import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Darts and the non-backtracking matrix

`DartGraph V D E` is a multigraph presented by its darts (oriented edges): every dart has a source, a reverse and an edge, and the two darts
of an edge are exchanged by `rev`. Loops and multiple edges are allowed. `B Y` is the 0/1 matrix of the relation "`d'` may follow `d` in a
walk without backtracking", restricted to the darts outside `Y`.
-/

set_option linter.unusedSectionVars false

namespace Cubic

open Finset

/-- A multigraph given by its darts. -/
structure DartGraph (V D E : Type*) where
  /-- the vertex where a dart starts -/
  src : D → V
  /-- the same edge in the opposite direction -/
  rev : D → D
  /-- the edge that carries the dart -/
  edge : D → E
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  edge_eq_iff : ∀ d d', edge d = edge d' ↔ d = d' ∨ d = rev d'

namespace DartGraph

variable {V D E : Type*} (G : DartGraph V D E)

/-- The vertex where a dart ends. -/
def tgt (d : D) : V := G.src (G.rev d)

@[simp] theorem src_rev (d : D) : G.src (G.rev d) = G.tgt d := rfl
@[simp] theorem tgt_rev (d : D) : G.tgt (G.rev d) = G.src d := by simp [tgt, G.rev_rev]

theorem rev_inj {d d' : D} (h : G.rev d = G.rev d') : d = d' := by
  rw [← G.rev_rev d, h, G.rev_rev]

@[simp] theorem edge_rev (d : D) : G.edge (G.rev d) = G.edge d := (G.edge_eq_iff _ _).2 (Or.inr rfl)

/-- `d'` may follow `d` in a non-backtracking walk that avoids `Y`. -/
def step (Y : Finset D) (d d' : D) : Prop := G.src d' = G.tgt d ∧ d' ≠ G.rev d ∧ d ∉ Y ∧ d' ∉ Y

/-- Every vertex is the source of exactly three darts (a loop counts twice). -/
def IsCubic [Fintype D] [DecidableEq V] : Prop := ∀ v, (univ.filter fun d => G.src d = v).card = 3

/-- `Y` contains the reverse of each of its darts. -/
def Symm (Y : Finset D) : Prop := ∀ d, d ∈ Y → G.rev d ∈ Y

variable {G} {Y : Finset D}

theorem Symm.iff (hY : G.Symm Y) (d : D) : G.rev d ∈ Y ↔ d ∈ Y :=
  ⟨fun h => by simpa [G.rev_rev] using hY _ h, hY d⟩

theorem step.rev (hY : G.Symm Y) {d d' : D} (h : G.step Y d d') : G.step Y (G.rev d') (G.rev d) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp [h1], fun h => h2 ?_, by rwa [hY.iff], by rwa [hY.iff]⟩
  rw [G.rev_rev] at h
  exact h.symm

theorem step_rev_iff (hY : G.Symm Y) (d d' : D) : G.step Y (G.rev d') (G.rev d) ↔ G.step Y d d' :=
  ⟨fun h => by simpa [G.rev_rev] using h.rev hY, fun h => h.rev hY⟩

variable [Fintype D] [DecidableEq D] (G) (Y)

open Classical in
/-- The non-backtracking matrix outside `Y`. -/
noncomputable def B : Matrix D D ℕ := fun d d' => if G.step Y d d' then 1 else 0

variable {G} {Y}

theorem B_apply_of {d d' : D} (h : G.step Y d d') : G.B Y d d' = 1 := by simp [B, h]
theorem B_apply_not {d d' : D} (h : ¬ G.step Y d d') : G.B Y d d' = 0 := by simp [B, h]
theorem B_ne_zero {d d' : D} : G.B Y d d' ≠ 0 ↔ G.step Y d d' := by
  by_cases h : G.step Y d d' <;> simp [B, h]
theorem B_le_one (d d' : D) : G.B Y d d' ≤ 1 := by
  by_cases h : G.step Y d d' <;> simp [B, h]

theorem B_rev (hY : G.Symm Y) (d d' : D) : G.B Y (G.rev d') (G.rev d) = G.B Y d d' := by
  by_cases h : G.step Y d d'
  · rw [B_apply_of h, B_apply_of (h.rev hY)]
  · rw [B_apply_not h, B_apply_not (fun h' => h ((step_rev_iff hY d d').1 h'))]

/-- Reversal as a permutation of the darts. -/
def revEquiv (G : DartGraph V D E) : D ≃ D := Function.Involutive.toPerm G.rev G.rev_rev

@[simp] theorem revEquiv_apply (d : D) : G.revEquiv d = G.rev d := rfl

theorem sum_rev {M : Type*} [AddCommMonoid M] (f : D → M) : ∑ d, f (G.rev d) = ∑ d, f d :=
  Equiv.sum_comp G.revEquiv f

theorem pow_rev (hY : G.Symm Y) (k : ℕ) (d d' : D) : (G.B Y ^ k) (G.rev d') (G.rev d) = (G.B Y ^ k) d d' := by
  induction k generalizing d d' with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    congr 1
    exact propext ⟨fun h => (G.rev_inj h).symm, fun h => by rw [h]⟩
  | succ k ih =>
    conv_lhs => rw [pow_succ', Matrix.mul_apply, ← sum_rev (G := G)]
    conv_rhs => rw [pow_succ, Matrix.mul_apply]
    refine sum_congr rfl fun e _ => ?_
    rw [B_rev hY, ih, mul_comm]

theorem pow_apply_add (k l : ℕ) (d d' : D) :
    (G.B Y ^ (k + l)) d d' = ∑ e, (G.B Y ^ k) d e * (G.B Y ^ l) e d' := by
  rw [pow_add, Matrix.mul_apply]

/-- Walks compose. -/
theorem pow_ne_zero_trans {k l : ℕ} {d e d' : D} (h : (G.B Y ^ k) d e ≠ 0) (h' : (G.B Y ^ l) e d' ≠ 0) :
    (G.B Y ^ (k + l)) d d' ≠ 0 := by
  rw [pow_apply_add]
  intro h0
  have := (Finset.sum_eq_zero_iff.1 h0) e (mem_univ _)
  exact (mul_ne_zero h h') this

theorem step.pow_ne_zero {d d' : D} (h : G.step Y d d') : (G.B Y ^ 1) d d' ≠ 0 := by
  rw [pow_one]; exact B_ne_zero.2 h

/-- The first step of a walk. -/
theorem exists_first {k : ℕ} {d d' : D} (h : (G.B Y ^ (k + 1)) d d' ≠ 0) :
    ∃ e, G.step Y d e ∧ (G.B Y ^ k) e d' ≠ 0 := by
  rw [pow_succ', Matrix.mul_apply] at h
  obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨e, B_ne_zero.1 (left_ne_zero_of_mul he), right_ne_zero_of_mul he⟩

/-- The last step of a walk. -/
theorem exists_last {k : ℕ} {d d' : D} (h : (G.B Y ^ (k + 1)) d d' ≠ 0) :
    ∃ e, (G.B Y ^ k) d e ≠ 0 ∧ G.step Y e d' := by
  rw [pow_succ, Matrix.mul_apply] at h
  obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨e, left_ne_zero_of_mul he, B_ne_zero.1 (right_ne_zero_of_mul he)⟩

section Cubic

variable [DecidableEq V] (hG : G.IsCubic)
include hG

/-- After a dart there are exactly two darts that do not backtrack. -/
theorem card_next (d : D) : (univ.filter fun e => G.src e = G.tgt d ∧ e ≠ G.rev d).card = 2 := by
  have h : (univ.filter fun e => G.src e = G.tgt d ∧ e ≠ G.rev d) =
      (univ.filter fun e => G.src e = G.tgt d).erase (G.rev d) := by
    ext e; simp [and_comm]
  rw [h, card_erase_of_mem (by simp), hG]

theorem row_sum_le (d : D) : ∑ e, G.B Y d e ≤ 2 := by
  classical
  rw [← card_next hG d, card_filter]
  refine sum_le_sum fun e _ => ?_
  by_cases h : G.step Y d e
  · rw [B_apply_of h, ite_eq_left ⟨h.1, h.2.1⟩]
  · rw [B_apply_not h]; exact Nat.zero_le _

theorem col_sum_le (hY : G.Symm Y) (d : D) : ∑ e, G.B Y e d ≤ 2 := by
  rw [← sum_rev (G := G)]
  refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) (row_sum_le (Y := Y) hG (G.rev d))
  rw [← B_rev hY, G.rev_rev]

theorem row_sum_pow_le (k : ℕ) (d : D) : ∑ e, (G.B Y ^ k) d e ≤ 2 ^ k := by
  induction k generalizing d with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ' (G.B Y), Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum]
    calc ∑ x, G.B Y d x * ∑ e, (G.B Y ^ k) x e ≤ ∑ x, G.B Y d x * 2 ^ k :=
          sum_le_sum fun x _ => Nat.mul_le_mul_left _ (ih x)
      _ = (∑ x, G.B Y d x) * 2 ^ k := by rw [sum_mul]
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_right _ (row_sum_le hG d)
      _ = 2 ^ (k + 1) := by ring

theorem col_sum_pow_le (hY : G.Symm Y) (k : ℕ) (d : D) : ∑ e, (G.B Y ^ k) e d ≤ 2 ^ k := by
  rw [← sum_rev (G := G)]
  refine le_trans (le_of_eq (sum_congr rfl fun e _ => ?_)) (row_sum_pow_le (Y := Y) hG k (G.rev d))
  rw [← pow_rev hY, G.rev_rev]

theorem card_darts [Fintype V] : Fintype.card D = 3 * Fintype.card V := by
  have h := card_eq_sum_card_fiberwise (f := G.src) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  rw [card_univ] at h
  rw [h, sum_congr rfl fun v _ => hG v]
  simp [mul_comm]

/-- **The cubic identity**: two darts with a common predecessor are equal or one follows the reverse of the other. -/
theorem sum_mul_le (hY : G.Symm Y) (e e' : D) :
    ∑ d, G.B Y d e * G.B Y d e' ≤ (if e = e' then 2 else 0) + G.B Y (G.rev e) e' := by
  classical
  by_cases h : e = e'
  · subst h
    rw [ite_eq_left rfl]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans (sum_le_sum fun d _ => ?_) (col_sum_le hG hY e)
    exact (Nat.mul_le_mul_left _ (B_le_one d e)).trans (le_of_eq (mul_one _))
  · rw [ite_eq_right h, zero_add]
    by_cases hs : ∃ d, G.step Y d e ∧ G.step Y d e'
    · obtain ⟨d₀, h1, h2⟩ := hs
      have hst : G.step Y (G.rev e) e' :=
        ⟨by simp [h1.1, h2.1], fun h' => h (by rw [h', G.rev_rev]), by rw [hY.iff]; exact h1.2.2.2, h2.2.2.2⟩
      rw [B_apply_of hst]
      -- the three darts at the common source are `e`, `e'` and `rev d`
      have hone : ∀ d, G.step Y d e → G.step Y d e' → d = d₀ := by
        intro d h3 h4
        by_contra hne
        have h5 : ({e, e', G.rev d, G.rev d₀} : Finset D) ⊆ univ.filter fun x => G.src x = G.src e := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          simp only [mem_filter, mem_univ, true_and]
          rcases hx with rfl | rfl | rfl | rfl
          · rfl
          · rw [h1.1, h2.1]
          · rw [h3.1]; rfl
          · rw [h1.1]; rfl
        have h6 := card_le_card h5
        rw [hG] at h6
        have h7 : ({e, e', G.rev d, G.rev d₀} : Finset D).card = 4 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp only [mem_singleton]; exact fun h => hne (G.rev_inj h)
          · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h4.2.1, h2.2.1⟩
          · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h, h3.2.1, h1.2.1⟩
        omega
      calc ∑ d, G.B Y d e * G.B Y d e' ≤ ∑ d, (if d = d₀ then 1 else 0) := by
            refine sum_le_sum fun d _ => ?_
            by_cases h3 : G.step Y d e
            · by_cases h4 : G.step Y d e'
              · rw [B_apply_of h3, B_apply_of h4, ite_eq_left (hone d h3 h4)]
              · rw [B_apply_not h4]; simp
            · rw [B_apply_not h3]; simp
        _ = 1 := by simp
    · refine le_trans (le_of_eq (sum_eq_zero fun d _ => ?_)) (Nat.zero_le _)
      by_cases h3 : G.step Y d e
      · rw [B_apply_not (d' := e') fun h4 => hs ⟨d, h3, h4⟩, mul_zero]
      · rw [B_apply_not h3, zero_mul]

end Cubic

end DartGraph

end Cubic
