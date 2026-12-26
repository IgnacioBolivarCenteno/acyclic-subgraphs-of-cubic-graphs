import Cubic.Count

/-!
# Consequences of a girth condition

`NoShort Y m` says that there is no closed non-backtracking walk of length between 1 and `m` outside `Y`. Step B of `README.md`.
-/

set_option linter.unusedSectionVars false

namespace Cubic

open Finset

namespace DartGraph

variable {V D E : Type*} {G : DartGraph V D E} {Y : Finset D} [Fintype D] [DecidableEq D]

variable (G Y) in
/-- No closed non-backtracking walk of length `1, …, m` avoids `Y`. -/
def NoShort (m : ℕ) : Prop := ∀ k, 1 ≤ k → k ≤ m → ∀ d, (G.B Y ^ k) d d = 0

theorem two_of_sum {ι : Type*} [Fintype ι] (f : ι → ℕ) (h1 : ∀ i, f i ≤ 1) (h2 : 2 ≤ ∑ i, f i) :
    ∃ i j, i ≠ j ∧ f i ≠ 0 ∧ f j ≠ 0 := by
  classical
  have h3 : ∑ i, f i ≤ (univ.filter fun i => f i ≠ 0).card := by
    rw [card_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases h : f i = 0
    · simp [h]
    · simpa [h] using h1 i
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (lt_of_lt_of_le one_lt_two (h2.trans h3))
  exact ⟨i, j, hij, (mem_filter.1 hi).2, (mem_filter.1 hj).2⟩

theorem two_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) {i j : ι} (hij : i ≠ j) (hi : f i ≠ 0) (hj : f j ≠ 0) :
    2 ≤ ∑ i, f i := by
  have h : ∑ x ∈ ({i, j} : Finset ι), f x ≤ ∑ x, f x := sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair hij] at h
  omega

/-- The two darts at the ends of a nonempty walk avoid `Y`. -/
theorem notMem_of_pow {k : ℕ} {d d' : D} (h : (G.B Y ^ k) d d' ≠ 0) (hd : d ∉ Y) : d' ∉ Y := by
  cases k with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    have : d = d' := by by_contra hne; simp [hne] at h
    rwa [← this]
  | succ k => obtain ⟨e, _, h2⟩ := exists_last h; exact h2.2.2.2

/-- A walk of at most `s + 1` steps is determined by its end darts. -/
theorem pow_le_one {s : ℕ} (hY : G.Symm Y) (hs : G.NoShort Y (2 * s)) (k : ℕ) (hk : k ≤ s + 1) (d d' : D) :
    (G.B Y ^ k) d d' ≤ 1 := by
  induction k using Nat.strong_induction_on generalizing d d' with
  | _ k ih =>
    match k with
    | 0 => rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | 1 => rw [pow_one]; exact B_le_one _ _
    | m + 2 =>
      by_contra hcon
      push Not at hcon
      rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ' (G.B Y), Matrix.mul_apply] at hcon
      obtain ⟨e₁, e₂, hne, h1, h2⟩ := two_of_sum (fun e => G.B Y d e * (G.B Y ^ (m + 1)) e d')
        (fun e => (Nat.mul_le_mul (B_le_one _ _) (ih (m + 1) (by omega) (by omega) e d')).trans (le_of_eq (mul_one 1))) hcon
      have h1a := B_ne_zero.1 (left_ne_zero_of_mul h1)
      have h2a := B_ne_zero.1 (left_ne_zero_of_mul h2)
      obtain ⟨x₁, h1b, h1c⟩ := exists_last (right_ne_zero_of_mul h1)
      obtain ⟨x₂, h2b, h2c⟩ := exists_last (right_ne_zero_of_mul h2)
      by_cases hx : x₁ = x₂
      · subst hx
        have h3 := ih (m + 1) (by omega) (by omega) d x₁
        rw [pow_succ' (G.B Y), Matrix.mul_apply] at h3
        have h4 := two_le_sum (fun e => G.B Y d e * (G.B Y ^ m) e x₁) hne
          (mul_ne_zero (B_ne_zero.2 h1a) h1b) (mul_ne_zero (B_ne_zero.2 h2a) h2b)
        omega
      · have h3 : G.step Y x₁ (G.rev x₂) :=
          ⟨by rw [src_rev, ← h2c.1, h1c.1], fun h => hx (G.rev_inj h).symm, h1c.2.2.1, by rw [hY.iff]; exact h2c.2.2.1⟩
        have h4 : G.step Y (G.rev e₂) e₁ :=
          ⟨by rw [tgt_rev, h1a.1, h2a.1], by rw [G.rev_rev]; exact hne, by rw [hY.iff]; exact h2a.2.2.2, h1a.2.2.2⟩
        have h5 : (G.B Y ^ m) (G.rev x₂) (G.rev e₂) ≠ 0 := by rw [pow_rev hY]; exact h2b
        have h6 := pow_ne_zero_trans (pow_ne_zero_trans (pow_ne_zero_trans h1b h3.pow_ne_zero) h5) h4.pow_ne_zero
        exact h6 (hs _ (by omega) (by omega) e₁)

theorem pow_le [DecidableEq V] {s : ℕ} (hG : G.IsCubic) (hY : G.Symm Y) (hs : G.NoShort Y (2 * s)) (k : ℕ) (d d' : D) :
    (G.B Y ^ (k + s)) d d' ≤ 2 ^ k := by
  rw [pow_apply_add]
  refine le_trans (sum_le_sum fun e _ => ?_) (row_sum_pow_le (Y := Y) hG k d)
  exact (Nat.mul_le_mul_left _ (pow_le_one hY hs s (by omega) e d')).trans (le_of_eq (mul_one _))

/-- No short walk returns to the vertex where it started. -/
theorem pow_eq_zero_of_loop {m : ℕ} (hs : G.NoShort Y m) (k : ℕ) (hk : k + 1 ≤ m) (d d' : D)
    (hd : d ∉ Y) (h : G.src d = G.tgt d') : (G.B Y ^ k) d d' = 0 := by
  induction k using Nat.strong_induction_on generalizing d d' with
  | _ k ih =>
    by_contra hcon
    by_cases hrev : d = G.rev d'
    · match k with
      | 0 =>
        rw [pow_zero, Matrix.one_apply] at hcon
        have h1 : d = d' := by by_contra hne; simp [hne] at hcon
        exact G.rev_ne d' (hrev.symm.trans h1)
      | 1 =>
        rw [pow_one] at hcon
        have h1 := B_ne_zero.1 hcon
        exact h1.2.1 (by rw [hrev, G.rev_rev])
      | m' + 2 =>
        obtain ⟨e, h1, h2⟩ := exists_first hcon
        obtain ⟨x, h3, h4⟩ := exists_last h2
        refine h3 (ih m' (by omega) (by omega) e x h1.2.2.2 ?_)
        rw [h1.1, hrev, tgt_rev, h4.1]
    · have h1 : G.step Y d' d := ⟨h, hrev, notMem_of_pow hcon hd, hd⟩
      exact pow_ne_zero_trans hcon h1.pow_ne_zero (hs (k + 1) (by omega) hk d)

end DartGraph

end Cubic
