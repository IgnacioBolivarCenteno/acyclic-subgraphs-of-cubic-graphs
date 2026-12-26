import Cubic.Girth
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Closed walks as functions on `ZMod N`

A closed walk of length `N` is a function `w : ZMod N → D` with `step (w i) (w (i + 1))` for all `i`. This file counts them through the
entries of the powers of `B`, bounds the number of *bad* ones (step C of `README.md`) and shows that good ones have distinct vertices.
-/

set_option linter.unusedSectionVars false

namespace Cubic

open Finset

namespace DartGraph

variable {V D E : Type*} {G : DartGraph V D E} {Y : Finset D}

variable (G Y) in
/-- A closed non-backtracking walk of length `N` outside `Y`. -/
def IsClosedWalk {N : ℕ} (w : ZMod N → D) : Prop := ∀ i, G.step Y (w i) (w (i + 1))

variable [Fintype D] [DecidableEq D]

/-! ### Chains -/

open Classical in
variable (G Y) in
/-- The walks of `k` steps from `d` to `d'`. -/
noncomputable def chains (k : ℕ) (d d' : D) : Finset (Fin (k + 1) → D) :=
  univ.filter fun p => p 0 = d ∧ p (Fin.last k) = d' ∧ ∀ i : Fin k, G.step Y (p i.castSucc) (p i.succ)

theorem mem_chains {k : ℕ} {d d' : D} {p : Fin (k + 1) → D} :
    p ∈ chains G Y k d d' ↔ p 0 = d ∧ p (Fin.last k) = d' ∧ ∀ i : Fin k, G.step Y (p i.castSucc) (p i.succ) := by
  simp [chains]

/-- The entries of `B ^ k` count walks. -/
theorem card_chains (k : ℕ) (d d' : D) : (chains G Y k d d').card = (G.B Y ^ k) d d' := by
  classical
  induction k generalizing d with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : d = d'
    · rw [ite_eq_left h, card_eq_one]
      refine ⟨fun _ => d, ?_⟩
      ext p
      rw [mem_chains, mem_singleton]
      constructor
      · rintro ⟨h1, -, -⟩
        funext i
        rw [show i = 0 from Fin.ext (by omega), h1]
      · rintro rfl
        exact ⟨rfl, h, fun i => i.elim0⟩
    · rw [ite_eq_right h, card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_chains] at hp
      exact h (hp.1.symm.trans hp.2.1)
  | succ k ih =>
    have h1 : chains G Y (k + 1) d d' = (univ.filter fun e => G.step Y d e).biUnion fun e =>
        (chains G Y k e d').image (Fin.cons (α := fun _ => D) d) := by
      ext p
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_image, mem_chains]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨p 1, ?_, Fin.tail p, ⟨rfl, ?_, fun i => ?_⟩, ?_⟩
        · have := h3 0
          rwa [Fin.castSucc_zero, h1] at this
        · rw [← h2]; rfl
        · exact h3 i.succ
        · rw [← h1]; exact Fin.cons_self_tail p
      · rintro ⟨e, h1, q, ⟨h2, h3, h4⟩, rfl⟩
        refine ⟨rfl, ?_, fun i => ?_⟩
        · rw [← h3]; rfl
        · refine Fin.cases ?_ (fun j => ?_) i
          · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h2]; exact h1
          · exact h4 j
    rw [h1, card_biUnion]
    · rw [pow_succ' (G.B Y), Matrix.mul_apply, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases h : G.step Y d e
      · rw [ite_eq_left h, B_apply_of h, one_mul, card_image_of_injective _ (Fin.cons_right_injective _), ih]
      · rw [ite_eq_right h, B_apply_not h, zero_mul]
    · intro e _ e' _ hne
      refine disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', hqq⟩ := mem_image.1 hp'
      have := Fin.cons_right_injective (α := fun _ => D) d hqq
      rw [mem_chains] at hq hq'
      exact hne (by rw [← hq.1, ← hq'.1, this])

/-! ### Closed walks -/

section Closed

variable {N : ℕ}

theorem IsClosedWalk.pow_ne_zero {w : ZMod N → D} (hw : G.IsClosedWalk Y w) (i : ZMod N) (k : ℕ) :
    (G.B Y ^ k) (w i) (w (i + k)) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine pow_ne_zero_trans ih (step.pow_ne_zero ?_)
    have := hw (i + k)
    rwa [Nat.cast_succ, ← add_assoc]

theorem IsClosedWalk.notMem {w : ZMod N → D} (hw : G.IsClosedWalk Y w) (i : ZMod N) : w i ∉ Y := (hw i).2.2.1

theorem IsClosedWalk.src_succ {w : ZMod N → D} (hw : G.IsClosedWalk Y w) (i : ZMod N) :
    G.src (w (i + 1)) = G.tgt (w i) := (hw i).1

theorem IsClosedWalk.rotate {w : ZMod N → D} (hw : G.IsClosedWalk Y w) (a : ZMod N) :
    G.IsClosedWalk Y fun i => w (a + i) := by
  intro i
  have := hw (a + i)
  rwa [add_assoc] at this

/-- If two vertices of a closed walk coincide, a shorter part of it closes up. -/
theorem IsClosedWalk.exists_shorter {w : ZMod N → D} (hw : G.IsClosedWalk Y w) (r : ℕ) (hr : 1 ≤ r) (i : ZMod N)
    (h : G.src (w i) = G.src (w (i + r))) : ∃ (i' : ZMod N) (ρ : ℕ), ρ + 1 ≤ r ∧ G.step Y (w (i' + ρ)) (w i') := by
  induction r using Nat.strong_induction_on generalizing i with
  | _ r ih =>
    obtain ⟨ρ, rfl⟩ : ∃ ρ, r = ρ + 1 := ⟨r - 1, by omega⟩
    have h1 : G.src (w i) = G.tgt (w (i + ρ)) := by
      rw [h, Nat.cast_succ, ← add_assoc, hw.src_succ]
    by_cases hrev : w i = G.rev (w (i + ρ))
    · match ρ with
      | 0 => exact absurd hrev.symm (by simpa using G.rev_ne (w i))
      | 1 =>
        have h2 := (hw i).2.1
        rw [Nat.cast_one] at hrev
        exact absurd (by rw [hrev, G.rev_rev]) h2
      | ρ' + 2 =>
        have h3 : G.src (w (i + 1)) = G.src (w (i + 1 + ((ρ' + 1 : ℕ) : ZMod N))) := by
          rw [hw.src_succ, hrev, tgt_rev]
          congr 2
          push_cast; ring
        obtain ⟨i', ρ'', h4, h5⟩ := ih (ρ' + 1) (by omega) (by omega) (i + 1) h3
        exact ⟨i', ρ'', by omega, h5⟩
    · exact ⟨i, ρ, le_rfl, h1, hrev, hw.notMem _, hw.notMem _⟩

variable [NeZero N]

theorem exists_natCast (i j : ZMod N) : ∃ r : ℕ, r < N ∧ j = i + r :=
  ⟨(j - i).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩

theorem IsClosedWalk.exists_step_of_not_injective {w : ZMod N → D} (hw : G.IsClosedWalk Y w)
    (h : ¬ Function.Injective fun i => G.src (w i)) :
    ∃ (i : ZMod N) (ρ : ℕ), ρ + 1 < N ∧ G.step Y (w (i + ρ)) (w i) := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  obtain ⟨r, hr, rfl⟩ := exists_natCast i j
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; simp at hne
    · exact h0
  obtain ⟨i', ρ, h1, h2⟩ := hw.exists_shorter r hr1 i hij
  exact ⟨i', ρ, by omega, h2⟩

/-- A shortest closed walk has distinct vertices. -/
theorem IsClosedWalk.injective_of_noShort {w : ZMod N → D} (hw : G.IsClosedWalk Y w) (h : G.NoShort Y (N - 1)) :
    Function.Injective fun i => G.src (w i) := by
  by_contra hinj
  obtain ⟨i, ρ, h1, h2⟩ := hw.exists_step_of_not_injective hinj
  exact pow_ne_zero_trans (hw.pow_ne_zero i ρ) h2.pow_ne_zero (h (ρ + 1) (by omega) (by omega) _)

open Classical in
variable (G Y N) in
/-- All closed walks of length `N`. -/
noncomputable def closedWalks : Finset (ZMod N → D) := univ.filter fun w => G.IsClosedWalk Y w

theorem mem_closedWalks {w : ZMod N → D} : w ∈ closedWalks G Y N ↔ G.IsClosedWalk Y w := by simp [closedWalks]

/-- A walk that returns to its first dart gives a closed walk. -/
theorem isClosedWalk_of_chain {d : D} {p : Fin (N + 1) → D} (hp : p ∈ chains G Y N d d) :
    G.IsClosedWalk Y fun i : ZMod N => p ⟨i.val, (ZMod.val_lt i).trans (Nat.lt_succ_self N)⟩ := by
  rw [mem_chains] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  intro i
  have h4 := h3 ⟨i.val, ZMod.val_lt i⟩
  have h5 : p ⟨(i + 1).val, (ZMod.val_lt (i + 1)).trans (Nat.lt_succ_self N)⟩ = p (Fin.succ ⟨i.val, ZMod.val_lt i⟩) := by
    have h6 : (i + 1).val = (i.val + 1) % N := by
      conv_lhs => rw [← ZMod.natCast_zmod_val i, ← Nat.cast_succ, ZMod.val_natCast]
    rcases Nat.lt_or_ge (i.val + 1) N with h7 | h7
    · congr 1
      ext
      simp only [Fin.val_succ]
      rw [h6, Nat.mod_eq_of_lt h7]
    · have h8 : i.val + 1 = N := le_antisymm (ZMod.val_lt i) h7
      have h9 : (⟨(i + 1).val, (ZMod.val_lt (i + 1)).trans (Nat.lt_succ_self N)⟩ : Fin (N + 1)) = 0 := by
        refine Fin.ext ?_
        show (i + 1).val = 0
        rw [h6, h8, Nat.mod_self]
      have h10 : Fin.succ ⟨i.val, ZMod.val_lt i⟩ = Fin.last N := by
        ext
        simp only [Fin.val_succ, Fin.val_last]; exact h8
      rw [h9, h10, h1, h2]
  show G.step Y (p ⟨i.val, _⟩) (p ⟨(i + 1).val, _⟩)
  rw [h5]
  exact h4

theorem tau_le_card : tau G Y N ≤ (closedWalks G Y N).card := by
  classical
  have h1 : (closedWalks G Y N).card = ∑ d, ((closedWalks G Y N).filter fun w => w 0 = d).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  rw [h1]
  refine sum_le_sum fun d _ => ?_
  rw [← card_chains]
  refine card_le_card_of_injOn (fun p i => p ⟨i.val, (ZMod.val_lt i).trans (Nat.lt_succ_self N)⟩) ?_ ?_
  · intro p hp
    have hp' := mem_chains.1 hp
    refine mem_coe.2 (mem_filter.2 ⟨mem_closedWalks.2 (isClosedWalk_of_chain hp), ?_⟩)
    rw [← hp'.1]
    exact congrArg p (Fin.ext (by simp))
  · intro p hp q hq hpq
    have hp' := mem_chains.1 hp
    have hq' := mem_chains.1 hq
    funext j
    rcases Nat.lt_or_ge j.val N with h | h
    · have h2 := congrFun hpq ((j.val : ℕ) : ZMod N)
      have h3 : (((j.val : ℕ) : ZMod N)).val = j.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]
      simp only [h3] at h2
      exact h2
    · have h2 : j = Fin.last N := by ext; have := j.isLt; simp only [Fin.val_last]; omega
      rw [h2, hp'.2.1, hq'.2.1]

/-- Closed walks through two given darts at distance `ρ`. -/
theorem card_two_point_le (ρ : ℕ) (hρ : ρ ≤ N) (d e : D) :
    ((closedWalks G Y N).filter fun w => w 0 = d ∧ w (ρ : ZMod N) = e).card ≤ (G.B Y ^ ρ) d e * (G.B Y ^ (N - ρ)) e d := by
  classical
  rw [← card_chains, ← card_chains, ← card_product]
  refine card_le_card_of_injOn (fun w => (fun j : Fin (ρ + 1) => w ((j.val : ℕ) : ZMod N),
    fun j : Fin (N - ρ + 1) => w (((ρ + j.val : ℕ)) : ZMod N))) ?_ ?_
  · intro w hw
    obtain ⟨hw, h1, h2⟩ := mem_filter.1 (mem_coe.1 hw)
    rw [mem_closedWalks] at hw
    refine mem_coe.2 (mem_product.2 ⟨mem_chains.2 ⟨?_, ?_, fun i => ?_⟩, mem_chains.2 ⟨?_, ?_, fun i => ?_⟩⟩)
    · simpa using h1
    · simpa using h2
    · have := hw ((i.val : ℕ) : ZMod N)
      simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ] using this
    · simpa using h2
    · have h3 : ρ + (N - ρ) = N := by omega
      simp only [Fin.val_last, h3, ZMod.natCast_self]
      exact h1
    · have := hw (((ρ + i.val : ℕ)) : ZMod N)
      simpa only [Fin.val_castSucc, Fin.val_succ, ← add_assoc, Nat.cast_succ] using this
  · intro w _ w' _ hww
    rw [Prod.mk.injEq] at hww
    funext i
    rw [← ZMod.natCast_zmod_val i]
    have hi := ZMod.val_lt i
    rcases Nat.lt_or_ge i.val (ρ + 1) with h | h
    · exact congrFun hww.1 ⟨i.val, h⟩
    · have := congrFun hww.2 ⟨i.val - ρ, by omega⟩
      have h3 : ρ + (i.val - ρ) = i.val := by omega
      simpa only [h3] using this

variable (G Y) in
/-- A closed walk is bad if a long part of it is closed up by a walk of at most `t + 1` steps. -/
def Bad (s t : ℕ) (w : ZMod N → D) : Prop :=
  ∃ (i : ZMod N) (ρ b : ℕ), ρ + s ≤ N ∧ b ≤ t ∧ (G.B Y ^ (b + 1)) (w (i + ρ)) (w i) ≠ 0

variable [DecidableEq V]

open Classical in
/-- **Step C**: few closed walks are bad. -/
theorem card_bad_le {s : ℕ} (hG : G.IsCubic) (hY : G.Symm Y) (hs : G.NoShort Y (2 * s)) (t : ℕ) :
    ((closedWalks G Y N).filter fun w => G.Bad Y s t w).card ≤
      N * ∑ ρ ∈ (range (N + 1)).filter (fun ρ => ρ + s ≤ N), ∑ b ∈ range (t + 1), 2 ^ (N - ρ - s) * tau G Y (ρ + (b + 1)) := by
  set R := (range (N + 1)).filter (fun ρ => ρ + s ≤ N) with hR
  -- one position, one length, one ear length
  have h1 : ∀ i : ZMod N, ∀ ρ ∈ R, ∀ b,
      ((closedWalks G Y N).filter fun w => (G.B Y ^ (b + 1)) (w (i + ρ)) (w i) ≠ 0).card ≤
        2 ^ (N - ρ - s) * tau G Y (ρ + (b + 1)) := by
    intro i ρ hρ b
    have hρ' : ρ + s ≤ N := (mem_filter.1 hρ).2
    have h2 : ((closedWalks G Y N).filter fun w => (G.B Y ^ (b + 1)) (w (i + ρ)) (w i) ≠ 0).card ≤
        ((closedWalks G Y N).filter fun w => (G.B Y ^ (b + 1)) (w ρ) (w 0) ≠ 0).card := by
      refine card_le_card_of_injOn (fun w j => w (i + j)) ?_ ?_
      · intro w hw
        obtain ⟨hw, h⟩ := mem_filter.1 (mem_coe.1 hw)
        refine mem_coe.2 (mem_filter.2 ⟨mem_closedWalks.2 ((mem_closedWalks.1 hw).rotate i), ?_⟩)
        simpa using h
      · intro w _ w' _ hww
        funext j
        have := congrFun hww (j - i)
        simpa using this
    refine h2.trans ?_
    have h3 : ((closedWalks G Y N).filter fun w => (G.B Y ^ (b + 1)) (w ρ) (w 0) ≠ 0) ⊆
        (univ : Finset (D × D)).biUnion fun q => if (G.B Y ^ (b + 1)) q.2 q.1 ≠ 0 then
          (closedWalks G Y N).filter fun w => w 0 = q.1 ∧ w (ρ : ZMod N) = q.2 else ∅ := by
      intro w hw
      obtain ⟨hw, h⟩ := mem_filter.1 hw
      refine mem_biUnion.2 ⟨(w 0, w ρ), mem_univ _, ?_⟩
      rw [ite_eq_left h]
      exact mem_filter.2 ⟨hw, rfl, rfl⟩
    refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
    rw [Fintype.sum_prod_type, tau, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [pow_apply_add, mul_sum]
    refine sum_le_sum fun e _ => ?_
    by_cases h : (G.B Y ^ (b + 1)) e d = 0
    · simp [h]
    · rw [ite_eq_left h]
      refine (card_two_point_le ρ (by omega) d e).trans ?_
      have h4 : (G.B Y ^ (N - ρ)) e d ≤ 2 ^ (N - ρ - s) := by
        have := pow_le hG hY hs (N - ρ - s) e d
        rwa [show N - ρ - s + s = N - ρ by omega] at this
      calc (G.B Y ^ ρ) d e * (G.B Y ^ (N - ρ)) e d ≤ (G.B Y ^ ρ) d e * 2 ^ (N - ρ - s) := Nat.mul_le_mul_left _ h4
        _ = 2 ^ (N - ρ - s) * ((G.B Y ^ ρ) d e * 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 h))
  have h2 : ((closedWalks G Y N).filter fun w => G.Bad Y s t w) ⊆
      (univ : Finset (ZMod N)).biUnion fun i => R.biUnion fun ρ => (range (t + 1)).biUnion fun b =>
        (closedWalks G Y N).filter fun w => (G.B Y ^ (b + 1)) (w (i + ρ)) (w i) ≠ 0 := by
    intro w hw
    obtain ⟨hw, i, ρ, b, h3, h4, h5⟩ := mem_filter.1 hw
    refine mem_biUnion.2 ⟨i, mem_univ _, mem_biUnion.2 ⟨ρ, ?_, mem_biUnion.2 ⟨b, ?_, mem_filter.2 ⟨hw, h5⟩⟩⟩⟩
    · rw [hR, mem_filter, mem_range]; omega
    · rw [mem_range]; omega
  refine (card_le_card h2).trans (card_biUnion_le.trans ?_)
  calc ∑ i : ZMod N, _ ≤ ∑ _i : ZMod N, ∑ ρ ∈ R, ∑ b ∈ range (t + 1), 2 ^ (N - ρ - s) * tau G Y (ρ + (b + 1)) :=
        sum_le_sum fun i _ => card_biUnion_le.trans (sum_le_sum fun ρ hρ => card_biUnion_le.trans
          (sum_le_sum fun b _ => h1 i ρ hρ b))
    _ = _ := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]

/-- A good closed walk has distinct vertices. -/
theorem IsClosedWalk.injective_of_good {s t : ℕ} {w : ZMod N → D} (hw : G.IsClosedWalk Y w) (hs : G.NoShort Y (2 * s))
    (hgood : ¬ G.Bad Y s t w) : Function.Injective fun i => G.src (w i) := by
  by_contra hinj
  obtain ⟨i, ρ, h1, h2⟩ := hw.exists_step_of_not_injective hinj
  rcases Nat.lt_or_ge N (ρ + s) with h3 | h3
  · have h4 := hw.pow_ne_zero (i + ρ + 1) (N - ρ - 2)
    refine h4 (pow_eq_zero_of_loop hs _ (by omega) _ _ (hw.notMem _) ?_)
    rw [hw.src_succ, ← h2.1, ← hw.src_succ]
    congr 2
    have h5 : ((N - ρ - 2 : ℕ) : ZMod N) + ((ρ + 2 : ℕ) : ZMod N) = 0 := by
      rw [← Nat.cast_add, show N - ρ - 2 + (ρ + 2) = N by omega, ZMod.natCast_self]
    push_cast at h5
    linear_combination (-1 : ZMod N) * h5
  · exact hgood ⟨i, ρ, 0, h3, Nat.zero_le _, h2.pow_ne_zero⟩

end Closed

end DartGraph

end Cubic
