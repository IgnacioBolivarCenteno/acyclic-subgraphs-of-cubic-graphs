import Cubic.Dart
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Nat

/-!
# Many closed non-backtracking walks

`tau Y N` is the number of rooted closed non-backtracking walks of length `N` outside `Y`. Step A of `README.md`:
`∑_{N ≤ 4 k₀} tau N / 2^N ≥ k₀ / 8` as soon as `2^k₀ ≥ 24 n` and `Y` is small.
-/

set_option linter.unusedSectionVars false

namespace Cubic

open Finset

namespace DartGraph

variable {V D E : Type*} {G : DartGraph V D E} {Y : Finset D} [Fintype D] [DecidableEq D]

variable (G Y) in
/-- The number of rooted closed non-backtracking walks of length `N`. -/
noncomputable def tau (N : ℕ) : ℕ := ∑ d, (G.B Y ^ N) d d

variable (G Y) in
/-- The number of pairs of walks of `k` steps with the same first and the same last dart. -/
noncomputable def pairs (k : ℕ) : ℕ := ∑ d, ∑ d', (G.B Y ^ k) d d' ^ 2

variable (G Y) in
/-- The number of walks of `j` steps from the reverse of a dart to that dart. -/
noncomputable def lolly (j : ℕ) : ℕ := ∑ d, (G.B Y ^ j) (G.rev d) d

theorem pairs_zero : pairs G Y 0 = Fintype.card D := by
  simp [pairs, Matrix.one_apply, ite_pow]

theorem lolly_one : lolly G Y 1 = 0 := by
  refine sum_eq_zero fun d _ => ?_
  rw [pow_one]
  exact B_apply_not fun h => h.2.1 (G.rev_rev d).symm

variable [DecidableEq V] (hG : G.IsCubic) (hY : G.Symm Y)
include hG hY

theorem pairs_succ_le (k : ℕ) : pairs G Y (k + 1) ≤ 2 * pairs G Y k + lolly G Y (2 * k + 1) := by
  have h1 : pairs G Y (k + 1) = ∑ d', ∑ e, ∑ e', (∑ d, G.B Y d e * G.B Y d e') *
      ((G.B Y ^ k) e d' * (G.B Y ^ k) e' d') := by
    unfold pairs
    rw [sum_comm]
    refine sum_congr rfl fun d' _ => ?_
    have : ∀ d, (G.B Y ^ (k + 1)) d d' ^ 2 = ∑ e, ∑ e', (G.B Y d e * G.B Y d e') *
        ((G.B Y ^ k) e d' * (G.B Y ^ k) e' d') := by
      intro d
      rw [pow_succ' (G.B Y), Matrix.mul_apply, sq, sum_mul_sum]
      exact sum_congr rfl fun e _ => sum_congr rfl fun e' _ => by ring
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun e' _ => by rw [sum_mul]
  have h2 : pairs G Y (k + 1) ≤ ∑ d', ∑ e, ∑ e', ((if e = e' then 2 else 0) + G.B Y (G.rev e) e') *
      ((G.B Y ^ k) e d' * (G.B Y ^ k) e' d') := by
    rw [h1]
    exact sum_le_sum fun d' _ => sum_le_sum fun e _ => sum_le_sum fun e' _ =>
      Nat.mul_le_mul_right _ (sum_mul_le hG hY e e')
  refine h2.trans (le_of_eq ?_)
  simp only [add_mul, sum_add_distrib]
  congr 1
  · unfold pairs
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d' _ => ?_
    simp [ite_mul, sq]
  · unfold lolly
    refine sum_congr rfl fun d' _ => ?_
    have h3 : 2 * k + 1 = k + (k + 1) := by ring
    rw [h3, pow_apply_add]
    refine Eq.trans ?_ (sum_rev (G := G) fun e => (G.B Y ^ k) (G.rev d') e * (G.B Y ^ (k + 1)) e d')
    refine sum_congr rfl fun e _ => ?_
    rw [pow_rev hY, pow_succ' (G.B Y), Matrix.mul_apply, mul_sum]
    exact sum_congr rfl fun e' _ => by ring

theorem lolly_succ_le (j : ℕ) : lolly G Y (j + 2) ≤ 2 * lolly G Y j + tau G Y (j + 1) := by
  have h1 : lolly G Y (j + 2) = ∑ e, ∑ e', (∑ d, G.B Y (G.rev d) e * G.B Y e' d) * (G.B Y ^ j) e e' := by
    unfold lolly
    have : ∀ d, (G.B Y ^ (j + 2)) (G.rev d) d = ∑ e, ∑ e', (G.B Y (G.rev d) e * G.B Y e' d) * (G.B Y ^ j) e e' := by
      intro d
      rw [show j + 2 = (j + 1) + 1 from rfl, pow_succ' (G.B Y), Matrix.mul_apply]
      refine sum_congr rfl fun e _ => ?_
      rw [pow_succ (G.B Y), Matrix.mul_apply, mul_sum]
      exact sum_congr rfl fun e' _ => by ring
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun e' _ => by rw [sum_mul]
  have h2 : ∀ e e', ∑ d, G.B Y (G.rev d) e * G.B Y e' d ≤ (if e = G.rev e' then 2 else 0) + G.B Y e' e := by
    intro e e'
    have h := sum_mul_le hG hY e (G.rev e')
    rw [B_rev hY, ← sum_rev (G := G)] at h
    simpa only [B_rev hY] using h
  rw [h1]
  refine (sum_le_sum fun e _ => sum_le_sum fun e' _ => Nat.mul_le_mul_right _ (h2 e e')).trans (le_of_eq ?_)
  simp only [add_mul, sum_add_distrib]
  congr 1
  · unfold lolly
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e' _ => ?_
    simp [ite_mul]
  · unfold tau
    refine sum_congr rfl fun e _ => ?_
    rw [pow_succ (G.B Y), Matrix.mul_apply]
    exact sum_congr rfl fun e' _ => by ring

/-- Few walks are lost when `Y` is removed. -/
theorem sum_pow_ge (k : ℕ) :
    2 ^ k * Fintype.card D ≤ ∑ d, ∑ d', (G.B Y ^ k) d d' + 2 ^ (k + 1) * k * Y.card := by
  classical
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    have hempty : G.Symm (∅ : Finset D) := fun d h => absurd h (notMem_empty d)
    have hrow : ∀ e, 2 ≤ ∑ d', G.B Y e d' + ((if e ∈ Y then 2 else 0) + ∑ d' ∈ Y, G.B ∅ e d') := by
      intro e
      have h1 : ∑ d', G.B ∅ e d' = 2 := by
        rw [← card_next hG e, card_filter]
        refine sum_congr rfl fun d' _ => ?_
        by_cases h : G.src d' = G.tgt e ∧ d' ≠ G.rev e
        · rw [ite_eq_left h, B_apply_of ⟨h.1, h.2, notMem_empty _, notMem_empty _⟩]
        · rw [ite_eq_right h, B_apply_not fun h' => h ⟨h'.1, h'.2.1⟩]
      by_cases he : e ∈ Y
      · rw [ite_eq_left he]; omega
      · rw [ite_eq_right he, zero_add]
        calc 2 = ∑ d', G.B ∅ e d' := h1.symm
          _ ≤ ∑ d', (G.B Y e d' + if d' ∈ Y then G.B ∅ e d' else 0) := by
              refine sum_le_sum fun d' _ => ?_
              by_cases hd : d' ∈ Y
              · rw [ite_eq_left hd]; exact Nat.le_add_left _ _
              · rw [ite_eq_right hd, add_zero]
                by_cases h : G.step ∅ e d'
                · rw [B_apply_of h, B_apply_of ⟨h.1, h.2.1, he, hd⟩]
                · rw [B_apply_not h]; exact Nat.zero_le _
          _ = _ := by rw [sum_add_distrib, sum_ite_mem, univ_inter]
    have hsum : ∑ d, ∑ d', (G.B Y ^ (k + 1)) d d' = ∑ e, (∑ d, (G.B Y ^ k) d e) * ∑ d', G.B Y e d' := by
      simp only [pow_succ (G.B Y), Matrix.mul_apply]
      calc ∑ d, ∑ d', ∑ e, (G.B Y ^ k) d e * G.B Y e d' = ∑ d, ∑ e, ∑ d', (G.B Y ^ k) d e * G.B Y e d' :=
            sum_congr rfl fun d _ => sum_comm
        _ = ∑ e, ∑ d, ∑ d', (G.B Y ^ k) d e * G.B Y e d' := sum_comm
        _ = _ := sum_congr rfl fun e _ => by rw [sum_mul_sum]
    have hq : ∑ e, ((if e ∈ Y then 2 else 0) + ∑ d' ∈ Y, G.B ∅ e d') ≤ 4 * Y.card := by
      have hc : ∑ e, ∑ d' ∈ Y, G.B ∅ e d' = ∑ d' ∈ Y, ∑ e, G.B ∅ e d' := sum_comm
      rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, hc]
      have : ∑ d' ∈ Y, ∑ e, G.B ∅ e d' ≤ ∑ _d' ∈ Y, 2 := sum_le_sum fun d' _ => col_sum_le hG hempty d'
      rw [sum_const] at this
      simp only [smul_eq_mul] at this ⊢
      omega
    have h3 : 2 * ∑ d, ∑ d', (G.B Y ^ k) d d' ≤
        ∑ d, ∑ d', (G.B Y ^ (k + 1)) d d' + 2 ^ k * (4 * Y.card) := by
      have hc : ∑ d, ∑ d', (G.B Y ^ k) d d' = ∑ d', ∑ d, (G.B Y ^ k) d d' := sum_comm
      rw [hsum, hc, mul_sum]
      calc ∑ e, 2 * ∑ d, (G.B Y ^ k) d e
          ≤ ∑ e, ((∑ d, (G.B Y ^ k) d e) * ∑ d', G.B Y e d' +
              2 ^ k * ((if e ∈ Y then 2 else 0) + ∑ d' ∈ Y, G.B ∅ e d')) := by
            refine sum_le_sum fun e _ => ?_
            calc 2 * ∑ d, (G.B Y ^ k) d e ≤ (∑ d', G.B Y e d' + ((if e ∈ Y then 2 else 0) + ∑ d' ∈ Y, G.B ∅ e d')) *
                  ∑ d, (G.B Y ^ k) d e := Nat.mul_le_mul_right _ (hrow e)
              _ = (∑ d, (G.B Y ^ k) d e) * ∑ d', G.B Y e d' +
                  (∑ d, (G.B Y ^ k) d e) * ((if e ∈ Y then 2 else 0) + ∑ d' ∈ Y, G.B ∅ e d') := by ring
              _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (col_sum_pow_le hG hY k e)) _
        _ ≤ _ := by
            rw [sum_add_distrib, ← mul_sum]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
    calc 2 ^ (k + 1) * Fintype.card D = 2 * (2 ^ k * Fintype.card D) := by ring
      _ ≤ 2 * (∑ d, ∑ d', (G.B Y ^ k) d d' + 2 ^ (k + 1) * k * Y.card) := Nat.mul_le_mul_left _ ih
      _ = 2 * ∑ d, ∑ d', (G.B Y ^ k) d d' + 2 * (2 ^ (k + 1) * k * Y.card) := by ring
      _ ≤ ∑ d, ∑ d', (G.B Y ^ (k + 1)) d d' + 2 ^ k * (4 * Y.card) + 2 * (2 ^ (k + 1) * k * Y.card) :=
          Nat.add_le_add_right h3 _
      _ = _ := by ring

/-- Cauchy-Schwarz: many pairs of walks share both end darts. -/
theorem pairs_ge (k : ℕ) (hD : 0 < Fintype.card D) (hk : 4 * k * Y.card ≤ Fintype.card D) :
    (1 / 4 : ℝ) ≤ pairs G Y k / 4 ^ k := by
  have h1 := (Nat.cast_le (α := ℝ)).2 (sum_pow_ge hG hY k)
  have h2 := (Nat.cast_le (α := ℝ)).2 hk
  have h3 : (∑ p : D × D, ((G.B Y ^ k) p.1 p.2 : ℝ)) ^ 2 ≤
      (Fintype.card D : ℝ) ^ 2 * ∑ p : D × D, ((G.B Y ^ k) p.1 p.2 : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D × D))) (f := fun p => ((G.B Y ^ k) p.1 p.2 : ℝ))
    rwa [card_univ, Fintype.card_prod, Nat.cast_mul, ← sq] at this
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h3
  have h4 : (pairs G Y k : ℝ) = ∑ d, ∑ d', ((G.B Y ^ k) d d' : ℝ) ^ 2 := by
    unfold pairs; push_cast; rfl
  rw [← h4] at h3
  push_cast at h1 h2
  set S : ℝ := ∑ d, ∑ d', ((G.B Y ^ k) d d' : ℝ)
  set N : ℝ := (Fintype.card D : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 hD
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h5 : 2 ^ k * (N / 2) ≤ S := by
    have : (2 : ℝ) ^ (k + 1) * k * Y.card ≤ 2 ^ k * (N / 2) := by
      rw [pow_succ, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      linarith
    linarith
  have h6 : (2 ^ k * (N / 2)) ^ 2 ≤ N ^ 2 * pairs G Y k := by
    refine le_trans ?_ h3
    exact pow_le_pow_left₀ (by positivity) h5 2
  have h7 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, h7] at h6
  have h8 : N ^ 2 * (4 ^ k * (1 / 4)) ≤ N ^ 2 * pairs G Y k := by
    calc N ^ 2 * (4 ^ k * (1 / 4)) = 4 ^ k * (N / 2) ^ 2 := by ring
      _ ≤ _ := h6
  have h9 := le_of_mul_le_mul_left h8 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith

omit hG hY in
/-- The numerical part of step A, for abstract sequences. -/
theorem recursion_bound (f y τ : ℕ → ℕ) (N k₀ : ℕ) (hf0 : f 0 = N) (hy1 : y 1 = 0)
    (hf : ∀ k, f (k + 1) ≤ 2 * f k + y (2 * k + 1)) (hy : ∀ k, y (2 * k + 1 + 2) ≤ 2 * y (2 * k + 1) + τ (2 * k + 1 + 1))
    (hk₀ : 8 * N ≤ 2 ^ k₀) (hlow : ∀ k ≤ 2 * k₀, (1 / 4 : ℝ) ≤ f k / 4 ^ k) :
    (k₀ : ℝ) / 8 ≤ ∑ M ∈ Icc 1 (4 * k₀), (τ M : ℝ) / 2 ^ M := by
  let h : ℕ → ℝ := fun k => Nat.rec 0 (fun k a => a / 2 + (y (2 * k + 1) : ℝ) / 4 ^ (k + 1)) k
  have h0 : h 0 = 0 := rfl
  have hs : ∀ k, h (k + 1) = h k / 2 + (y (2 * k + 1) : ℝ) / 4 ^ (k + 1) := fun k => rfl
  have hnn : ∀ k, 0 ≤ h k := by
    intro k
    induction k with
    | zero => exact h0.ge
    | succ k ih => rw [hs]; positivity
  have hup : ∀ k, (f k : ℝ) / 4 ^ k ≤ N / 2 ^ k + h k := by
    intro k
    induction k with
    | zero => simp [h0, hf0]
    | succ k ih =>
      have h1 := (Nat.cast_le (α := ℝ)).2 (hf k)
      push_cast at h1
      rw [hs]
      calc (f (k + 1) : ℝ) / 4 ^ (k + 1) ≤ (2 * f k + y (2 * k + 1)) / 4 ^ (k + 1) := by gcongr
        _ = (f k / 4 ^ k) / 2 + y (2 * k + 1) / 4 ^ (k + 1) := by rw [pow_succ]; field_simp; ring
        _ ≤ (N / 2 ^ k + h k) / 2 + y (2 * k + 1) / 4 ^ (k + 1) := by gcongr
        _ = _ := by
            have h2 : (N : ℝ) / 2 ^ (k + 1) = N / 2 ^ k / 2 := by rw [pow_succ, div_div]
            rw [h2]; ring
  have hpot : ∀ K, ∑ k ∈ range (K + 1), h k + h K + 4 * ((y (2 * K + 1) : ℝ) / 4 ^ (K + 1)) ≤
      ∑ j ∈ range K, (τ (2 * j + 2) : ℝ) / 2 ^ (2 * j + 2) := by
    intro K
    induction K with
    | zero => simp [h0, hy1]
    | succ K ih =>
      have h1 := (Nat.cast_le (α := ℝ)).2 (hy K)
      push_cast at h1
      rw [sum_range_succ h (K + 1), sum_range_succ (fun j => (τ (2 * j + 2) : ℝ) / 2 ^ (2 * j + 2)) K, hs]
      have h2 : (y (2 * (K + 1) + 1) : ℝ) / 4 ^ (K + 1 + 1) ≤
          (y (2 * K + 1) : ℝ) / 4 ^ (K + 1) / 2 + (τ (2 * K + 2) : ℝ) / 2 ^ (2 * K + 2) / 4 := by
        have h3 : (2 : ℝ) ^ (2 * K + 2) = 4 ^ (K + 1) := by
          rw [show 2 * K + 2 = 2 * (K + 1) by ring, pow_mul]; norm_num
        rw [h3, pow_succ _ (K + 1)]
        have h4 : (0 : ℝ) < 4 ^ (K + 1) := by positivity
        calc (y (2 * (K + 1) + 1) : ℝ) / (4 ^ (K + 1) * 4) ≤ (2 * y (2 * K + 1) + τ (2 * K + 1 + 1)) / (4 ^ (K + 1) * 4) := by
              gcongr
              exact h1
          _ = _ := by field_simp; ring
      linarith
  have h1 : ∑ k ∈ range (2 * k₀ + 1), h k ≤ ∑ M ∈ Icc 1 (4 * k₀), (τ M : ℝ) / 2 ^ M := by
    have h2 := hpot (2 * k₀)
    have h3 : (0 : ℝ) ≤ (y (2 * (2 * k₀) + 1) : ℝ) / 4 ^ (2 * k₀ + 1) := by positivity
    have h4 : ∑ j ∈ range (2 * k₀), (τ (2 * j + 2) : ℝ) / 2 ^ (2 * j + 2) ≤ ∑ M ∈ Icc 1 (4 * k₀), (τ M : ℝ) / 2 ^ M := by
      rw [← sum_image (s := range (2 * k₀)) (g := fun j => 2 * j + 2) (f := fun M => (τ M : ℝ) / 2 ^ M)
        (fun a _ b _ hab => by simpa using hab)]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro M hM
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hM
      rw [mem_range] at hj
      rw [mem_Icc]
      omega
    linarith [hnn (2 * k₀)]
  refine le_trans ?_ h1
  have h5 : ∑ k ∈ Icc k₀ (2 * k₀), (1 / 8 : ℝ) ≤ ∑ k ∈ range (2 * k₀ + 1), h k := by
    refine (sum_le_sum (g := h) fun k hk => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hnn k)
    · rw [mem_Icc] at hk
      have h6 := hlow k hk.2
      have h7 := hup k
      have h8 : (N : ℝ) / 2 ^ k ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have h9 := (Nat.cast_le (α := ℝ)).2 hk₀
        push_cast at h9
        have h10 : (2 : ℝ) ^ k₀ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk.1
        linarith
      linarith
    · rw [mem_Icc] at hk
      rw [mem_range]; omega
  refine le_trans ?_ h5
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show 2 * k₀ + 1 - k₀ = k₀ + 1 by omega]
  push_cast
  linarith

/-- **Step A.** -/
theorem sum_tau_ge (k₀ : ℕ) (hD : 0 < Fintype.card D) (hk₀ : 8 * Fintype.card D ≤ 2 ^ k₀)
    (hYs : 8 * k₀ * Y.card ≤ Fintype.card D) :
    (k₀ : ℝ) / 8 ≤ ∑ M ∈ Icc 1 (4 * k₀), (tau G Y M : ℝ) / 2 ^ M := by
  refine recursion_bound (pairs G Y) (lolly G Y) (tau G Y) (Fintype.card D) k₀ pairs_zero lolly_one
    (pairs_succ_le hG hY) (fun k => lolly_succ_le hG hY _) hk₀ fun k hk => pairs_ge hG hY k hD ?_
  refine le_trans ?_ hYs
  exact Nat.mul_le_mul_right _ (by omega)

end DartGraph

end Cubic
