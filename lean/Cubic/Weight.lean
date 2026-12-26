import Cubic.Ears
import Cubic.Harris

/-!
# The total weight of the good edge sets

Steps S and H of `README.md` together: outside a small set `Y` that kills the short closed walks, a cubic multigraph has at most
`(256/257) 2^|E|` edge sets that contain no good closed walk.
-/

set_option linter.unusedSectionVars false

namespace Cubic

open Finset

namespace DartGraph

variable {V D E : Type*} {G : DartGraph V D E} {Y : Finset D} [Fintype D] [DecidableEq D] [DecidableEq E]

open Classical in
variable (G Y) in
/-- The good closed walks of length `N`. -/
noncomputable def goodWalks (s t N : ℕ) [NeZero N] : Finset (ZMod N → D) := (closedWalks G Y N).filter fun w => ¬ G.Bad Y s t w

variable (G Y) in
/-- The edge sets of the good closed walks of length at most `L`. -/
noncomputable def goodSets (s t L : ℕ) : Finset (Finset E) :=
  (range L).biUnion fun M => (goodWalks G Y s t (M + 1)).image G.supp

theorem mem_goodWalks {s t N : ℕ} [NeZero N] {w : ZMod N → D} :
    w ∈ goodWalks G Y s t N ↔ G.IsClosedWalk Y w ∧ ¬ G.Bad Y s t w := by
  simp [goodWalks, mem_closedWalks]

theorem mem_goodSets {s t L : ℕ} {C : Finset E} : C ∈ goodSets G Y s t L ↔
    ∃ M < L, ∃ w : ZMod (M + 1) → D, G.IsClosedWalk Y w ∧ ¬ G.Bad Y s t w ∧ G.supp w = C := by
  simp only [goodSets, mem_biUnion, mem_range, mem_image, mem_goodWalks, and_assoc]

variable [DecidableEq V]

variable (G Y) in
/-- The sum of `tau k / 2 ^ k` over `1 ≤ k ≤ L`. -/
noncomputable def tauSum (L : ℕ) : ℝ := ∑ k ∈ Icc 1 L, (tau G Y k : ℝ) / 2 ^ k

theorem tauSum_nonneg (L : ℕ) : 0 ≤ tauSum G Y L := sum_nonneg fun _ _ => by positivity

/-- The share of bad walks, in terms of the same sum. -/
theorem bad_share_le {s t L N : ℕ} [NeZero N] (hts : t < s) (hN : N ≤ L) :
    ((N * ∑ ρ ∈ (range (N + 1)).filter (fun ρ => ρ + s ≤ N), ∑ b ∈ range (t + 1), 2 ^ (N - ρ - s) * tau G Y (ρ + (b + 1)) : ℕ) : ℝ)
      / (2 * N * 2 ^ N) ≤ (t + 1) * 2 ^ t / 2 ^ s * tauSum G Y L := by
  set R := (range (N + 1)).filter (fun ρ => ρ + s ≤ N) with hR
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 : ∀ b ∈ range (t + 1), ∑ ρ ∈ R, ((2 : ℝ) ^ (N - ρ - s) * tau G Y (ρ + (b + 1))) / 2 ^ N ≤
      2 ^ (t + 1) / 2 ^ s * tauSum G Y L := by
    intro b hb
    rw [mem_range] at hb
    have h2 : ∀ ρ ∈ R, ((2 : ℝ) ^ (N - ρ - s) * tau G Y (ρ + (b + 1))) / 2 ^ N ≤
        2 ^ (t + 1) / 2 ^ s * ((tau G Y (ρ + (b + 1)) : ℝ) / 2 ^ (ρ + (b + 1))) := by
      intro ρ hρ
      have hρ' : ρ + s ≤ N := (mem_filter.1 hρ).2
      have h3 : (2 : ℝ) ^ (N - ρ - s) * (2 ^ s * 2 ^ (ρ + (b + 1))) = 2 ^ N * 2 ^ (b + 1) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      have h4 : (2 : ℝ) ^ (b + 1) ≤ 2 ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (2 : ℝ) ^ (N - ρ - s) * tau G Y (ρ + (b + 1)) * (2 ^ s * 2 ^ (ρ + (b + 1)))
          = (2 ^ (N - ρ - s) * (2 ^ s * 2 ^ (ρ + (b + 1)))) * tau G Y (ρ + (b + 1)) := by ring
        _ = 2 ^ (b + 1) * (tau G Y (ρ + (b + 1)) * 2 ^ N) := by rw [h3]; ring
        _ ≤ 2 ^ (t + 1) * (tau G Y (ρ + (b + 1)) * 2 ^ N) := by gcongr
        _ = _ := by ring
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold tauSum
    rw [← sum_image (s := R) (g := fun ρ => ρ + (b + 1)) (f := fun k => (tau G Y k : ℝ) / 2 ^ k)
      (fun a _ b _ hab => by simpa using hab)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro k hk
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hk
    have hρ' : ρ + s ≤ N := (mem_filter.1 hρ).2
    rw [mem_Icc]
    omega
  have h5 : ∑ ρ ∈ R, ∑ b ∈ range (t + 1), ((2 : ℝ) ^ (N - ρ - s) * tau G Y (ρ + (b + 1))) / 2 ^ N ≤
      (t + 1) * (2 ^ (t + 1) / 2 ^ s * tauSum G Y L) := by
    rw [sum_comm]
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  push_cast
  calc (N * ∑ ρ ∈ R, ∑ b ∈ range (t + 1), (2 : ℝ) ^ (N - ρ - s) * tau G Y (ρ + (b + 1))) / (2 * N * 2 ^ N)
      = (∑ ρ ∈ R, ∑ b ∈ range (t + 1), ((2 : ℝ) ^ (N - ρ - s) * tau G Y (ρ + (b + 1))) / 2 ^ N) / 2 := by
        simp only [← sum_div]
        field_simp
    _ ≤ ((t + 1) * (2 ^ (t + 1) / 2 ^ s * tauSum G Y L)) / 2 := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- The good edge sets of one length. -/
theorem weight_one_length {s t L N : ℕ} [NeZero N] (hG : G.IsCubic) (hY : G.Symm Y) (hs : G.NoShort Y (2 * s)) (hts : t < s)
    (hN : N ≤ L) :
    (tau G Y N : ℝ) / 2 ^ N / (2 * L) - (t + 1) * 2 ^ t / 2 ^ s * tauSum G Y L ≤
      ∑ C ∈ (goodWalks G Y s t N).image G.supp, (1 / 2 : ℝ) ^ C.card := by
  classical
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hgood : ∀ w ∈ goodWalks G Y s t N, G.IsClosedWalk Y w ∧ Function.Injective fun i => G.src (w i) := by
    intro w hw
    rw [mem_goodWalks] at hw
    exact ⟨hw.1, hw.1.injective_of_good hs hw.2⟩
  have h1 : (goodWalks G Y s t N).card ≤ 2 * N * ((goodWalks G Y s t N).image G.supp).card :=
    card_le_mul_card_image _ _ fun C _ => card_fiber_le C _ hgood
  have h2 : tau G Y N ≤ (goodWalks G Y s t N).card +
      N * ∑ ρ ∈ (range (N + 1)).filter (fun ρ => ρ + s ≤ N), ∑ b ∈ range (t + 1), 2 ^ (N - ρ - s) * tau G Y (ρ + (b + 1)) := by
    refine tau_le_card.trans ?_
    rw [← card_filter_add_card_filter_not (s := closedWalks G Y N) (fun w => G.Bad Y s t w), add_comm]
    exact Nat.add_le_add_left (card_bad_le hG hY hs t) _
  have h3 := bad_share_le (G := G) (Y := Y) hts hN
  set bd : ℕ := N * ∑ ρ ∈ (range (N + 1)).filter (fun ρ => ρ + s ≤ N), ∑ b ∈ range (t + 1), 2 ^ (N - ρ - s) * tau G Y (ρ + (b + 1))
  have h4 : ∑ C ∈ (goodWalks G Y s t N).image G.supp, (1 / 2 : ℝ) ^ C.card =
      ((goodWalks G Y s t N).image G.supp).card * (1 / 2) ^ N := by
    rw [sum_congr rfl (g := fun _ => (1 / 2 : ℝ) ^ N), sum_const, nsmul_eq_mul]
    intro C hC
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hC
    rw [card_supp (hgood w hw).1 (hgood w hw).2]
  rw [h4]
  have h1' := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  push_cast at h1' h2'
  set q : ℝ := (((goodWalks G Y s t N).image G.supp).card : ℝ)
  have h5 : (tau G Y N : ℝ) / (2 * N * 2 ^ N) ≤ q * (1 / 2) ^ N + bd / (2 * N * 2 ^ N) := by
    have h6 : (1 / 2 : ℝ) ^ N = 1 / 2 ^ N := by rw [one_div_pow]
    calc (tau G Y N : ℝ) / (2 * N * 2 ^ N) ≤ (2 * N * q + bd) / (2 * N * 2 ^ N) := by gcongr; linarith
      _ = _ := by rw [h6]; field_simp
  have h7 : (tau G Y N : ℝ) / 2 ^ N / (2 * L) ≤ tau G Y N / (2 * N * 2 ^ N) := by
    have h8 : (N : ℝ) ≤ L := Nat.cast_le.2 hN
    rw [div_div]
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
    have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℝ) ≤ 2 ^ N by positivity)
    linarith
  linarith

/-- **Step S.** -/
theorem weight_goodSets_ge {s t L : ℕ} (hG : G.IsCubic) (hY : G.Symm Y) (hs : G.NoShort Y (2 * s)) (hts : t < s) (hL0 : 0 < L)
    (hL : 4 * L ^ 2 * (t + 1) * 2 ^ t ≤ 2 ^ s) :
    tauSum G Y L / (4 * L) ≤ ∑ C ∈ goodSets G Y s t L, (1 / 2 : ℝ) ^ C.card := by
  classical
  have hL0' : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  unfold goodSets
  rw [sum_biUnion]
  · refine le_trans ?_ (sum_le_sum fun M hM => weight_one_length (L := L) hG hY hs hts (mem_range.1 hM))
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
    have h1 : ∑ M ∈ range L, (tau G Y (M + 1) : ℝ) / 2 ^ (M + 1) = tauSum G Y L := by
      unfold tauSum
      rw [range_eq_Ico, sum_Ico_add' (fun k => (tau G Y k : ℝ) / 2 ^ k) 0 L 1]
      rfl
    rw [h1]
    have h2 : (L : ℝ) * ((t + 1) * 2 ^ t / 2 ^ s) ≤ 1 / (4 * L) := by
      have h3 := (Nat.cast_le (α := ℝ)).2 hL
      push_cast at h3
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right h2 (tauSum_nonneg (G := G) (Y := Y) L)
    have h5 : tauSum G Y L / (2 * L) = tauSum G Y L / (4 * L) + 1 / (4 * L) * tauSum G Y L := by field_simp; ring
    rw [h5]
    linarith
  · intro M _ M' _ hne
    refine disjoint_left.2 fun C hC hC' => hne ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hC
    obtain ⟨w', hw', h⟩ := mem_image.1 hC'
    rw [mem_goodWalks] at hw hw'
    have h1 := congrArg card h
    rw [card_supp hw.1 (hw.1.injective_of_good hs hw.2), card_supp hw'.1 (hw'.1.injective_of_good hs hw'.2)] at h1
    omega

/-- **Large graphs without short closed walks outside `Y`.** -/
theorem card_avoid_goodSets_le [Fintype E] {s t k₀ : ℕ} (hG : G.IsCubic) (hY : G.Symm Y) (hs : G.NoShort Y (2 * s)) (hts : t < s)
    (hk0 : 0 < k₀) (hD : 0 < Fintype.card D) (hk₀ : 8 * Fintype.card D ≤ 2 ^ k₀) (hYs : 8 * k₀ * Y.card ≤ Fintype.card D)
    (hL1 : 36 * (4 * k₀) ^ 3 ≤ 2 ^ t) (hL2 : 4 * (4 * k₀) ^ 2 * (t + 1) * 2 ^ t ≤ 2 ^ s) :
    ((avoid (goodSets G Y s t (4 * k₀))).card : ℝ) * (257 / 256) ≤ 2 ^ Fintype.card E := by
  have h1 := card_avoid_mul_le (goodSets G Y s t (4 * k₀)) (earSet G Y t (4 * k₀))
    (fun C _ P hP => disjoint_of_mem_earSet hP)
    (by
      intro C hC C' hC' hne
      obtain ⟨M, hM, w, hw, hgood, rfl⟩ := mem_goodSets.1 hC
      obtain ⟨M', hM', w', hw', hgood', rfl⟩ := mem_goodSets.1 hC'
      by_cases hd : Disjoint (G.supp w') (G.supp w)
      · exact Or.inl hd
      · exact Or.inr (exists_ear hw hY hs hts hgood hw' hgood' hM' hne hd))
    (by
      intro C hC
      obtain ⟨M, hM, w, hw, hgood, rfl⟩ := mem_goodSets.1 hC
      refine sum_earSet_le hG hY hs hts.le hL1 _ ?_
      rw [card_supp hw (hw.injective_of_good hs hgood)]
      exact hM)
  have h2 := weight_goodSets_ge hG hY hs hts (L := 4 * k₀) (by omega) hL2
  have h3 : (k₀ : ℝ) / 8 ≤ tauSum G Y (4 * k₀) := sum_tau_ge hG hY k₀ hD hk₀ hYs
  have hk : (0 : ℝ) < k₀ := Nat.cast_pos.2 hk0
  have h4 : (1 / 128 : ℝ) ≤ tauSum G Y (4 * k₀) / (4 * ((4 * k₀ : ℕ) : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h1
  linarith

end DartGraph

end Cubic
