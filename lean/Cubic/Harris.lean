import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Finset.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The Harris step

`avoid 𝒞` is the family of edge sets that contain no member of `𝒞`. If every other member of `𝒞` is disjoint from `C` or contains one
of the "ears" `𝒬 C`, and the ears of `C` have total weight at most `1/2`, then
`|avoid 𝒞| (1 + (1/2) ∑_C 2^-|C|) ≤ 2^|E|`.
-/

set_option linter.unusedSectionVars false

namespace Cubic

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The edge sets that contain no member of `𝒞`. -/
def avoid (𝒞 : Finset (Finset E)) : Finset (Finset E) := univ.filter fun ω => ∀ C ∈ 𝒞, ¬ C ⊆ ω

theorem isLowerSet_avoid (𝒞 : Finset (Finset E)) : IsLowerSet (avoid 𝒞 : Set (Finset E)) := by
  intro a b hab ha
  simp only [avoid, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
  exact fun C hC h => ha C hC (h.trans hab)

theorem card_supersets (P : Finset E) :
    ((univ.filter fun ω : Finset E => P ⊆ ω).card : ℝ) = 2 ^ Fintype.card E * (1 / 2) ^ P.card := by
  have h : (univ.filter fun ω : Finset E => P ⊆ ω) = Finset.Icc P univ := by
    ext ω; simp
  rw [h, Finset.card_Icc_finset (subset_univ _), card_univ]
  have : Fintype.card E = (Fintype.card E - P.card) + P.card :=
    (Nat.sub_add_cancel (card_le_univ P)).symm
  push_cast
  conv_rhs => rw [this, pow_add, mul_assoc, ← mul_pow]
  norm_num

/-- Most sets avoid a family of small total weight. -/
theorem card_avoid_ge (𝒬 : Finset (Finset E)) :
    (2 : ℝ) ^ Fintype.card E * (1 - ∑ P ∈ 𝒬, (1 / 2 : ℝ) ^ P.card) ≤ (avoid 𝒬).card := by
  have h1 : (univ : Finset (Finset E)) ⊆ avoid 𝒬 ∪ 𝒬.biUnion fun P => univ.filter fun ω => P ⊆ ω := by
    intro ω _
    simp only [avoid, mem_union, mem_filter, mem_univ, true_and, mem_biUnion]
    by_cases h : ∀ C ∈ 𝒬, ¬ C ⊆ ω
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_univ, Fintype.card_finset] at h2
  have h3 : ((2 ^ Fintype.card E : ℕ) : ℝ) ≤ (avoid 𝒬).card + ∑ P ∈ 𝒬, (2 ^ Fintype.card E * (1 / 2 : ℝ) ^ P.card) := by
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at this ⊢
    simpa only [card_supersets] using this
  rw [← mul_sum] at h3
  push_cast at h3
  linarith

/-- If membership in `𝒟` does not depend on the edges of `C`, then `C` is open in a share of at least `2^-|C|` of `𝒟`. -/
theorem card_le_open (𝒟 : Finset (Finset E)) (C : Finset E) (h : ∀ ω ∈ 𝒟, ω ∪ C ∈ 𝒟) :
    𝒟.card ≤ 2 ^ C.card * (𝒟.filter fun ω => C ⊆ ω).card := by
  refine card_le_mul_card_image_of_maps_to (f := fun ω => ω ∪ C) ?_ _ ?_
  · intro ω hω
    exact mem_filter.2 ⟨h ω hω, subset_union_right⟩
  · intro ω₀ _
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun ω => ω ∩ C) (fun ω _ => by simp) ?_
    intro ω hω ω' hω' hh
    simp only [coe_filter, Set.mem_ofPred_eq] at hω hω'
    have h1 : ω ∪ C = ω' ∪ C := hω.2.trans hω'.2.symm
    ext x
    have h2 := Finset.ext_iff.1 h1 x
    have h3 := Finset.ext_iff.1 hh x
    simp only [mem_union, mem_inter] at h2 h3
    tauto

/-- The Harris step for one member `C`: the event "`C` is open and is the only open member". -/
theorem card_only_ge (𝒞 : Finset (Finset E)) (𝒬 : Finset (Finset E)) (C : Finset E)
    (hdisj : ∀ P ∈ 𝒬, Disjoint P C)
    (hcov : ∀ C' ∈ 𝒞, C' ≠ C → Disjoint C' C ∨ ∃ P ∈ 𝒬, P ⊆ C')
    (hsum : ∑ P ∈ 𝒬, (1 / 2 : ℝ) ^ P.card ≤ 1 / 2) :
    ((avoid 𝒞).card : ℝ) * ((1 / 2) * (1 / 2) ^ C.card) ≤
      (univ.filter fun ω : Finset E => C ⊆ ω ∧ ∀ C' ∈ 𝒞, C' ⊆ ω → C' = C).card := by
  set 𝒞' := 𝒞.filter fun C' => C' ≠ C ∧ Disjoint C' C with h𝒞'
  have hA : (avoid 𝒞).card ≤ (avoid 𝒞').card := by
    refine card_le_card fun ω hω => ?_
    simp only [avoid, mem_filter, mem_univ, true_and, h𝒞'] at hω ⊢
    exact fun C' hC' => hω C' hC'.1
  have hH := (isLowerSet_avoid 𝒞').le_card_inter_finset (isLowerSet_avoid 𝒬)
  have hP := card_avoid_ge 𝒬
  have hO := card_le_open (avoid 𝒞' ∩ avoid 𝒬) C (by
    intro ω hω
    simp only [avoid, mem_inter, mem_filter, mem_univ, true_and] at hω ⊢
    have key : ∀ S : Finset E, Disjoint S C → S ⊆ ω ∪ C → S ⊆ ω := by
      intro S hS h x hx
      rcases mem_union.1 (h hx) with h | h
      · exact h
      · exact absurd h (disjoint_left.1 hS hx)
    refine ⟨fun C' hC' h => hω.1 C' hC' (key C' ?_ h), fun P hP h => hω.2 P hP (key P (hdisj P hP) h)⟩
    exact (mem_filter.1 hC').2.2)
  have hU : ((avoid 𝒞' ∩ avoid 𝒬).filter fun ω => C ⊆ ω).card ≤
      (univ.filter fun ω : Finset E => C ⊆ ω ∧ ∀ C' ∈ 𝒞, C' ⊆ ω → C' = C).card := by
    refine card_le_card fun ω hω => ?_
    simp only [avoid, mem_inter, mem_filter, mem_univ, true_and, h𝒞'] at hω ⊢
    refine ⟨hω.2, fun C' hC' hsub => ?_⟩
    by_contra hne
    rcases hcov C' hC' hne with h | ⟨P, hP, h⟩
    · exact hω.1.1 C' ⟨hC', hne, h⟩ hsub
    · exact hω.1.2 P hP (h.trans hsub)
  have hA' := (Nat.cast_le (α := ℝ)).2 hA
  have hH' := (Nat.cast_le (α := ℝ)).2 hH
  have hO' := (Nat.cast_le (α := ℝ)).2 hO
  have hU' := (Nat.cast_le (α := ℝ)).2 hU
  push_cast at hH' hO'
  set M : ℝ := 2 ^ Fintype.card E with hM
  have hMpos : 0 < M := by positivity
  set a : ℝ := ((avoid 𝒞).card : ℝ)
  set d1 : ℝ := ((avoid 𝒞').card : ℝ)
  set d2 : ℝ := ((avoid 𝒬).card : ℝ)
  set d : ℝ := ((avoid 𝒞' ∩ avoid 𝒬).card : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have h2 : M / 2 ≤ d2 := by nlinarith
  have h3 : a * (M / 2) ≤ M * d := by
    calc a * (M / 2) ≤ d1 * d2 := mul_le_mul hA' h2 (by positivity) (Nat.cast_nonneg _)
      _ ≤ M * d := hH'
  have h4 : a / 2 ≤ d := by
    have : M * (a / 2) ≤ M * d := by linarith
    exact le_of_mul_le_mul_left this hMpos
  have h5 : (0 : ℝ) < 2 ^ C.card := by positivity
  have h6 : (1 / 2 : ℝ) ^ C.card * 2 ^ C.card = 1 := by rw [← mul_pow]; norm_num
  have h7 : (0 : ℝ) < (1 / 2) ^ C.card := by positivity
  calc a * (1 / 2 * (1 / 2) ^ C.card) = (1 / 2) ^ C.card * (a / 2) := by ring
    _ ≤ (1 / 2) ^ C.card * d := by gcongr
    _ ≤ (1 / 2) ^ C.card * (2 ^ C.card * _) := by gcongr
    _ = _ := by rw [← mul_assoc, h6, one_mul]
    _ ≤ _ := hU'

/-- **The Harris step.** -/
theorem card_avoid_mul_le (𝒞 : Finset (Finset E)) (𝒬 : Finset E → Finset (Finset E))
    (hdisj : ∀ C ∈ 𝒞, ∀ P ∈ 𝒬 C, Disjoint P C)
    (hcov : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C' ≠ C → Disjoint C' C ∨ ∃ P ∈ 𝒬 C, P ⊆ C')
    (hsum : ∀ C ∈ 𝒞, ∑ P ∈ 𝒬 C, (1 / 2 : ℝ) ^ P.card ≤ 1 / 2) :
    ((avoid 𝒞).card : ℝ) * (1 + (1 / 2) * ∑ C ∈ 𝒞, (1 / 2 : ℝ) ^ C.card) ≤ 2 ^ Fintype.card E := by
  set U : Finset E → Finset (Finset E) := fun C =>
    univ.filter fun ω : Finset E => C ⊆ ω ∧ ∀ C' ∈ 𝒞, C' ⊆ ω → C' = C with hU
  have h1 : (𝒞.biUnion U).card = ∑ C ∈ 𝒞, (U C).card := by
    refine card_biUnion fun C hC C' hC' hne => disjoint_left.2 fun ω h h' => hne ?_
    simp only [hU, mem_filter, mem_univ, true_and] at h h'
    exact h'.2 C hC h.1
  have h2 : Disjoint (avoid 𝒞) (𝒞.biUnion U) := by
    refine disjoint_left.2 fun ω h h' => ?_
    simp only [hU, avoid, mem_biUnion, mem_filter, mem_univ, true_and] at h h'
    obtain ⟨C, hC, h', _⟩ := h'
    exact h C hC h'
  have h3 : (avoid 𝒞).card + ∑ C ∈ 𝒞, (U C).card ≤ 2 ^ Fintype.card E := by
    rw [← h1, ← card_union_of_disjoint h2, ← Fintype.card_finset]
    exact card_le_univ _
  have h4 := (Nat.cast_le (α := ℝ)).2 h3
  push_cast at h4
  have h5 : ∑ C ∈ 𝒞, ((avoid 𝒞).card : ℝ) * ((1 / 2) * (1 / 2) ^ C.card) ≤ ∑ C ∈ 𝒞, ((U C).card : ℝ) :=
    sum_le_sum fun C hC => card_only_ge 𝒞 (𝒬 C) C (hdisj C hC) (hcov C hC) (hsum C hC)
  rw [← mul_sum, ← mul_sum] at h5
  linarith

end Cubic
