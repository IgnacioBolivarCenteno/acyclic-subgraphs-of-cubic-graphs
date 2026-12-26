import Cubic.Walks

/-!
# Edge sets of good closed walks

`supp w` is the set of edges of a closed walk. If the vertices of `w` are distinct, `supp w` has `N` edges, comes from at most `2 N`
closed walks of length `N`, and does not properly contain another such set.
-/

set_option linter.unusedSectionVars false

namespace Cubic

open Finset

namespace DartGraph

variable {V D E : Type*} {G : DartGraph V D E} {Y : Finset D} [Fintype D] [DecidableEq D] [DecidableEq E]

variable (G) in
/-- The edges of a closed walk. -/
def supp {N : ℕ} [NeZero N] (w : ZMod N → D) : Finset E := univ.image fun i => G.edge (w i)

section

variable {N : ℕ} [NeZero N] {w : ZMod N → D}

theorem mem_supp {e : E} : e ∈ G.supp w ↔ ∃ i, G.edge (w i) = e := by simp [supp]

theorem edge_mem_supp (i : ZMod N) : G.edge (w i) ∈ G.supp w := mem_supp.2 ⟨i, rfl⟩

variable (hw : G.IsClosedWalk Y w) (hi : Function.Injective fun i => G.src (w i))
include hw hi

theorem edge_injective : Function.Injective fun i => G.edge (w i) := by
  intro i j hij
  rcases (G.edge_eq_iff _ _).1 hij with h | h
  · exact hi (congrArg G.src h)
  · have h1 : G.src (w i) = G.src (w (j + 1)) := by rw [h, src_rev, hw.src_succ]
    have h2 : i = j + 1 := hi h1
    subst h2
    exact absurd h (hw j).2.1

theorem card_supp : (G.supp w).card = N := by
  rw [supp, card_image_of_injective _ (edge_injective hw hi), card_univ, ZMod.card]

/-- At each vertex of the closed walk only two darts carry an edge of it. -/
theorem eq_or_eq_rev {x : D} (hx : G.edge x ∈ G.supp w) (j : ZMod N) (h : G.src x = G.src (w (j + 1))) :
    x = w (j + 1) ∨ x = G.rev (w j) := by
  obtain ⟨l, hl⟩ := mem_supp.1 hx
  rcases (G.edge_eq_iff _ _).1 hl.symm with h1 | h1
  · left
    have h2 : l = j + 1 := hi (by simp only [← h1, h])
    rw [h1, h2]
  · right
    have h2 : G.src (w (l + 1)) = G.src (w (j + 1)) := by rw [hw.src_succ, ← h, h1, src_rev]
    have h3 : l + 1 = j + 1 := hi h2
    rw [h1, add_right_cancel h3]

/-- A closed walk inside `supp w` follows `w`. -/
theorem follow {N' : ℕ} {w' : ZMod N' → D} (hw' : G.IsClosedWalk Y w') {i : ZMod N'} {j : ZMod N} (h : w' i = w j)
    (hx : G.edge (w' (i + 1)) ∈ G.supp w) : w' (i + 1) = w (j + 1) := by
  rcases eq_or_eq_rev hw hi hx j (by rw [hw'.src_succ, hw.src_succ, h]) with h1 | h1
  · exact h1
  · exact absurd (by rw [h1, h]) (hw' i).2.1

theorem supp_subset_of_subset {N' : ℕ} [NeZero N'] {w' : ZMod N' → D} (hw' : G.IsClosedWalk Y w')
    (h : G.supp w' ⊆ G.supp w) : G.supp w ⊆ G.supp w' := by
  have hstep : ∀ j, G.edge (w j) ∈ G.supp w' → G.edge (w (j + 1)) ∈ G.supp w' := by
    intro j hj
    obtain ⟨i, hij⟩ := mem_supp.1 hj
    rcases (G.edge_eq_iff _ _).1 hij with h1 | h1
    · rw [← follow hw hi hw' h1 (h (edge_mem_supp _))]
      exact edge_mem_supp _
    · have h2 := hw' (i - 1)
      rw [sub_add_cancel] at h2
      have h3 : G.edge (G.rev (w' (i - 1))) ∈ G.supp w := by rw [edge_rev]; exact h (edge_mem_supp _)
      rcases eq_or_eq_rev hw hi h3 j (by rw [src_rev, ← h2.1, h1, src_rev, hw.src_succ]) with h4 | h4
      · rw [← h4, edge_rev]; exact edge_mem_supp _
      · exact absurd (by rw [h1, h4]) h2.2.1
  obtain ⟨j₀, hj₀⟩ := mem_supp.1 (h (edge_mem_supp (0 : ZMod N')))
  have hall : ∀ k : ℕ, G.edge (w (j₀ + k)) ∈ G.supp w' := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, add_zero, hj₀]; exact edge_mem_supp _
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact hstep _ ih
  intro e he
  obtain ⟨j, rfl⟩ := mem_supp.1 he
  obtain ⟨r, -, rfl⟩ := exists_natCast j₀ j
  exact hall r

end

theorem card_edge_fiber_le (c : E) : (univ.filter fun d => G.edge d = c).card ≤ 2 := by
  classical
  by_cases h : ∃ d, G.edge d = c
  · obtain ⟨d, rfl⟩ := h
    refine (card_le_card (t := {d, G.rev d}) fun x hx => ?_).trans card_le_two
    rw [mem_filter] at hx
    simpa using (G.edge_eq_iff _ _).1 hx.2
  · rw [card_eq_zero.2]
    · exact Nat.zero_le _
    · exact filter_eq_empty_iff.2 fun d _ hd => h ⟨d, hd⟩

theorem card_darts_over_le (C : Finset E) : (univ.filter fun d => G.edge d ∈ C).card ≤ 2 * C.card := by
  classical
  have h : (univ.filter fun d => G.edge d ∈ C) ⊆ C.biUnion fun c => univ.filter fun d => G.edge d = c := by
    intro d hd
    exact mem_biUnion.2 ⟨G.edge d, (mem_filter.1 hd).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_sum fun c _ => card_edge_fiber_le c).trans ?_))
  rw [sum_const, smul_eq_mul, mul_comm]

/-- An edge set comes from at most `2 N` closed walks of length `N` with distinct vertices. -/
theorem card_fiber_le {N : ℕ} [NeZero N] (C : Finset E) (S : Finset (ZMod N → D))
    (hS : ∀ w ∈ S, G.IsClosedWalk Y w ∧ Function.Injective fun i => G.src (w i)) :
    (S.filter fun w => G.supp w = C).card ≤ 2 * N := by
  by_cases hne : (S.filter fun w => G.supp w = C) = ∅
  · rw [hne]; exact Nat.zero_le _
  obtain ⟨w₀, hw₀⟩ := nonempty_iff_ne_empty.2 hne
  have h0 := mem_filter.1 hw₀
  have hcard : C.card = N := by rw [← h0.2, card_supp (hS _ h0.1).1 (hS _ h0.1).2]
  refine le_trans (card_le_card_of_injOn (fun w => w 0) ?_ ?_)
    ((card_darts_over_le (G := G) C).trans (le_of_eq (by rw [hcard])))
  · intro w hw
    have h1 := mem_filter.1 (mem_coe.1 hw)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [← h1.2]; exact edge_mem_supp _
  · intro w hw w' hw' h
    have h1 := mem_filter.1 (mem_coe.1 hw)
    have h2 := mem_filter.1 (mem_coe.1 hw')
    have hall : ∀ k : ℕ, w' (k : ZMod N) = w (k : ZMod N) := by
      intro k
      induction k with
      | zero => simpa using h.symm
      | succ k ih =>
        rw [Nat.cast_succ]
        refine follow (hS _ h1.1).1 (hS _ h1.1).2 (hS _ h2.1).1 ih ?_
        rw [h1.2, ← h2.2]; exact edge_mem_supp _
    funext i
    have := hall i.val
    rw [ZMod.natCast_zmod_val] at this
    exact this.symm

end DartGraph

end Cubic
