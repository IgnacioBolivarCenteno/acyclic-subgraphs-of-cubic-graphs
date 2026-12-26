import Cubic.Defs

/-!
# Sanity checks: `forestCount` on small graphs

A triangle has 8 edge sets, of which 7 are acyclic. Two vertices joined by three edges (a cubic multigraph) have 8 edge sets, of which 4 are
acyclic: the empty one and the three single edges.
-/

namespace Cubic

open Finset

/-- A set of at most two edges is acyclic. -/
theorem acyclicEdgeSet_of_card_lt {V : Type*} [DecidableEq V] {A : Finset (Sym2 V)} (h : A.card < 3) : AcyclicEdgeSet A := by
  intro v c hc
  have h1 := hc.three_le_length
  have h2 : c.edges.toFinset ⊆ A := by
    intro e he
    have h3 := c.edges_subset_edgeSet (List.mem_toFinset.1 he)
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h3
    exact h3.1
  have h4 := card_le_card h2
  rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges] at h4
  omega

/-- `F(K₃) = 7`. -/
theorem forestCount_triangle : forestCount (⊤ : SimpleGraph (Fin 3)) = 7 := by
  classical
  have hc : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have h : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.powerset.filter fun A => AcyclicEdgeSet A) =
      (⊤ : SimpleGraph (Fin 3)).edgeFinset.powerset.erase (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
    ext A
    rw [mem_filter, mem_erase, mem_powerset, and_comm]
    refine and_congr_left fun hA => ⟨fun h1 h2 => not_acyclic_triangle (h2 ▸ h1), fun h1 => acyclicEdgeSet_of_card_lt ?_⟩
    exact (card_lt_card (hA.ssubset_of_ne h1)).trans_eq hc
  unfold forestCount
  rw [h, card_erase_of_mem (mem_powerset_self _), card_powerset, hc]
  norm_num

/-- Two vertices joined by three edges. -/
def theta : Multigraph (Fin 2) (Fin 3) := ⟨fun _ => 0, fun _ => 1⟩

/-- An edge set of `theta` has a cycle exactly when it has at least two edges. -/
theorem theta_hasCycle_iff (A : Finset (Fin 3)) : theta.HasCycle A ↔ 2 ≤ A.card := by
  constructor
  · rintro ⟨N, hN, v, e, -, he, h⟩
    have : NeZero N := ⟨by omega⟩
    have h1 : (univ.image e).card = N := by rw [card_image_of_injective _ he, card_univ, ZMod.card]
    have h2 : univ.image e ⊆ A := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact (h i).1
    have h3 := card_le_card h2
    rcases Nat.lt_or_ge N 2 with h4 | h4
    · obtain rfl : N = 1 := by omega
      rcases (h 0).2 with ⟨a, b⟩ | ⟨a, b⟩
      · have : v 0 = v (0 + 1) := congrArg v (Subsingleton.elim (α := Fin 1) _ _)
        rw [← a, ← b] at this
        exact absurd (show (0 : Fin 2) = 1 from this) (by decide)
      · have : v 0 = v (0 + 1) := congrArg v (Subsingleton.elim (α := Fin 1) _ _)
        rw [← a, ← b] at this
        exact absurd (show (1 : Fin 2) = 0 from this) (by decide)
    · omega
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h
    refine ⟨2, by norm_num, (fun i : Fin 2 => i), (fun i : Fin 2 => if i = 0 then a else b), fun _ _ h => h, ?_, ?_⟩
    · intro i j hij
      change Fin 2 at i j
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp_all)
    · intro i
      change Fin 2 at i
      fin_cases i
      · exact ⟨ha, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hb, Or.inr ⟨rfl, rfl⟩⟩

/-- `F(theta) = 4`. -/
theorem forestCount_theta : theta.forestCount = 4 := by
  classical
  unfold Multigraph.forestCount
  have h : (univ.filter fun A : Finset (Fin 3) => ¬ theta.HasCycle A) = univ.filter fun A : Finset (Fin 3) => ¬ 2 ≤ A.card := by
    ext A; simp only [mem_filter, mem_univ, true_and, theta_hasCycle_iff]
  rw [h]
  decide

end Cubic
