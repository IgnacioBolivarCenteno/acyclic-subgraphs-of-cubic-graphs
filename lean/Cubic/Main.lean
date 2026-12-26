import Cubic.Large
import Cubic.Statement
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The theorem for simple graphs and for multigraphs

The abstract theorem of `Cubic/Large.lean` is applied to the darts of a simple graph and to the pairs (edge, direction) of a multigraph.
-/

set_option linter.unusedSectionVars false

universe u v

namespace Cubic

open Finset

/-! ### Simple graphs -/

section Simple

variable {V : Type u} (G : SimpleGraph V)

/-- The darts of a simple graph. -/
def ofSimple : DartGraph V G.Dart G.edgeSet where
  src d := d.fst
  rev d := d.symm
  edge d := ⟨d.edge, d.edge_mem⟩
  rev_rev d := d.symm_symm
  rev_ne d := d.symm_ne
  edge_eq_iff d d' := by
    rw [Subtype.mk.injEq]
    exact SimpleGraph.dart_edge_eq_iff d d'

theorem ofSimple_isCubic [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (h : G.IsRegularOfDegree 3) : (ofSimple G).IsCubic := by
  intro v
  rw [← h v, ← G.dart_fst_fiber_card_eq_degree v]
  rfl

theorem ofSimple_edge_surjective : Function.Surjective (ofSimple G).edge := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩

variable {G}

/-- A cycle of the dart graph is a cycle in the sense of Mathlib. -/
theorem not_acyclic_of_hasCycle [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {A : Finset (Sym2 V)} {A' : Finset G.edgeSet}
    (hA : ∀ e ∈ A', (e : Sym2 V) ∈ A) (h : (ofSimple G).HasCycle A') : ¬ AcyclicEdgeSet A := by
  obtain ⟨M, w, hw, hi, hmem⟩ := h
  have hedge := DartGraph.edge_injective hw hi
  have hnext : ∀ i, (w (i + 1)).fst = (w i).snd := fun i => (hw i).1
  have hin : ∀ i, (w i).edge ∈ A := fun i => hA _ (hmem i)
  intro hac
  unfold AcyclicEdgeSet at hac
  set H := SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) with hH
  have hadj : ∀ i, H.Adj (w i).fst (w i).snd := by
    intro i
    rw [hH, SimpleGraph.fromEdgeSet_adj]
    exact ⟨hin i, (w i).fst_ne_snd⟩
  have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hac (hadj 0)
  rw [SimpleGraph.isBridge_iff] at hbridge
  refine hbridge ?_
  -- the other darts of the cycle join the two ends of the first one
  have hreach : ∀ k : ℕ, k ≤ M → (H \ SimpleGraph.fromEdgeSet {s((w 0).fst, (w 0).snd)}).Reachable (w 0).snd (w ((k + 1 : ℕ) : ZMod (M + 1))).fst := by
    intro k hk
    induction k with
    | zero =>
      have := hnext 0
      rw [zero_add] at this
      rw [zero_add, Nat.cast_one, this]
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [Nat.cast_succ (k + 1), hnext, SimpleGraph.sdiff_adj]
      refine ⟨hadj _, fun h => ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h
      have h1 : ((k + 1 : ℕ) : ZMod (M + 1)) = 0 := hedge (Subtype.ext h.1)
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at h2
      omega
  have h1 := hreach M le_rfl
  rw [ZMod.natCast_self] at h1
  exact h1.symm

theorem forestCount_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    forestCount G ≤ (DartGraph.acyclicSets (ofSimple G)).card := by
  classical
  unfold forestCount
  refine card_le_card_of_injOn (fun A => A.subtype (· ∈ G.edgeSet)) ?_ ?_
  · intro A hA
    obtain ⟨-, h2⟩ := mem_filter.1 (mem_coe.1 hA)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun h => ?_⟩)
    exact not_acyclic_of_hasCycle (fun e he => mem_subtype.1 he) h h2
  · intro A hA B hB hAB
    have h1 := mem_powerset.1 (mem_filter.1 (mem_coe.1 hA)).1
    have h2 := mem_powerset.1 (mem_filter.1 (mem_coe.1 hB)).1
    ext e
    constructor
    · intro he
      have h3 : (⟨e, SimpleGraph.mem_edgeFinset.1 (h1 he)⟩ : G.edgeSet) ∈ A.subtype (· ∈ G.edgeSet) := mem_subtype.2 he
      have h4 : A.subtype (· ∈ G.edgeSet) = B.subtype (· ∈ G.edgeSet) := hAB
      rw [h4] at h3
      exact mem_subtype.1 h3
    · intro he
      have h3 : (⟨e, SimpleGraph.mem_edgeFinset.1 (h2 he)⟩ : G.edgeSet) ∈ B.subtype (· ∈ G.edgeSet) := mem_subtype.2 he
      have h4 : A.subtype (· ∈ G.edgeSet) = B.subtype (· ∈ G.edgeSet) := hAB
      rw [← h4] at h3
      exact mem_subtype.1 h3

end Simple

/-- **Main theorem, simple graphs.** -/
theorem main : MainStatement.{u} := by
  classical
  obtain ⟨c, hc, h⟩ := exists_constant_dartGraph.{u, u, u}
  refine ⟨c, hc, ?_⟩
  intro V _ _ _ G _ hG
  have h1 := h V G.Dart G.edgeSet (ofSimple G) (ofSimple_isCubic G hG) (ofSimple_edge_surjective G)
  rw [← SimpleGraph.edgeFinset_card] at h1
  exact (Nat.cast_le.2 forestCount_le).trans h1

/-- **Large simple cubic graphs**: from `2 ^ 256` vertices on, at most `256/257` of the edge sets are acyclic. -/
theorem main_large (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    (hn : 2 ^ 256 ≤ Fintype.card V) : (forestCount G : ℝ) ≤ 256 / 257 * 2 ^ G.edgeFinset.card := by
  classical
  have h1 := DartGraph.card_acyclicSets_le_of_large (ofSimple_isCubic G hG) hn
  rw [← SimpleGraph.edgeFinset_card] at h1
  have h2 : (forestCount G : ℝ) ≤ (DartGraph.acyclicSets (ofSimple G)).card := Nat.cast_le.2 forestCount_le
  linarith

/-! ### Multigraphs -/

section Multi

variable {V : Type u} {E : Type v} (G : Multigraph V E)

/-- The darts of a multigraph: `(e, false)` runs from `fst e` to `snd e`, and `(e, true)` back. -/
def ofMultigraph : DartGraph V (E × Bool) E where
  src d := bif d.2 then G.snd d.1 else G.fst d.1
  rev d := (d.1, !d.2)
  edge d := d.1
  rev_rev d := by simp
  rev_ne d h := by have := congrArg Prod.snd h; simp at this
  edge_eq_iff d d' := by
    obtain ⟨e, b⟩ := d
    obtain ⟨e', b'⟩ := d'
    cases b <;> cases b' <;> simp

theorem ofMultigraph_isCubic [Fintype E] [DecidableEq V] (h : ∀ x, G.degree x = 3) : (ofMultigraph G).IsCubic := by
  classical
  intro v
  rw [← h v, Multigraph.degree, card_filter, Fintype.sum_prod_type_right, Fintype.sum_bool, card_filter, card_filter, add_comm]
  rfl

theorem hasCycle_of_hasCycle [Fintype E] {A : Finset E} (h : (ofMultigraph G).HasCycle A) : G.HasCycle A := by
  classical
  obtain ⟨M, w, hw, hi, hmem⟩ := h
  refine ⟨M + 1, by omega, fun i => (ofMultigraph G).src (w i), fun i => (ofMultigraph G).edge (w i), hi,
    DartGraph.edge_injective hw hi, fun i => ⟨hmem i, ?_⟩⟩
  simp only [(hw i).1]
  rcases w i with ⟨e, b⟩
  cases b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end Multi

/-- **Main theorem, multigraphs.** -/
theorem main_multigraph : MainStatementMultigraph.{u, v} := by
  classical
  obtain ⟨c, hc, h⟩ := exists_constant_dartGraph.{u, v, v}
  refine ⟨c, hc, ?_⟩
  intro V E _ _ _ _ G hG
  have h1 := h V (E × Bool) E (ofMultigraph G) (ofMultigraph_isCubic G hG) fun e => ⟨(e, false), rfl⟩
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) h1
  intro A hA
  exact mem_filter.2 ⟨mem_univ _, fun hcyc => (mem_filter.1 hA).2 (hasCycle_of_hasCycle G hcyc)⟩

/-! ### The supremum -/

/-- **The answer to the question**: the supremum over the simple cubic graphs is not 1. -/
theorem supremum_lt_one : SupremumStatement := by
  obtain ⟨c, hc, h⟩ := main.{0}
  have hbound : ∀ x ∈ cubicRatios, x ≤ 1 - c := by
    rintro x ⟨n, G, _, hG, rfl⟩
    rw [forestRatio, div_le_iff₀ (by positivity)]
    exact h (Fin (n + 1)) G hG
  have hne : cubicRatios.Nonempty := by
    classical
    refine ⟨_, 3, (⊤ : SimpleGraph (Fin 4)), inferInstance, ?_, rfl⟩
    intro v; simp [SimpleGraph.complete_graph_degree]
  exact ⟨hne, ⟨1 - c, hbound⟩, lt_of_le_of_lt (csSup_le hne hbound) (by linarith)⟩

end Cubic
