import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Definitions

Source: Borbenyi, Csikvari, Luo, "On the number of forests and connected spanning subgraphs", arXiv 2005.12752, Problem 1.3. For a graph
`G`, `F(G)` is the number of acyclic edge sets (spanning forests). The question: is `sup F(G) / 2^e(G)` over the 3-regular graphs equal
to 1?

Simple graphs are Mathlib's `SimpleGraph`; a cubic graph is one with `G.IsRegularOfDegree 3`. For multigraphs (loops and multiple edges
allowed) this file has its own small structure.
-/

namespace Cubic

/-! ## Simple graphs -/

section Simple

variable {V : Type*}

/-- A finite set `A` of edges (unordered pairs of vertices) is *acyclic* if the graph on the same vertices whose edges are exactly those in
`A` contains no cycle, in the sense of Mathlib's `SimpleGraph.IsAcyclic`. -/
def AcyclicEdgeSet (A : Finset (Sym2 V)) : Prop := (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).IsAcyclic

open Classical in
/-- `F(G)`: the number of subsets of the edge set of `G` that are acyclic. -/
noncomputable def forestCount (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ :=
  (G.edgeFinset.powerset.filter fun A => AcyclicEdgeSet A).card

/-- `F(G) / 2^e(G)`: the share of the edge sets of `G` that are acyclic. -/
noncomputable def forestRatio (G : SimpleGraph V) [Fintype G.edgeSet] : ℝ := forestCount G / 2 ^ G.edgeFinset.card

end Simple

/-! ## Multigraphs -/

/-- A multigraph with vertices `V` and edges `E`: every edge `e` joins the vertices `fst e` and `snd e`. The order of the two ends has no
meaning. A loop has `fst e = snd e`; several edges may join the same two vertices. -/
structure Multigraph (V E : Type*) where
  /-- one end of the edge -/
  fst : E → V
  /-- the other end of the edge -/
  snd : E → V

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- The degree of `v`: the number of edge ends at `v`. A loop counts twice. -/
def degree [Fintype E] [DecidableEq V] (v : V) : ℕ :=
  (Finset.univ.filter fun e => G.fst e = v).card + (Finset.univ.filter fun e => G.snd e = v).card

/-- The edge `e` joins `u` and `v`. -/
def Joins (e : E) (u v : V) : Prop := (G.fst e = u ∧ G.snd e = v) ∨ (G.fst e = v ∧ G.snd e = u)

/-- The edge set `A` contains a cycle: for some length `N ≥ 1` there are `N` different vertices `v 0, …, v (N-1)` and `N` different edges
`e 0, …, e (N-1)` in `A` such that `e i` joins `v i` to `v (i+1)`, the indices being taken modulo `N`. A loop is a cycle with `N = 1`, two
parallel edges form a cycle with `N = 2`. -/
def HasCycle (A : Finset E) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ (v : ZMod N → V) (e : ZMod N → E), Function.Injective v ∧ Function.Injective e ∧
    ∀ i, e i ∈ A ∧ G.Joins (e i) (v i) (v (i + 1))

open Classical in
/-- `F(G)`: the number of edge sets of `G` without a cycle. -/
noncomputable def forestCount [Fintype E] : ℕ := (Finset.univ.filter fun A : Finset E => ¬ G.HasCycle A).card

end Multigraph

/-! ## Sanity checks -/

section Checks

/-- `K₄` is a cubic graph with 6 edges. -/
example : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
  intro v; simp [SimpleGraph.complete_graph_degree]

example : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide

/-- The empty edge set is acyclic. -/
example (V : Type) : AcyclicEdgeSet (∅ : Finset (Sym2 V)) := by
  simp [AcyclicEdgeSet]

/-- The three edges of a triangle are not acyclic. -/
theorem not_acyclic_triangle : ¬ AcyclicEdgeSet (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
  intro h
  unfold AcyclicEdgeSet at h
  rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet] at h
  have h1 := h.ncard_edgeSet_add_one_le_card
  have h2 : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide
  rw [h2] at h1
  simp at h1

/-- One vertex with two loops: the degree is 4. -/
example : (⟨fun _ => 0, fun _ => 0⟩ : Multigraph (Fin 1) (Fin 2)).degree 0 = 4 := by decide

/-- Two vertices joined by three edges: a cubic multigraph. -/
example : ∀ v, (⟨fun _ => 0, fun _ => 1⟩ : Multigraph (Fin 2) (Fin 3)).degree v = 3 := by decide

/-- A loop is a cycle. -/
example : (⟨fun _ => 0, fun _ => 0⟩ : Multigraph (Fin 1) (Fin 1)).HasCycle {0} :=
  ⟨1, le_rfl, fun _ => 0, fun _ => 0, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
    fun _ => ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩⟩

end Checks

end Cubic
