import Cubic.Defs

/-!
# The statements

`Cubic.MainStatement` is the theorem on simple cubic graphs, `Cubic.MainStatementMultigraph` the same for multigraphs, and
`Cubic.SupremumStatement` the answer to the question of the source. They are proved in `Cubic/Main.lean`.
-/

universe u v

namespace Cubic

/-- There is one constant `c > 0` such that every finite cubic graph with at least one vertex has at most `(1 - c) 2^e` acyclic edge sets,
where `e` is its number of edges. The graph need not be connected. (Without vertices the ratio is `1 / 2^0 = 1`.) -/
def MainStatement : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (forestCount G : ℝ) ≤ (1 - c) * 2 ^ G.edgeFinset.card

/-- The same for cubic multigraphs: loops and multiple edges are allowed. -/
def MainStatementMultigraph : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] (G : Multigraph V E),
    (∀ x, G.degree x = 3) → (G.forestCount : ℝ) ≤ (1 - c) * 2 ^ Fintype.card E

/-- The set of all ratios `F(G) / 2^e(G)` of cubic graphs. Every finite graph is isomorphic to one on the vertices `0, …, n-1`. -/
def cubicRatios : Set ℝ := {x | ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (_ : DecidableRel G.Adj),
  G.IsRegularOfDegree 3 ∧ x = forestRatio G}

/-- The answer to Problem 1.3 for simple graphs: the supremum of `F(G) / 2^e(G)` is not 1. -/
def SupremumStatement : Prop := cubicRatios.Nonempty ∧ BddAbove cubicRatios ∧ sSup cubicRatios < 1

end Cubic
