import Cubic.Main
import Cubic.Checks

/-!
# The theorem on cubic graphs

The statements of `Cubic/Statement.lean` written out, with their proofs from `Cubic/Main.lean`, and the axioms they use. The definitions to
read are in `Cubic/Defs.lean`.
-/

open Cubic

/-- One constant `c > 0` serves for all finite simple cubic graphs with at least one vertex. -/
example : ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → (forestCount G : ℝ) ≤ (1 - c) * 2 ^ G.edgeFinset.card := main

/-- The same for cubic multigraphs, with loops and multiple edges. -/
example : ∃ c : ℝ, 0 < c ∧
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] (G : Multigraph V E),
      (∀ x, G.degree x = 3) → (G.forestCount : ℝ) ≤ (1 - c) * 2 ^ Fintype.card E := main_multigraph

/-- The supremum of `F(G) / 2^e(G)` over the simple cubic graphs is less than 1. -/
example : cubicRatios.Nonempty ∧ BddAbove cubicRatios ∧ sSup cubicRatios < 1 := supremum_lt_one

#print axioms Cubic.main
#print axioms Cubic.main_large
#print axioms Cubic.main_multigraph
#print axioms Cubic.supremum_lt_one
#print axioms Cubic.forestCount_triangle
#print axioms Cubic.forestCount_theta
