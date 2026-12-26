# Lean proof that the supremum is less than 1

`Cubic.main` and `Cubic.main_multigraph` say that one constant c > 0 satisfies F(G) <= (1 - c) 2^e(G) for every finite cubic graph with at
least one vertex. `Cubic.supremum_lt_one` is the answer to Problem 1.3 of [Borbényi, Csikvári and Luo](https://arxiv.org/abs/2005.12752)
for simple graphs. Nothing is assumed and nothing is quoted from the literature beyond Mathlib.

**Not covered:** the value 1 - 2^-32 in part (a) of Theorem 1.2 of [the note](../note.pdf), and part (b), the bound C n^-κ.

## The statements

From `Cubic/Statement.lean`; `Cubic.lean` writes them out again and proves them:

```lean
def MainStatement : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (forestCount G : ℝ) ≤ (1 - c) * 2 ^ G.edgeFinset.card

def MainStatementMultigraph : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ (V : Type u) (E : Type v) [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] (G : Multigraph V E),
    (∀ x, G.degree x = 3) → (G.forestCount : ℝ) ≤ (1 - c) * 2 ^ Fintype.card E

def cubicRatios : Set ℝ := {x | ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (_ : DecidableRel G.Adj),
  G.IsRegularOfDegree 3 ∧ x = forestRatio G}

def SupremumStatement : Prop := cubicRatios.Nonempty ∧ BddAbove cubicRatios ∧ sSup cubicRatios < 1

theorem main : MainStatement.{u}
theorem main_multigraph : MainStatementMultigraph.{u, v}
theorem supremum_lt_one : SupremumStatement
```

## The definitions to read

From `Cubic/Defs.lean`. For simple graphs, with Mathlib's `SimpleGraph`:

```lean
def AcyclicEdgeSet (A : Finset (Sym2 V)) : Prop := (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).IsAcyclic

noncomputable def forestCount (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ :=
  (G.edgeFinset.powerset.filter fun A => AcyclicEdgeSet A).card

noncomputable def forestRatio (G : SimpleGraph V) [Fintype G.edgeSet] : ℝ := forestCount G / 2 ^ G.edgeFinset.card
```

For multigraphs (namespace `Cubic.Multigraph`):

```lean
structure Multigraph (V E : Type*) where
  fst : E → V
  snd : E → V

def degree [Fintype E] [DecidableEq V] (v : V) : ℕ :=
  (Finset.univ.filter fun e => G.fst e = v).card + (Finset.univ.filter fun e => G.snd e = v).card

def Joins (e : E) (u v : V) : Prop := (G.fst e = u ∧ G.snd e = v) ∨ (G.fst e = v ∧ G.snd e = u)

def HasCycle (A : Finset E) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ (v : ZMod N → V) (e : ZMod N → E), Function.Injective v ∧ Function.Injective e ∧
    ∀ i, e i ∈ A ∧ G.Joins (e i) (v i) (v (i + 1))

noncomputable def forestCount [Fintype E] : ℕ := (Finset.univ.filter fun A : Finset E => ¬ G.HasCycle A).card
```

Remarks for a reader of the statements:

- `Nonempty V` and `Fin (n + 1)` exclude the graph without vertices, whose ratio is 1. The graphs need not be connected.
- A loop adds 2 to the degree and is a cycle with N = 1; two parallel edges are a cycle with N = 2.
- The supremum is stated for simple graphs. For multigraphs the uniform bound is proved, which gives the same conclusion.
- `Cubic/Checks.lean` proves from the definitions that a triangle has 7 acyclic edge sets and that two vertices joined by three edges
  have 4.

## Build

The folder contains all files except Mathlib. With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
LEAN_NUM_THREADS=1 lake build
```

The first command downloads the compiled Mathlib library. The second compiles 14 files, in about one minute and with less than 2 GB of
memory. The last module, `Cubic.lean`, prints the axioms: `propext`, `Classical.choice` and `Quot.sound`. `native_decide` is not used. lake
also prints warnings that recommend the module system; they do not matter.

`lake build` was run in a copy of this folder, offline, with Mathlib v4.36.0 already installed. `lake exe cache get` was not run in this
folder.

## The route of the proof

The plan is that of the note, with cruder estimates. The comments in the files refer to the following steps.

Notation: D is the set of darts (edges with a direction), 3n of them; `rev` reverses a dart. Y is a set of forbidden darts that is closed under
`rev`. B is the 0/1 matrix of "d' may follow d without backtracking", restricted to the darts outside Y. tau_N is the trace of B^N and
T_N = tau_N / 2^N.

**Step X, short cycles** (`Large.lean`). Take a maximal family of vertex-disjoint cycles of length at most 2s. If there are at least 2^(2s) of them,
step H with no ears gives the bound. Otherwise let Y be the set of darts that touch them; then |Y| <= 6 * 2s * 2^(2s), and tau_k = 0 for
1 <= k <= 2s.

**Step A, many closed walks** (`Dart.lean`, `Count.lean`). Let f_k be the sum of the squares of the entries of B^k and y_j the sum over d of
B^j(rev d, d). Then f_(k+1) <= 2 f_k + y_(2k+1) and y_(j+2) <= 2 y_j + tau_(j+1), with y_1 = 0 and f_0 = 3n; these are the recursions
(2.2) of the note. If 4k|Y| <= 3n, then f_k >= 4^k / 4. If 2^k0 >= 24n and 8 k0 |Y| <= 3n, it follows that the sum of T_N over
N <= L = 4 k0 is at least k0 / 8.

**Step B, girth** (`Girth.lean`). If tau_k = 0 for 1 <= k <= 2s, then the entries of B^k are at most 1 for k <= s + 1 and at most 2^(k-s) for
k >= s, and B^k(d, d') = 0 if d starts where d' ends and k + 1 <= 2s.

**Step C, good walks** (`Walks.lean`). Let t < s. A closed walk w of length N is bad if one can go from w_(i+r) to w_i in b + 1 steps for
some i, some r <= N - s and some b <= t. The number of bad walks is bounded by step B. A good walk has distinct vertices, and at most 2N good
walks of length N have the same edge set.

**Step D, ears** (`Support.lean`, `Ears.lean`). Take the edge sets of the good walks of length at most L. If two of them, C and C', are different and
meet, then C' contains an ear of C with more than t edges. The ears of C have total weight at most 1/2 if 36 L^3 <= 2^t.

**Step S, weights** (`Weight.lean`). The sum of 2^-|C| over these edge sets is at least 1/128 if 4 L^2 (t+1) <= 2^(s-t).

**Step H, Harris' inequality** (`Harris.lean`). Let a be the share of the edge sets that contain no member of a family of sets C. If any other member
is disjoint from C or contains one of the ears of C, and the ears of C have total weight at most 1/2, then
a (1 + (1/2) sum of 2^-|C|) <= 1. This uses `IsLowerSet.le_card_inter_finset` of Mathlib. With step S, a <= 256/257.

**Parameters** (`Large.lean`). With 2^(k0-1) < 24n <= 2^k0, 2^(u-1) < 4 k0 <= 2^u, t = 3u + 6 and s = 6u + 8, all conditions hold for
n >= 2^256. This is `Cubic.main_large`. For smaller n a cubic graph contains a cycle, so F(G) <= 2^e(G) - 1, and the constant of the proof is
the minimum of 1/257 and 2^-(3 * 2^256).

**Transfer** (`Main.lean`). The theorem is proved for multigraphs given by darts and applied to `SimpleGraph` and to `Multigraph`.

The files were written by agents running Anthropic's Claude Opus 5.6.
