# Acyclic subgraphs of cubic graphs

For a finite graph G let F(G) be the number of edge sets of G that contain no cycle (forests), and e(G) the number of edges.
Borbényi, Csikvári and Luo asked ([arXiv:2005.12752](https://arxiv.org/abs/2005.12752), Problem 1.3) whether the supremum of
F(G) / 2^e(G) over all 3-regular graphs is equal to 1. **It is not.**

**Theorem.** A cubic graph is a finite graph with at least one vertex in which every vertex has degree 3; loops, multiple edges and
disconnected graphs are allowed.

(a) Every cubic graph G satisfies

```math
\frac{F(G)}{2^{e(G)}}\le 1-2^{-32}.
```

(b) For every κ < 1/30 there is a constant C such that, for every cubic graph G with n vertices,

```math
\frac{F(G)}{2^{e(G)}}\le C\,n^{-\kappa}.
```

By (b) the ratio tends to 0 when n grows, so its supremum is attained by some cubic graph. Which one is not known to us. The largest
value that we computed is 0.7279, for the Tutte-Coxeter graph; the authors of the question give it too.

## Status (2026-12-26)

| | |
|---|---|
| Original problem | Answered in the negative, for simple graphs and for multigraphs |
| Proof | Written: [note.pdf](note.pdf), source [note.tex](note.tex), 6 pages. Archived at [doi:10.5281/zenodo.25667317](https://doi.org/10.5281/zenodo.25667317). In the note the theorem has the number 1.2. The proof does not depend on a computer |
| Lean | **Partial.** Complete for the statement that the supremum is less than 1, in [lean](lean/), for simple graphs and for multigraphs, with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The value 2^-32 in (a) and all of (b) are not in Lean |
| Review | No human expert has refereed the proof. Two separate AI agents (Claude), which had neither found nor written the proof, checked (a) and (b) line by line and with programs of their own. One of them read an earlier text, with another proof of Lemma 2.1 and computed numbers in (a); the other read the note as it is here. A third agent (Claude) compared the statement in Lean with the question |
| Earlier sources | We did not find an earlier answer (search of 2026-12-26; its limits are listed in Section 7 of the note). Closest: [Alon and Bachmat](https://doi.org/10.1002/rsa.20107) (2006) and [Nelson](https://arxiv.org/abs/1502.05009), see below |
| Not proved | The true rate of decay, the best constant in (a), the graph with the largest ratio, and the analogue for regular graphs of degree 4 or more |

## What was known

Keep every edge of G independently with probability p. For p = 1/2 the probability that no cycle is left is F(G) / 2^e(G). Alon and
Bachmat proved for d-regular graphs that this probability tends to 0, uniformly in the graph, if p = (1+ε)/(d-1) with a fixed ε > 0,
and that for p = (1-ε)/(d-1) it can be as close to 1 as one likes. Nelson extended the statement for p above the critical value to
simple graphs of given average degree. For cubic graphs the critical value 1/(d-1) is exactly 1/2, the case of the question, and these
theorems do not decide it.

## Idea of the proof

1. If G has many disjoint short cycles, one of them is kept with high probability. Otherwise delete few vertices, so that no short cycle
   is left.
2. The remaining graph still has many closed walks without backtracking. This follows from two recursions for the powers of the
   non-backtracking matrix and the Cauchy-Schwarz inequality.
3. Without short cycles, most of these walks run around a cycle. So the expected number of kept cycles of length at most L is at least of
   order log L.
4. The kept cycles could come in clusters. This is excluded by a lower bound, from Harris' inequality, for the probability that a given
   cycle is the only one that is kept.

## Check it yourself

The programs test the main identities and inequalities of Sections 2 and 3 of the note on small graphs in exact arithmetic, recompute its numbers, and compute the
quoted values of F(G) in two ways. The proof does not need them. They were run with Python 3.12 and need one package:

```bash
cd checks && python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
```

```bash
.venv/bin/python run_all.py
```

The last line should be `ALL CHECKS PASSED`; the run takes about 15 seconds and 0.2 GB of memory.

| Program | What it does |
|---|---|
| `walks.py` | Section 2: closed walks without backtracking, on 33 graphs with up to 80 vertices, with and without deleted vertices |
| `one_cycle.py` | Section 3: the events and inequalities, over all edge sets of small graphs; the count of ears also on larger graphs |
| `constants.py` | Section 4: every number in the proof of (a). Section 5: the choice of the parameters |
| `small_graphs.py` | Section 1: F(G) for K4, K33, the Petersen, Heawood, McGee and Tutte-Coxeter graphs |
| `graphs.py` | graphs, cycles and ears, used by the others |

`walks.py` and `one_cycle.py` contain controls: changed statements that have to fail. How to build the Lean proof is described in
[lean/README.md](lean/README.md).

## Credit and use of AI

The question is due to Borbényi, Csikvári and Luo. The study of random subgraphs of regular graphs by non-backtracking walks and disjoint
short cycles goes back to Alon and Bachmat.

The proofs, programs and text were produced with Anthropic's Claude Opus 5.6, directed by Ignacio Bolívar Centeno, and checked by separate AI
agents (Claude) and, in part, by Lean, as described above. The author has reviewed the text and takes responsibility for its content.

## Corrections

If you find an error or an earlier source, please open an issue.

## Licence

Text: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean code: [Apache 2.0](LICENSE-APACHE-2.0.txt).
