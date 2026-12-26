"""Small multigraphs, their cycles, and the ears of a cycle. A graph is a list of edges (u, v); loops and parallel edges are allowed.

Edge i has the darts 2i (from u to v) and 2i+1 (from v to u), so the reverse of the dart d is d ^ 1.
"""
from itertools import combinations


def lcf(n, code):
    """Cubic graph with a Hamiltonian cycle 0, ..., n-1 and the chords i, i + code[i]."""
    edges = {tuple(sorted((i, (i + 1) % n))) for i in range(n)}
    edges |= {tuple(sorted((i, (i + code[i % len(code)]) % n))) for i in range(n)}
    assert len(edges) == 3 * n // 2
    return sorted(edges)


K4 = list(combinations(range(4), 2))
K33 = [(i, 3 + j) for i in range(3) for j in range(3)]
PRISM = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
PETERSEN = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
HEAWOOD = lcf(14, [5, -5])
MCGEE = lcf(24, [12, 7, -7])
TUTTE_COXETER = lcf(30, [-13, -9, 7, -7, 9, 13])
THREE_PARALLEL = [(0, 1)] * 3
TWO_LOOPS = [(0, 0), (0, 1), (1, 1)]


def random_cubic(n, rng, simple=True):
    while True:
        ends = [v for v in range(n) for _ in range(3)]
        rng.shuffle(ends)
        edges = [tuple(sorted(ends[i:i + 2])) for i in range(0, 3 * n, 2)]
        if not simple or (all(u != v for u, v in edges) and len(set(edges)) == len(edges)):
            return edges


def neighbours(edges, without=frozenset()):
    adj = {}
    for i, (u, v) in enumerate(edges):
        if i not in without and u != v:
            adj.setdefault(u, []).append((v, i))
            adj.setdefault(v, []).append((u, i))
    return adj


def vertices(edges, edge_set):
    return {x for i in edge_set for x in edges[i]}


def cycles(edges, longest):
    """The cycles of length at most `longest`, as frozensets of edges. A loop has length 1, two parallel edges length 2."""
    adj = neighbours(edges)
    found = {frozenset([i]) for i, (u, v) in enumerate(edges) if u == v and longest >= 1}

    def go(root, x, used, seen):
        for y, i in adj.get(x, []):
            if i in used:
                continue
            if y == root:
                if used and len(used) < longest:
                    found.add(used | {i})
            elif y > root and y not in seen and len(used) + 1 < longest:
                go(root, y, used | {i}, seen | {y})

    for r in adj:
        go(r, r, frozenset(), frozenset([r]))
    return found


def ears(edges, cycle, longest):
    """Paths with at most `longest` edges, none of them in the cycle, that meet the cycle in their two different ends only."""
    adj, on, found = neighbours(edges, cycle), vertices(edges, cycle), set()

    def go(x, used, seen):
        if len(used) == longest:
            return
        for y, i in adj.get(x, []):
            if y in seen:
                continue
            if y in on:
                found.add(used | {i})
            else:
                go(y, used | {i}, seen | {y})

    for r in on:
        go(r, frozenset(), frozenset([r]))
    return found


def girth(edges):
    return next((g for g in range(1, len(edges) + 1) if cycles(edges, g)), None)


def delete_short_cycles(edges, s):
    """A maximal family of vertex-disjoint cycles of length at most 2s: number, vertex set X, and the edges of G - X."""
    x, m = set(), 0
    for c in sorted(cycles(edges, 2 * s), key=lambda c: (len(c), sorted(c))):
        if not vertices(edges, c) & x:
            x |= vertices(edges, c)
            m += 1
    return m, x, [e for e in edges if e[0] not in x and e[1] not in x]
