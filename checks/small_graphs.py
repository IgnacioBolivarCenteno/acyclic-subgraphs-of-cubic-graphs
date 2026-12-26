"""The numbers F(G) quoted in the note, each computed in two ways."""
from fractions import Fraction as Fr

from graphs import HEAWOOD, K33, K4, MCGEE, PETERSEN, THREE_PARALLEL, TUTTE_COXETER, cycles, girth

QUOTED = [("three parallel edges", THREE_PARALLEL, 4, 3), ("K4", K4, 38, 6), ("K33", K33, 328, 9), ("Petersen", PETERSEN, 22292, 15),
          ("Heawood", HEAWOOD, 1469920, 21), ("McGee", MCGEE, 49387384676, 36), ("Tutte-Coxeter", TUTTE_COXETER, 25610812464320, 45)]


def order(edges, breadth):
    """An order of the edges, by the position of the vertices in a breadth-first search or by their numbers."""
    pos = {v: v for e in edges for v in e}
    if breadth:
        queue, pos = [edges[0][0]], {edges[0][0]: 0}
        for v in queue:
            for a, b in edges:
                for x, y in ((a, b), (b, a)):
                    if x == v and y not in pos:
                        pos[y] = len(pos)
                        queue.append(y)
    return sorted(edges, key=lambda e: sorted((pos[e[0]], pos[e[1]]), reverse=True))


def forests(edges):
    """Adds the edges one at a time and keeps the partition of the vertices that still have edges to come."""
    last = {v: i for i, e in enumerate(edges) for v in e}
    states, active = {(): 1}, []
    for i, (a, b) in enumerate(edges):
        for v in (a, b):
            if v not in active:
                active.append(v)
                states = {t + (v,): c for t, c in states.items()}
        ia, ib, new = active.index(a), active.index(b), {}
        for t, c in states.items():
            new[t] = new.get(t, 0) + c
            if t[ia] != t[ib]:
                joined = tuple(t[ia] if x == t[ib] else x for x in t)
                new[joined] = new.get(joined, 0) + c
        keep = [j for j, v in enumerate(active) if last[v] > i]
        active, states = [active[j] for j in keep], {}
        for t, c in new.items():
            names = {}
            key = tuple(names.setdefault(t[j], active[p]) for p, j in enumerate(keep))
            states[key] = states.get(key, 0) + c
    return sum(states.values())


def forests_by_cycles(edges):
    """The edge sets that contain no cycle, one by one (for at most 15 edges)."""
    masks = [sum(1 << i for i in c) for c in cycles(edges, len(edges))]
    return sum(all(a & m != m for m in masks) for a in range(1 << len(edges)))


def main():
    for name, edges, value, e in QUOTED:
        assert len(edges) == e and forests(order(edges, False)) == forests(order(edges, True)) == value
        if e <= 15:
            assert forests_by_cycles(edges) == value
        short = next(g for g in range(1, 10) if cycles(edges, g))
        print("  %-20s n = %2d, girth %d, F = %d, F / 2^%d = %.4f" % (name, 2 * e // 3, short, value, e, Fr(value, 2 ** e)))


if __name__ == "__main__":
    main()
