"""Section 3 of the note: Lemmas 3.1 and 3.2, by listing all edge sets of small graphs with maximum degree at most 3."""
from collections import Counter
from fractions import Fraction as Fr
import random

import numpy as np

from graphs import (HEAWOOD, K33, K4, MCGEE, PETERSEN, PRISM, TUTTE_COXETER, cycles, delete_short_cycles, ears, girth, random_cubic)

done, caught = Counter(), Counter()


def count_ears(edges, longest):
    """Lemma 3.2, with the number of longest arcs for given ends."""
    g = girth(edges)
    s, total, weight = (g - 1) // 2, Fr(0), Fr(0)
    for c in cycles(edges, longest):
        weight += Fr(1, 2 ** len(c))
        number = Counter()
        for p in ears(edges, c, longest):
            total += Fr(1, 2 ** (len(c) + len(p)))
            degree = Counter(x for i in p for x in edges[i])
            number[frozenset(x for x in degree if degree[x] == 1), len(p)] += 1
        for (ends, b), k in number.items():
            if b > s:
                assert k <= 2 ** (b - s - 1)
                done["arcs with given ends"] += 1
                caught["half as many arcs"] += 2 * k > 2 ** (b - s - 1)
    assert total <= Fr(3, 4) * longest ** 3 * Fr(1, 2 ** s) * weight
    done["Lemma 3.2"] += 1


def percolation(edges):
    """Lemma 3.1: the events E_C and the inequality for all pairs M < L."""
    e = len(edges)
    sets = np.arange(1 << e, dtype=np.int64)
    all_cycles = sorted(cycles(edges, e), key=lambda c: (len(c), sorted(c)))
    is_open = lambda part: (sets & sum(1 << i for i in part)) == sum(1 << i for i in part)
    probability = lambda event: Fr(int(event.sum()), 1 << e)
    lengths = sorted({len(c) for c in all_cycles})
    q = {0: Fr(1)}
    for longest in lengths:
        short = [c for c in all_cycles if len(c) <= longest]
        number, which = np.zeros(1 << e, dtype=np.int32), np.zeros(1 << e, dtype=np.int32)
        for i, c in enumerate(short):
            o = is_open(c)
            number += o
            which[o] = i
        q[longest] = probability(number == 0)
        gain = []
        for i, c in enumerate(short):
            ear = ears(edges, c, longest)
            weight = sum((Fr(1, 2 ** len(p)) for p in ear), Fr(0))
            only = (number == 1) & (which == i)
            if e <= 12:
                first, second = np.ones(1 << e, dtype=bool), np.ones(1 << e, dtype=bool)
                for c2 in short:
                    if not c & c2:
                        first &= ~is_open(c2)
                for p in ear:
                    second &= ~is_open(p)
                assert not (is_open(c) & first & second & ~only).any()
                assert probability(first & second) >= probability(first) * probability(second)
                assert probability(first) >= q[longest] and probability(second) >= 1 - weight
                done["events, separately"] += 1
            bound = Fr(1, 2 ** len(c)) * q[longest]
            assert probability(only) >= bound * (1 - weight)
            caught["E_C without the factor 1 - e(C)"] += probability(only) < bound
            gain.append(Fr(1, 2 ** len(c)) * (1 - weight))
        for m in q:
            if m < longest:
                assert q[m] - q[longest] >= q[longest] * sum(x for x, c in zip(gain, short) if len(c) > m)
                done["Lemma 3.1"] += 1
        count_ears(edges, longest)


def main():
    rng = random.Random(11)
    for edges in (K4, K33, PRISM, PETERSEN):
        percolation(edges)
    for _ in range(20):
        n = rng.choice([4, 6, 8])
        edges = random_cubic(n, rng)
        if rng.random() < 0.5:
            edges = [x for x in edges if rng.random() < 0.9]
        if girth(edges):
            percolation(edges)
    for edges, longest in ((PETERSEN, 9), (HEAWOOD, 10), (MCGEE, 10), (TUTTE_COXETER, 11)):
        count_ears(edges, longest)
    for n, s in ((40, 2), (80, 2), (120, 2)):
        rest = delete_short_cycles(random_cubic(n, rng), s)[2]
        count_ears(rest, 10)
    print("  verified:", dict(done))
    print("  changed statements that failed, as they should:", dict(caught))
    assert len(caught) == 2 and all(caught.values())


if __name__ == "__main__":
    main()
