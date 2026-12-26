"""Section 2 of the note: the main identities and inequalities of Lemmas 2.1 and 2.2, in exact arithmetic on small graphs."""
from collections import Counter
from fractions import Fraction as Fr
import random

import numpy as np

from graphs import (HEAWOOD, K33, K4, MCGEE, PETERSEN, PRISM, THREE_PARALLEL, TUTTE_COXETER, TWO_LOOPS, cycles, delete_short_cycles, girth,
                    random_cubic)

done, caught = Counter(), Counter()


def weight(m):
    return Fr(m, 2 ** (m + 1))


def check(n, removed, edges, kmax, cubic):
    """`edges` is G - X, where G is cubic with n vertices and |X| = removed. If `cubic`, X is empty and the recursions are equalities."""
    darts = range(2 * len(edges))
    src = [edges[d // 2][d % 2] for d in darts]
    rev = np.array([d ^ 1 for d in darts])
    b = np.array([[int(src[e] == src[d ^ 1] and e != d ^ 1) for e in darts] for d in darts], dtype=object)
    verts = sorted(set(src))
    start = np.array([[int(src[d] == v) for d in darts] for v in verts], dtype=object)
    end = start[:, rev].T
    g = girth(edges)
    s = (g - 1) // 2 if g else 6
    top = 2 * kmax
    power, f, y, tau, walks, closed = np.array(np.eye(len(darts), dtype=int), dtype=object), {}, {}, {}, {}, {}
    for k in range(top + 1):
        f[k], walks[k], tau[k] = int((power * power).sum()), int(power.sum()), int(np.trace(power))
        y[k] = int(power[rev, np.arange(len(darts))].sum())
        closed[k + 1] = [int(x) for x in np.diag(start.dot(power).dot(end))]         # A_{k+1}(u)
        power = power.dot(b)

    # inequality (2.3) and the two recursions (2.2) of Lemma 2.1
    pairs, bound = b.T.dot(b), 2 * np.array(np.eye(len(darts), dtype=int), dtype=object) + b[rev]
    assert (pairs == bound).all() if cubic else (pairs <= bound).all()
    done["inequality (2.3)"] += 1
    assert f[0] == 2 * len(edges) and y[0] == y[1] == 0
    for k in range(kmax):
        right = 2 * f[k] + y[2 * k + 1]
        assert f[k + 1] == right if cubic else f[k + 1] <= right
        done["recursion for f"] += 1
    for j in range(top - 1):
        right = 2 * y[j] + tau[j + 1]
        assert y[j + 2] == right if cubic else y[j + 2] <= right
        done["recursion for y"] += 1
    # inequality (2.1)
    for k in range(1, kmax + 1):
        left = sum(weight(k - h) * Fr(tau[2 * h], 4 ** h) for h in range(1, k))
        if cubic:
            assert walks[k] == 3 * n * 2 ** k and Fr(f[k], 4 ** k) == Fr(3 * n, 2 ** k) + left
        assert Fr(f[k], 4 ** k) <= Fr(3 * n, 2 ** k) + left
        beta = 1 - Fr((k + 2) * removed, n)
        assert walks[k] >= 3 * n * 2 ** k * beta
        if beta >= 0:
            right = beta ** 2 - Fr(3 * n, 2 ** k)
            assert left >= right
            done["inequality (2.1)"] += 1
            caught["(2.1) with weights m/2^(m+2)"] += left / 2 < right

    # the numbers A_r(u), and the walks that repeat a vertex
    for r in range(1, top + 1):
        assert sum(closed[r]) == tau[r] + y[r - 1] <= tau[r] + sum(2 ** (i - 1) * tau[r - 2 * i] for i in range(1, (r + 1) // 2))
        assert all(2 * a * 2 ** s <= 3 * 2 ** r for a in closed[r])
        assert r > 2 * s or not any(closed[r])
        caught["A_r(u) at most 2^(r-s)"] += any(a * 2 ** s > 2 ** r for a in closed[r])
        done["bound for A_r(u)"] += 1
    longest = min(top, 11)
    number = Counter(len(c) for c in cycles(edges, longest))
    share = r_sum = Fr(0)
    for length in range(1, longest + 1):
        u = tau[length] - 2 * length * number[length]
        assert 0 <= u <= length * sum(a * c for r in range(1, length) for a, c in zip(closed[r], closed[length - r]))
        share += Fr(u, length * 2 ** length)
        r_sum += Fr(tau[length], length * 2 ** length)
        assert share <= Fr(9, 4) * length ** 2 * Fr(1, 2 ** s) * r_sum
        done["Lemma 2.2"] += 1


def main():
    rng = random.Random(5)
    for edges in (THREE_PARALLEL, TWO_LOOPS, K4, K33, PRISM, PETERSEN, HEAWOOD, MCGEE, TUTTE_COXETER):
        check(2 * len(edges) // 3, 0, edges, 8, True)
    for _ in range(12):
        n = rng.choice([4, 6, 8, 10])
        check(n, 0, random_cubic(n, rng, simple=False), 8, True)
    for n, s in ((20, 1), (30, 1), (40, 1), (40, 2), (60, 2), (80, 2)):
        for simple in (True, False):
            edges = random_cubic(n, rng, simple)
            m, x, rest = delete_short_cycles(edges, s)
            assert len(x) <= 2 * s * m and (girth(rest) or 99) > 2 * s
            check(n, len(x), rest, 8, False)
    # the sums of the weights
    assert 1 - sum(weight(m) for m in range(1, 61)) == Fr(62, 2 ** 61)      # the rest of the series is (M+2)/2^(M+1)
    assert max(weight(m) for m in range(1, 61)) == Fr(1, 4)
    assert Fr(1, 2) - sum(Fr(2 ** (i - 1), 4 ** i) for i in range(1, 61)) == Fr(1, 2 ** 61)
    print("  verified:", dict(done))
    print("  changed statements that failed, as they should:", dict(caught))
    assert len(caught) == 2 and all(caught.values())


if __name__ == "__main__":
    main()
