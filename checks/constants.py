"""Sections 4 and 5 of the note: the numbers in the proof of the bound 1 - 2^-32, and the choice of the exponents. Exact rationals, with
safe rational bounds for the logarithms in Section 4; only the search for A in Section 5 uses floating point numbers."""
from fractions import Fraction as Fr
from math import log


def moore_bound():
    for r in range(0, 200):
        if r:
            assert Fr(1, 2 ** (2 * r)) == Fr(4, (2 * (2 ** r - 1) + 2) ** 2)             # girth 2r, n >= 2(2^r - 1)
        assert Fr(1, 2 ** (2 * r + 1)) == Fr(9, 2 * (3 * 2 ** r - 2 + 2) ** 2)           # girth 2r+1, n >= 3 * 2^r - 2
    assert Fr(4, (2 ** 17) ** 2) == Fr(1, 2 ** 32)


def many_cycles():
    assert Fr(1, 2 ** 31) - Fr(1, 2 ** 63) > Fr(1, 2 ** 32)                              # exp(-x) <= 1 - x + x^2/2


def middle_range():
    for a in range(17, 30):
        s, k, length = (17 if a <= 19 else 19), a + 4, 2 * a + 6
        assert 40 <= length <= 64 and 2 * 2 ** s >= 3 * length ** 3
        removed = 2 * s * (2 ** (2 * s - 31) - 1)
        assert removed == (238 if a <= 19 else 4826)
        loss = Fr((k + 2) * removed, 2 ** a)
        assert loss <= Fr(12, 100)
        assert 4 * ((1 - Fr(12, 100)) ** 2 - Fr(3, 8)) >= Fr(3, 2)
        r_sum = Fr(3, 2) / length
        assert r_sum >= Fr(1, 43)
        weight = Fr(1, 2) * (1 - Fr(3, 2 * length)) * r_sum
        assert weight / 2 >= Fr(1, 190) and 1 / (1 + weight / 2) <= 1 - Fr(1, 200)


def log2_upper(x, digits=20):
    """A rational number that is at least log2(x)."""
    k = 0
    while 2 ** k < x ** digits:
        k += 1
    return Fr(k, digits)


def large_range():
    a, length = 30, 134
    assert length == 4 * a + 14 and 3 * length ** 3 < 2 ** 23
    loss = Fr(2 * a + 10) * 2 * 22 * 9 * length ** 6 / 2 ** 31 / 2 ** a
    assert loss <= Fr(8, 100)
    loss = Fr(2 * a + 10) * 2 * log2_upper(3 * length ** 3) * 9 * length ** 6 / 2 ** 31 / 2 ** a
    assert loss <= Fr(8, 100)
    # from a to a + 1 the bound for the loss grows by less than a factor 2; log2(3 * 134^3) > 22
    assert 3 * length ** 3 > 2 ** 22
    growth = Fr(length + 4, length) ** 6 * Fr(2 * a + 12, 2 * a + 10) * log2_upper(3 * (length + 4) ** 3) / 22
    assert growth < 2
    # sum of 1/k for K <= k <= 2K is at least log 2 > 0.69
    assert sum(Fr(1, 1000 + i) for i in range(1, 1001)) > Fr(69, 100)                    # this sum is less than log 2
    total = Fr(92, 100) ** 2 * Fr(69, 100) - Fr(3, 4 * (a + 4))
    assert total >= Fr(56, 100)
    weight = Fr(1, 2) * (1 - Fr(3, 2 * length)) * total / 2
    assert weight / 2 >= Fr(6, 100) and 1 / (1 + weight / 2) < Fr(95, 100)


def exponents():
    """For kappa < 1/30: x and c as in Section 5, and a number A for which the final exponent is larger than kappa."""
    for i in range(1, 100):
        kappa = Fr(i, 3000)
        x = (4 * kappa + Fr(2, 15)) / 2
        assert 4 * kappa < x < Fr(2, 15) and 6 * x + 2 * kappa < Fr(13, 2) * x < 1 - x
        c = (6 * x + 2 * kappa + 1 - x) / 2
        assert 3 * x + kappa < c / 2 and x + c < 1 and 2 * x < c / 2
        t = 1.0                                                                           # t = log A
        while float(x) * log(1 + t / 4) / t <= float(kappa) + 1e-9:
            t /= 2
            assert t > 1e-6
    assert Fr(13, 2) * Fr(2, 15) == 1 - Fr(2, 15)


def main():
    for step in (moore_bound, many_cycles, middle_range, large_range, exponents):
        step()
        print("  verified:", step.__name__.replace("_", " "))


if __name__ == "__main__":
    main()
