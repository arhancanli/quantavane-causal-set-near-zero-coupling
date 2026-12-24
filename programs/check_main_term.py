"""The main term T_n(z) of "Three-layer orders dominate the causal set path sum near zero coupling":

    T_n(z) = sum_m C(n,m) 2^(n-m) (1+z)^(m(n-m)).

  part 1   T_n as a sum over all maps to three layers (exact, n <= 7); T_n(1) against the sum of Kleitman and Rothschild;
           the constant in the asymptotic formula
  part 2   zeros of T_n near z = 1 (winding numbers, floating point) and zeros of the limit
  part 3   the four-level sum M_n and the bound of Lemma 16, floating point
  part 4   the exact sums Z_n(z) for n <= 11 and the numbers of orders for n <= 18 and n = 22 against T_n

Usage: python3 check_main_term.py       (reads link_polynomials.txt)      Last line: RESULT ALL CHECKS PASSED

The numbers of sections, lemmas and formulas are those of version 1.2 of the paper.
"""
import cmath
import itertools
import math
import os
import time
from fractions import Fraction
from math import comb

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))


def t_sum(n, z):
    return sum(comb(n, m) * 2 ** (n - m) * (1 + z) ** (m * (n - m)) for m in range(n + 1))


def kr_sum(n):
    """Kleitman and Rothschild 1975, with i, j = sizes of the bottom and the middle layer (Proemel 1987, p. 91, prints 2^i in both factors)."""
    return sum(comb(n, i) * comb(n - i, j) * (2 ** i - 1) ** j * (2 ** j - 1) ** (n - i - j)
               for i in range(1, n + 1) for j in range(1, n - i + 1))


def sigma(n, w):
    """T_n / [ w^floor(n^2/4) C(n,p) 2^(n-p) ] with p = floor(n/2), w = 1+z: the sum Sigma_n of Lemma 17."""
    p, total, lw = n // 2, 0, cmath.log(w)
    base = math.lgamma(p + 1) + math.lgamma(n - p + 1)
    for m in range(n + 1):
        x = base - math.lgamma(m + 1) - math.lgamma(n - m + 1) - (m - p) * math.log(2)
        total += cmath.exp(x + (m * (n - m) - n * n // 4) * lw)
    return total


def limit(w, odd):
    return sum(2.0 ** (-j) * w ** (-(j * j - (j if odd else 0))) for j in range(-25, 26))


def winding(f, centre, radius, steps=720):
    v = [f(centre + radius * cmath.exp(2j * math.pi * k / steps)) for k in range(steps)]
    return round(sum(cmath.phase(v[(k + 1) % steps] / v[k]) for k in range(steps)) / (2 * math.pi)), min(map(abs, v))


def part1():
    for n in range(1, 8):
        count = {}
        for s in itertools.product((1, 2, 3), repeat=n):
            m = s.count(2)
            e = sum(1 for a in s for b in s if b == a + 1)
            assert e == m * (n - m)
            count[e] = count.get(e, 0) + 1
        for w in (2, 3, Fraction(5, 7), -1):
            assert sum(c * w ** e for e, c in count.items()) == t_sum(n, w - 1)
    print('part 1: T_n equals the sum over all maps to three layers for n <= 7')
    ratio = [(n, float(Fraction(t_sum(n, 1), kr_sum(n)) - 1)) for n in (10, 20, 40, 80, 120)]
    print('        T_n(1) / Kleitman-Rothschild sum - 1:', ', '.join('n=%d: %.2g' % r for r in ratio))
    assert all(0 < b[1] < a[1] for a, b in zip(ratio, ratio[1:])) and ratio[-1][1] < 2e-6
    for n in (1000, 1001):
        x = Fraction(1, 2) if n % 2 == 0 else 0
        theta = sum(2.0 ** -float((k + x) ** 2) for k in range(-30, 31))
        lead = math.log2(t_sum(n, 1)) - (n * n / 4 + 1.5 * n - .5 * math.log2(n))
        print('        n=%d: T_n(1) / (2^(n^2/4+3n/2) n^(-1/2)) = %.4f, formula 2^(1/4) sqrt(2/pi) theta = %.4f'
              % (n, 2 ** lead, 2 ** .25 * math.sqrt(2 / math.pi) * theta))
        assert abs(2 ** lead / (2 ** .25 * math.sqrt(2 / math.pi) * theta) - 1) < 3 / n


def part2():
    for radius in (.1, .25, .5, .75, .9):
        res = [winding(lambda w: sigma(n, w), 2, radius) for n in range(2, 61)]
        assert all(r[0] == 0 for r in res)
        print('part 2: no zero of T_n in |z-1| < %.2f for 2 <= n <= 60; least |Sigma_n| on the circle for n >= 10: %.2f' % (radius, min(r[1] for r in res[8:])))
    best = (9, 0)
    for x in range(1, 2000):                                        # zeros of the limit: w^x = -2, x odd for even n, x even for odd n
        w = 2 ** (1 / x) * cmath.exp(1j * math.pi / x)
        if x <= 12:
            assert abs(limit(w, x % 2 == 0)) < 1e-6
        best = min(best, (abs(w - 2), x))
    print('        zeros of the limit: w^x = -2 with w = 1+z; distance from z = 1 at least %.4f (x = %d)' % best)
    assert best[0] > .98
    low = min(abs(limit(2 + .5 * i / 40 * cmath.exp(2j * math.pi * k / 72), odd)) for i in range(41) for k in range(72) for odd in (0, 1))
    print('        least modulus of the limit of Sigma_n for |z-1| <= 1/2: %.3f' % low)
    assert low > 1.87


def m_minus_t(n, w):
    """(M_n - T_n) / T_n, with M_n the sum over the classes of level maps with four levels (Lemma 17)."""
    lw, lf, big = cmath.log(w), [math.lgamma(i + 1) for i in range(n + 1)], n * n // 4
    norm = lf[n] - lf[n // 2] - lf[n - n // 2] + (n - n // 2) * math.log(2)
    total = 0
    for p in range(n + 1):
        ex = p * (n - p) - big
        if ex < -6 * n:
            continue
        x = 0
        for l0 in range(1, p + 1):
            u = cmath.exp(-l0 * lw)
            x += cmath.exp(lf[p] - lf[l0] - lf[p - l0]) * (cmath.exp((n - p) * cmath.log(1 + u)) - 1 if abs(u) > 1e-9 else (n - p) * u)
        total += cmath.exp(lf[n] - lf[p] - lf[n - p] + ex * lw - norm) * (x - 1)
    return total / sigma(n, w)


def part3():
    for n in range(1, 7):                                           # exact comparison at w = 2: classes = maps with lowest level 0
        direct = sum(2 ** sum(1 for a in s for b in s if b == a + 1) for s in itertools.product(range(4), repeat=n) if min(s) == 0)
        assert abs(direct / t_sum(n, 1) - 1 - m_minus_t(n, 2)) < 1e-9
    vals = [(n, max(abs(m_minus_t(n, 2 + .1 * cmath.exp(1j * a))) for a in (0, 1, 2, math.pi))) for n in (40, 80, 160, 300)]
    print('part 3: |M_n - T_n| / |T_n| at |z-1| = 0.1:', ', '.join('n=%d: %.1e' % v for v in vals))
    assert all(v < 2 ** (-n / 300) for n, v in vals)
    worst = 0
    for q in (1.95, 2.0, 2.05):
        for n in (30, 40, 60, 80):
            for k in range(0, n // 10 + 1, 2):
                nn, s = n - k, 0.0
                for p in range(nn + 1):
                    for l0 in range(p + 1):
                        s += math.exp((p * (nn - p) + max(p, nn - p) * k) * math.log(q) + (nn - p) * math.log1p(q ** -l0) + math.lgamma(nn + 1)
                                      - math.lgamma(nn - p + 1) - math.lgamma(l0 + 1) - math.lgamma(p - l0 + 1) - 1.5 * n * math.log(2) - n * n / 4 * math.log(q))
                worst = max(worst, s)
    print('        Lemma 16: sum / (2^(3n/2) q^(n^2/4)) at most %.2f for q in {1.95, 2, 2.05}, n in {30, 40, 60, 80}, k <= n/10' % worst)
    assert worst < 2


# numbers of labelled partial orders on n points, n = 0..18 (sequence A001035 of the OEIS)
ORDERS = [1, 1, 3, 19, 219, 4231, 130023, 6129859, 431723379, 44511042511, 6611065248783, 1396281677105899, 414864951055853499,
          171850728381587059351, 98484324257128207032183, 77567171020440688353049939, 83480529785490157813844256579,
          122152541250295322862941281269151, 241939392597201176602897820148085023]
# n = 22: R. Ayala, arXiv:2612.23733 (15 December 2026)
ORDERS_22 = 71555924581522336649448907874459537213444374743303


def part4():
    poly = {}
    for line in open(os.path.join(HERE, 'link_polynomials.txt')):
        n, links, c = map(int, line.split())
        poly.setdefault(n, {})[links] = c
    from check_lemmas import all_hasse
    for n in (2, 3, 4, 5):
        d = {}
        for h in all_hasse(n):
            d[len(h)] = d.get(len(h), 0) + 1
        assert d == poly[n]
    assert all(sum(poly[n].values()) == ORDERS[n] for n in range(2, 12))
    # a cyclic permutation of p points fixes exactly the orders in which these p points are copies of one point
    tests = 0
    for p in (2, 3, 5, 7, 11, 13, 17):
        for m in range(0, 19 - p):
            assert (ORDERS[m + p] - ORDERS[m + 1]) % p == 0
            tests += 1
    print('part 4: table for n <= 5 recomputed; numbers of orders for n <= 18 pass %d congruences' % tests)
    print('        Z_n(1)/T_n(1):', ', '.join('n=%d: %.4g' % (n, ORDERS[n] / t_sum(n, 1)) for n in range(4, 19, 2)))
    residues = [(ORDERS_22 - ORDERS[22 - p + 1]) % p for p in (5, 7, 11, 13, 17, 19)]
    assert residues == [0] * 6
    assert (ORDERS_22 + 1 - ORDERS[22 - 19 + 1]) % 19 != 0      # control: a changed number is rejected
    print('        n=22: number of orders passes %d congruences, Z_n(1)/T_n(1): %.4g' % (len(residues), ORDERS_22 / t_sum(22, 1)))
    z = cmath.exp(.4j)
    vals = [abs(sum(c * z ** l for l, c in poly[n].items()) / t_sum(n, z)) for n in range(7, 12)]
    print('        |Z_n/T_n| at z = exp(0.4 i):', ', '.join('n=%d: %.3g' % v for v in zip(range(7, 12), vals)))


if __name__ == '__main__':
    part1()
    part2()
    part3()
    part4()
    print('time %.0f s' % (time.time() - T0))
    print('RESULT ALL CHECKS PASSED')
