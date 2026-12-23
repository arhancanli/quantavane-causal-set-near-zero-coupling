#!/usr/bin/env python3
"""The constants of Theorem 3 (sum over isomorphism classes) of
"Three-layer orders dominate the causal set path sum near zero coupling".

Proves every inequality (A1) to (A7) of the second table in the section "The inequalities between the constants" with
interval arithmetic (mpmath.iv).  All constants except nu0 are those of Theorem 1.  Then two tests that are no part of the
proof: the closed formula for the three-layer sum fixed by a transposition, and the numbers of orders at b = 0.
Needs the package mpmath.   Last line: RESULT ALL CHECKS PASSED
"""
import cmath
import sys
from itertools import product
from math import comb, factorial
from mpmath import iv

iv.dps = 30


def num(x):
    """the exact decimal number x as an interval"""
    return iv.mpf(str(x))


def log2(x):
    return iv.log(x) / iv.log(2)


failed = 0


def check(label, left, right):
    """left > right for all numbers in the two intervals"""
    global failed
    left, right = iv.mpf(left), iv.mpf(right)
    ok = left.a > right.b
    failed += not ok
    print('%-6s %-6s %.6g > %.6g' % (label, 'ok' if ok else 'FAILED', float(left.a), float(right.b)))


def test(text, ok):
    global failed
    failed += not ok
    print('%-6s %s' % ('ok' if ok else 'FAILED', text))


# ---------------------------------------------------------------- the constants of Theorem 1 (exact decimals), and nu0
b = num('0.12')
x0, sigma, beta1 = num('6.502e-4'), num('7.355e-4'), num('0.4728')
eta, kappa, w = num('0.00807'), num('0.044'), num('0.00174')
r2, gamma0 = num('0.0117'), num('0.0391')
eta2 = eta + r2
L = -log2(iv.cos(b / 2))
gamma1 = gamma0 * (2 * (1 - beta1 + w) + eta2)      # gamma' in the paper
d1 = kappa / 4 + (1 - beta1 + w) * L
mu0 = (1 - kappa) / 2
nu0 = num('0.0027')

# ---------------------------------------------------------------- the support of a permutation
check('A1', nu0 / 4 - nu0 ** 2 / 8, x0)
check('A2', eta, nu0)
check('A3', (beta1 - eta) / 2, sigma / eta)
check('A4', mu0 / 2 - gamma1 - d1, num('0.1844'))
check('A5', 2 * num('0.184'), num('0.36'))
# ---------------------------------------------------------------- the remark on b = 0
check('A6', num('0.86'), log2(iv.mpf(3)) / 2 + iv.mpf(1) / 16)
check('A7', num('0.1') / 4 - num('0.1') ** 2 / 8, num('0.0237'))

# ---------------------------------------------------------------- tests
print('Tests (no part of the proof)')


def three_layer_sum(n, z):
    return sum(comb(n, m) * 2 ** (n - m) * (1 + z) ** (m * (n - m)) for m in range(n + 1))


def three_layer_sum_transposition(n, z):
    """pairs (map s, set S of standard pairs) that are fixed by the exchange of two points; the two have the same level"""
    N = n - 2
    return sum(comb(N, m) * 2 ** (N - m) * (1 + z) ** (m * (N - m)) * ((1 + z * z) ** (N - m) + 2 * (1 + z * z) ** m)
               for m in range(N + 1))


def brute_force(n, z, exchange):
    swap = {0: 1, 1: 0}
    total = 0
    for s in product((1, 2, 3), repeat=n):
        if exchange and s[0] != s[1]:
            continue
        pairs = [(i, j) for i in range(n) for j in range(n) if s[j] == s[i] + 1]
        index = {e: k for k, e in enumerate(pairs)}
        image = [index[(swap.get(i, i), swap.get(j, j))] for i, j in pairs] if exchange else []
        for c in range(1 << len(pairs)):
            if exchange and any((c >> k & 1) != (c >> image[k] & 1) for k in range(len(pairs))):
                continue
            total += z ** bin(c).count('1')
    return total


z = cmath.exp(0.7j)
error = max(max(abs(brute_force(n, z, False) - three_layer_sum(n, z)),
                abs(brute_force(n, z, True) - three_layer_sum_transposition(n, z))) for n in (2, 3, 4, 5))
test('three-layer sum, and its part fixed by a transposition, against brute force for n = 2..5: error %.0e' % error, error < 1e-6)

# numbers of isomorphism classes of orders (OEIS A000112) and of labelled orders (OEIS A001035)
classes = [1, 1, 2, 5, 16, 63, 318, 2045, 16999, 183231, 2567284, 46749427, 1104891746, 33823827452, 1338193159771,
           68275077901156, 4483130665195087]
labelled = [1, 1, 3, 19, 219, 4231, 130023, 6129859, 431723379, 44511042511, 6611065248783, 1396281677105899,
            414864951055853499, 171850728381587059351, 98484324257128207032183, 77567171020440688353049939,
            83480529785490157813844256579]
ratios = ['%.3f' % (factorial(n) * classes[n] / labelled[n] - 1) for n in range(6, 17, 2)]
test('n! U_n(0) / Z_n(0) - 1 for n = 6, 8, ..., 16: ' + ', '.join(ratios),
     ratios == ['0.761', '0.588', '0.409', '0.276', '0.185', '0.124'])
second = comb(16, 2) * labelled[15] / labelled[16]
test('second term C(n,2) Z_(n-1)(0) / Z_n(0) at n = 16: %.4f' % second, '%.4f' % second == '0.1115')
n = 400                                             # exact integers; n is even, so 2^(n/2) is one too
value = comb(n, 2) * three_layer_sum(n - 1, 1) * 2 ** (n // 2) * 10 ** 9 // (n * n * three_layer_sum(n, 1)) / 1e9
test('C(n,2) T_(n-1)(1) / T_n(1) = %.4f n^2 2^(-n/2) at n = 400; limit 2^(-9/4) = %.4f' % (value, 2 ** -2.25),
     abs(value / 2 ** -2.25 - 1) < 0.003)

if failed:
    print('RESULT %d CHECKS FAILED' % failed)
    sys.exit(1)
print('RESULT ALL CHECKS PASSED')
