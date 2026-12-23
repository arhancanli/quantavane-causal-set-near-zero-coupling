"""The constants of "Three-layer orders dominate the causal set path sum near zero coupling" (table in Section 3).

Every numerical inequality between constants that the proof uses is checked, with the place where it is used.
All numbers are decimal numbers with 90 digits.  Last line: RESULT ALL CHECKS PASSED

The numbers of sections, lemmas and formulas are those of version 1.2 of the paper.
"""
from decimal import Decimal as D, getcontext

getcontext().prec = 90
LN2 = D(2).ln()


def log2(x):
    return D(x).ln() / LN2


def ent(x):
    x = D(x)
    return -(x * log2(x) + (1 - x) * log2(1 - x))


a = D('1e-2')
zeta, xi = D('2.5e-7'), D('1e-7')
eta3, eta2, eta1, eta0 = D('1e-15'), D('2e-19'), D('5e-21'), D('1e-25')
kappa, tau, eta = D('2.5e-27'), D('3.125e-56'), D('3.125e-58')
delta = D('5e-57')
gamma, g = D('0.24') * tau, a / 200
L3 = log2(3)
C = {K: max(D(t + 1) ** (2 * K) * D(2) ** (K * K) * D('1.01') ** (K * K) / D('1.99') ** t for t in range(200)) for K in (2, 3, 4)}
count = 0


def check(place, *conditions):
    global count
    for c in conditions:
        assert c, place
        count += 1
    print('ok  ', place)


check('table: a', ent(a) <= D('0.081'), ent(a * D('1.1')) <= D('0.1'), ent(2 * a) + 2 * a <= D('0.162'))
check('table: zeta, xi', zeta <= a / 8, ent(8 * zeta) + 10 * zeta <= a / 220, xi < zeta)
check('table: eta_3, eta_2, eta_1, eta_0', eta3 <= xi ** 2 / 10, eta3 <= zeta ** 2 / 60, eta2 <= a * eta3 / 50, eta1 <= eta2 / 40,
      eta0 <= a * eta1 / 500, ent(eta0) <= a / 4)
check('table: kappa, tau, eta, delta', kappa <= eta0 / 40, tau <= kappa ** 2 / 200, eta <= tau / 100, delta <= gamma)
check('table: C_K < 710, 1.3e6, 1.8e10 and C_K delta <= 1e-16', C[2] < 710, C[3] < D('1.3e6'), C[4] < D('1.8e10'), C[4] * delta <= D('1e-16'))
check('Section 3: log(1+delta)/4 <= 0.4 delta, log(2-delta)/4 >= 1/4 - 0.2 delta, log(r/q) <= 3 delta, 0.6 delta < 3 gamma/4',
      log2(1 + delta) / 4 <= D('0.4') * delta, 1 - log2(2 - delta) <= D('0.8') * delta, log2(2 + delta) - log2(2 - delta) <= 3 * delta,
      D('0.6') * delta < 3 * gamma / 4)
check('Lemma 9, two cores', 2 * L3 * eta0 <= a ** 2 / 2, 2 * (a - eta0) ** 2 >= D('1.5') * a ** 2, a ** 2 > gamma)
check('Lemma 9, containers with few or many edges', tau / 4 - eta >= gamma, tau / 4 + 15 * eta <= tau / 2, tau / 2 + eta <= D('0.003') * kappa ** 2,
      D('0.027') * kappa ** 2 > gamma, D('0.5') - tau.sqrt() >= D('0.49'))
check('Lemma 9 (i)', tau <= kappa ** 2 / 100, D(1) / 16 - D(1) / 100 >= D(1) / 20, (1 - ent(D('0.25') / D('0.9'))) * D('0.9') >= D('0.13'))
check('Lemma 9 (ii), (iii)', 80 * tau < kappa, D('0.49') - 5 * kappa - D(1) / 20 >= D('0.4'), D('0.4') * log2(D(4) / 3) >= D('0.16'),
      5 * kappa + eta0 / 4 < eta0 / 2, D('0.08') / 8 > D('0.009'))
check('Lemma 9 (iv)', a + 2 * eta0 < D('0.03') * D('0.46'), (1 - ent('0.03')) * D('0.46') >= D('0.2'), D('0.009') * eta0 > D('0.04') * kappa ** 2)
check('balanced: both sides at least n/4', D(1) / 4 * (1 - D(1) / 4) < D(1) / 5)
check('Lemma 10', a / 4 >= zeta, a / 4 > xi)
check('Lemma 11', xi ** 2 / zeta <= zeta, D(1) / 4 - zeta >= 2 * zeta, D(1) / 8 >= 2 * zeta)
check('(A1), core, not quasi-random, not balanced', L3 * eta0 < zeta ** 2 / 2, L3 * eta0 < xi ** 2 / 4, xi ** 2 / 2 + eta0 < D(1) / 20)
check('(A1), cases 1, 2, 3', (a - eta0) / 16 >= a / 20, L3 * eta0 < a * eta1 / 40, L3 * eta0 < D('0.004') * eta1, a + eta0 <= D('1.1') * a,
      eta0 + ent(eta0) <= a / 2, L3 * eta0 < a * eta1 / 200, a * eta1 / 200 < a * eta1 / 96)
check('(A2)', L3 * eta1 <= D('0.04') * eta2, D('0.04') < D('0.07'))
check('(A3)', L3 * (eta1 + eta2) <= D('3.2') * eta2, D('3.2') * eta2 < zeta ** 2 / 2)
check('(A4), (A5)', D('3.2') * eta2 <= D('0.064') * a * eta3, D('0.064') * a < (a - eta2) / 6, D('3.2') * eta2 < D('0.07') * eta3)
check('(A6)', 10 * eta1 + eta2 <= eta3, 3 * L3 * eta3 <= D('4.8') * eta3, D('4.8') * eta3 < xi ** 2 / 2,
      3 * C[4] * delta + delta <= xi ** 2 / 4, D('0.5') - D('0.25') > D('0.2'))
check('Lemma 15, many missing pairs', log2(3 + 2 * delta) <= D('1.6'), D('1.6') - 4 * log2(2 - delta) <= -2)
check('Lemma 15, not quasi-random', (D('1.6') + a / 90) * 3 * eta3 <= D('4.9') * eta3, D('4.9') * eta3 < D('0.9') * zeta ** 2)
check('Lemma 15, attachments', ent(a) + 2 * a * delta <= D('0.1'), ent(2 * a) + 2 * a * (1 + 2 * delta) <= D('0.18'), 8 * zeta <= a,
      3 * eta3 <= a / 2, D('0.48') - D('0.18') > a / 2, ent(8 * zeta) + 10 * zeta + D('2.4') * eta3 < a / 180)
check('Lemma 15, end', a / 60 - a / 90 == a / 180 or abs(a / 60 - a / 90 - a / 180) < D('1e-50'), 15 * delta < a / 90 - a / 200)
check('terms with k >= 1', 3 * C[4] * delta <= g / 4, g / 2 > D('1e-5'))
check('Lemma 17', ent('0.02') <= D('0.142'), log2(1 + 1 / D('1.95')) <= D('0.6'), (D('0.142') + D('0.6')) / 2 < D('0.39'),
      D('0.01') * log2('1.95') > D('0.009'), D('0.5') - D('0.492') > D(1) / 300)
theta = D('3e-28')          # range for |z| = 1 (real couplings)
check('Section 3, |z| = 1: loss 0.05 theta^2 <= 0.6 gamma; -log cos(theta/2) / 4 <= 0.05 theta^2 (with -ln cos x <= 1.01 x^2 / 2 for small x)',
      D('0.05') * theta ** 2 <= D('0.6') * gamma, D('1.01') * theta ** 2 / 8 / LN2 / 4 <= D('0.05') * theta ** 2)
check('Section 3, |z| = 1: the other conditions on delta hold with theta', C[4] * theta <= D('1e-16'), 3 * C[4] * theta + theta <= xi ** 2 / 4,
      15 * theta < a / 90 - a / 200, 3 * C[4] * theta <= g / 4)
check('remaining simple inequalities', a - eta2 - zeta > 0, eta0 <= eta1 / 2, 2 - theta >= D('1.99'), 1 + theta <= D('1.01'),
      (1 - 3 * eta3) / 2 >= D('0.49'), D('0.49') * log2(2 - theta) >= D('0.48'), 12 * theta <= 1)
print('%d inequalities' % count)
planck = (D(6).sqrt() / 4)
for name, c in (('link action', 1), ('d = 2', 2), ('d = 4', 16)):
    b0 = theta / c
    print('%-12s b_0 = 3e-28 / max|c_j| = %.1e' % (name, b0) + ('   discreteness length %.1e Planck lengths' % (b0 * planck).sqrt() if c == 16 else ''))
other = min(xi ** 2 / 4 / (3 * C[4]), (a * eta1 / 96 - L3 * eta0) / D('0.6'))
print('without the conditions from Lemma 9 delta could be about %.0e (K = 4)' % other)
print('RESULT ALL CHECKS PASSED')
