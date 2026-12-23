#!/usr/bin/env python3
"""The constants of Theorem 1 (every real b within 0.12 of a multiple of 2 pi) of
"Three-layer orders dominate the causal set path sum near zero coupling".

Proves every inequality (C1) to (C38) of the table in the section "The inequalities between the constants" with interval
arithmetic (mpmath.iv).  The names are those of the table of constants in the section "Conventions and constants".
Needs the package mpmath.   Last line: RESULT ALL CHECKS PASSED
"""
import sys
from mpmath import iv, mpf

iv.dps = 30
LN2 = iv.log(2)


def num(x):
    """the exact decimal number x as an interval"""
    return iv.mpf(str(x))


def log2(x):
    return iv.log(x) / LN2


def entropy_raw(x):
    return -(x * iv.log(x) + (1 - x) * iv.log(1 - x)) / LN2


def ent(x):
    """Ent*(x) = Ent(min(x, 1/2)).  It is non-decreasing, so the two ends of the interval are enough."""
    def at(t):
        return iv.mpf(0) if t <= 0 else (iv.mpf(1) if t >= mpf(1) / 2 else entropy_raw(iv.mpf(t)))
    return iv.mpf([at(mpf(x.a)).a, at(mpf(x.b)).b])


def Phi(t, d):
    return t * (1 - ent(d / t))


failed = 0


def check(label, left, right):
    """left > right for all numbers in the two intervals"""
    global failed
    left, right = iv.mpf(left), iv.mpf(right)
    ok = left.a > right.b
    failed += not ok
    print('%-6s %-6s %.6g > %.6g' % (label, 'ok' if ok else 'FAILED', float(left.a), float(right.b)))


def smaller(x, y):
    return x if x.b < y.b else y


# ---------------------------------------------------------------- the constants (exact decimals)
b = num('0.12')
x0, iota, sigma, beta1 = num('6.502e-4'), num('8.5e-5'), num('7.355e-4'), num('0.4728')
e1, e2, e3, e4 = num('0.039'), num('0.1144'), num('0.1728'), num('0.0453')
theta2, m0 = num('0.0208'), num('0.0039')
theta3 = sigma / theta2
betaA, betaB = num('0.266'), num('0.292')
aA, aB, zetaA, zetaB = num('0.0492'), num('0.0413'), num('0.0036'), num('0.0029')
a, eta, kappa, w = num('0.114'), num('0.00807'), num('0.044'), num('0.00174')
p0, rbar, tau = num('0.095'), num('0.0097'), num('0.02')
r1, r2, r3 = num('0.0161'), num('0.0117'), num('0.0117')
gamma0, Ga, gD, g = num('0.0391'), num('0.056'), num('0.099'), num('0.0014')
eta1, eta2, eta3 = eta + r1, eta + r2, eta + r3
beta3 = beta1 - eta - w
log3 = log2(iv.mpf(3))
l3 = 2 - log3
L, q = -log2(iv.cos(b / 2)), 2 * iv.cos(b / 2)

# ---------------------------------------------------------------- containers and the rough base
check('C1', x0, L / 4)
y = x0
for _ in range(8):
    u = x0 + y
    bb = num('0.5') - iv.sqrt(u)
    y = 2 * iv.sqrt(u) * u / (bb - 2 * u / bb)
check('C2', iota, y)
check('C3', sigma, x0 + iota)
check('C4', num('0.5') - iv.sqrt(x0 + iota), beta1)
rho2, rho3 = Phi(e2, theta2), Phi(e3, theta3)
check('C5', e1, sigma / rho2)
check('C6', e4, sigma / rho3 + sigma / e1)
check('C6b', e4, sigma / (e1 - sigma / rho2))
check('C7', m0 * l3 * (beta1 - 2 * m0), sigma)
check('C7b', beta1 / 4, m0)
check('C8', beta1, e1 + e2)
check('C9', beta1 - e1 - e2 - e4 - 2 * m0, betaA)
check('C9b', beta1 - e3 - 2 * m0, betaB)
# ---------------------------------------------------------------- cores
check('C10', zetaA, sigma / (betaA - 4 * sigma / aA))
check('C10b', betaA, 4 * sigma / aA)
check('C11', zetaB, sigma / (betaB - 2 * sigma / aB))
check('C11b', betaB, 2 * sigma / aB)
check('C12', (aA - zetaA) / 2 * (aB - zetaB), sigma)
check('C13.1', eta * Phi(betaB - eta, aA), sigma)
check('C13.2', eta * Phi(betaA - eta, aB), sigma)
check('C13.3', eta * Phi(betaB / 2 - eta, zetaA), sigma)
check('C13.4', eta * l3 * (beta1 - eta) / 2, sigma)
check('C13.5', eta * Phi(beta1 - eta, a), sigma)
beta = beta1 - kappa
check('C14', w, sigma / (beta - 2 * sigma / beta))
check('C14b', beta / 2, 2 * sigma / beta)
check('C14c', 2 * sigma / beta1, w)
check('C15', (a - eta - w) ** 2, sigma)
check('C16', kappa, 2 * eta)
# ---------------------------------------------------------------- many exceptional elements
theta = log3 * eta / (num('0.75') * p0)
need = x0 + eta ** 2 / 4
check('C17', num('0.18'), theta)
check('C18', p0 * (p0 / 2 - log3 * eta), need)
check('C19', ((a - eta) / 2 - w) ** 2, sigma)
t = beta3 - r1
f = r1 * (1 - theta)
check('C20.1', (a - eta - r1) * f, need)
check('C20.2', Phi(t, a + eta) * f, need)
check('C20.3', Phi(a - eta - r1, eta) * f, need)
f = r2 * (1 - theta)
check('C21.1', Phi(beta3 - r2 - eta1, a) * f, need)
check('C21.2', (a - eta - r2 - eta1) * f, need)
f = r3 * (1 - theta)
check('C22.1', Phi(beta3 - r3 - eta2, a) * f, need)
check('C22.2', (a - eta2 - r3) * f, need)
check('C22.3', l3 / 2 * (beta3 - r3 - eta2) * f, need)
check('C23', kappa, eta1 + eta3)
check('C23b', beta1 - kappa - w, num('0.4'))
# ---------------------------------------------------------------- wrong neighbours, few exceptional elements
mu0, side = (1 - kappa) / 2, 1 - beta1 + w
check('C24', rbar, w + sigma / (p0 - w))
check('C24b', p0, rbar)
check('C24c', p0, w)
check('C25', (a / 2 - w) * ((a - eta2) / 2 - w), sigma)
low = a - rbar - kappa
check('C25b', (low / 2 - w) * ((a - kappa) / 2 - w), sigma)
check('C25c', low, rbar)
check('C25d', low / 2, w)
check('C25e', kappa, eta2)
check('C25f', a, eta2)
check('C26', (1 - tau) * (1 - L) * p0 / 2, log3 * eta1)
# minimum of D(p) over 0 <= p < p0: on [p, p'] each term is bounded by its largest value
grid, best = 800, None
for j in range(grid):
    left, right = p0 * j / grid, p0 * (j + 1) / grid
    r = 2 * right
    if left.a > w.b:
        r = smaller(w + sigma / (left - w), r)
    value = mu0 - mu0 * ent(right / mu0) - mu0 * ent(r / mu0) - r
    best = value.a if best is None or value.a < best else best
check('C27', best, Ga)
check('C27b', (1 - p0 / mu0) * (1 - num('0.045') / mu0), num('0.5'))
check('C27c', num('0.045'), w + sigma / (num('0.0225') - w))
c, best = a - kappa, None
for j in range(400):
    left, right = low + (p0 - low) * j / 400, low + (p0 - low) * (j + 1) / 400
    r = w + sigma / (left - w)
    value = mu0 - (mu0 - c) * ent(right / (mu0 - c)) - mu0 * ent(r / mu0) - r
    best = value.a if best is None or value.a < best else best
check('C27d', best, c)
check('C27e', (1 - p0 / (mu0 - c)) * (1 - num('0.045') / mu0), num('0.5'))
check('C28', Phi(mu0, a), gD)


def Pi(t):
    """number of subsets with at most 3 elements of a set of t elements"""
    return 1 + t + t * (t - 1) // 2 + t * (t - 1) * (t - 2) // 6


check('C29', gamma0, 15 * L)
check('C29b', gamma0, log2(1 + 2 * Pi(16) * q ** (-16)))
check('C29c', q, iv.mpf(17) / 14)
gamma_ = gamma0 * (2 * side + eta2)
loss, goal = kappa / 4 + side * L, g + num('1e-5')
check('C30.1', (c - gamma_) / 2 - loss, goal)
check('C30.2', c - gamma_ - loss, goal)
check('C30.3', l3 / 2 * mu0 - gamma_ - loss, goal)
check('C30.4', gD - gamma_ - loss, goal)
check('C30.5', Ga - gamma_ - loss, goal)
check('C31', a - eta2 - w - sigma / (a - eta2 - w), num('0.01'))
phi = (1 + iv.sqrt(iv.mpf(5))) / 2
check('C32', log3 / 2, log2(phi) + log2(1 + phi ** (-6)) / 3)
# ---------------------------------------------------------------- numbers used at the end of the proof
check('C33', num('0.0025985'), L)
check('C33b', num('6.51e-4'), L / 4)
check('C34', num('0.65') * g, iv.mpf(1) / 2000)
check('C35', q, num('1.99'))
check('C36', num('1.987'), 1 + iv.exp(-tau * iv.log(num('1.99'))))
check('C37', iv.pi / 2, num('1.2'))
tail = sum(2 ** j * num('1.99') ** (-(j * j - j)) for j in range(5, 40))      # the terms with j >= 40 are less than 1e-100 together
check('C38', num('0.001'), 2 * tail + num('1e-100'))
print('discreteness length in d = 4: %.6f Planck lengths' % float(iv.sqrt(b * iv.sqrt(iv.mpf(6)) / 4).a))
if failed:
    print('RESULT %d CHECKS FAILED' % failed)
    sys.exit(1)
print('RESULT ALL CHECKS PASSED')
