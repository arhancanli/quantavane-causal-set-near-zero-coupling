"""Exact tests of the structural lemmas of "Three-layer orders dominate the causal set path sum near zero coupling".

Everything is integer arithmetic on small cases.  The estimates for large n in the paper cannot be tested in this way.

  part 1   Lemmas 5 and 6: all 219 Hasse diagrams on 4 points, and all 4231 on 5 points with a random choice of the sets W
  part 2   Lemma 12 and formula (6): the exact expansion, for all diagrams on 4 points and small thresholds
  part 3   Lemma 13: short intervals in random diagrams with 13 to 16 points
  part 4   Lemma 10 and Lemma 11 with complete bipartite levels

Usage: python3 check_lemmas.py          Last line: RESULT ALL CHECKS PASSED

The numbers of sections, lemmas and formulas are those of version 1.2 of the paper.
"""
import itertools
import random
import time
from collections import Counter, defaultdict

T0 = time.time()


def closure(n, edges):
    """reach[a] = bit set of the elements b with a directed path of length >= 1 from a to b."""
    reach = [0] * n
    for a, b in edges:
        reach[a] |= 1 << b
    changed = True
    while changed:
        changed = False
        for a in range(n):
            x = y = reach[a]
            while y:
                b = (y & -y).bit_length() - 1
                y &= y - 1
                x |= reach[b]
            if x != reach[a]:
                reach[a] = x
                changed = True
    return reach


def is_hasse(n, edges):
    """Acyclic, and no edge (a,b) with a path of length >= 2 from a to b."""
    reach = closure(n, edges)
    if any(reach[a] >> a & 1 for a in range(n)):
        return False
    out = defaultdict(list)
    for a, b in edges:
        out[a].append(b)
    return not any(c != b and reach[c] >> b & 1 for a, b in edges for c in out[a])


def all_hasse(n):
    """All Hasse diagrams on n points.  The family is closed under deleting edges."""
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    seen, front = {frozenset()}, [frozenset()]
    while front:
        new = []
        for e in front:
            for p in pairs:
                f = e | {p}
                if p not in e and f not in seen and is_hasse(n, f):
                    seen.add(f)
                    new.append(f)
        front = new
    return seen


def touching(edges, v):
    return [e for e in edges if e[0] in v or e[1] in v]


def conflicts(n, j, s, w):
    """The conflicts of type I and type II in w with respect to the edge set j."""
    reach = closure(n, j)

    def le(a, b):
        return a == b or reach[a] >> b & 1
    out = []
    for x in w:
        for y in w:
            if x == y:
                continue
            if reach[x] >> y & 1 and s[x] >= s[y]:
                out.append((x, y))
            elif s[y] >= s[x] + 2 and any(le(p, x) and le(y, q) for p, q in j):
                out.append((x, y))
    return out


def free(n, j, s, w):
    """The set Fr(J,s) of Lemma 6."""
    reach = closure(n, j)

    def le(a, b):
        return a == b or reach[a] >> b & 1
    return [(u, v) for u in w for v in w if s[v] == s[u] + 1 and not reach[u] >> v & 1
            and not any(le(p, u) and le(v, q) for p, q in j)]


def subsets(items):
    items = list(items)
    for r in range(len(items) + 1):
        yield from itertools.combinations(items, r)


# ---------------------------------------------------------------- part 1
def part1(n, diagrams, fraction, seed):
    rnd = random.Random(seed)
    pairs = cubes = 0
    for h in sorted(diagrams, key=sorted):
        for m in range(1, 1 << n):
            if rnd.random() > fraction:
                continue
            w = [i for i in range(n) if m >> i & 1]
            j = touching(h, set(range(n)) - set(w))
            inside = [e for e in h if e not in j]
            for lab in itertools.product(range(4), repeat=len(w)):
                s = dict(zip(w, lab))
                if any(s[b] != s[a] + 1 for a, b in inside) or conflicts(n, j, s, w):
                    continue
                pairs += 1
                for x in w:                                         # Lemma 5: leave out one more element
                    w2 = [y for y in w if y != x]
                    assert not conflicts(n, touching(h, set(range(n)) - set(w2)), s, w2)
                std = [(a, b) for a in w for b in w if s[b] == s[a] + 1]
                fr = set(free(n, j, s, w))
                if len(std) <= 6:                                   # Lemma 6: every subset of the standard pairs
                    for t in subsets(std):
                        assert (frozenset(j) | frozenset(t) in diagrams) == (set(t) <= fr)
                        cubes += 1
    print('part 1: n=%d, %d diagrams, %d pairs (s,W) without conflict, %d subsets, no failure' % (n, len(diagrams), pairs, cubes), flush=True)


# ---------------------------------------------------------------- part 2
def norm(s, w):
    w = sorted(w)
    if not w:
        return ()
    m = min(s[x] for x in w)
    return tuple(s[x] - m for x in w)


def level_maps(w):
    w = sorted(w)
    return [()] if not w else [t for t in itertools.product(range(4), repeat=len(w)) if min(t) == 0]


def cores(e, n, deg, small, exempt=frozenset(), need=frozenset()):
    """All cores: degree at least deg, |V| <= small.  For J-cores the elements of exempt need no degree and W contains need."""
    out, everything = [], frozenset(range(n))
    for r in range(small + 1):
        for v in itertools.combinations(range(n), r):
            w = everything - set(v)
            if not need <= w:
                continue
            inside = [p for p in e if p[0] in w and p[1] in w]
            d = Counter(x for p in inside for x in p)
            if any(d[u] < deg for u in w if u not in exempt):
                continue
            j, ws = touching(e, set(v)), sorted(w)
            for t in level_maps(w):
                s = dict(zip(ws, t))
                if all(s[b] == s[a] + 1 for a, b in inside) and not conflicts(n, j, s, w):
                    out.append((frozenset(v), s))
    return out


def psi(cs, x, n):
    """{class of s on the complement of X : psi_{X,s}} from the list of cores."""
    rest = frozenset(range(n)) - x
    by_class, out = defaultdict(list), {}
    for v, s in cs:
        if v <= x:
            by_class[norm(s, rest)].append(v)
    for c, vs in by_class.items():
        total = sum((-1) ** (len(x) - len(u)) for u in map(frozenset, subsets(sorted(x))) if any(v <= u for v in vs))
        if total:
            out[c] = total
    return out


def part2(n, diagrams, deg, small):
    everything = frozenset(range(n))
    table, exc, cases, rebuilt = defaultdict(dict), 0, 0, 0
    xs = [frozenset(x) for x in subsets(range(n))]
    for e in diagrams:
        cs = cores(e, n, deg, small)
        exceptional = not cs or any(norm(s, everything - v - v2) != norm(s2, everything - v - v2)
                                    for (v, s), (v2, s2) in itertools.combinations(cs, 2))
        total = 0
        for x in xs:
            for c, value in psi(cs, x, n).items():
                table[x, c][e] = value
                total += value
                for y in x:                                         # Lemma 12 (b)
                    assert any(y in v and v <= x and norm(s, everything - x) == c and
                               not any(v2 == v - {y} and norm(s2, everything - v) == norm(s, everything - v) for v2, s2 in cs)
                               for v, s in cs)
                    cases += 1
        exc += exceptional
        assert exceptional or total == 1                            # Lemma 12 (a)
    for (x, c), value in table.items():                             # formula (6): rebuild psi from D, J and the cubes
        lam = everything - x
        s, new = dict(zip(sorted(lam), c)), {}
        for d in map(frozenset, subsets(sorted(lam))):
            lam0, a = lam - d, x | d
            for j in diagrams:
                if any(p in lam0 and q in lam0 for p, q in j) or any(p in lam and q in lam and s[q] != s[p] + 1 for p, q in j):
                    continue
                dj = Counter(y for p in j if p[0] in lam and p[1] in lam for y in p)
                if any(dj[u] >= deg for u in d):
                    continue
                val = psi(cores(j, n, deg, small, exempt=lam0, need=lam), x, n).get(c, 0)
                if not val:
                    continue
                assert not conflicts(n, j, s, lam0)
                for t in subsets(free(n, j, s, lam0)):
                    dd = dj + Counter(y for p in t for y in p)
                    if all(dd[u] >= deg for u in lam0):
                        h = j | frozenset(t)
                        assert h in diagrams and h not in new
                        new[h] = val
                        rebuilt += 1
        assert new == value
    print('part 2: n=%d, degree >= %d, |V| <= %d: %d exceptional diagrams, %d cases of Lemma 12 (b), %d values of psi rebuilt by (6), no mismatch'
          % (n, deg, small, exc, cases, rebuilt), flush=True)


# ---------------------------------------------------------------- part 3
def part3(trials, seed):
    rnd, done, kinds, short = random.Random(seed), 0, Counter(), 0
    while done < trials:
        n, k = rnd.randint(13, 16), rnd.choice((2, 3))
        a = set(range(rnd.randint(1, 3)))
        lam0 = [v for v in range(n) if v not in a]
        levels = rnd.choice(((1, 2, 3), (0, 1, 2, 3), (1, 2, 2, 3)))
        s = {v: rnd.choice(levels) for v in lam0}
        cand = [(x, y) for x in a for y in range(n) if x != y] + [(y, x) for x in a for y in lam0]
        rnd.shuffle(cand)
        j = []
        for e in cand[:rnd.randint(1, 18)]:
            if is_hasse(n, j + [e]):
                j.append(e)
        if conflicts(n, j, s, lam0):
            continue
        p = rnd.choice((.6, .8, .9))
        sset = set(e for e in free(n, j, s, lam0) if rnd.random() < p)
        assert is_hasse(n, j + list(sset))
        done += 1

        def interval(edges):
            reach = closure(n, edges)
            return lambda u, v: None if not reach[u] >> v & 1 else frozenset(w for w in range(n) if reach[u] >> w & 1 and reach[w] >> v & 1)

        def first(u, up):
            """G_u (up) or its dual: the elements of Lambda_0 joined to u by a path of J with all other elements in A."""
            if u not in a:
                return {u}
            seen, stack, out = {u}, [u], set()
            while stack:
                x = stack.pop()
                for e in j:
                    b, c = e if up else e[::-1]
                    if b == x and c not in seen:
                        seen.add(c)
                        if c in a:
                            stack.append(c)
                        else:
                            out.add(c)
            return out
        up, down, lo, hi = {}, {}, {}, {}
        for u in range(n):
            g, h = first(u, True), first(u, False)
            lo[u] = min((s[x] for x in g), default=None)
            hi[u] = max((s[x] for x in h), default=None)
            up[u] = {x for x in g if s[x] == lo[u]}
            down[u] = {x for x in h if s[x] == hi[u]}
        poor = [(t, v) for t in lam0 for v in lam0 if s[v] == s[t] + 2 and sum((t, w) in sset and (w, v) in sset for w in lam0) < k]
        delta = set(x for e in poor for x in e)                     # the largest member of the family Q(S)
        full, only_j = interval(j + list(sset)), interval(j)
        with_delta = interval(j + touching(sset, delta))
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                true = full(u, v)
                d = None if lo[u] is None or hi[v] is None else hi[v] - lo[u]
                if d is None or d <= 0:
                    kind = 'd<=0'
                    assert true == only_j(u, v)
                elif d == 1 and u not in a and v not in a:
                    kind = 'd=1 free'
                    assert (true == frozenset() if (u, v) in sset else true == only_j(u, v))
                elif d == 1:
                    kind = 'd=1 block'
                    part = [e for e in sset if e[0] in up[u] and e[1] in down[v]]
                    assert true == interval(j + part)(u, v)
                    if true is not None and 1 <= len(true) < k:
                        assert len({e[0] for e in part}) < k and len({e[1] for e in part}) < k
                elif d == 2 and up[u] | down[v] <= delta:
                    kind = 'd=2 poor'
                    assert true == with_delta(u, v)
                elif d == 2:
                    kind = 'd=2 rich'
                    assert true is not None and len(true) >= k
                else:
                    assert d == 3
                    kind = 'd=3 (not tested, needs quasi-randomness)'
                    true = None
                kinds[kind] += 1
                short += true is not None and 1 <= len(true) < k
    print('part 3: %d random diagrams, %d short intervals, pairs by kind %s, no failure' % (done, short, dict(kinds)), flush=True)


# ---------------------------------------------------------------- part 4
def part4(trials, seed):
    tested = good = 0
    for size in itertools.product(range(3), repeat=4):              # Lemma 11: every attachment of one new element
        m = sum(size)
        if not 0 < m <= 6:
            continue
        lev = [i for i in range(4) for _ in range(size[i])]
        base = [(x, y) for x in range(m) for y in range(m) if lev[y] == lev[x] + 1]
        for att in itertools.product((0, 1, 2), repeat=m):
            used = {lev[x] for x in range(m) if att[x]}
            if (0 in used and (3 in used or not size[1])) or (3 in used and not size[2]) or \
               (1 in used and not size[0] + size[2]) or (2 in used and not size[1] + size[3]):
                continue
            tested += 1
            if is_hasse(m + 1, base + [(m, x) for x in range(m) if att[x] == 1] + [(x, m) for x in range(m) if att[x] == 2]):
                assert len({lev[x] - 1 for x in range(m) if att[x] == 1} | {lev[x] + 1 for x in range(m) if att[x] == 2}) <= 1
                good += 1
    print('part 4: Lemma 11, %d attachments, %d of them Hasse diagrams, all standard for one level' % (tested, good), flush=True)
    rnd, count = random.Random(seed), 0
    sizes = [z for z in itertools.product(range(3), repeat=4) if 2 <= sum(z) <= 5 and z[0] * z[3] == 0]
    while count < trials:                                           # Lemma 10: two elements x, y and one helper z
        size = rnd.choice(sizes)
        m = sum(size)
        lev = [i for i in range(4) for _ in range(size[i])] + [rnd.randrange(4), rnd.randrange(4)]
        x, y, z = m, m + 1, m + 2
        e = {(u, v) for u in range(m) for v in range(m) if lev[v] == lev[u] + 1}
        nb = {}
        for v in (x, y):
            side = [u for u in range(m) if abs(lev[u] - lev[v]) == 1]
            if not side:
                break
            nb[v] = {u for u in side if rnd.random() < .5} or {rnd.choice(side)}
            e |= {(u, v) if lev[u] < lev[v] else (v, u) for u in nb[v]}
        if len(nb) < 2:
            continue
        if rnd.random() < .4:
            e.add(rnd.choice(((x, y), (y, x))))
        for v in range(m + 2):
            if rnd.random() < (.5 if v >= m else .15):
                e.add(rnd.choice(((v, z), (z, v))))
        if not is_hasse(m + 3, e):
            continue
        s = {x: lev[x], y: lev[y]}
        if conflicts(m + 3, e, s, [x, y]):
            count += 1
            assert (lev[x] - lev[y]) % 2 == 0 and not nb[x] & nb[y]
    print('part 4: Lemma 10, %d random diagrams with a conflict, no failure' % count, flush=True)


if __name__ == '__main__':
    d4, d5 = all_hasse(4), all_hasse(5)
    assert (len(d4), len(d5)) == (219, 4231)
    part1(4, d4, 1.0, 1)
    part1(5, d5, .06, 1)
    for deg, small in ((1, 1), (1, 2), (2, 1)):
        part2(4, d4, deg, small)
    part3(400, 7)
    part4(3000, 5)
    print('time %.0f s' % (time.time() - T0))
    print('RESULT ALL CHECKS PASSED')
