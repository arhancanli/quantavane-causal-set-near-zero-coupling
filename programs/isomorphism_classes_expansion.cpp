// Isomorphism classes of orders, program 2 of 2 (Theorem 3 of the paper).
//
// For 10 cycle types of a permutation alpha with n = 5 or 6 this program lists the Hasse diagrams H that are fixed by alpha in another
// way than program 1: as unions of an edge set on the fixed points of alpha and of whole orbits of directed pairs with an end in the
// support Xi of alpha. Their numbers and the sums Z^alpha must be those that program 1 prints.
// Then it tests the exact statements of the expansion with cores that avoid Xi, with small thresholds: at most e elements
// outside Xi are missing in the core (in place of eta n), and each element of the core has at least d neighbours in it
// (in place of a n):
//   (1) the sum of psi over all X, s is 1 for every H that has a core and whose cores have the same levels;
//   (2) if psi is not 0, each x in X \ Xi has a core as in part (c) of the lemma on the expansion, from which partners are taken;
//   (3) psi depends on X, s, D and J only;
//   (4) for given X, s, D, J the diagrams H fixed by alpha are J u S for ALL typical subsets S of Fr(J,s): the sum runs over a full cube.
// Control: with ordinary cores, which may meet Xi, statement (4) must fail.
// Not tested here: the further expansion with partners, low elements and poor pairs, and all estimates for large n.
//
//   c++ -O2 -std=c++17 isomorphism_classes_expansion.cpp -o expansion.out && ./expansion.out
//
// Last line: RESULT ALL CHECKS PASSED
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
typedef unsigned long long Edges;      // bit 6u+v is the directed pair (u,v)
typedef complex<double> Complex;

int n;

Edges edge(int u, int v) { return 1ULL << (6 * u + v); }
bool in(int set, int x) { return set >> x & 1; }

// reach[x]: elements that are reached from x by a directed walk of length at least 1
void closure(Edges H, int* reach) {
    for (int i = 0; i < n; i++) reach[i] = (H >> (6 * i)) & 63;
    for (int k = 0; k < n; k++)
        for (int i = 0; i < n; i++)
            if (in(reach[i], k)) reach[i] |= reach[k];
}

bool isHasse(Edges H) {                // no closed walk, no edge with a bypass
    int reach[6];
    closure(H, reach);
    for (int i = 0; i < n; i++) {
        if (in(reach[i], i)) return false;
        int out = (H >> (6 * i)) & 63;
        for (int w = 0; w < n; w++)
            if (in(out, w) && (reach[w] & out)) return false;
    }
    return true;
}

Edges edgesAt(int V) {                 // all pairs with an end in V
    Edges m = 0;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (in(V, i) || in(V, j)) m |= edge(i, j);
    return m;
}

int degree(Edges H, int x, int L) {    // number of neighbours of x in L
    int d = 0;
    for (int v = 0; v < n; v++)
        if (in(L, v) && (H & (edge(x, v) | edge(v, x)))) d++;
    return d;
}

// is there an edge (p,q) of J with p <= x and y <= q ?
bool insideEdge(Edges J, const int* reach, int x, int y) {
    for (int p = 0; p < n; p++)
        if (p == x || in(reach[p], x))
            for (int q = 0; q < n; q++)
                if ((J & edge(p, q)) && (q == y || in(reach[y], q))) return true;
    return false;
}

bool conflict(Edges J, int W, const int* s) {
    int reach[6];
    closure(J, reach);
    for (int x = 0; x < n; x++)
        for (int y = 0; y < n; y++)
            if (x != y && in(W, x) && in(W, y)) {
                if (in(reach[x], y) && s[x] >= s[y]) return true;                        // type (I)
                if (s[y] >= s[x] + 2 && insideEdge(J, reach, x, y)) return true;         // type (II)
            }
    return false;
}

Edges freePairs(Edges J, int L0, const int* s) {                                         // Fr(J,s) on L0
    int reach[6];
    closure(J, reach);
    Edges F = 0;
    for (int u = 0; u < n; u++)
        for (int v = 0; v < n; v++)
            if (in(L0, u) && in(L0, v) && s[v] == s[u] + 1 && !in(reach[u], v) && !insideEdge(J, reach, u, v)) F |= edge(u, v);
    return F;
}

int levelClass(int L, const int* s) {  // the class of s on L (levels up to a constant) as a number in base 8
    int lowest = 9, k = 0;
    for (int i = 0; i < n; i++)
        if (in(L, i)) lowest = min(lowest, s[i]);
    for (int i = 0; i < n; i++) k = 8 * k + (in(L, i) ? s[i] - lowest + 1 : 0);
    return k;
}

struct Core { int W; int s[6]; };

struct Counts { long unique = 0, sumBad = 0, exceptional = 0, partners = 0, partnerBad = 0, psiBad = 0, cubes = 0, cubeBad = 0; };

// All cores of H that avoid Xi, with at most e elements outside Xi missing and at least d neighbours for each element.
vector<Core> coresOf(Edges H, int Xi, int e, int d) {
    const int all = (1 << n) - 1, rest = all & ~Xi;
    vector<Core> cores;
    for (int W = 1; W <= all; W++) {
        if ((W & Xi) || __builtin_popcount(rest & ~W) > e) continue;
        vector<int> el;
        for (int i = 0; i < n; i++)
            if (in(W, i)) el.push_back(i);
        for (int c = 0; c < (1 << (2 * el.size())); c++) {
            Core q = {W, {}};
            int lowest = 9;
            for (size_t i = 0; i < el.size(); i++) lowest = min(lowest, q.s[el[i]] = (c >> (2 * i)) & 3);
            if (lowest) continue;
            bool ok = true;
            for (int x : el) {
                for (int y : el)
                    if ((H & edge(x, y)) && q.s[y] != q.s[x] + 1) ok = false;
                if (!ok || degree(H, x, W) < d) { ok = false; break; }
            }
            if (ok && !conflict(H & edgesAt(all & ~W), W, q.s)) cores.push_back(q);
        }
    }
    return cores;
}

Counts testExpansion(const vector<Edges>& diagrams, int Xi, int e, int d) {
    const int all = (1 << n) - 1, rest = all & ~Xi;
    Counts r;
    map<vector<Edges>, pair<int, long>> cube;                                            // (L, s, D, J) -> psi, number of H
    for (Edges H : diagrams) {
        vector<Core> cores = coresOf(H, Xi, e, d);
        bool exceptional = cores.empty();
        for (auto& p : cores)
            for (auto& q : cores)
                if (levelClass(p.W & q.W, p.s) != levelClass(p.W & q.W, q.s)) exceptional = true;
        long sum = 0;
        for (int L = 0; L <= all; L++) {
            if (L & Xi) continue;
            const int X1 = rest & ~L;                                                    // X = Xi u X1, L = [n] \ X
            map<int, int> psi;
            for (int U = X1;; U = (U - 1) & X1) {
                map<int, int> phi;
                for (auto& q : cores)
                    if (!(rest & ~q.W & ~U)) phi[levelClass(L, q.s)] = 1;
                for (auto& p : phi) psi[p.first] += (__builtin_popcount(X1 & ~U) & 1) ? -1 : 1;
                if (!U) break;
            }
            for (auto& p : psi) {
                if (!p.second) continue;
                sum += p.second;
                for (int x = 0; x < n; x++) {
                    if (!in(X1, x)) continue;
                    bool found = false;
                    for (auto& q : cores) {
                        if (in(q.W, x) || (rest & ~q.W & ~X1) || levelClass(L, q.s) != p.first) continue;
                        bool extends = false;
                        for (auto& t : cores)
                            if (t.W == (q.W | 1 << x) && levelClass(q.W, t.s) == levelClass(q.W, q.s)) extends = true;
                        if (!extends) found = true;
                    }
                    r.partners++;
                    r.partnerBad += !found;
                }
                if (!L) continue;
                int D = 0;
                for (int u = 0; u < n; u++)
                    if (in(L, u) && degree(H, u, L) < d) D |= 1 << u;
                vector<Edges> key = {(Edges)L, (Edges)p.first, (Edges)D, H & edgesAt((all & ~L) | D)};
                auto it = cube.emplace(key, make_pair(p.second, 0L)).first;
                if (it->second.first != p.second) r.psiBad++;
                it->second.second++;
            }
        }
        if (exceptional) r.exceptional++;
        else { r.unique++; r.sumBad += sum != 1; }
    }
    for (auto& c : cube) {
        const int L = c.first[0], D = c.first[2], L0 = L & ~D;
        const Edges J = c.first[3];
        int s[6];
        long k = c.first[1], typical = 0;
        for (int i = n - 1; i >= 0; i--) s[i] = k % 8, k /= 8;
        bool ok = !conflict(J, L0, s);
        const Edges F = freePairs(J, L0, s);
        for (Edges S = F;; S = (S - 1) & F) {
            bool isTypical = true;
            for (int u = 0; u < n; u++)
                if (in(L0, u) && degree(J | S, u, L) < d) isTypical = false;
            if (isTypical) { typical++; ok = ok && isHasse(J | S); }
            if (!S) break;
        }
        r.cubes++;
        r.cubeBad += !ok || typical != c.second.second;
    }
    return r;
}

int main() {
    struct Case { int n; vector<int> cycles; size_t fixed; double re, im; };             // the numbers that program 1 prints
    const vector<Case> cases = {
        {5, {2}, 219, 77.939409, -10.748201},     {5, {2, 2}, 39, 19.411038, -0.539483}, {5, {3}, 19, 10.011181, 2.849406},
        {6, {2}, 4231, 790.610780, -96.703659},   {6, {2, 2}, 415, 127.783422, 3.442636}, {6, {2, 2, 2}, 151, 35.497375, 4.654650},
        {6, {3}, 219, 64.543744, 39.062562},      {6, {3, 2}, 19, 15.045214, 7.171832},  {6, {3, 3}, 15, 12.068872, 7.833869},
        {6, {4}, 19, 8.779682, 9.808641}};
    const double b = 0.12, d4[4] = {1, -9, 16, -8};
    long bad = 0, partners = 0, cubes = 0;
    for (const Case& t : cases) {
        n = t.n;
        vector<int> alpha(n), cycleOf(n);
        for (int i = 0; i < n; i++) alpha[i] = cycleOf[i] = i;
        int moved = 0;
        for (int l : t.cycles) {
            for (int i = 0; i < l; i++) alpha[moved + i] = moved + (i + 1) % l, cycleOf[moved + i] = moved;
            moved += l;
        }
        const int Xi = (1 << moved) - 1;

        vector<Edges> orbits;                                                            // orbits of pairs with an end in Xi
        Edges seen = 0;
        for (int u = 0; u < n; u++)
            for (int v = 0; v < n; v++) {
                if (cycleOf[u] == cycleOf[v] || !(in(Xi, u) || in(Xi, v)) || (seen & edge(u, v))) continue;
                Edges o = 0;
                int x = u, y = v;
                do { o |= edge(x, y); x = alpha[x]; y = alpha[y]; } while (x != u || y != v);
                seen |= o;
                if (__builtin_popcountll(o) < 2) bad++;
                orbits.push_back(o);
            }
        vector<Edges> inner(1, 0);                                                       // Hasse diagrams on the fixed points
        for (int u = moved; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                size_t m = inner.size();
                for (size_t i = 0; i < m; i++) { inner.push_back(inner[i] | edge(u, v)); inner.push_back(inner[i] | edge(v, u)); }
            }
        inner.erase(remove_if(inner.begin(), inner.end(), [](Edges S) { return !isHasse(S); }), inner.end());

        vector<Edges> diagrams;
        Complex Z = 0;
        for (long c = 0; c < (1L << orbits.size()); c++) {
            Edges J = 0;
            for (size_t i = 0; i < orbits.size(); i++)
                if (c >> i & 1) J |= orbits[i];
            if (!isHasse(J)) continue;
            for (Edges S : inner) {
                if (!isHasse(J | S)) continue;
                diagrams.push_back(J | S);
                int reach[6];
                closure(J | S, reach);
                double action = 0;
                for (int x = 0; x < n; x++)
                    for (int y = 0; y < n; y++)
                        if (in(reach[x], y)) {
                            int between = 0;
                            for (int k = 0; k < n; k++) between += in(reach[x], k) && in(reach[k], y);
                            if (between < 4) action += d4[between];
                        }
                Z += polar(1.0, b * action);
            }
        }
        const bool same = diagrams.size() == t.fixed && abs(Z - Complex(t.re, t.im)) < 2e-6;
        bad += !same;
        printf("n = %d, cycles", n);
        for (int l : t.cycles) printf(" %d", l);
        printf(": %zu fixed diagrams, Z^alpha = %.6f %+.6f i, %s as program 1\n", diagrams.size(), Z.real(), Z.imag(), same ? "same" : "NOT the same");

        const int f = n - moved;
        for (int e = 0; e <= 2; e++)
            for (int d = 1; d <= 2; d++) {
                if (f - e < 2 || 2 * (f - e) < f || (d == 2 && f < 4)) continue;
                Counts r = testExpansion(diagrams, Xi, e, d);
                printf("   e = %d, d = %d: unique levels %ld (sum of psi not 1: %ld), exceptional %ld, partners %ld (missing %ld), "
                       "psi not a function of J: %ld, cubes %ld (not full: %ld)\n",
                       e, d, r.unique, r.sumBad, r.exceptional, r.partners, r.partnerBad, r.psiBad, r.cubes, r.cubeBad);
                bad += r.sumBad + r.partnerBad + r.psiBad + r.cubeBad;
                partners += r.partners;
                cubes += r.cubes;
            }
        if (n == 5 && t.cycles == vector<int>{2}) {
            Counts r = testExpansion(diagrams, 0, 1, 1);
            printf("   control, cores that may meet Xi, e = 1, d = 1: cubes %ld (not full: %ld; must not be 0)\n", r.cubes, r.cubeBad);
            if (!r.cubeBad) bad++;
        }
    }
    printf("altogether %ld partners and %ld cubes\n", partners, cubes);
    if (bad) printf("RESULT %ld CHECKS FAILED\n", (long)bad); else printf("RESULT ALL CHECKS PASSED\n");
    return bad ? 1 : 0;
}
