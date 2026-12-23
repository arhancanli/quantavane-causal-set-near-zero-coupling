// Isomorphism classes of orders, program 1 of 2 (Theorem 3 of the paper).
//
// Enumerates all partial orders on n <= 6 labelled points and tests, for three choices of the weights (the d = 4 action at
// b = 0.12, and two random choices of z, w1, w2, w3 on the unit circle):
//   - the formula  n! U_n = sum over all permutations alpha of Z_n^alpha ,  where U_n is the sum over isomorphism classes, computed here
//     directly from the orbits of relabelling, and Z_n^alpha is the sum over the labelled orders that are fixed by alpha;
//   - Z_n^alpha depends on the cycle type of alpha only;
//   - two elements of one cycle of an automorphism are never comparable.
// The counts are exact, the weights are floating-point numbers.
//
//   c++ -O2 -std=c++17 isomorphism_classes_burnside.cpp -o burnside.out && ./burnside.out
//
// Last line: RESULT ALL CHECKS PASSED
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <map>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
typedef complex<double> Complex;

int n;

struct Order {
    int up[6];    // up[i]: set of the elements above i (bits)
    int N[4];     // N[j]: number of pairs with exactly j elements between them, j < 4
};

unsigned long long code(const int* up) {
    unsigned long long c = 0;
    for (int i = 0; i < n; i++) c |= (unsigned long long)up[i] << (6 * i);
    return c;
}

// All orders on n points from those on n - 1 points: the new point gets a set of elements below and a set of elements above it.
vector<Order> extend(const vector<Order>& smaller) {
    vector<Order> result;
    int m = n - 1, full = (1 << m) - 1;
    for (const Order& p : smaller)
        for (int below = 0; below <= full; below++) {
            bool ok = true;
            for (int i = 0; i < m && ok; i++)
                if (!(below >> i & 1) && (p.up[i] & below)) ok = false;                  // closed downwards
            if (!ok) continue;
            for (int above = 0; above <= full; above++) {
                if (above & below) continue;
                bool good = true;
                for (int i = 0; i < m && good; i++) {
                    if ((above >> i & 1) && (p.up[i] & ~above)) good = false;            // closed upwards
                    if ((below >> i & 1) && (above & ~p.up[i])) good = false;            // transitive
                }
                if (!good) continue;
                Order r = p;
                r.up[m] = above;
                for (int i = 0; i < m; i++)
                    if (below >> i & 1) r.up[i] |= 1 << m;
                result.push_back(r);
            }
        }
    for (Order& p : result) {
        int down[6] = {};
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (p.up[i] >> j & 1) down[j] |= 1 << i;
        for (int j = 0; j < 4; j++) p.N[j] = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (p.up[i] >> j & 1) {
                    int between = __builtin_popcount(p.up[i] & down[j]);
                    if (between < 4) p.N[between]++;
                }
    }
    return result;
}

int main() {
    mt19937 random(5);
    uniform_real_distribution<double> angle(-M_PI, M_PI);
    Complex weight[3][4];
    for (auto& w : weight)
        for (Complex& x : w) x = polar(1.0, angle(random));
    const double b = 0.12, d4[4] = {1, -9, 16, -8};
    for (int j = 0; j < 4; j++) weight[0][j] = polar(1.0, b * d4[j]);

    const long knownClasses[7] = {1, 1, 2, 5, 16, 63, 318};
    long bad = 0;
    vector<Order> orders(1, Order{});
    for (n = 1; n <= 6; n++) {
        orders = extend(orders);

        vector<vector<int>> perm;
        vector<int> alpha(n);
        for (int i = 0; i < n; i++) alpha[i] = i;
        do perm.push_back(alpha); while (next_permutation(alpha.begin(), alpha.end()));
        const int F = perm.size();
        vector<vector<int>> image(F, vector<int>(1 << n)), type(F);                      // images of sets, cycle types
        for (int a = 0; a < F; a++) {
            for (int x = 0; x < (1 << n); x++)
                for (int i = 0; i < n; i++)
                    if (x >> i & 1) image[a][x] |= 1 << perm[a][i];
            vector<char> seen(n, 0);
            for (int i = 0; i < n; i++) {
                int length = 0;
                for (int x = i; !seen[x]; x = perm[a][x]) seen[x] = 1, length++;
                if (length) type[a].push_back(length);
            }
            sort(type[a].rbegin(), type[a].rend());
        }

        // the sums Z^alpha
        vector<vector<Complex>> Z(3, vector<Complex>(F, 0));
        vector<long> count(F, 0);
        long comparable = 0;
        auto weightOf = [&](const Order& p, int t) {
            Complex W = 1;
            for (int j = 0; j < 4; j++) W *= pow(weight[t][j], p.N[j]);
            return W;
        };
        for (const Order& p : orders) {
            Complex W[3];
            for (int t = 0; t < 3; t++) W[t] = weightOf(p, t);
            for (int a = 0; a < F; a++) {
                bool fixed = true;
                for (int i = 0; i < n && fixed; i++) fixed = image[a][p.up[i]] == p.up[perm[a][i]];
                if (!fixed) continue;
                count[a]++;
                for (int t = 0; t < 3; t++) Z[t][a] += W[t];
                for (int i = 0; i < n; i++)
                    for (int x = perm[a][i]; x != i; x = perm[a][x]) comparable += p.up[i] >> x & 1;
            }
        }

        // the sums over isomorphism classes, one representative for each orbit of relabelling
        unordered_set<unsigned long long> done;
        long classes = 0;
        Complex U[3] = {0, 0, 0};
        for (const Order& p : orders) {
            if (done.count(code(p.up))) continue;
            classes++;
            for (int t = 0; t < 3; t++) U[t] += weightOf(p, t);
            for (int a = 0; a < F; a++) {
                int q[6] = {};
                for (int i = 0; i < n; i++) q[perm[a][i]] = image[a][p.up[i]];
                done.insert(code(q));
            }
        }

        double error = 0, typeError = 0;
        for (int t = 0; t < 3; t++) {
            Complex sum = 0;
            for (int a = 0; a < F; a++) sum += Z[t][a];
            error = max(error, abs(sum / (double)F - U[t]));
        }
        long fixedPairs = 0;
        map<vector<int>, int> first;
        for (int a = 0; a < F; a++) {
            fixedPairs += count[a];
            int r = first.emplace(type[a], a).first->second;
            if (count[r] != count[a]) bad++;
            for (int t = 0; t < 3; t++) typeError = max(typeError, abs(Z[t][a] - Z[t][r]));
        }
        if (error > 1e-7 || typeError > 1e-7 || comparable || fixedPairs != classes * F || classes != knownClasses[n]) bad++;
        printf("n = %d: %zu labelled orders, %ld classes (orbits), %ld classes (fixed orders / n!), error of the formula %.0e, "
               "error between equal cycle types %.0e, comparable pairs in a cycle %ld\n",
               n, orders.size(), classes, fixedPairs / F, error, typeError, comparable);
        if (n >= 5)
            for (auto& r : first) {
                printf("   cycle type");
                for (int l : r.first) printf(" %d", l);
                printf(": %ld fixed orders, Z^alpha(d = 4, b = 0.12) = %.6f %+.6f i\n", count[r.second], Z[0][r.second].real(),
                       Z[0][r.second].imag());
            }
    }
    if (bad) printf("RESULT %ld CHECKS FAILED\n", (long)bad); else printf("RESULT ALL CHECKS PASSED\n");
    return bad ? 1 : 0;
}
