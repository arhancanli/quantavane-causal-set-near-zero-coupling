# Three-layer orders dominate the causal set path sum near zero coupling

**Arhan Canli** (Quantavane). Preprint, version 2.0, 23 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

In causal set theory spacetime is a finite partial order, and quantum gravity is a sum Z(b) over all of them, weighted by exp(i b S). Here S is the link action (the number of links) or the Benincasa-Dowker-Glaser action in d = 2 or d = 4, scaled so that b is the phase per link. The sum runs over all partial orders on n labelled points.
Almost all partial orders have three layers and do not look like a spacetime. Do the phases remove them from the sum?

**Scope first.**
- Couplings of order one are not covered. The range is |b| ≤ 0.12, almost seven degrees, and the same around every multiple of 2π, where the phases repeat.
- In four dimensions b = (4/√6)(ℓ/ℓ_p)² with ℓ_p² = 8πħG. The range means discreteness lengths ℓ ≤ 0.271 ℓ_p, about 1.36 √(ħG). Lengths near ℓ_p are not covered. In two dimensions the physical coupling is b = 4, which is not covered.
- In the range that is covered the sum is large, not small, and orders that look like a spacetime do not dominate it.
- The theorems hold for n ≥ n₀. The number n₀ is not explicit and must be very large. Nothing about the theorems can be seen in exact counts (n ≤ 18).
- The sum over isomorphism classes (unlabelled causal sets) is not covered.

The three-layer sum is T_n(z) = Σ_m C(n,m) 2^(n-m) (1+z)^(m(n-m)).

**Theorem 1 (explicit range).** Let S = N₀ + c₁N₁ + c₂N₂ + c₃N₃ with *any* real c₁, c₂, c₃; this includes the link action, d = 2 and d = 4. There is n₀ such that for all n ≥ n₀ and *every* real b at distance at most 0.12 from 2πℤ

|Z_n(b) - T_n(e^(ib))| ≤ 2^(-n/2000) |T_n(e^(ib))|.

The phases of N₁, N₂, N₃ may even be replaced by arbitrary numbers of modulus 1; only the phase per link limits the range.

**Theorem 2 (version 1.2).** For actions with any finite number of terms, and for complex weights z per link near 1, the same holds in *some* neighbourhood of zero coupling, with an error 2^(-cn).

Theorem 2 is proved in Lean 4. **Theorem 1 is not in Lean.** It is proved by hand, in full, in the paper, and uses two known results: the container theorem for triangle-free graphs and the count of partial orders by Kleitman and Rothschild.

## New in version 2.0
Theorem 1 is new. Version 1.2 gave only |b| ≤ 3·10⁻²⁸ for the link action, 1.5·10⁻²⁸ in d = 2 and 1.9·10⁻²⁹ in d = 4. The factor was gained in the estimates for the orders that are bounded by their number: gaps between layers are measured by their area, the levels are first defined on a rough base, neighbours in a wrong level pay for themselves, and each exceptional element needs one partner only. The phases of N₁, N₂, N₃ are treated by a new lemma that does not need that they are small.
The proof by hand of Theorem 2 is in version 1.2 (commit [7e3362e](https://github.com/arhancanli/quantavane-causal-set-near-zero-coupling/tree/7e3362e)).

## What follows
- **From Theorem 1:** for the link action, d = 2 and d = 4, and every real b within 0.12 of 2πℤ, the limit h(b) of log₂|Z(b)|/n² exists and is (1/4) log₂|1+e^(ib)|. There are no exceptional couplings there, and Z_n(b) ≠ 0 for n ≥ n₀. An [earlier paper](https://github.com/arhancanli/quantavane-causal-set-lower-bound) had the limit only in the mean and left a small set of exceptional couplings open.
- **From Theorem 1:** no class of 2^(o(n²)) orders dominates the sum there. This applies to the orders realised by points of Minkowski space of a fixed dimension.
- **From Theorem 1:** the orders that are not regular three-layer orders add up to at most 2^(-n/2000)|Z_n(b)|, although there are many more than |Z_n(b)| of them if b is not a multiple of 2π.
- **From Theorem 2, in its small range:** Z_n, as a function of a complex weight per link, has no zero near 1.

**Not covered:** the smeared actions, naturally labelled orders, isomorphism classes (unlabelled causal sets).

**Not visible at small n.** At b = 0 the ratio of the exact number of orders to T_n is 0.30, 0.79, 2.79, 11.3, 46, 177, 602, 1744 for n = 4, 6, ..., 18. It tends to 1, but it still grows at n = 18.

**Earlier work.** At b = 0 the theorem is that of Kleitman and Rothschild (1975) with another error term. A shorter proof is due to Brightwell, Prömel and Steger (1996); we could not open that paper and do not know whether the exponentially small error at b = 0 is new.
Loomis and Carlip (1709.00064), Mathur, Singh and Surya (2009.07623) and Carlip, Carlip and Surya (2209.00327, 2311.18238) studied parts of the sum. They find that typical layered orders, the dominant three-layer orders among them, are suppressed at larger couplings; the theorem here is about weak coupling and about the whole sum. For the whole sum there is an [upper bound](https://github.com/arhancanli/quantavane-causal-set-sum) and the lower bound for most small b in the paper mentioned above.
If you know an earlier result of this kind, please open an issue and it will be credited.

## The idea
One may not take absolute values of n²/4 links, because the loss is exponential in n². One may do so for the links at k exceptional elements: the loss is then only 2^(O(b²) kn), and k exceptional elements are rarer by a factor 2^(-ckn).
So the sum is written exactly, by inclusion and exclusion, as a signed sum over sets of exceptional elements, in such a way that all other links stay free bits. Orders that do not fit into this scheme are estimated by their number. They must be rarer than all orders by more than the loss 2^(0.0451 b² n²), and this decides how large b may be.
Numerically an exceptional element costs about 2^(-0.10 n), and the proof uses 2^(-0.0014 n). So the range is limited by the method.

## Checked by Lean (Theorem 2 only)
The inequality of Theorem 2, for every action S = Σ_{j<K} c_j N_j, and the growth rate are proved in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms (folder `lean`; [public build](https://github.com/arhancanli/quantavane-causal-set-near-zero-coupling/actions/workflows/lean.yml) from the sources, with a replay through Lean's kernel).

| Statement | Lean name |
|---|---|
| for every K there is δ > 0 with \|Z_n(z,w) - T_n(z)\| ≤ 2^(-n/10000) \|T_n(z)\| for all large n, all complex z with \|z - 1\| ≤ δ and all w_j on the unit circle with \|w_j - 1\| ≤ δ | `QGCW.mainK_c` |
| the same for every action with real coefficients and real b, \|b\| ≤ b₀ | `QGCW.act_main` |
| the limit of log₂\|Z(b)\|/n² is (1/4) log₂\|1+e^(ib)\|: link action, d = 2, d = 4, every action | `QGCW.limit_link`, `limit_d2`, `limit_d4`, `limit_act` |
| the size of T_n and of Z(b) up to constants | `QGCW.T_theta`, `QGCW.size_act` |
| Z_n(z,w) has no zero there | `QGCW.no_zerosK` |

The numbers δ, b₀ and n₀ are not explicit in Lean. Not in Lean: Theorem 1 and its range 0.12; the statement on orders that are not regular three-layer orders. The definitions are `orders`, `Nj` in `lean/QGCausDefs.lean`, `T` in `lean/QGCWT.lean`, and `Zw`, `Zact` in `lean/QGCKThm.lean`.

## What a reader should check
The proof of Theorem 1 is the part to read with most care, because Lean has not checked it. Its estimates for large n cannot be tested by computation. All 73 inequalities between its constants are listed in a table in the paper and are proved by a program with interval arithmetic; a second program derives the constants in another way.
The container theorem says: for every η > 0 and large n there are at most 2^(ηn²) graphs with fewer than ηn³ triangles that contain all triangle-free graphs on n points (Balogh, Morris and Samotij; in this form it goes back to Erdős, Frankl and Rödl). It is proved in Lean 4 in the repository of the upper bound (`QGCF.weak_container`).

## Programs
Details and running times are in `programs/README.txt`. The [public checks](https://github.com/arhancanli/quantavane-causal-set-near-zero-coupling/actions/workflows/checks.yml) run all of them.

| Program | What it does |
|---|---|
| `explicit_range_constants.py` | Theorem 1: proves the inequalities (C1) to (C38) with interval arithmetic (needs `mpmath`) |
| `explicit_range_constants_2.py` | Theorem 1: derives the constants a second time by another method |
| `explicit_range_lemmas.py` | Theorem 1: tests of exact statements on small cases, with controls (needs `numpy`) |
| `check_constants.py` | version 1.2: the table of constants and the 90 inequalities between them |
| `check_main_term.py` | the three-layer sum, its zeros, and the numbers for small n |
| `check_lemmas.py` | version 1.2: exact tests of the structural lemmas and of the expansion on small cases |

Apart from the inequalities between constants the proofs do not depend on the programs.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
