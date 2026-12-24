# Three-layer orders dominate the causal set path sum near zero coupling

**Arhan Canli** (Quantavane). Preprint, version 2.8, 24 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

In causal set theory spacetime is a finite partial order, and quantum gravity is a sum Z(b) over all of them, weighted by exp(i b S). Here S is the link action (the number of links) or the Benincasa-Dowker-Glaser action in d = 2 or d = 4, scaled so that b is the phase per link. Z(b) runs over all partial orders on n labelled points. U(b) is the same sum over isomorphism classes, in which every causal set is counted once; the labels have no physical meaning.
Almost all partial orders have three layers and do not look like a spacetime. Do the phases remove them from these sums?

**Scope first.**
- Couplings of order one are not covered. The range is |b| ≤ 0.12, almost seven degrees, and the same around every multiple of 2π, where the phases repeat.
- In four dimensions b = (4/√6)(ℓ/ℓ_p)² with ℓ_p² = 8πħG. The range means discreteness lengths ℓ ≤ 0.271 ℓ_p, about 1.36 √(ħG). Lengths near ℓ_p are not covered. In two dimensions the physical coupling is b = 4, which is not covered.
- In the range that is covered the sums are large, not small, and orders that look like a spacetime do not dominate them.
- The theorems hold for n ≥ n₀. The number n₀ is not explicit and must be very large. Nothing about the theorems can be seen in exact counts, which are known for n ≤ 22.
- At zero coupling, b = 0, the statement for labelled orders is a known theorem on counting partial orders (Brightwell, Prömel and Steger, 1996), and the passage to isomorphism classes is due to Prömel (1987). Lim Li (19 December 2026) gives a sharper expansion there. New are the couplings b ≠ 0.
- The sum over isomorphism classes is covered in the same range as the sum over labelled orders, for the link action, d = 2 and d = 4.

The three-layer sum is T_n(z) = Σ_m C(n,m) 2^(n-m) (1+z)^(m(n-m)).

**Theorem 1 (explicit range).** Let S = N₀ + c₁N₁ + c₂N₂ + c₃N₃ with *any* real c₁, c₂, c₃; this includes the link action, d = 2 and d = 4. There is n₀ such that for all n ≥ n₀ and *every* real b at distance at most 0.12 from 2πℤ

|Z_n(b) - T_n(e^(ib))| ≤ 2^(-n/2000) |T_n(e^(ib))|.

The phases of N₁, N₂, N₃ may even be replaced by arbitrary numbers of modulus 1; only the phase per link limits the range.

**Theorem 2 (version 1.2).** For actions with any finite number of terms, and for complex weights z per link near 1, the same holds in *some* neighbourhood of zero coupling, with an error 2^(-cn).

**Theorem 3 (isomorphism classes).** For the same actions and the same b as in Theorem 1, and all n ≥ n₀

|n! U_n(b) - T_n(e^(ib))| ≤ 2^(-n/2000) |T_n(e^(ib))| and |n! U_n(b) - Z_n(b)| ≤ 2^(-0.36 n) |T_n(e^(ib))|.

So it does not matter for these results whether labelled orders or isomorphism classes are summed.

Theorem 2 is proved in Lean 4. Theorem 1 is proved in Lean 4 for the link action, in the full range 0.12. For all actions of Theorem 1, also d = 2 and d = 4, and for Theorem 3, Lean covers b within 1/100 of 2πℤ, Theorem 3 with 2^(-n/1800) in place of 2^(-0.36 n). **The rest of Theorems 1 and 3 is not in Lean.** It is proved by hand, in full, in the paper, and uses two known results: the container theorem for triangle-free graphs and the count of partial orders by Kleitman and Rothschild.

## New in version 2.8
Wording only; no statement, proof, number or program is changed.

## New in version 2.7
Corrections to the case b = 0: the exponentially small error is credited to Brightwell, Prömel and Steger, the expansion of Lim Li is cited, and the exact number of orders for n = 22 (R. Ayala) is added to the comparison at small n. The theorems, the proofs and the Lean files are those of version 2.5.

## New in version 2.6
Credit to four preprints on classes of layered orders, see "Earlier work". The theorems, the proofs and the Lean files are those of version 2.5.

## New in version 2.5
Theorem 1 for the link action was proved in Lean 4 in its full range, for every real b within 0.12 of a multiple of 2π, with the error 2^(-n/1000). The theorems and their proofs by hand are those of version 2.1.

## New in version 2.4
The sum over isomorphism classes was treated in Lean 4 too, for b within 1/100 of a multiple of 2π. The theorems and their proofs by hand are those of version 2.1.

## New in version 2.3
The proof in Lean 4 for b within 1/100 of a multiple of 2π was extended to d = 2, d = 4 and all phases of N₁, N₂, N₃. The theorems and their proofs by hand are those of version 2.1.

## New in version 2.1
Theorem 3 on the sum over isomorphism classes is new, and the statements on the growth rate and on the orders that are not regular three-layer orders now hold for this sum too. The results for labelled orders are those of version 2.0.

## New in version 2.0
Theorem 1 was new. Version 1.2 gave only |b| ≤ 3·10⁻²⁸ for the link action, 1.5·10⁻²⁸ in d = 2 and 1.9·10⁻²⁹ in d = 4. The factor was gained in the estimates for the orders that are bounded by their number: gaps between layers are measured by their area, the levels are first defined on a rough base, neighbours in a wrong level pay for themselves, and each exceptional element needs one partner only. The phases of N₁, N₂, N₃ are treated by a new lemma that does not need that they are small.
The proof by hand of Theorem 2 is in version 1.2 (commit [7e3362e](https://github.com/arhancanli/quantavane-causal-set-near-zero-coupling/tree/7e3362e)).

## What follows
- **From Theorems 1 and 3:** for the link action, d = 2 and d = 4, and every real b within 0.12 of 2πℤ, the limit h(b) of log₂|Z(b)|/n² exists and is (1/4) log₂|1+e^(ib)|. The limit for U(b) is the same. There are no exceptional couplings there, and Z_n(b) ≠ 0 and U_n(b) ≠ 0 for n ≥ n₀. An [earlier paper](https://github.com/arhancanli/quantavane-causal-set-lower-bound) had the limit only in the mean and left a small set of exceptional couplings open.
- **From Theorems 1 and 3:** no set of 2^(o(n²)) orders dominates either sum there. This applies to the orders realised by points of Minkowski space of a fixed dimension.
- **From the proofs of Theorems 1 and 3:** the orders that are not regular three-layer orders add up to at most 2^(-n/2000)|Z_n(b)| in the sum over labelled orders, and to at most 2^(-n/2000)|U_n(b)| in the sum over isomorphism classes, although there are many more of them if b is not a multiple of 2π.
- **From Theorem 2, in its small range:** Z_n, as a function of a complex weight per link, has no zero near 1.

**Not covered:** the smeared actions, naturally labelled orders; for isomorphism classes also actions with more terms and complex weights per link.

**Not visible at small n.** At b = 0 the ratio of the exact number of orders to T_n is 0.30, 0.79, 2.79, 11.3, 46, 177, 602, 1744 for n = 4, 6, ..., 18, and 7961 for n = 22 (number of orders from R. Ayala, [arXiv:2612.23733](https://arxiv.org/abs/2612.23733), 15 December 2026). It tends to 1, but it still grows at n = 22.

**Earlier work.** At b = 0 the theorem is that of Kleitman and Rothschild (1975) with another error term. A shorter proof is due to Brightwell, Prömel and Steger (1996); the exponentially small error at b = 0 is due to that paper, as quoted in Brightwell and Luczak ([arXiv:1510.05612](https://arxiv.org/abs/1510.05612), Section 5) and in Lim Li ([arXiv:2612.32254](https://arxiv.org/abs/2612.32254), 19 December 2026). We could not open the 1996 paper itself. Li gives an asymptotic expansion of the number of partial orders to every fixed order and a formula with relative error O(2^(-2n/3)); there are no phases or weights per link there.
Loomis and Carlip (1709.00064), Mathur, Singh and Surya (2009.07623) and Carlip, Carlip and Surya (2209.00327, 2311.18238) studied parts of the sum. They find that typical layered orders, the dominant three-layer orders among them, are suppressed at larger couplings; the theorem here is about weak coupling and about the whole sum. For the whole sum there is an [upper bound](https://github.com/arhancanli/quantavane-causal-set-sum) and the lower bound for most small b in the paper mentioned above.
At b = 0 Prömel (1987) proved that n! times the number of isomorphism classes of partial orders is the number of labelled orders up to an exponentially small relative error; we know that paper only through Prömel's own summary of it.
Four preprints on Zenodo, all older than the first version of this paper, study exact sums over classes of layered orders; none treats the sum over all orders. S. Kaneko ([7 October 2026](https://doi.org/10.5281/zenodo.23128024)) finds a class of three-layer orders whose sum with the link action grows like exp(0.049 n²) at a coupling where the leading-order estimates predict suppression. An anonymous preprint ([2 December 2026](https://doi.org/10.5281/zenodo.24751936)) shows for two-layer orders that the exact sums do not follow the leading-order estimate; with each isomorphism class counted once, the sum is exponentially large in n² at phase π per link, and for infinitely many n on a set of couplings of positive measure in the window where suppression was predicted. D. Rozhkov ([6 December 2026](https://doi.org/10.5281/zenodo.24890587)) and D. V. Vi ([14 December 2026](https://doi.org/10.5281/zenodo.25191827)) study three-layer orders with the full action in d = 4. We found these works on 23 December 2026, after version 2.5 was public.
If you know an earlier result of this kind, please open an issue and it will be credited.

## The idea
One may not take absolute values of n²/4 links, because the loss is exponential in n². One may do so for the links at k exceptional elements: the loss is then only 2^(O(b²) kn), and k exceptional elements are rarer by a factor 2^(-ckn).
So the sum is written exactly, by inclusion and exclusion, as a signed sum over sets of exceptional elements, in such a way that all other links stay free bits. Orders that do not fit into this scheme are estimated by their number. They must be rarer than all orders by more than the loss 2^(0.0451 b² n²), and this decides how large b may be.
Numerically an exceptional element costs about 2^(-0.10 n), and the proof uses 2^(-0.0014 n). So the range is limited by the method.

For isomorphism classes, n! U is the sum over all permutations of the sums over the orders that have this permutation as an automorphism, and the identity gives Z. The links between a fixed point and an orbit of moved points are all present or all absent, so each moved point costs about n/4 bits. The proof is repeated for each permutation, with the moved points declared exceptional from the beginning.

## Checked by Lean (Theorem 2, and parts of Theorems 1 and 3)
For the link action Theorem 1 is proved in Lean 4 in its full range: for every real b within 0.12 of a multiple of 2π (almost seven degrees) and all n ≥ n₀, with the error 2^(-n/1000). For the actions in d = 2 and d = 4 the theorem for labelled orders is proved in Lean 4 for every real b within 1/100 of a multiple of 2π (about 0.57 degrees), for all n ≥ n₀. The error is 2^(-n/700), and 2^(-n/400) for the link action in this smaller range. The phases of N₁, N₂, N₃ may be arbitrary numbers of modulus 1. In d = 4 the range around b = 0 means ℓ ≤ 0.078 ℓ_p, about 0.39 √(ħG); this conversion is not in Lean. n₀ is not explicit. The same is proved for the sum over isomorphism classes: |n! U_n - T_n| ≤ 2^(-n/2000) |T_n| and |n! U_n - Z_n| ≤ 2^(-n/1800) |T_n|. Not in Lean: the range from 1/100 to 0.12 for d = 2, for d = 4 and for isomorphism classes; the exponent 0.36 n in Theorem 3; the orders that are not regular three-layer orders; actions with five or more terms in an explicit range. The physical coupling b = 4 in d = 2 is not covered by any of the theorems.
The formal proofs have the same plan as the proof in the paper. Those for the range 1/100 have cruder estimates. The one for the link action in the range 0.12 has many of the same constants, but some lemmas have another proof, and the parts that are needed only for d = 2 and d = 4 do not occur in it. None of them is a check of the proof in the paper. The formal proof for isomorphism classes also takes another route than the paper.

| Statement (K ≤ 4, all unit weights) | Lean name |
|---|---|
| \|Z_n - T_n(e^(ib))\| ≤ 2^(-n/700) \|T_n(e^(ib))\| for all n ≥ n₀, all real b within 1/100 of 2πℤ and all w₁, w₂, w₃ of modulus 1 | `IntervalAction.all_weights` |
| no zeros; the limit of log₂\|Z_n\|/n² | `IntervalAction.all_weights_ne_zero`, `all_weights_limit` |
| the actions for d = 2 and d = 4 | `IntervalAction.d2_d4`, `d2_limit`, `d4_limit` |

| Statement (isomorphism classes, same n, b, w) | Lean name |
|---|---|
| \|n! U_n - T_n\| ≤ 2^(-n/2000) \|T_n\| and \|n! U_n - Z_n\| ≤ 2^(-n/1800) \|T_n\| | `OrderClasses.classes` |
| U_n ≠ 0; the limit of log₂\|U_n\|/n² | `OrderClasses.classes_ne_zero`, `classes_limit` |
| link action, d = 2, d = 4 | `OrderClasses.classes_actions`, `classes_actions_limit` |
| n! U is the sum over labelled orders with the weight \|Aut\| | `OrderClasses.classTotal_aut` |

| Statement (link action) | Lean name |
|---|---|
| \|Z_n(b) - T_n(e^(ib))\| ≤ 2^(-n/1000) \|T_n(e^(ib))\| for all n ≥ n₀ and all real b within 3/25 = 0.12 of 2πℤ | `LinkPhase12.link_action_phase` |
| the limit of log₂\|Z_n(b)\|/n², and Z_n(b) ≠ 0, T_n(e^(ib)) ≠ 0 for n ≥ n₀, for these b | `LinkPhase12.link_action_limit`, `link_action_ne_zero` |
| \|Z_n(b) - T_n(e^(ib))\| ≤ 2^(-n/400) \|T_n(e^(ib))\| for all n ≥ n₀ and all real b within 1/100 of 2πℤ | `LinkPhase.link_action_phase` |
| log₂\|Z_n(b)\|/n² tends to (1/4) log₂\|1+e^(ib)\| for b within 1/100 of 2πℤ | `LinkPhase.link_action_limit` |
| Z_n(b) ≠ 0 for these b and n ≥ n₀ | `LinkPhase.link_action_ne_zero` |

The definitions are in `lean/QGCRStatements.lean`, `lean/QGCEStatements.lean`, `lean/QGCDStatements.lean` and `lean/QGCUStatements.lean`, from Mathlib only.

The inequality of Theorem 2, for every action S = Σ_{j<K} c_j N_j, and the growth rate are proved in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms (folder `lean`; [public build](https://github.com/arhancanli/quantavane-causal-set-near-zero-coupling/actions/workflows/lean.yml) from the sources, with a replay through Lean's kernel).

| Statement | Lean name |
|---|---|
| for every K there is δ > 0 with \|Z_n(z,w) - T_n(z)\| ≤ 2^(-n/10000) \|T_n(z)\| for all large n, all complex z with \|z - 1\| ≤ δ and all w_j on the unit circle with \|w_j - 1\| ≤ δ | `QGCW.mainK_c` |
| the same for every action with real coefficients and real b, \|b\| ≤ b₀ | `QGCW.act_main` |
| the limit of log₂\|Z(b)\|/n² is (1/4) log₂\|1+e^(ib)\|: link action, d = 2, d = 4, every action | `QGCW.limit_link`, `limit_d2`, `limit_d4`, `limit_act` |
| the size of T_n and of Z(b) up to constants | `QGCW.T_theta`, `QGCW.size_act` |
| Z_n(z,w) has no zero there | `QGCW.no_zerosK` |

The number n₀ is not explicit in any of the formal theorems; δ and b₀ are not explicit in Theorem 2. Not in Lean: Theorem 1 beyond 1/100, except for the link action; Theorem 3 beyond 1/100; the exponent 0.36 n in Theorem 3; the statement on orders that are not regular three-layer orders. The definitions are `orders`, `Nj` in `lean/QGCausDefs.lean`, `T` in `lean/QGCWT.lean`, and `Zw`, `Zact` in `lean/QGCKThm.lean`.

## What a reader should check
The proofs of Theorems 1 and 3 are the parts to read with most care, because Lean has not checked these proofs. The formal proofs are other proofs, also the one for the link action in the full range and those for isomorphism classes. Their estimates for large n cannot be tested by computation. All 73 inequalities between the constants of Theorem 1 are listed in a table in the paper and are proved by a program with interval arithmetic; a second program derives the constants in another way. Theorem 3 uses the same constants, one more number and 7 more inequalities, in a second table.
The container theorem says: for every η > 0 and large n there are at most 2^(ηn²) graphs with fewer than ηn³ triangles that contain all triangle-free graphs on n points (Balogh, Morris and Samotij; in this form it goes back to Erdős, Frankl and Rödl). It is proved in Lean 4 in the repository of the upper bound (`QGCF.weak_container`).

## Programs
Details and running times are in `programs/README.txt`. The [public checks](https://github.com/arhancanli/quantavane-causal-set-near-zero-coupling/actions/workflows/checks.yml) run all of them.

| Program | What it does |
|---|---|
| `explicit_range_constants.py` | Theorem 1: proves the inequalities (C1) to (C38) with interval arithmetic (needs `mpmath`) |
| `explicit_range_constants_2.py` | Theorem 1: derives the constants a second time by another method |
| `explicit_range_lemmas.py` | Theorem 1: tests of exact statements on small cases, with controls (needs `numpy`) |
| `isomorphism_classes_constants.py` | Theorem 3: proves the inequalities (A1) to (A7) with interval arithmetic, and checks the numbers at b = 0 (needs `mpmath`) |
| `isomorphism_classes_burnside.cpp` | Theorem 3: the formula n! U = sum over permutations, for all orders with n ≤ 6 |
| `isomorphism_classes_expansion.cpp` | Theorem 3: the same sums by another enumeration, and exact statements of the expansion on small cases, with a control |
| `check_constants.py` | version 1.2: the table of constants and the 90 inequalities between them |
| `check_main_term.py` | the three-layer sum, its zeros, and the numbers for small n |
| `check_lemmas.py` | version 1.2: exact tests of the structural lemmas and of the expansion on small cases |

Apart from the inequalities between constants the proofs do not depend on the programs.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
