# Three-layer orders dominate the causal set path sum near zero coupling

**Arhan Canli** (Quantavane). Preprint, version 1.2, 23 December 2026: [`paper/main.pdf`](paper/main.pdf). The theorem is proved in Lean 4 for the link action and for d = 2 and d = 4, with a range that is not explicit there. Not peer reviewed.

In causal set theory spacetime is a finite partial order, and quantum gravity is a sum Z(b) over all of them, weighted by exp(i b S) with the Benincasa-Dowker-Glaser action S. Here S is scaled so that b is the phase per link.
Almost all partial orders have three layers and do not look like a spacetime. Do the phases remove them from the sum?

**Scope first.** This is an existence theorem. It shows that there is a neighbourhood of zero coupling in which three-layer orders dominate the sum. The proof gives only an extremely small one: |b| up to 3·10⁻²⁸ for the link action.
In four dimensions, where b = (4/√6)(ℓ/ℓ_p)², this means a discreteness length ℓ below about 3·10⁻¹⁵ Planck lengths (and equally small neighbourhoods of the points b = 2πk, where the phases repeat).
The theorem says nothing about couplings of physical interest: apart from these tiny neighbourhoods, nothing for b of order one, nothing for ℓ near the Planck length, nothing for the couplings at which layered causal sets are known to be suppressed.

**Theorem.** For the link action, for d = 2 and for d = 4 there is b₀ > 0 such that for *every* real b with |b| ≤ b₀ the sum over all partial orders on n labelled points equals the explicit three-layer sum

T_n = Σ_m C(n,m) 2^(n-m) (1+e^(ib))^(m(n-m))

up to a relative error 2^(-cn), for all large n.

**What follows, for these b**
- The limit h(b) of log₂|Z(b)|/n² exists and is (1/4) log₂|1+e^(ib)|. There are no exceptional couplings near b = 0. An [earlier paper](https://github.com/arhancanli/quantavane-causal-set-lower-bound) had this only in the mean and left a small set of exceptional couplings open.
- The orders that are not regular three-layer orders add up to at most 2^(-cn)|Z(b)|, although there are many more than |Z(b)| of them if b ≠ 0.
- The sum is large, not small, and orders that look like a spacetime do not dominate it.
- As a function of a complex weight per link the sum has no zero near 1.

**Not covered:** the smeared actions, naturally labelled orders, isomorphism classes (unlabelled causal sets).

**Not visible at small n.** At b = 0 the ratio of the exact number of orders to T_n is 0.30, 0.79, 2.79, 11.3, 46, 177, 602, 1744 for n = 4, 6, ..., 18. It tends to 1, but it still grows at n = 18.

**Earlier work.** At b = 0 the theorem is that of Kleitman and Rothschild (1975) with another error term. A shorter proof is due to Brightwell, Prömel and Steger (1996); we could not open that paper and do not know whether the exponentially small error at b = 0 is new.
Loomis and Carlip (1709.00064), Mathur, Singh and Surya (2009.07623) and Carlip, Carlip and Surya (2209.00327, 2311.18238) studied parts of the sum. For the whole sum there is an [upper bound](https://github.com/arhancanli/quantavane-causal-set-sum) and the lower bound for most small b in the paper mentioned above.
If you know an earlier result of this kind, please open an issue and it will be credited.

## The idea
One may not take absolute values of n²/4 links, because the loss is exponential in n². One may do so for the links at k exceptional elements: the loss is then 2^(O(b) kn), and k exceptional elements are rarer by a factor 2^(-ckn).
So the sum is written exactly, by inclusion and exclusion, as a signed sum over sets of exceptional elements, in such a way that all other links stay free bits. The coupling has to be small compared with the constant c and with the constants of a counting argument, and these are very small.

## Checked by Lean
The inequality of the theorem, for every action S = Σ_{j<K} c_j N_j, and the growth rate are proved in Lean 4 with Mathlib, with nothing assumed and only the three standard axioms (folder `lean`; [public build](https://github.com/arhancanli/quantavane-causal-set-near-zero-coupling/actions/workflows/lean.yml) from the sources, with a replay through Lean's kernel).

| Statement | Lean name |
|---|---|
| for every K there is δ > 0 with \|Z_n(z,w) - T_n(z)\| ≤ 2^(-n/10000) \|T_n(z)\| for all large n, all complex z with \|z - 1\| ≤ δ and all w_j on the unit circle with \|w_j - 1\| ≤ δ | `QGCW.mainK_c` |
| the same for every action with real coefficients and real b, \|b\| ≤ b₀ | `QGCW.act_main` |
| the limit of log₂\|Z(b)\|/n² is (1/4) log₂\|1+e^(ib)\|: link action, d = 2, d = 4, every action | `QGCW.limit_link`, `limit_d2`, `limit_d4`, `limit_act` |
| the size of T_n and of Z(b) up to constants | `QGCW.T_theta`, `QGCW.size_act` |
| Z_n(z,w) has no zero there | `QGCW.no_zerosK` |

The numbers δ, b₀ and n₀ are not explicit in Lean: the ranges given above rest on the proof by hand. Not in Lean: the statement on orders that are not regular three-layer orders. The definitions are `orders`, `Nj` in `lean/QGCausDefs.lean`, `T` in `lean/QGCWT.lean`, and `Zw`, `Zact` in `lean/QGCKThm.lean`.

## What a reader should check
The proof is written out in full, with a table of all constants. One theorem is used without proof: for every η > 0 and large n there are at most 2^(ηn²) graphs with fewer than ηn³ triangles that contain all triangle-free graphs on n points (Balogh, Morris and Samotij; in this form it goes back to Erdős, Frankl and Rödl).
It is proved in Lean 4 in the repository of the upper bound (`QGCF.weak_container`). The estimates for large n (Sections 5 and 9 of the paper) cannot be tested by computation. Lean has checked them. The size of the range in b is not checked by Lean and is the part to read with most care.

## Programs
`programs/` contains tests of the exact lemmas on small cases, the numbers for the three-layer sum, and a check of all constants, in Python; see `programs/README.txt`. The proofs do not depend on them.

## Use of AI
AI tools were used for assistance in all parts of this work: finding and writing the proof, the programs, the literature search, the internal checks and the text. The author takes responsibility for the content.
Nobody outside the project has checked it yet.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
