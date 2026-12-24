Programs for "Three-layer orders dominate the causal set path sum near zero coupling" (Arhan Canli, Quantavane), version 2.1
https://github.com/arhancanli/quantavane-causal-set-near-zero-coupling

Python 3.9 or newer. The programs 1 and 4 also need the package mpmath, program 3 numpy (python3 -m pip install mpmath numpy).
The programs 5 and 6 need a C++ compiler (C++17, g++ or clang++).
Run everything inside this folder. Times are for one core of a laptop.
Each program stops with an error if a check fails; otherwise its last line is RESULT ALL CHECKS PASSED.
./run_and_check.sh COMMAND runs a program and fails unless this line is in the output and no check failed.
Apart from the inequalities between constants the programs test finitely many cases. The theorems are about very large n and cannot
be seen at any n that can be computed; the proofs are in the paper.

THEOREM 1 (link action, d = 2, d = 4; every real b within 0.12 of a multiple of 2 pi)

1. python3 explicit_range_constants.py          1 second
   Proves the 73 inequalities (C1) to (C38) of the table in the paper with interval arithmetic.

2. python3 explicit_range_constants_2.py        a few seconds
   Derives the constants a second time, in the order of the proof, without interval arithmetic and without the entropy function
   (logarithms of binomial sums with 10^7 elements, floating-point arithmetic). It prints the final gain for several b and K. It also
   tries b = 0.121, 0.1225 and 0.125, where the same parameters must not work.

3. python3 explicit_range_lemmas.py             less than 1 minute
   Tests of exact statements in the proof on small cases, with controls: wrong neighbours, the index of an element, blocks, and the
   patterns on a cycle.

THEOREM 3 (isomorphism classes; same actions and same b)

4. python3 isomorphism_classes_constants.py     less than 1 second
   Proves the 7 inequalities (A1) to (A7) of the second table in the paper with interval arithmetic. Also the numbers in the
   remark on b = 0, from the numbers of orders for n <= 16 (sequences A000112 and A001035 of the OEIS).

5. c++ -O2 -std=c++17 isomorphism_classes_burnside.cpp -o burnside.out && ./burnside.out          about 1 second
   All orders with n <= 6. n! times the sum over isomorphism classes is the sum over all permutations of the sums over the orders that
   are fixed by the permutation, for the d = 4 action at b = 0.12 and for two random choices of the weights.

6. c++ -O2 -std=c++17 isomorphism_classes_expansion.cpp -o expansion.out && ./expansion.out       about 1 second
   For 10 cycle types with n = 5 and 6 the diagrams that are fixed by a permutation, listed in another way; same numbers and sums as in
   program 5. For the 6 types with at least two fixed points: exact statements of the expansion with cores that avoid the moved points, with small thresholds. Control: with cores that
   may contain moved points the sum over the free links is not full. Not tested: the further steps of the expansion (partners, elements
   with few links, poor pairs), and all estimates for large n.

VERSION 1.2 (Theorem 2: every number of terms, complex weights). The numbers of sections, lemmas and formulas in these programs and
below are those of version 1.2 of the paper, commit 7e3362e of this repository.

7. python3 check_constants.py                   less than 1 second
   The table of constants in Section 3 and the 90 inequalities between constants that the proof of version 1.2 uses.
   Also the range that this proof gives: b_0 = 3.0e-28 for the link action, 1.9e-29 in d = 4.

8. python3 check_main_term.py                   10 seconds
   The three-layer sum T_n(z). Its definition as a sum over maps (n <= 7); T_n(1) against the sum of Kleitman and Rothschild for n = 10, 20, 40, 80, 120;
   the constant in the asymptotic formula at n = 1000 and 1001; no zeros with |z-1| < 0.9 for 2 <= n <= 60 (floating point); the zeros of the limit;
   the four-level sum of Lemma 17; Lemma 16; the ratios Z_n/T_n of Section 1.
   Its input link_polynomials.txt has the lines: n, number of links, number of labelled orders on n points with this number of links, for 2 <= n <= 11.
   The table comes from the program enumerate_orders.c in https://github.com/arhancanli/quantavane-causal-set-lower-bound . For n <= 5 it is computed again here.
   The numbers of all orders for n = 12..18 are quoted (sequence A001035 of the OEIS) and tested by 75 congruences modulo primes.
   The number for n = 22 is quoted (R. Ayala, arXiv:2612.23733) and tested by 6 congruences.

9. python3 check_lemmas.py                      15 to 30 seconds
   Exact tests of Lemmas 5, 6, 10, 11, 12, 13 and of formula (6) on small cases, with small thresholds in place of n/100. The same
   structural lemmas, the expansion and the classification of pairs are used in the proof of Theorem 1.
   Not tested: case (6) in the proof of Lemma 13, which needs quasi-randomness, and all estimates for large n.
