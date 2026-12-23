Programs for "Three-layer orders dominate the causal set path sum near zero coupling" (Arhan Canli, Quantavane)
https://github.com/arhancanli/quantavane-causal-set-near-zero-coupling

Python 3.9 or newer, nothing else to install. Run everything inside this folder. Times are for one core of a laptop.
Each program stops with an error if a check fails; otherwise its last line is ALL CHECKS PASSED.
The programs test finitely many cases. The theorem is about large n and cannot be seen at any n that can be computed; the proofs are in the paper.

1. python3 check_constants.py                   less than 1 second
   The table of constants in Section 3 and the 90 inequalities between constants that the proof uses, each with the place where it is used.
   Also the range that the proof gives: b_0 = 3.0e-28 for the link action, 1.9e-29 in d = 4, discreteness length 3.4e-15 Planck lengths.

2. python3 check_main_term.py                   10 seconds
   The three-layer sum T_n(z). Its definition as a sum over maps (n <= 7); T_n(1) against the sum of Kleitman and Rothschild for n = 10, 20, 40, 80, 120;
   the constant in the asymptotic formula at n = 1000 and 1001; no zeros with |z-1| < 0.9 for 2 <= n <= 60 (floating point); the zeros of the limit;
   the four-level sum of Lemma 17; Lemma 16; the ratios Z_n/T_n of Section 1.
   Its input link_polynomials.txt has the lines: n, number of links, number of labelled orders on n points with this number of links, for 2 <= n <= 11.
   The table comes from the program enumerate_orders.c in https://github.com/arhancanli/quantavane-causal-set-lower-bound . For n <= 5 it is computed again here.
   The numbers of all orders for n = 12..18 are quoted (sequence A001035 of the OEIS) and tested by 75 congruences modulo primes.

3. python3 check_lemmas.py                      15 to 30 seconds
   Exact tests of Lemmas 5, 6, 10, 11, 12, 13 and of formula (6) on small cases, with small thresholds in place of n/100.
   Not tested: case (6) in the proof of Lemma 13, which needs quasi-randomness, and all estimates for large n.
