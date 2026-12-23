import QGCWComb

/-! # Entropy by tangent lines

`Tri y A B`: `0 < y <= 1`, `1 + y <= 2^A`, `1/y <= 2^B`. Then a set with `T` elements has at most `2^(A T + B e)` subsets with at most `e` elements.
So `Φ(t, d) = t (1 - H(d/t)) >= (1 - A) t - B d` with rational `A`, `B`: linear in `t` and `d`, no entropy function, no monotonicity lemma.
The numbers come from `table12.py` (tangent point `y = u/v` near `r/(1-r)`, `r = d/t`); each is one inequality between powers of integers. -/

set_option exponentiation.threshold 4000

namespace QGCR
open Finset
noncomputable section

structure Tri (y A B : ℝ) : Prop where
  y0 : 0 < y
  y1 : y ≤ 1
  hA : 1 + y ≤ (2 : ℝ) ^ A
  hB : y⁻¹ ≤ (2 : ℝ) ^ B
  B0 : 0 ≤ B

theorem frac_le {a b p q : ℕ} (hb : 0 < b) (hq : 0 < q) (h : a ^ q ≤ 2 ^ p * b ^ q) : (a : ℝ) / b ≤ (2 : ℝ) ^ ((p : ℝ) / q) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine le_of_pow_le_pow_left₀ hq.ne' (by positivity) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / q)) q, ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hq'.ne', Real.rpow_natCast, div_pow,
    div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem Tri.mk' {u v p q p' q' : ℕ} (hu : 0 < u) (huv : u ≤ v) (hq : 0 < q) (hq' : 0 < q') (h1 : Nat.ble ((v + u) ^ q) (2 ^ p * v ^ q) = true)
    (h2 : Nat.ble (v ^ q') (2 ^ p' * u ^ q') = true) : Tri ((u : ℝ) / v) ((p : ℝ) / q) ((p' : ℝ) / q') := by
  have hv : 0 < v := hu.trans_le huv
  have u0 : (0 : ℝ) < u := by exact_mod_cast hu
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  refine ⟨by positivity, (div_le_one v0).2 (by exact_mod_cast huv), ?_, ?_, by positivity⟩
  · have := frac_le hv hq (Nat.le_of_ble_eq_true h1)
    push_cast at this
    rwa [add_div, div_self v0.ne'] at this
  · rw [inv_div]; exact frac_le hu hq' (Nat.le_of_ble_eq_true h2)

/-- Number of small subsets, linear exponent. -/
theorem small_lin {α : Type*} [DecidableEq α] {y A B e : ℝ} (h : Tri y A B) (Q : Finset α) {d : ℕ} (hd : (d : ℝ) ≤ e) :
    ((Q.powerset.filter fun S => S.card ≤ d).card : ℝ) ≤ (2 : ℝ) ^ (A * Q.card + B * e) := by
  refine (QGCW.small_sets Q d h.y0 h.y1).trans ?_
  have y2 := inv_pos.2 h.y0
  calc y⁻¹ ^ d * (1 + y) ^ Q.card ≤ ((2 : ℝ) ^ B) ^ d * ((2 : ℝ) ^ A) ^ Q.card :=
        mul_le_mul (pow_le_pow_left₀ y2.le h.hB d) (pow_le_pow_left₀ (by linarith [h.y0]) h.hA _) (pow_nonneg (by linarith [h.y0]) _) (by positivity)
    _ = (2 : ℝ) ^ (B * d + A * Q.card) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left hd h.B0])

/-- The same as a cost: the block bound that `add_cost` needs, `c = (1 - A) t - B e` for every `t <= |Q|`. -/
theorem small_cost {α : Type*} [DecidableEq α] {y A B e t : ℝ} (h : Tri y A B) (hA1 : A ≤ 1) (Q : Finset α) {d : ℕ} (hd : (d : ℝ) ≤ e) (ht : t ≤ Q.card) :
    ((Q.powerset.filter fun S => S.card ≤ d).card : ℝ) ≤ (2 : ℝ) ^ ((Q.card : ℝ) - ((1 - A) * t - B * e)) := by
  refine (small_lin h Q hd).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.2 hA1)]

theorem c5 : Tri (2 / 9) (9 / 31) (50 / 23) := by
  exact_mod_cast Tri.mk' (u := 2) (v := 9) (p := 9) (q := 31) (p' := 50) (q' := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c6 : Tri (1 / 4) (10 / 31) (387 / 193) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 4) (p := 10) (q := 31) (p' := 387) (q' := 193) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c13_1 : Tri (1 / 5) (5 / 19) (72 / 31) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 5) (p := 5) (q := 19) (p' := 72) (q' := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c13_2 : Tri (1 / 5) (5 / 19) (72 / 31) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 5) (p := 5) (q := 19) (p' := 72) (q' := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c13_3 : Tri (1 / 26) (1 / 18) (19 / 4) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 26) (p := 1) (q := 18) (p' := 19) (q' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c13_5 : Tri (1 / 3) (22 / 53) (46 / 29) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 3) (p := 22) (q := 53) (p' := 46) (q' := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c20_2 : Tri (2 / 5) (17 / 35) (41 / 31) := by
  exact_mod_cast Tri.mk' (u := 2) (v := 5) (p := 17) (q := 35) (p' := 41) (q' := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c20_3 : Tri (1 / 9) (2 / 13) (35 / 11) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 9) (p := 2) (q := 13) (p' := 35) (q' := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c21_1 : Tri (3 / 8) (17 / 37) (75 / 53) := by
  exact_mod_cast Tri.mk' (u := 3) (v := 8) (p := 17) (q := 37) (p' := 75) (q' := 53) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c22_1 : Tri (4 / 11) (30 / 67) (54 / 37) := by
  exact_mod_cast Tri.mk' (u := 4) (v := 11) (p := 30) (q := 67) (p' := 54) (q' := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem c28 : Tri (4 / 13) (173 / 447) (250 / 147) := by
  exact_mod_cast Tri.mk' (u := 4) (v := 13) (p := 173) (q := 447) (p' := 250) (q' := 147) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl

end
end QGCR
#print axioms QGCR.small_cost
#print axioms QGCR.c28
