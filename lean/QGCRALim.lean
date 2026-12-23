import QGCRTn

/-! # From a relative error to the limit, range `|b| <= 3/25` -/

namespace QGCR
open Finset Filter Topology QGCW
noncomputable section

set_option maxHeartbeats 1000000 in
/-- From a relative error to the limit of `n^-2 log2 |F_n|`, for `|b| <= 3/25` (used for every `K`). -/
theorem limit_of12 {F : ℕ → ℂ} {b : ℝ} (hb : |b| ≤ 3 / 25) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, ‖F n - T n (Complex.exp (b * Complex.I))‖ ≤ (2 : ℝ) ^ (-(c * (n : ℝ))) * ‖T n (Complex.exp (b * Complex.I))‖) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖F n‖ / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (b * Complex.I)‖)) := by
  obtain ⟨q1, q2, q3⟩ := q_facts hb
  have hT1' := fun n : ℕ => T_lower12 (n := n) hb
  have hT2' := fun n : ℕ => T_upper12 (n := n) hb
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (b * Complex.I) := ⟨_, rfl⟩
  rw [← hz] at q1 h hT1' hT2' ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hq] at q1 hT1' hT2' ⊢
  have q0 : 0 < q := by rw [q1]; linarith
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (|Real.logb 2 q| + 9)))
  filter_upwards [h, eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / c)] with n h1 hn hnc
  have hT1 := hT1' n
  have hT2 := hT2' n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcn : 1 ≤ c * n := by rw [div_le_iff₀ hc] at hnc; linarith
  have e1 : (2 : ℝ) ^ (-(c * (n : ℝ))) ≤ 1 / 2 := by
    rw [half_neg]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e2 := h1.trans (mul_le_mul_of_nonneg_right e1 (norm_nonneg _))
  have b1 : ‖F n‖ ≤ 2 * ‖T n z‖ := by
    have := norm_add_le (F n - T n z) (T n z)
    rw [sub_add_cancel] at this; linarith [norm_nonneg (T n z)]
  have b2 : ‖T n z‖ ≤ 2 * ‖F n‖ := by
    have := norm_sub_le (F n) (F n - T n z)
    rw [sub_sub_cancel] at this; linarith
  unfold Wm at hT1 hT2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2) := ⟨_, rfl⟩
  have P1 : 1 ≤ P := by
    rw [hP]
    have a1 : 1 ≤ n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self _ _)
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast a1) (one_le_pow₀ (by norm_num))
  have P2 : P ≤ (2 : ℝ) ^ (2 * (n : ℝ)) := by
    have a1 : (n.choose (n / 2) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n (n / 2)
    have a2 : (2 : ℝ) ^ (n - n / 2) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have a3 : (2 : ℝ) ^ (2 * (n : ℝ)) = 2 ^ n * 2 ^ n := by
      rw [two_mul, Real.rpow_add (by norm_num), Real.rpow_natCast]
    rw [hP, a3]; exact mul_le_mul a1 a2 (by positivity) (by positivity)
  rw [← hP] at hT1 hT2
  obtain ⟨N, hN⟩ : ∃ N, N = n ^ 2 / 4 := ⟨_, rfl⟩
  rw [← hN] at hT1 hT2
  have qN : 0 < q ^ N := pow_pos q0 _
  have l1 : (2 : ℝ) ^ (-2 : ℝ) * q ^ N ≤ ‖F n‖ := by
    have := mul_le_mul_of_nonneg_right P1 qN.le
    rw [← quarter_neg]; linarith
  have l2 : ‖F n‖ ≤ (2 : ℝ) ^ (7 + 2 * (n : ℝ)) * q ^ N := by
    have a1 : (2 : ℝ) ^ (7 + 2 * (n : ℝ)) = 128 * (2 : ℝ) ^ (2 * (n : ℝ)) := by
      rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (7 : ℝ) = 2 ^ (7 : ℕ) by exact_mod_cast Real.rpow_natCast 2 7]; norm_num
    have a2 : P * q ^ N ≤ (2 : ℝ) ^ (2 * (n : ℝ)) * q ^ N := mul_le_mul_of_nonneg_right P2 qN.le
    have a3 : 0 ≤ P * q ^ N := mul_nonneg (by linarith) qN.le
    rw [a1, mul_assoc]; linarith
  have g0 : 0 < (2 : ℝ) ^ (-2 : ℝ) * q ^ N := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) qN
  have g1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) g0 l1
  have g2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (g0.trans_le l1) l2
  rw [lg q0] at g1 g2
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 q := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.logb 2 ‖F n‖ := ⟨_, rfl⟩
  rw [← hL] at g1 g2 ⊢
  rw [← hl] at g1 g2 ⊢
  exact lim_num hn' hN g1 g2

end
end QGCR
#print axioms QGCR.limit_of12
