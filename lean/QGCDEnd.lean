import QGCDCore
import QGCWxRest
import QGCK1

/-! # Range |b| <= 1/100, step 9a: few diagrams against the main term; the limit from the main estimate -/

namespace QGCD
open Finset Filter QGCF QGCW
open scoped Classical Topology
noncomputable section

theorem phase_facts {b : ℝ} (hb : |b| ≤ 1 / 100) : ‖Complex.exp (b * Complex.I)‖ = 1 ∧ ‖Complex.exp (b * Complex.I) - 1‖ ≤ 1 / 100 ∧
    2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + Complex.exp (b * Complex.I)‖ := by
  have hb2 : b ^ 2 ≤ 1 / 10 ^ 4 := by
    have := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2; norm_num at this ⊢; linarith
  have hc := Real.one_sub_sq_div_two_le_cos (x := b)
  have hs := Real.sin_sq_add_cos_sq b
  have e1 : ‖Complex.exp (b * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos b := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    nlinarith
  have e2 : ‖1 + Complex.exp (b * Complex.I)‖ ^ 2 = 2 + 2 * Real.cos b := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    nlinarith
  refine ⟨Complex.norm_exp_ofReal_mul_I b, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [e1]; norm_num; linarith
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [e2]; norm_num; linarith

/-- `T` is at least `2^((1/4 - 4.55e-6) n² - 2)`. -/
theorem T_low2 {b : ℝ} (hb : |b| ≤ 1 / 100) (n : ℕ) :
    (2 : ℝ) ^ ((1 / 4 - 455 / 10 ^ 8) * (n : ℝ) ^ 2 - 2) ≤ ‖T n (Complex.exp (b * Complex.I))‖ := by
  obtain ⟨-, h1, h2⟩ := phase_facts hb
  refine le_trans ?_ (T_lower h1)
  have hy : (2 : ℝ) ^ (1 - 182 / 10 ^ 7 : ℝ) ≤ 2 * (1 - 12501 / 10 ^ 9) := by
    have g1 : 1 + 182 / 10 ^ 7 * Real.log 2 ≤ (2 : ℝ) ^ (182 / 10 ^ 7 : ℝ) := by
      rw [Real.rpow_def_of_pos two_pos]
      have := Real.add_one_le_exp (Real.log 2 * (182 / 10 ^ 7)); linarith
    have g2 := Real.log_two_gt_d9
    rw [Real.rpow_sub two_pos, Real.rpow_one, div_le_iff₀ (by positivity)]
    have g3 : (1 : ℝ) + 1261 / 10 ^ 8 ≤ (2 : ℝ) ^ (182 / 10 ^ 7 : ℝ) := by
      refine le_trans ?_ g1
      norm_num at g2 ⊢; linarith
    nlinarith
  have hq := hy.trans h2
  have h3 : ((2 : ℝ) ^ (1 - 182 / 10 ^ 7 : ℝ)) ^ (n ^ 2 / 4) ≤ ‖1 + Complex.exp (b * Complex.I)‖ ^ (n ^ 2 / 4) :=
    pow_le_pow_left₀ (by positivity) hq _
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le] at h3
  have h4 : (1 : ℝ) ≤ (n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2) := by
    have : 1 ≤ n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self _ _)
    have : (1 : ℝ) ≤ n.choose (n / 2) := by exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ one_le_two)
  have h5 : (n : ℝ) ^ 2 / 4 - 1 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
    have : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 4 := by omega
    have : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast this
    linarith
  calc (2 : ℝ) ^ ((1 / 4 - 455 / 10 ^ 8) * (n : ℝ) ^ 2 - 2)
      ≤ (2 : ℝ) ^ ((1 - 182 / 10 ^ 7) * ((n ^ 2 / 4 : ℕ) : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    _ = 1 / 2 * (2 : ℝ) ^ ((1 - 182 / 10 ^ 7) * ((n ^ 2 / 4 : ℕ) : ℝ)) := by rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
    _ ≤ 3 / 4 * (‖1 + Complex.exp (b * Complex.I)‖ ^ (n ^ 2 / 4) * 1) := by
        rw [mul_one]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 - 182 / 10 ^ 7) * ((n ^ 2 / 4 : ℕ) : ℝ)) := by positivity
        linarith
    _ ≤ _ := by gcongr

/-- **Few diagrams do not matter**: a sum over at most `2^((1/4 - 4.65e-6) n²)` diagrams with coefficients up to `2^(5n)`. -/
theorem few_vs_T : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 1 / 100 → ∀ (F : Finset (Rel n)) (a : Rel n → ℂ), (∀ H ∈ F, ‖a H‖ ≤ 2 ^ (5 * n)) →
    (F.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) →
    ‖∑ H ∈ F, a H * Complex.exp (b * Complex.I) ^ H.card‖ ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [ev_quad (9 / 10 ^ 8) 5 (by norm_num)] with n hn b hb F a ha hF
  obtain ⟨h0, -, -⟩ := phase_facts hb
  have h1 : ‖∑ H ∈ F, a H * Complex.exp (b * Complex.I) ^ H.card‖ ≤ F.card * 2 ^ (5 * n) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun H hH => ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
    rw [norm_mul, norm_pow, h0, one_pow, mul_one]; exact ha H hH
  have h2 := T_low2 hb n
  calc _ ≤ (F.card : ℝ) * 2 ^ (5 * n) := h1
    _ ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) * 2 ^ (5 * n) := mul_le_mul_of_nonneg_right hF (by positivity)
    _ = (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2 + 5 * n) := by
        rw [← Real.rpow_natCast 2 (5 * n), ← Real.rpow_add two_pos]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2) + ((1 / 4 - 455 / 10 ^ 8) * (n : ℝ) ^ 2 - 2)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * (2 : ℝ) ^ ((1 / 4 - 455 / 10 ^ 8) * (n : ℝ) ^ 2 - 2) := Real.rpow_add two_pos _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The last term of `QGCW.Z_total` (diagrams without a core or with two different ones) is negligible. -/
theorem exc_restD : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 1 / 100 →
    ‖∑ H ∈ (diags n).filter (fun H => ¬ Good (3 * n / 25) (n / 1000) H),
      (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi (3 * n / 25) (n / 1000) X t H : ℂ)) * Complex.exp (b * Complex.I) ^ H.card‖ ≤
      (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [few_vs_T, exc_few, eventually_ge_atTop 1] with n h1 h2 hn b hb
  exact h1 b hb _ (fun H => 1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi (3 * n / 25) (n / 1000) X t H : ℂ))
    (fun H _ => coef_le hn _ _ H) h2

/-- The limit follows from the main estimate. -/
theorem limit_of_main (h : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 1 / 100 →
      ‖Z n (Complex.exp (b * Complex.I)) - T n (Complex.exp (b * Complex.I))‖ ≤
        (2 : ℝ) ^ (-((n : ℝ) / 400)) * ‖T n (Complex.exp (b * Complex.I))‖) (b : ℝ) (hb : |b| ≤ 1 / 100) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖Z n (Complex.exp (b * Complex.I))‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (b * Complex.I)‖)) := by
  refine limit_of (F := fun n => Z n (Complex.exp (b * Complex.I))) (phase_facts hb).2.1 (c := 1 / 400) (by norm_num) ?_
  filter_upwards [h] with n hn
  refine (hn b hb).trans (le_of_eq ?_)
  congr 2; ring

end
end QGCD
#print axioms QGCD.few_vs_T
#print axioms QGCD.exc_restD
#print axioms QGCD.limit_of_main
