import QGCRTn
import QGCWxRest

/-! # Range |b| <= 3/25: main term against `T`, few diagrams against `T` -/

namespace QGCR
open Finset Filter QGCF QGCW
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem M_T_bound12 (hn : 23 ≤ n) {z : ℂ} (h1 : 199 / 100 ≤ ‖1 + z‖) (h2 : ‖1 + z‖ ≤ 201 / 100) :
    ‖M n z - T n z‖ ≤ 2 ^ n * (‖1 + z‖ ^ (n ^ 2 / 4) * ((2 * n + 18) * (1386 / 1000) ^ n)) := by
  have hq : 0 < ‖1 + z‖ := by linarith
  rw [M_sub_T (by omega)]
  have h3 : ∀ P ∈ (univ : Finset (Finset (Fin n))), ‖∑ L ∈ P.powerset, ∑ K ∈ Pᶜ.powerset,
      (if L.Nonempty ∧ K.Nonempty then (1 + z) ^ (Es (enc P L K) univ).card else 0) - (1 + z) ^ (P.card * Pᶜ.card)‖ ≤
      ‖1 + z‖ ^ (n ^ 2 / 4) * ((2 * n + 18) * (1386 / 1000) ^ n) := by
    intro P _
    refine le_trans ?_ (side_bound hn h1 h2 P)
    refine (norm_sub_le _ _).trans ?_
    rw [mul_add, mul_one, norm_pow, mul_sum]
    refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun L hL => ?_)) le_rfl
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun K hK => ?_)
    split_ifs with h
    · have h4 := card_Es_enc (mem_powerset.1 hL) (mem_powerset.1 hK)
      rw [norm_pow, ← h4, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
    · simp
  refine (norm_sum_le _ _).trans ((sum_le_sum h3).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl

/-- **Lemma "Tn", second half**, for `|b| <= 3/25`. -/
theorem M_near12 : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 3 / 25 →
    ‖M n (Complex.exp (b * Complex.I)) - T n (Complex.exp (b * Complex.I))‖ ≤ (99 / 100) ^ n * ‖T n (Complex.exp (b * Complex.I))‖ := by
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (show |(1386 / 1399 : ℝ)| < 1 by rw [abs_of_pos] <;> norm_num)).const_mul (54 : ℝ)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), eventually_ge_atTop 23] with n hl hn b hb
  obtain ⟨f1, f2, f3⟩ := q_facts hb
  have hT := T_lower12 (n := n) hb
  refine (M_T_bound12 hn (by rw [f1]; linarith) (by rw [f1]; linarith)).trans ?_
  have hC := choose_mid n
  have hn' : (23 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : (1414 / 1000 : ℝ) ^ n ≤ 2 ^ (n - n / 2) := by
    refine le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by norm_num) (by positivity) ?_
    rw [← pow_mul, ← pow_mul, mul_comm n 2, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (show ((1414 / 1000 : ℝ) ^ 2) ≤ 2 by norm_num) n).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hr : (0 : ℝ) < (99 / 100) ^ n := by positivity
  have hY : 4 / 3 * ((2 * n + 18) * (n + 1)) * (1386 / 1000 : ℝ) ^ n ≤ (99 / 100) ^ n * (1414 / 1000) ^ n := by
    have e1 : (1386 / 1000 : ℝ) ^ n = (1386 / 1399) ^ n * (1399 / 1000) ^ n := by rw [← mul_pow]; norm_num
    have e2 : (1399 / 1000 : ℝ) ^ n ≤ (99 / 100) ^ n * (1414 / 1000) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have e3 : 4 / 3 * ((2 * (n : ℝ) + 18) * (n + 1)) ≤ 54 * n ^ 2 := by nlinarith
    have e4 : (0 : ℝ) < (1386 / 1399) ^ n := by positivity
    have e5 : (0 : ℝ) < (1399 / 1000) ^ n := by positivity
    refine le_trans ?_ e2
    rw [e1, ← mul_assoc]
    have e6 : 4 / 3 * ((2 * (n : ℝ) + 18) * (n + 1)) * (1386 / 1399) ^ n ≤ 1 := by
      have := mul_le_mul_of_nonneg_right e3 e4.le
      linarith
    nlinarith
  unfold Wm at hT
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖1 + Complex.exp (b * Complex.I)‖ ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← hQ] at hT ⊢
  have hc0 : (0 : ℝ) ≤ n.choose (n / 2) := Nat.cast_nonneg _
  have hW : 0 ≤ Q * ((2 * n + 18) * (1386 / 1000 : ℝ) ^ n) := by positivity
  have hT' : 3 / 4 * (Q * (n.choose (n / 2) * 2 ^ (n - n / 2))) ≤ ‖T n (Complex.exp (b * Complex.I))‖ := by
    refine le_trans ?_ hT
    have : (0 : ℝ) ≤ n.choose (n / 2) * 2 ^ (n - n / 2) * Q := by positivity
    linarith
  calc (2 : ℝ) ^ n * (Q * ((2 * n + 18) * (1386 / 1000) ^ n))
      ≤ ((n + 1) * n.choose (n / 2)) * (Q * ((2 * n + 18) * (1386 / 1000) ^ n)) := mul_le_mul_of_nonneg_right hC hW
    _ = 3 / 4 * (Q * n.choose (n / 2)) * (4 / 3 * ((2 * n + 18) * (n + 1)) * (1386 / 1000 : ℝ) ^ n) := by ring
    _ ≤ 3 / 4 * (Q * n.choose (n / 2)) * ((99 / 100) ^ n * (1414 / 1000) ^ n) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ ≤ 3 / 4 * (Q * n.choose (n / 2)) * ((99 / 100) ^ n * 2 ^ (n - n / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hr.le) (by positivity)
    _ = (99 / 100) ^ n * (3 / 4 * (Q * (n.choose (n / 2) * 2 ^ (n - n / 2)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT' hr.le

/-! ## few against `T` -/

theorem two_sub_le {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (h : 2 ≤ q * (1 + 69314718 / 10 ^ 8 * a + (69314718 / 10 ^ 8 * a) ^ 2 / 2)) : (2 : ℝ) ^ (1 - a) ≤ q := by
  have g : 1 + 69314718 / 10 ^ 8 * a + (69314718 / 10 ^ 8 * a) ^ 2 / 2 ≤ (2 : ℝ) ^ a := by
    have h1 := Real.log_two_gt_d9
    have h2 : 69314718 / 10 ^ 8 * a ≤ Real.log 2 * a := mul_le_mul_of_nonneg_right (by norm_num at h1 ⊢; linarith) ha
    have h3 := Real.quadratic_le_exp_of_nonneg (x := 69314718 / 10 ^ 8 * a) (by positivity)
    rw [Real.rpow_def_of_pos two_pos]
    exact h3.trans (Real.exp_le_exp.2 h2)
  rw [Real.rpow_sub two_pos, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left g hq)

/-- `L/4 <= 6.4985e-4` for `|b| <= 3/25`. -/
theorem q_low12 {b : ℝ} (hb : |b| ≤ 3 / 25) : (2 : ℝ) ^ (1 - 4 * (64985 / 10 ^ 8) : ℝ) ≤ ‖1 + Complex.exp (b * Complex.I)‖ := by
  obtain ⟨f1, f2, -⟩ := q_facts hb
  refine (two_sub_le (q := 2 * (9982 / 10000)) (by norm_num) (by norm_num) (by norm_num)).trans (by rw [f1]; exact f2)

/-- `L/4 <= 9.5e-6` for `|b| <= 7/500`. -/
theorem q_low_small {b : ℝ} (hb : |b| ≤ 7 / 500) : (2 : ℝ) ^ (1 - 4 * (950 / 10 ^ 8) : ℝ) ≤ ‖1 + Complex.exp (b * Complex.I)‖ := by
  obtain ⟨f1, -, -⟩ := q_facts (hb.trans (by norm_num))
  have h := Real.one_sub_sq_div_two_le_cos (x := b / 2)
  have h2 : b ^ 2 ≤ (7 / 500) ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  norm_num at h2
  refine (two_sub_le (q := 2 * (1 - 245 / 10 ^ 7)) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  rw [f1]; norm_num; linarith

theorem T_low_gen {b l : ℝ} (hb : |b| ≤ 3 / 25) (l0 : 0 ≤ l) (l1 : l ≤ 1 / 4) (h : (2 : ℝ) ^ (1 - 4 * l) ≤ ‖1 + Complex.exp (b * Complex.I)‖) (n : ℕ) :
    (2 : ℝ) ^ ((1 / 4 - l) * (n : ℝ) ^ 2 - 2) ≤ ‖T n (Complex.exp (b * Complex.I))‖ := by
  refine le_trans ?_ (T_lower12 hb)
  have h3 : ((2 : ℝ) ^ (1 - 4 * l)) ^ (n ^ 2 / 4) ≤ ‖1 + Complex.exp (b * Complex.I)‖ ^ (n ^ 2 / 4) := pow_le_pow_left₀ (by positivity) h _
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le] at h3
  have h4 : (1 : ℝ) ≤ (n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2) := by
    have : 1 ≤ n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self _ _)
    have : (1 : ℝ) ≤ n.choose (n / 2) := by exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ one_le_two)
  have h5 : (n : ℝ) ^ 2 / 4 - 1 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
    have : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 4 := by omega
    have : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast this
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 - 4 * l by linarith)
  unfold Wm
  calc (2 : ℝ) ^ ((1 / 4 - l) * (n : ℝ) ^ 2 - 2)
      ≤ (2 : ℝ) ^ ((1 - 4 * l) * ((n ^ 2 / 4 : ℕ) : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 1 / 2 * (2 : ℝ) ^ ((1 - 4 * l) * ((n ^ 2 / 4 : ℕ) : ℝ)) := by rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
    _ ≤ 99 / 100 * (1 * ‖1 + Complex.exp (b * Complex.I)‖ ^ (n ^ 2 / 4)) := by
        rw [one_mul]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 - 4 * l) * ((n ^ 2 / 4 : ℕ) : ℝ)) := by positivity
        linarith
    _ ≤ _ := by gcongr

/-- **Few diagrams do not matter**, `l`: bound for `L/4`, `f`: exponent of "few". -/
theorem few_vs_gen {l f e β : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1 / 4) (he : 0 < e) (hf : l + 2 * e ≤ f) (hβ : β ≤ 3 / 25)
    (h : ∀ b : ℝ, |b| ≤ β → (2 : ℝ) ^ (1 - 4 * l) ≤ ‖1 + Complex.exp (b * Complex.I)‖) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ β → ∀ (F : Finset (Rel n)) (a : Rel n → ℂ), (∀ H ∈ F, ‖a H‖ ≤ 2 ^ (5 * n)) →
    (F.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - f) * (n : ℝ) ^ 2) →
    ‖∑ H ∈ F, a H * Complex.exp (b * Complex.I) ^ H.card‖ ≤ (2 : ℝ) ^ (-(e * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [ev_quad e 5 he] with n hn b hb F a ha hF
  have h1 : ‖∑ H ∈ F, a H * Complex.exp (b * Complex.I) ^ H.card‖ ≤ F.card * 2 ^ (5 * n) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun H hH => ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
    rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]; exact ha H hH
  have h2 := T_low_gen (hb.trans hβ) l0 l1 (h b hb) n
  have h3 := mul_le_mul_of_nonneg_right hf (show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity)
  calc _ ≤ (F.card : ℝ) * 2 ^ (5 * n) := h1
    _ ≤ (2 : ℝ) ^ ((1 / 4 - f) * (n : ℝ) ^ 2) * 2 ^ (5 * n) := mul_le_mul_of_nonneg_right hF (by positivity)
    _ = (2 : ℝ) ^ ((1 / 4 - f) * (n : ℝ) ^ 2 + 5 * n) := by
        rw [← Real.rpow_natCast 2 (5 * n), ← Real.rpow_add two_pos]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ (-(e * (n : ℝ) ^ 2) + ((1 / 4 - l) * (n : ℝ) ^ 2 - 2)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = (2 : ℝ) ^ (-(e * (n : ℝ) ^ 2)) * (2 : ℝ) ^ ((1 / 4 - l) * (n : ℝ) ^ 2 - 2) := Real.rpow_add two_pos _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Numbers for `|b| <= 3/25`. -/
theorem few_vs_T12 : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 3 / 25 → ∀ (F : Finset (Rel n)) (a : Rel n → ℂ), (∀ H ∈ F, ‖a H‖ ≤ 2 ^ (5 * n)) →
    (F.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) →
    ‖∑ H ∈ F, a H * Complex.exp (b * Complex.I) ^ H.card‖ ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ :=
  few_vs_gen (l := 64985 / 10 ^ 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl fun _ hb => q_low12 hb

/-- Numbers for `|b| <= 7/500`. -/
theorem few_vs_T_small : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 7 / 500 → ∀ (F : Finset (Rel n)) (a : Rel n → ℂ), (∀ H ∈ F, ‖a H‖ ≤ 2 ^ (5 * n)) →
    (F.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 960 / 10 ^ 8) * (n : ℝ) ^ 2) →
    ‖∑ H ∈ F, a H * Complex.exp (b * Complex.I) ^ H.card‖ ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ :=
  few_vs_gen (l := 950 / 10 ^ 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun _ hb => q_low_small hb

end
end QGCR
#print axioms QGCR.M_near12
#print axioms QGCR.few_vs_T12
#print axioms QGCR.few_vs_T_small
