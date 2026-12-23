import QGCWLevSum

/-! # Step S2, numbers (no graphs)

`δ = 10^-6`, `ζ = 10^-7`, `κ = 10^-15`, `d = n/100`. Every factor is bounded by a power of 2 with a real exponent; the
exponents are compared in units of `L = k n` and `n²`. -/

namespace QGCW
open Finset Filter
open scoped Classical
noncomputable section

/-! ## Powers of 2 with real exponents -/

theorem pw {b e E : ℝ} {N : ℕ} (h0 : 0 ≤ b) (h : b ≤ (2 : ℝ) ^ e) (hE : e * N ≤ E) : b ^ N ≤ (2 : ℝ) ^ E := by
  refine (pow_le_pow_left₀ h0 h N).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE

theorem pwl {b e E : ℝ} {N : ℕ} (h : (2 : ℝ) ^ e ≤ b) (hE : E ≤ e * N) : (2 : ℝ) ^ E ≤ b ^ N := by
  refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h N)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE

theorem mm {x y a b : ℝ} (hx : x ≤ (2 : ℝ) ^ a) (hy : y ≤ (2 : ℝ) ^ b) (h0 : 0 ≤ y) : x * y ≤ (2 : ℝ) ^ (a + b) := by
  rw [Real.rpow_add (by norm_num)]
  exact mul_le_mul hx hy h0 (Real.rpow_nonneg (by norm_num) _)

theorem mml {x y a b : ℝ} (hx : (2 : ℝ) ^ a ≤ x) (hy : (2 : ℝ) ^ b ≤ y) : (2 : ℝ) ^ (a + b) ≤ x * y := by
  rw [Real.rpow_add (by norm_num)]
  exact mul_le_mul hx hy (Real.rpow_nonneg (by norm_num) _) ((Real.rpow_nonneg (by norm_num) _).trans hx)

theorem two_one : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
theorem half_neg : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
theorem quarter_neg : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
  rw [Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num

theorem one_add_le {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ (2 : ℝ) ^ (2 * x) := by
  have h1 : Real.exp x ≤ (2 : ℝ) ^ (2 * x) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.2
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    nlinarith
  linarith [Real.add_one_le_exp x]

theorem seventeen : (17 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 / 10 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (show (10 : ℕ) ≠ 0 by norm_num) (Real.rpow_nonneg (by norm_num) _) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 10 : ℝ)), ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `C n ≤ 2^(ε n)` for large `n`. -/
theorem lin_exp (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ≤ (2 : ℝ) ^ (ε * n) := by
  have hr : |(2 : ℝ) ^ (-ε)| < 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with n hn
  have e : ((2 : ℝ) ^ (-ε)) ^ n * (2 : ℝ) ^ (ε * n) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
      show -ε * (n : ℝ) + ε * n = 0 by ring, Real.rpow_zero]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (ε * n) := Real.rpow_pos_of_pos (by norm_num) _
  calc C * (n : ℝ) = C * ((n : ℝ) ^ 1 * ((2 : ℝ) ^ (-ε)) ^ n) * (2 : ℝ) ^ (ε * n) := by
        rw [pow_one, mul_assoc C, mul_assoc (n : ℝ), e, mul_one]
    _ ≤ 1 * (2 : ℝ) ^ (ε * n) := mul_le_mul_of_nonneg_right hn.le hp.le
    _ = _ := one_mul _

/-- Three terms, each at most a quarter of the bound. -/
theorem comb {A B C1 C2 D R a b c1 c2 d : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (C10 : 0 ≤ C1) (C20 : 0 ≤ C2) (D0 : 0 ≤ D)
    (hA : A ≤ (2 : ℝ) ^ a) (hB : B ≤ (2 : ℝ) ^ b) (hC1 : C1 ≤ (2 : ℝ) ^ c1) (hC2 : C2 ≤ (2 : ℝ) ^ c2) (hD : D ≤ (2 : ℝ) ^ d)
    (h1 : a + b + c1 ≤ R - 2) (h2 : a + b + c2 ≤ R - 2) (h3 : a + d ≤ R - 2) :
    A * (B * (C1 + C2) + D) ≤ (2 : ℝ) ^ R := by
  have mono : ∀ {x : ℝ}, x ≤ R - 2 → (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (R - 2) := fun h =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have g1 := (mm (mm hA hB B0) hC1 C10).trans (mono h1)
  have g2 := (mm (mm hA hB B0) hC2 C20).trans (mono h2)
  have g3 := (mm hA hD D0).trans (mono h3)
  have g4 : (2 : ℝ) ^ R = 4 * (2 : ℝ) ^ (R - 2) := by
    rw [show R = (R - 2) + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast (by norm_num)]
    push_cast; ring_nf
  have g5 : (0 : ℝ) ≤ (2 : ℝ) ^ (R - 2) := Real.rpow_nonneg (by norm_num) _
  rw [g4]
  calc A * (B * (C1 + C2) + D) = A * B * C1 + A * B * C2 + A * D := by ring
    _ ≤ _ := by linarith

/-! ## The constants -/

/-- `σ = 2^(4·10^-5 n)`: the count of the few non-standard neighbours of one element. -/
def sgS (n : ℕ) : ℝ := (2 : ℝ) ^ ((4 / 10 ^ 5 : ℝ) * n)
/-- `β = 2^(-1/4000)`: gain per exposed element and per `n`. -/
def btS : ℝ := (2 : ℝ) ^ (-(1 / 4000 : ℝ))

theorem btS_pos : 0 < btS := Real.rpow_pos_of_pos (by norm_num) _
theorem sgS_pos (n : ℕ) : 0 < sgS n := Real.rpow_pos_of_pos (by norm_num) _

theorem lam_le : (1 + 1 / 10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ (2 / 10 ^ 6 : ℝ) :=
  (one_add_le (by norm_num)).trans (le_of_eq (by congr 1; norm_num))

theorem q_low {q : ℝ} (hq : 1 ≤ q) (h : 2 ≤ (1 + 1 / 10 ^ 6) * q) : (2 : ℝ) ^ (1 - 2 / 10 ^ 6 : ℝ) ≤ q := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ (2 / 10 ^ 6 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_le_iff₀ hp]
  have := mul_le_mul_of_nonneg_right lam_le (show (0 : ℝ) ≤ q by linarith)
  linarith

theorem d_real (n : ℕ) : (n : ℝ) / 100 - 1 ≤ ((n / 100 : ℕ) : ℝ) ∧ ((n / 100 : ℕ) : ℝ) ≤ n / 100 := by
  have h1 : n ≤ 100 * (n / 100) + 100 := by omega
  have h2 : 100 * (n / 100) ≤ n := by omega
  have h1' : (n : ℝ) ≤ 100 * ((n / 100 : ℕ) : ℝ) + 100 := by exact_mod_cast h1
  have h2' : 100 * ((n / 100 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
  constructor <;> linarith

/-- Balanced level maps: the bound of `block_nine`. -/
theorem num_bal : ∀ᶠ n : ℕ in atTop, ∀ (k x0 a μ m : ℕ) (q : ℝ), 1 ≤ k → (k : ℝ) ≤ 1 / 10 ^ 15 * n → x0 ≤ k →
    k ≤ 9 * a → μ ≤ n → 1 / 10 ^ 7 * (n : ℝ) ≤ m → 1 ≤ q → 2 ≤ (1 + 1 / 10 ^ 6) * q →
    (2 : ℝ) ^ x0 * (1 + 1 / 10 ^ 6) ^ (2 * k * n) * ((1 + 1 / 10 ^ 6) ^ (4 * k * n) *
      (2 ^ (k * k) * (12 * (n : ℝ)) ^ k * ((2 ^ μ * sgS n) ^ k * ((1 / 2 : ℝ) ^ (n / 100 - k)) ^ ((a + 2) / 3)) +
        4 * ((2 : ℝ) ^ (n - k)) ^ 2 * (1 / 2) ^ (m * m) * 2 ^ (2 * k * n)) + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n)) ≤
      q ^ (μ * k) * btS ^ (n * k) := by
  filter_upwards [lin_exp 12 (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num), eventually_ge_atTop (10 ^ 18)]
    with n h12 hn k x0 a μ m q hk1 hk hx0 ha hμ hm hq hωq
  have hn' : (10 : ℝ) ^ 18 ≤ n := by exact_mod_cast hn
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hx0' : (x0 : ℝ) ≤ k := by exact_mod_cast hx0
  have hμ' : (μ : ℝ) ≤ n := by exact_mod_cast hμ
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = k * n := ⟨_, rfl⟩
  have f1 : (k : ℝ) * 10 ^ 18 ≤ L := by rw [hL]; exact mul_le_mul_of_nonneg_left hn' hk0
  have f2 : (k : ℝ) * k ≤ 1 / 10 ^ 15 * L := by rw [hL]; nlinarith [mul_le_mul_of_nonneg_left hk hk0]
  have f3 : (μ : ℝ) * k ≤ L := by rw [hL, mul_comm (k : ℝ)]; exact mul_le_mul_of_nonneg_right hμ' hk0
  have f3' : 0 ≤ (μ : ℝ) * k := by positivity
  have f4 : L ≤ 1 / 10 ^ 15 * ((n : ℝ) * n) := by rw [hL]; nlinarith [mul_le_mul_of_nonneg_right hk hn0]
  have f5 : 1 / 10 ^ 14 * ((n : ℝ) * n) ≤ (m : ℝ) * m := by
    have := mul_le_mul hm hm (by positivity) (by positivity); nlinarith
  have f6 : (n : ℝ) * 10 ^ 18 ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hn' hn0
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = n / 100 - k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (a + 2) / 3 := ⟨_, rfl⟩
  have f7 : L / 2700 - (k : ℝ) / 27 - (k : ℝ) * k / 27 ≤ (u : ℝ) * v := by
    have g1 : (n : ℝ) / 100 - 1 - k ≤ u := by
      have : n / 100 ≤ u + k := by omega
      have h' : ((n / 100 : ℕ) : ℝ) ≤ u + k := by exact_mod_cast this
      linarith [(d_real n).1]
    have g2 : (k : ℝ) / 27 ≤ v := by
      have : k ≤ 27 * v := by omega
      have h' : (k : ℝ) ≤ 27 * v := by exact_mod_cast this
      linarith
    have := mul_le_mul g1 g2 (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) this
    rw [hL]; ring
  rw [← hu, ← hv]
  have hql := q_low hq hωq
  have hq0 : 0 < q := by linarith
  have hqi : 1 / q ≤ (2 : ℝ) ^ (-(1 - 2 / 10 ^ 6) : ℝ) := by
    rw [Real.rpow_neg (by norm_num), one_div]; exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hql
  have hA : (2 : ℝ) ^ x0 * (1 + 1 / 10 ^ 6) ^ (2 * k * n) ≤ (2 : ℝ) ^ ((k : ℝ) + 4 / 10 ^ 6 * L) :=
    mm (pw (by norm_num) two_one.le (by linarith)) (pw (by norm_num) lam_le (le_of_eq (by rw [hL]; push_cast; ring))) (by positivity)
  have hB : (1 + 1 / 10 ^ 6 : ℝ) ^ (4 * k * n) ≤ (2 : ℝ) ^ (8 / 10 ^ 6 * L) :=
    pw (by norm_num) lam_le (le_of_eq (by rw [hL]; push_cast; ring))
  have h2kn : (2 : ℝ) ^ (2 * k * n) ≤ (2 : ℝ) ^ (2 * L) :=
    pw (by norm_num) two_one.le (le_of_eq (by rw [hL]; push_cast; ring))
  have hC1 : 2 ^ (k * k) * (12 * (n : ℝ)) ^ k * ((2 ^ μ * sgS n) ^ k * ((1 / 2 : ℝ) ^ u) ^ v) ≤
      (2 : ℝ) ^ ((k : ℝ) * k + 1 / 10 ^ 6 * L + (((μ : ℝ) * k + 4 / 10 ^ 5 * L) + -(L / 2700 - (k : ℝ) / 27 - (k : ℝ) * k / 27))) := by
    refine mm (mm (pw (by norm_num) two_one.le (le_of_eq (by push_cast; ring)))
      (pw (by positivity) h12 (le_of_eq (by rw [hL]; ring))) (by positivity)) (mm ?_ ?_ (by positivity))
      (mul_nonneg (pow_nonneg (mul_nonneg (by positivity) (sgS_pos n).le) _) (by positivity))
    · refine pw (mul_nonneg (by positivity) (sgS_pos n).le)
        (mm (a := (μ : ℝ)) (pw (by norm_num) two_one.le (by linarith)) (le_refl (sgS n)) (sgS_pos n).le) (le_of_eq (by rw [hL]; ring))
    · rw [← pow_mul]
      exact pw (by norm_num) half_neg.le (by push_cast; linarith)
  have hC2 : 4 * ((2 : ℝ) ^ (n - k)) ^ 2 * (1 / 2) ^ (m * m) * 2 ^ (2 * k * n) ≤
      (2 : ℝ) ^ (2 + 2 * (n : ℝ) + -((m : ℝ) * m) + 2 * L) := by
    refine mm (mm (mm ?_ ?_ (by positivity)) (pw (by norm_num) half_neg.le (le_of_eq (by push_cast; ring))) (by positivity)) h2kn (by positivity)
    · refine le_of_eq ?_
      rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
    · rw [← pow_mul]
      refine pw (by norm_num) two_one.le ?_
      have : (n - k) * 2 ≤ 2 * n := by omega
      have h' : (((n - k) * 2 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast this
      linarith
  have hD : (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n) ≤ (2 : ℝ) ^ (-(1 - 2 / 10 ^ 6) * (4 * L) + 2 * L) :=
    mm (pw (by positivity) hqi (le_of_eq (by rw [hL]; push_cast; ring))) h2kn (by positivity)
  have hR : (2 : ℝ) ^ ((1 - 2 / 10 ^ 6) * ((μ : ℝ) * k) + -(1 / 4000) * L) ≤ q ^ (μ * k) * btS ^ (n * k) :=
    mml (pwl hql (le_of_eq (by push_cast; ring))) (pwl (le_refl btS) (le_of_eq (by rw [hL]; push_cast; ring)))
  refine (comb (by positivity) (by positivity) ?_ (by positivity) (by positivity) hA hB hC1 hC2 hD ?_ ?_ ?_).trans hR
  · exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (mul_nonneg (by positivity) (sgS_pos n).le) _) (by positivity))
  · linarith
  · linarith
  · linarith

/-- Unbalanced level maps. -/
theorem num_unbal : ∀ᶠ n : ℕ in atTop, ∀ (k x0 m E : ℕ) (q : ℝ), 1 ≤ k → (k : ℝ) ≤ 1 / 10 ^ 15 * n → x0 ≤ k →
    1 / 10 ^ 7 * (n : ℝ) ≤ m → E + m * m ≤ n ^ 2 / 4 → 1 ≤ q → 2 ≤ (1 + 1 / 10 ^ 6) * q →
    (2 : ℝ) ^ x0 * (1 + 1 / 10 ^ 6) ^ (2 * k * n) * ((q / 2) ^ E * (1 + 1 / 10 ^ 6) ^ (4 * k * n) *
      (2 ^ E * 2 ^ (2 * k * n)) + q ^ E * (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n)) ≤
      q ^ (n ^ 2 / 4) * btS ^ (n * k) * (1 / 4) ^ n := by
  filter_upwards [eventually_ge_atTop (10 ^ 18)] with n hn k x0 m E q hk1 hk hx0 hm hE hq hωq
  have hn' : (10 : ℝ) ^ 18 ≤ n := by exact_mod_cast hn
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hx0' : (x0 : ℝ) ≤ k := by exact_mod_cast hx0
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = k * n := ⟨_, rfl⟩
  have f1 : (k : ℝ) * 10 ^ 18 ≤ L := by rw [hL]; exact mul_le_mul_of_nonneg_left hn' hk0
  have f4 : L ≤ 1 / 10 ^ 15 * ((n : ℝ) * n) := by rw [hL]; nlinarith [mul_le_mul_of_nonneg_right hk hn0]
  have f5 : 1 / 10 ^ 14 * ((n : ℝ) * n) ≤ (m : ℝ) * m := by
    have := mul_le_mul hm hm (by positivity) (by positivity); nlinarith
  have f6 : (n : ℝ) * 10 ^ 18 ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hn' hn0
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hql := q_low hq hωq
  have hq0 : 0 < q := by linarith
  have hA : (2 : ℝ) ^ x0 * (1 + 1 / 10 ^ 6) ^ (2 * k * n) ≤ (2 : ℝ) ^ ((k : ℝ) + 4 / 10 ^ 6 * L) :=
    mm (pw (by norm_num) two_one.le (by linarith)) (pw (by norm_num) lam_le (le_of_eq (by rw [hL]; push_cast; ring))) (by positivity)
  have hB : (1 + 1 / 10 ^ 6 : ℝ) ^ (4 * k * n) ≤ (2 : ℝ) ^ (8 / 10 ^ 6 * L) :=
    pw (by norm_num) lam_le (le_of_eq (by rw [hL]; push_cast; ring))
  have h2kn : (2 : ℝ) ^ (2 * k * n) ≤ (2 : ℝ) ^ (2 * L) :=
    pw (by norm_num) two_one.le (le_of_eq (by rw [hL]; push_cast; ring))
  have hD : (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n) ≤ (2 : ℝ) ^ (2 * L) := by
    refine le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ?_)) h2kn
    rw [div_le_one hq0]; exact hq
  have hR : (2 : ℝ) ^ ((1 - 2 / 10 ^ 6) * ((m : ℝ) * m) + (-(1 / 4000) * L + -2 * n)) ≤ q ^ (m * m) * (btS ^ (n * k) * (1 / 4) ^ n) :=
    mml (pwl hql (le_of_eq (by push_cast; ring))) (mml (pwl (le_refl btS) (le_of_eq (by rw [hL]; push_cast; ring)))
      (pwl quarter_neg.symm.le le_rfl))
  have h1 : (2 : ℝ) ^ x0 * (1 + 1 / 10 ^ 6) ^ (2 * k * n) * ((1 + 1 / 10 ^ 6) ^ (4 * k * n) *
      (2 ^ (2 * k * n) + 2 ^ (2 * k * n)) + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n)) ≤ q ^ (m * m) * (btS ^ (n * k) * (1 / 4) ^ n) := by
    refine (comb (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hA hB h2kn h2kn hD ?_ ?_ ?_).trans hR
    all_goals linarith
  have h2 : q ^ E * q ^ (m * m) ≤ q ^ (n ^ 2 / 4) := by rw [← pow_add]; exact pow_le_pow_right₀ hq hE
  have h3 : (q / 2) ^ E * 2 ^ E = q ^ E := by rw [← mul_pow]; congr 1; ring
  have hb : 0 ≤ btS ^ (n * k) * (1 / 4 : ℝ) ^ n := mul_nonneg (pow_nonneg btS_pos.le _) (by positivity)
  calc _ = q ^ E * ((2 : ℝ) ^ x0 * (1 + 1 / 10 ^ 6) ^ (2 * k * n) * ((1 + 1 / 10 ^ 6) ^ (4 * k * n) *
        2 ^ (2 * k * n) + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n))) := by rw [← h3]; ring
    _ ≤ q ^ E * ((2 : ℝ) ^ x0 * (1 + 1 / 10 ^ 6) ^ (2 * k * n) * ((1 + 1 / 10 ^ 6) ^ (4 * k * n) *
      (2 ^ (2 * k * n) + 2 ^ (2 * k * n)) + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n))) := by
        have : (0 : ℝ) ≤ 2 ^ (2 * k * n) := by positivity
        gcongr
        linarith
    _ ≤ q ^ E * (q ^ (m * m) * (btS ^ (n * k) * (1 / 4) ^ n)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (q ^ E * q ^ (m * m)) * (btS ^ (n * k) * (1 / 4) ^ n) := by ring
    _ ≤ q ^ (n ^ 2 / 4) * (btS ^ (n * k) * (1 / 4) ^ n) := mul_le_mul_of_nonneg_right h2 hb
    _ = _ := by ring

/-- The two conditions of `nine` on `σ` and on low rows. -/
theorem num_sig : ∀ᶠ n : ℕ in atTop, ∀ (k T μ m : ℕ), T + k = n → (k : ℝ) ≤ 1 / 10 ^ 15 * n → T ≤ 2 * μ →
    (m : ℝ) ≤ 1 / 10 ^ 7 * n + 1 →
    ((1 / 10 ^ 7 : ℝ)⁻¹ ^ (8 * m) * (1 + 1 / 10 ^ 7) ^ T) ^ 2 ≤ sgS n ∧
    ((16 : ℝ) ^ (n / 100) * (17 / 16) ^ T) ^ 2 ≤ 2 ^ μ * sgS n * (1 / 2) ^ (n / 100 - k) := by
  filter_upwards [eventually_ge_atTop (10 ^ 10)] with n hn k T μ m hT hk hμ hm
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have hT' : (T : ℝ) + k = n := by exact_mod_cast hT
  have hμ' : (T : ℝ) ≤ 2 * μ := by exact_mod_cast hμ
  have hk0 : (0 : ℝ) ≤ k := by positivity
  constructor
  · have h1 : (1 / 10 ^ 7 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (24 : ℝ) := by
      rw [show (2 : ℝ) ^ (24 : ℝ) = 2 ^ (24 : ℕ) by exact_mod_cast Real.rpow_natCast 2 24]; norm_num
    have h2 : (1 + 1 / 10 ^ 7 : ℝ) ≤ (2 : ℝ) ^ (2 / 10 ^ 7 : ℝ) :=
      (one_add_le (by norm_num)).trans (le_of_eq (by congr 1; norm_num))
    refine pw (by positivity) (mm (pw (E := 24 * (8 * (m : ℝ))) (by positivity) h1 (le_of_eq (by push_cast; ring)))
      (pw (E := 2 / 10 ^ 7 * (T : ℝ)) (by positivity) h2 le_rfl) (by positivity)) ?_
    push_cast; linarith
  · have h1 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by
      rw [show (2 : ℝ) ^ (4 : ℝ) = 2 ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast 2 4]; norm_num
    have hd := d_real n
    have hu : (((n / 100 - k : ℕ)) : ℝ) ≤ n / 100 := (Nat.cast_le.2 (Nat.sub_le _ _)).trans hd.2
    refine (pw (E := (μ : ℝ) + 4 / 10 ^ 5 * n + -(n / 100)) (by positivity)
      (mm (pw (E := 4 * ((n / 100 : ℕ) : ℝ)) (by positivity) h1 le_rfl)
        (pw (E := 1 / 10 * (T : ℝ)) (by positivity) seventeen le_rfl) (by positivity)) ?_).trans
      (mml (mml (pwl two_one.symm.le (by linarith)) (le_refl (sgS n))) (pwl half_neg.symm.le ?_))
    · push_cast; linarith [hd.2]
    · linarith

/-- The sum over the exposed sets against the main term. -/
theorem num_end : ∀ᶠ n : ℕ in atTop, ∀ (q : ℝ), 0 ≤ q →
    (((1 + 4 * btS ^ n) ^ n) ^ 3 - 1) * (57 * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) ≤
      (2 : ℝ) ^ (-((n : ℝ) / 5000)) * (3 / 4 * (q ^ (n ^ 2 / 4) * ((n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2)))) := by
  have h100 : ∀ᶠ n : ℕ in atTop, 100 * (n : ℝ) ≤ (2 : ℝ) ^ (1 / 80000 * (n : ℝ)) := lin_exp 100 (by norm_num)
  filter_upwards [h100, eventually_ge_atTop 1] with n h1 hn q hq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (2 : ℝ) ^ (-((n : ℝ) / 5000)) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (2 : ℝ) ^ (1 / 80000 * (n : ℝ)) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hg1 : g ≤ 1 := by rw [hg]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hb : btS ^ n * (p * p * (p * p)) = g := by
    unfold btS
    rw [hp, hg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [← hp] at h1
  have hb0 : 0 < btS ^ n := pow_pos btS_pos n
  have h1' : 1 ≤ p := by linarith
  have h2 : (100 * (n : ℝ)) * (100 * n) ≤ p * p := mul_le_mul h1 h1 (by positivity) hp0.le
  have hpp : 1 ≤ p * p := by nlinarith
  have h3 : btS ^ n * ((100 * (n : ℝ)) * (100 * n)) ≤ g := by
    rw [← hb]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) hb0.le
    nlinarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 3 * n * (4 * btS ^ n) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyn : 10000 * (n * y) ≤ 12 * g := by rw [hy]; nlinarith
  have hy1 : y ≤ 1 := by nlinarith
  have h4 : ((1 + 4 * btS ^ n) ^ n) ^ 3 - 1 ≤ 2 * y := by
    have e1 : ((1 + 4 * btS ^ n) ^ n) ^ 3 ≤ Real.exp y := by
      have : 1 + 4 * btS ^ n ≤ Real.exp (4 * btS ^ n) := by linarith [Real.add_one_le_exp (4 * btS ^ n)]
      rw [← pow_mul]
      refine (pow_le_pow_left₀ (by positivity) this _).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul, hy]; congr 1; push_cast; ring
    have e2 := Real.abs_exp_sub_one_le (x := y) (by rwa [abs_of_nonneg hy0])
    rw [abs_of_nonneg hy0] at e2
    linarith [le_abs_self (Real.exp y - 1)]
  have h5 := choose_mid n
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (n.choose (n / 2) : ℝ) := ⟨_, rfl⟩
  rw [← hC] at h5 ⊢
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  rw [← hB, ← hg]
  have h6 : 2 * y * (57 * 2 ^ n) ≤ g * (3 / 4 * C) := by
    calc 2 * y * (57 * 2 ^ n) ≤ 2 * y * (57 * ((n + 1) * C)) := by gcongr
      _ ≤ 2 * y * (57 * ((2 * n) * C)) := by gcongr; linarith
      _ = 228 * (n * y) * C := by ring
      _ ≤ (3 / 4 * g) * C := mul_le_mul_of_nonneg_right (by linarith) hC0
      _ = _ := by ring
  calc _ ≤ 2 * y * (57 * 2 ^ n * B) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (2 * y * (57 * 2 ^ n)) * B := by ring
    _ ≤ g * (3 / 4 * C) * B := mul_le_mul_of_nonneg_right h6 hB0
    _ = _ := by rw [hB]; ring

end
end QGCW
#print axioms QGCW.num_bal
#print axioms QGCW.num_unbal
#print axioms QGCW.num_sig
#print axioms QGCW.num_end
