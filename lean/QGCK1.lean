import QGCWsMain
import Mathlib.Data.Nat.Choose.Central

/-! # Corollaries for the link action: size of `T n z`, limit of `n^-2 log |Z|` -/

namespace QGCW
open Finset Filter Topology
noncomputable section

theorem cb_both (m : ℕ) : 16 ^ m ≤ (4 * m + 1) * m.centralBinom ^ 2 ∧ (2 * m + 1) * m.centralBinom ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have h := Nat.succ_mul_centralBinom_succ m
    obtain ⟨C, hC⟩ : ∃ C, C = m.centralBinom := ⟨_, rfl⟩
    obtain ⟨C', hC'⟩ : ∃ C, C = (m + 1).centralBinom := ⟨_, rfl⟩
    rw [← hC] at h h1 h2
    rw [← hC'] at h ⊢
    have e : (m + 1) ^ 2 * C' ^ 2 = 4 * (2 * m + 1) ^ 2 * C ^ 2 := by rw [← mul_pow, h]; ring
    have hp : 0 < (m + 1) ^ 2 := by positivity
    constructor
    · refine le_of_mul_le_mul_left ?_ hp
      calc (m + 1) ^ 2 * 16 ^ (m + 1) = 16 * (m + 1) ^ 2 * 16 ^ m := by ring
        _ ≤ 16 * (m + 1) ^ 2 * ((4 * m + 1) * C ^ 2) := Nat.mul_le_mul_left _ h1
        _ = (16 * (m + 1) ^ 2 * (4 * m + 1)) * C ^ 2 := by ring
        _ ≤ ((4 * (m + 1) + 1) * (4 * (2 * m + 1) ^ 2)) * C ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (4 * (m + 1) + 1) * ((m + 1) ^ 2 * C' ^ 2) := by rw [e]; ring
        _ = _ := by ring
    · refine le_of_mul_le_mul_left ?_ hp
      calc (m + 1) ^ 2 * ((2 * (m + 1) + 1) * C' ^ 2) = (2 * (m + 1) + 1) * ((m + 1) ^ 2 * C' ^ 2) := by ring
        _ = ((2 * (m + 1) + 1) * (4 * (2 * m + 1))) * ((2 * m + 1) * C ^ 2) := by rw [e]; ring
        _ ≤ (16 * (m + 1) ^ 2) * 16 ^ m := Nat.mul_le_mul (by nlinarith) h2
        _ = _ := by ring

theorem mid_both (n : ℕ) : 4 ^ n ≤ 3 * (n + 1) * n.choose (n / 2) ^ 2 ∧ (n + 1) * n.choose (n / 2) ^ 2 ≤ 4 ^ n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨h1, h2⟩ := cb_both m
    have e : 2 * m / 2 = m := by omega
    rw [Nat.centralBinom_eq_two_mul_choose] at h1 h2
    rw [e, pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num]
    exact ⟨h1.trans (Nat.mul_le_mul_right _ (by omega)), h2⟩
  · obtain ⟨h1, h2⟩ := cb_both (m + 1)
    have e : (2 * m + 1) / 2 = m := by omega
    have e2 : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]; ring
    have e3 : (16 : ℕ) ^ (m + 1) = 4 * 4 ^ (2 * m + 1) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
    rw [e2, e3] at h1 h2
    rw [e]
    constructor <;> nlinarith [Nat.zero_le ((2 * m + 1).choose m ^ 2)]

/-- Upper bound for the three-layer sum. -/
theorem T_upper {n : ℕ} {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 100) :
    ‖T n z‖ ≤ 56 * (‖1 + z‖ ^ (n ^ 2 / 4) * ((n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2))) := by
  have hA : ∀ m ∈ range (n + 1), A n m ≤ 15 * A n (n / 2) * (1 / 2) ^ ((n / 2 - m) + (m - n / 2)) := by
    intro m hm
    have hmn : m ≤ n := by have := mem_range.1 hm; omega
    have hA0 := A_nonneg n (n / 2)
    rcases Nat.lt_or_ge m (n / 2) with h | h
    · obtain ⟨e, he, hd⟩ := gap_lo h.le
      have h1 := term_bound hmn he
      have h2 : 1 ≤ e := by
        have : 1 ≤ (n / 2 - m) ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      have h3 : (1 : ℝ) ≤ e * (102 / 100) ^ e :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast h2) (one_le_pow₀ (by norm_num))
      exact (le_mul_of_one_le_right (A_nonneg n m) h3).trans h1
    · have hc : (n.choose m : ℝ) ≤ n.choose (n / 2) := by exact_mod_cast Nat.choose_le_middle m n
      have h1 : (2 : ℝ) ^ (n - m) = 2 ^ (n - n / 2) * (1 / 2) ^ ((n / 2 - m) + (m - n / 2)) := by
        have a1 : n - n / 2 = (n - m) + (m - n / 2) := by omega
        have a2 : n / 2 - m = 0 := by omega
        rw [a1, a2, zero_add, pow_add, mul_assoc, ← mul_pow]; norm_num
      have h2 : (2 : ℝ) ^ (m * (n - m)) ≤ 2 ^ (n / 2 * (n - n / 2)) := by
        rw [← N_eq]; exact pow_le_pow_right₀ (by norm_num) (mul_le_N (by omega))
      have h3 : A n m ≤ A n (n / 2) * (1 / 2) ^ ((n / 2 - m) + (m - n / 2)) := by
        unfold A; rw [h1]
        calc _ ≤ (n.choose (n / 2) : ℝ) * (2 ^ (n - n / 2) * (1 / 2) ^ ((n / 2 - m) + (m - n / 2))) * 2 ^ (n / 2 * (n - n / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) h2 (by positivity) (by positivity)
          _ = _ := by ring
      refine h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h1 : T1 n ≤ 45 * A n (n / 2) := by
    unfold T1
    refine (sum_le_sum hA).trans ?_
    rw [← mul_sum]
    have := geo_both n; have := A_nonneg n (n / 2)
    nlinarith
  have h2 := T_approx (n := n) hz
  have h3 : ‖((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1‖ = ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * T1 n := by
    rw [T_one, norm_mul, norm_pow, Complex.norm_of_nonneg ((A_nonneg _ _).trans (T1_ge n))]
  have h4 : ‖1 + z‖ ^ (n ^ 2 / 4) * ((n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2)) =
      ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * A n (n / 2) := by
    unfold A; rw [← N_eq, norm_div, div_pow]
    have : (2 : ℝ) ^ (n ^ 2 / 4) ≠ 0 := by positivity
    simp only [Complex.norm_ofNat]
    field_simp
  have h5 : ‖T n z‖ ≤ ‖T n z - ((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1‖ + ‖((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1‖ := by
    have a1 := norm_add_le (T n z - ((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1) (((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1)
    rwa [sub_add_cancel] at a1
  have h6 : 0 ≤ ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * T1 n := mul_nonneg (by positivity) ((A_nonneg _ _).trans (T1_ge n))
  have h7 : ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * T1 n ≤ ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * (45 * A n (n / 2)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h8 : 0 ≤ ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * A n (n / 2) := mul_nonneg (by positivity) (A_nonneg _ _)
  rw [h3] at h5; rw [h4]
  nlinarith [norm_nonneg (z - 1)]

/-- **Two-sided size of the three-layer sum**: `|T n z| = Θ(1) n^(-1/2) 2^(3n/2) |1+z|^⌊n²/4⌋`, uniformly in `|z-1| ≤ 1/100`. -/
theorem T_theta {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 100) :
    1 / 4 * ((n : ℝ) ^ (-(1 / 2) : ℝ) * 2 ^ (3 / 2 * (n : ℝ)) * ‖1 + z‖ ^ (n ^ 2 / 4)) ≤ ‖T n z‖ ∧
    ‖T n z‖ ≤ 112 * ((n : ℝ) ^ (-(1 / 2) : ℝ) * 2 ^ (3 / 2 * (n : ℝ)) * ‖1 + z‖ ^ (n ^ 2 / 4)) := by
  have hl := T_lower (n := n) hz
  have hu := T_upper (n := n) hz
  obtain ⟨m1, m2⟩ := mid_both n
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (n.choose (n / 2) : ℝ) := ⟨_, rfl⟩
  have m1' : (4 : ℝ) ^ n ≤ 3 * (n + 1) * c ^ 2 := by rw [hc]; exact_mod_cast m1
  have m2' : ((n : ℝ) + 1) * c ^ 2 ≤ 4 ^ n := by rw [hc]; exact_mod_cast m2
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt n := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (by linarith)
  have hs2 : s ^ 2 = n := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have e4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have p0 : (0 : ℝ) < 2 ^ n := by positivity
  have r1 : (2 : ℝ) ^ n ≤ 3 * (c * s) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← e4]; nlinarith [sq_nonneg c]
  have r2 : c * s ≤ 2 ^ n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← e4]; nlinarith [sq_nonneg c]
  have q1 : (n : ℝ) ^ (-(1 / 2) : ℝ) = s⁻¹ := by rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, ← hs]
  have q2 : (2 : ℝ) ^ (3 / 2 * (n : ℝ)) = 2 ^ n * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_add (by norm_num)]; congr 1; ring
  have q3 : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ 2 ^ (n - n / 2) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : n ≤ 2 * (n - n / 2) := by omega
    have : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have q4 : (2 : ℝ) ^ (n - n / 2) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
    have : (2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ (1 + (n : ℝ) / 2) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [this, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : 2 * (n - n / 2) ≤ n + 1 := by omega
    have : 2 * ((n - n / 2 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast this
    linarith
  rw [← hc] at hl hu
  rw [q1, q2]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖1 + z‖ ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← hQ] at hl hu ⊢
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (2 : ℝ) ^ ((n : ℝ) / 2) := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; exact Real.rpow_pos_of_pos (by norm_num) _
  rw [← hh] at q3 q4 ⊢
  have t1 : s⁻¹ * 2 ^ n ≤ 3 * c := by rw [inv_mul_le_iff₀ hs0]; linarith
  have t2 : c ≤ s⁻¹ * 2 ^ n := by rw [le_inv_mul_iff₀ hs0]; linarith
  have t0 : 0 ≤ s⁻¹ * 2 ^ n := by positivity
  constructor
  · refine le_trans ?_ hl
    have a1 : s⁻¹ * 2 ^ n * h ≤ 3 * c * 2 ^ (n - n / 2) := mul_le_mul t1 q3 hh0.le (by positivity)
    have a2 := mul_le_mul_of_nonneg_right a1 hQ0
    nlinarith
  · refine hu.trans ?_
    have a1 : c * 2 ^ (n - n / 2) ≤ s⁻¹ * 2 ^ n * (2 * h) := mul_le_mul t2 q4 (by positivity) t0
    have a2 := mul_le_mul_of_nonneg_right a1 hQ0
    nlinarith

theorem lg {q : ℝ} (hq : 0 < q) (x : ℝ) (N : ℕ) : Real.logb 2 ((2 : ℝ) ^ x * q ^ N) = x + N * Real.logb 2 q := by
  rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (pow_pos hq _).ne', Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow]

theorem lim_num {n N : ℕ} (hn' : (1 : ℝ) ≤ n) (hN : N = n ^ 2 / 4) {L l : ℝ} (g1 : -2 + N * L ≤ l) (g2 : l ≤ 7 + 2 * (n : ℝ) + N * L) :
    ‖l / (n : ℝ) ^ 2 - 1 / 4 * L‖ ≤ (|L| + 9) / n := by
  have n1 : (n : ℝ) ^ 2 ≤ 4 * N + 4 := by
    have : n ^ 2 ≤ 4 * N + 4 := by rw [hN]; omega
    exact_mod_cast this
  have n2 : 4 * (N : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : 4 * N ≤ n ^ 2 := by rw [hN]; omega
    exact_mod_cast this
  have k1 : |((n : ℝ) ^ 2 / 4 - N) * L| ≤ |L| := by
    rw [abs_mul]
    have : |(n : ℝ) ^ 2 / 4 - N| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg L]
  have k2 := abs_le.1 k1
  have k0 := abs_nonneg L
  have k5 : |L| ≤ |L| * n := le_mul_of_one_le_right k0 hn'
  have k3 : |l - (n : ℝ) ^ 2 / 4 * L| ≤ (|L| + 9) * n := by
    refine abs_le.2 ⟨by linarith [k2.1, k2.2], by linarith [k2.1, k2.2]⟩
  have k4 : l / (n : ℝ) ^ 2 - 1 / 4 * L = (l - (n : ℝ) ^ 2 / 4 * L) / (n : ℝ) ^ 2 := by field_simp
  rw [k4, Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) ^ 2 by positivity), div_le_div_iff₀ (by positivity) (by linarith)]
  have k6 := mul_le_mul_of_nonneg_right k3 (show (0 : ℝ) ≤ n by linarith)
  calc _ ≤ _ := k6
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- From a relative error to the limit (used for every `K`). -/
theorem limit_of {F : ℕ → ℂ} {z : ℂ} (z2 : ‖z - 1‖ ≤ 1 / 100) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, ‖F n - T n z‖ ≤ (2 : ℝ) ^ (-(c * (n : ℝ))) * ‖T n z‖) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖F n‖ / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * Real.logb 2 ‖1 + z‖)) := by
  obtain ⟨-, q1, q2⟩ := norm_facts z2
  obtain ⟨q, hq⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hq] at q1 q2 ⊢
  have q0 : 0 < q := by linarith
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (|Real.logb 2 q| + 9)))
  filter_upwards [h, eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / c)] with n h1 hn hnc
  have hT1 := T_lower (n := n) z2
  have hT2 := T_upper (n := n) z2
  rw [← hq] at hT1 hT2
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
    rw [← quarter_neg]; nlinarith
  have l2 : ‖F n‖ ≤ (2 : ℝ) ^ (7 + 2 * (n : ℝ)) * q ^ N := by
    have a1 : (2 : ℝ) ^ (7 + 2 * (n : ℝ)) = 128 * (2 : ℝ) ^ (2 * (n : ℝ)) := by
      rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (7 : ℝ) = 2 ^ (7 : ℕ) by exact_mod_cast Real.rpow_natCast 2 7]; norm_num
    have a2 : q ^ N * P ≤ q ^ N * (2 : ℝ) ^ (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left P2 qN.le
    have a3 : 0 ≤ q ^ N * P := by positivity
    rw [a1]; nlinarith
  have g0 : 0 < (2 : ℝ) ^ (-2 : ℝ) * q ^ N := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) qN
  have g1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) g0 l1
  have g2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (g0.trans_le l1) l2
  rw [lg q0] at g1 g2
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 q := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.logb 2 ‖F n‖ := ⟨_, rfl⟩
  rw [← hL] at g1 g2 ⊢
  rw [← hl] at g1 g2 ⊢
  exact lim_num hn' hN g1 g2

theorem exp_near {δ : ℝ} (hδ : 0 < δ) : ∃ b0 : ℝ, 0 < b0 ∧ ∀ b : ℝ, |b| ≤ b0 → ‖Complex.exp (b * Complex.I) - 1‖ ≤ δ := by
  have h : Tendsto (fun b : ℝ => Complex.exp (b * Complex.I)) (𝓝 0) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨e, he, h1⟩ := Metric.tendsto_nhds_nhds.1 h δ hδ
  refine ⟨e / 2, by positivity, fun b hb => ?_⟩
  have := h1 (x := b) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [dist_eq_norm] at this; exact this.le

/-- **Corollary for the link action.** For every real coupling `b` near `0` the limit of `n^-2 log2 |Z_n(e^{ib})|` exists. -/
theorem limit_link : ∃ b0 : ℝ, 0 < b0 ∧ ∀ b : ℝ, |b| ≤ b0 →
    Tendsto (fun n : ℕ => Real.logb 2 ‖Z n (Complex.exp (b * Complex.I))‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (b * Complex.I)‖)) := by
  obtain ⟨δ, hδ, c, hc, h⟩ := main
  obtain ⟨b0, hb0, h1⟩ := exp_near (lt_min hδ (show (0 : ℝ) < 1 / 100 by norm_num))
  refine ⟨b0, hb0, fun b hb => limit_of ((h1 b hb).trans (min_le_right _ _)) hc ?_⟩
  filter_upwards [h] with n h2
  exact h2 _ ((h1 b hb).trans (min_le_left _ _))

end
end QGCW
#print axioms QGCW.T_theta
#print axioms QGCW.limit_link
