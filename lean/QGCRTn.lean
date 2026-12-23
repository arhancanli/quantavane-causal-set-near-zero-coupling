import QGCK1
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Range |b| <= 3/25: the three-layer sum on the unit circle (paper, Lemma "Tn")

`z = e^{ib}`, `1 + z = q e^{ib/2}`, `q = 2 cos (b/2)`. After multiplication by `e^{-iNb/2}`, `N = ⌊n²/4⌋`, the term with `m (n-m) = N - e` has the
real part `cos (e b/2) >= 0` for `e <= 20`; the terms with `e >= 21` are together at most `3/500` of the middle one. -/

namespace QGCR
open Finset Filter QGCW
open scoped Classical
noncomputable section

/-- Distance of `m` from the middle. -/
def ds (n m : ℕ) : ℕ := (n / 2 - m) + (m - n / 2)

theorem gap {n m : ℕ} (h : m ≤ n) : ∃ e, n ^ 2 / 4 = m * (n - m) + e ∧ e ≤ ds n m ^ 2 + ds n m ∧ ds n m ^ 2 ≤ e + ds n m ∧
    ((m ≤ n / 2 ∧ ds n m ^ 2 ≤ e ∧ n - m = n - n / 2 + ds n m) ∨ (n / 2 ≤ m ∧ n - n / 2 = n - m + ds n m)) := by
  obtain ⟨p, k, hk, rfl⟩ : ∃ p k, k ≤ 1 ∧ n = 2 * p + k := ⟨n / 2, n % 2, by omega, by omega⟩
  have hp : (2 * p + k) / 2 = p := by omega
  have hq : 2 * p + k - p = p + k := by omega
  unfold ds
  rw [N_eq, hp, hq]
  rcases le_total m p with h1 | h1
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    have e1 : m + d - m + (m - (m + d)) = d := by omega
    have e2 : 2 * (m + d) + k - m = m + 2 * d + k := by omega
    rw [e1, e2]
    refine ⟨d ^ 2 + d * k, by ring, ?_, by nlinarith, Or.inl ⟨h1, by nlinarith, by omega⟩⟩
    nlinarith [Nat.mul_le_mul_left d hk]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    have e1 : p - (p + d) + (p + d - p) = d := by omega
    have hd : d ≤ p + k := by omega
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hd
    have e2 : 2 * p + k - (p + d) = c := by omega
    have e3 : d * k ≤ d ^ 2 := by
      rcases Nat.eq_zero_or_pos d with rfl | h0
      · simp
      · rw [sq]; exact Nat.mul_le_mul_left d (hk.trans h0)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le e3
    rw [e1, e2]
    refine ⟨e, ?_, by omega, by have := Nat.mul_le_mul_left d hk; omega, Or.inr ⟨h1, by omega⟩⟩
    have : (p + d) * c + d ^ 2 = p * (p + k) + d * k := by
      rw [hc]; have : p + k = d + c := hc
      nlinarith
    omega

/-- Middle term. -/
def Wm (n : ℕ) (q : ℝ) : ℝ := (n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)
def tm (n : ℕ) (q : ℝ) (m : ℕ) : ℝ := (n.choose m : ℝ) * 2 ^ (n - m) * q ^ (m * (n - m))

theorem tm_aux {n m d e : ℕ} {q c : ℝ} (hq : 199 / 100 ≤ q) (h1 : n ^ 2 / 4 = m * (n - m) + e) (h3 : (2 : ℝ) ^ (n - m) ≤ c * 2 ^ (n - n / 2) * q ^ e * (1 / 2) ^ d) :
    tm n q m ≤ c * (1 / 2) ^ d * Wm n q := by
  have q0 : 0 < q := by linarith
  have h2 : (n.choose m : ℝ) ≤ n.choose (n / 2) := by exact_mod_cast Nat.choose_le_middle m n
  unfold tm Wm; rw [h1, pow_add]
  calc _ ≤ (n.choose (n / 2) : ℝ) * (c * 2 ^ (n - n / 2) * q ^ e * (1 / 2) ^ d) * q ^ (m * (n - m)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by ring

theorem tm_le {n m : ℕ} (hm : m ≤ n) {q : ℝ} (hq : 199 / 100 ≤ q) : tm n q m ≤ 12 / 5 * (1 / 2) ^ ds n m * Wm n q := by
  obtain ⟨e, h1, -, -, h2⟩ := gap hm
  refine tm_aux hq h1 ?_
  obtain ⟨d, hd⟩ : ∃ d, d = ds n m := ⟨_, rfl⟩
  rw [← hd] at h2 ⊢
  have p1 : (0 : ℝ) < 2 ^ (n - n / 2) := by positivity
  have hh : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by rw [← mul_pow]; norm_num
  rcases h2 with ⟨-, h3, h4⟩ | ⟨-, h4⟩
  · have f := four_bound h3
    have g : (1 : ℝ) ≤ (6 / 10) ^ e * q ^ e := by rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    have g2 : (4 : ℝ) ^ d ≤ 12 / 5 * q ^ e := by
      have a0 : 0 < q ^ e := pow_pos (by linarith) e
      calc (4 : ℝ) ^ d ≤ 4 ^ d * ((6 / 10) ^ e * q ^ e) := le_mul_of_one_le_right (by positivity) g
        _ = 4 ^ d * (6 / 10) ^ e * q ^ e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right f a0.le
    have g3 : (2 : ℝ) ^ d = 4 ^ d * (1 / 2) ^ d := by rw [← mul_pow]; norm_num
    rw [h4, pow_add, g3]
    have a0 : (0 : ℝ) < (1 / 2) ^ d := by positivity
    calc _ = 2 ^ (n - n / 2) * (1 / 2) ^ d * 4 ^ d := by ring
      _ ≤ 2 ^ (n - n / 2) * (1 / 2) ^ d * (12 / 5 * q ^ e) := mul_le_mul_of_nonneg_left g2 (by positivity)
      _ = _ := by ring
  · have g : (1 : ℝ) ≤ q ^ e := one_le_pow₀ (by linarith)
    have g3 : (2 : ℝ) ^ (n - m) = 2 ^ (n - n / 2) * (1 / 2) ^ d := by rw [h4, pow_add, mul_assoc, hh, mul_one]
    rw [g3]
    have a0 : (0 : ℝ) < 2 ^ (n - n / 2) * (1 / 2) ^ d := by positivity
    nlinarith

theorem tm_small {n m e : ℕ} (hm : m ≤ n) {q : ℝ} (hq : 199 / 100 ≤ q) (h1 : n ^ 2 / 4 = m * (n - m) + e) (he : 21 ≤ e) :
    tm n q m ≤ 1 / 500 * (1 / 2) ^ ds n m * Wm n q := by
  obtain ⟨e', h1', b1, b2, h2⟩ := gap hm
  have : e' = e := by omega
  subst this
  refine tm_aux hq h1 ?_
  obtain ⟨d, hd⟩ : ∃ d, d = ds n m := ⟨_, rfl⟩
  rw [← hd] at h2 b1 b2 ⊢
  have d5 : 5 ≤ d := by by_contra k; have : d ≤ 4 := by omega
                        interval_cases d <;> omega
  have e4 : 4 * d ≤ e' := by nlinarith
  have hh : (2 : ℝ) ^ d * (1 / 2) ^ d = 1 := by rw [← mul_pow]; norm_num
  have a0 : (0 : ℝ) < (1 / 2) ^ d := by positivity
  rcases h2 with ⟨-, -, h4⟩ | ⟨-, h4⟩
  · have g2 : (4 : ℝ) ^ d ≤ 1 / 500 * q ^ e' := by
      have c1 : (156 / 10 : ℝ) ^ d ≤ q ^ e' := by
        calc (156 / 10 : ℝ) ^ d ≤ ((199 / 100) ^ 4) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
          _ = (199 / 100) ^ (4 * d) := by rw [pow_mul]
          _ ≤ (199 / 100) ^ e' := pow_le_pow_right₀ (by norm_num) e4
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq e'
      have c2 : (500 : ℝ) ≤ (39 / 10) ^ d := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) d5 : (39 / 10 : ℝ) ^ 5 ≤ (39 / 10) ^ d)
      have c3 : (156 / 10 : ℝ) ^ d = 4 ^ d * (39 / 10) ^ d := by rw [← mul_pow]; norm_num
      have c4 : (0 : ℝ) < 4 ^ d := by positivity
      rw [c3] at c1; nlinarith
    have g3 : (2 : ℝ) ^ d = 4 ^ d * (1 / 2) ^ d := by rw [← mul_pow]; norm_num
    rw [h4, pow_add, g3]
    calc _ = 2 ^ (n - n / 2) * (1 / 2) ^ d * 4 ^ d := by ring
      _ ≤ 2 ^ (n - n / 2) * (1 / 2) ^ d * (1 / 500 * q ^ e') := mul_le_mul_of_nonneg_left g2 (by positivity)
      _ = _ := by ring
  · have g : (500 : ℝ) ≤ q ^ e' := by
      calc (500 : ℝ) ≤ (199 / 100) ^ 21 := by norm_num
        _ ≤ (199 / 100) ^ e' := pow_le_pow_right₀ (by norm_num) he
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq e'
    have g3 : (2 : ℝ) ^ (n - m) = 2 ^ (n - n / 2) * (1 / 2) ^ d := by rw [h4, pow_add, mul_assoc, hh, mul_one]
    rw [g3]
    have a1 : (0 : ℝ) < 2 ^ (n - n / 2) * (1 / 2) ^ d := by positivity
    nlinarith

/-- Polar form of `1 + z`. -/
theorem polar (b : ℝ) : 1 + Complex.exp (b * Complex.I) = ((2 * Real.cos (b / 2) : ℝ) : ℂ) * Complex.exp ((b / 2 : ℝ) * Complex.I) := by
  have h1 : Complex.exp (b * Complex.I) = Complex.exp ((b / 2 : ℝ) * Complex.I) * Complex.exp ((b / 2 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : (1 : ℂ) = Complex.exp ((b / 2 : ℝ) * Complex.I) * Complex.exp (-((b / 2 : ℝ) * Complex.I)) := by rw [← Complex.exp_add]; simp
  have h3 : ((2 * Real.cos (b / 2) : ℝ) : ℂ) = Complex.exp ((b / 2 : ℝ) * Complex.I) + Complex.exp (-((b / 2 : ℝ) * Complex.I)) := by
    push_cast; rw [Complex.two_cos]; congr 2; ring
  rw [h3, h1]; nth_rw 1 [h2]; ring

theorem q_facts {b : ℝ} (hb : |b| ≤ 3 / 25) : ‖1 + Complex.exp (b * Complex.I)‖ = 2 * Real.cos (b / 2) ∧ 2 * (9982 / 10000) ≤ 2 * Real.cos (b / 2) ∧
    2 * Real.cos (b / 2) ≤ 2 := by
  have h1 : 9982 / 10000 ≤ Real.cos (b / 2) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := b / 2)
    have h2 : b ^ 2 ≤ (3 / 25) ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
    norm_num at h2; linarith
  refine ⟨?_, by linarith, by linarith [Real.cos_le_one (b / 2)]⟩
  rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by linarith)]

theorem T_lower12 {n : ℕ} {b : ℝ} (hb : |b| ≤ 3 / 25) :
    99 / 100 * Wm n ‖1 + Complex.exp (b * Complex.I)‖ ≤ ‖T n (Complex.exp (b * Complex.I))‖ := by
  obtain ⟨h1, h2, h3⟩ := q_facts hb
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Real.cos (b / 2) := ⟨_, rfl⟩
  rw [h1, ← hq]; rw [← hq] at h2 h3
  have q0 : 0 < q := by linarith
  have q1 : 199 / 100 ≤ q := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Complex.exp ((-((n ^ 2 / 4 : ℕ) * (b / 2)) : ℝ) * Complex.I) := ⟨_, rfl⟩
  have w1 : ‖w‖ = 1 := by rw [hw]; exact Complex.norm_exp_ofReal_mul_I _
  have W0 : 0 ≤ Wm n q := by unfold Wm; positivity
  have t0 : ∀ m, 0 ≤ tm n q m := fun m => by unfold tm; positivity
  have key : ∀ m ∈ range (n + 1), (if m = n / 2 then Wm n q else 0) - 1 / 500 * (1 / 2) ^ ds n m * Wm n q ≤
      (w * ((n.choose m : ℂ) * 2 ^ (n - m) * (1 + Complex.exp (b * Complex.I)) ^ (m * (n - m)))).re := by
    intro m hm
    have hmn : m ≤ n := by have := mem_range.1 hm; omega
    obtain ⟨e, he, -⟩ := gap hmn
    have e1 : w * ((n.choose m : ℂ) * 2 ^ (n - m) * (1 + Complex.exp (b * Complex.I)) ^ (m * (n - m))) =
        ((tm n q m : ℝ) : ℂ) * Complex.exp ((-(e * (b / 2)) : ℝ) * Complex.I) := by
      have a1 : w * Complex.exp ((b / 2 : ℝ) * Complex.I) ^ (m * (n - m)) = Complex.exp ((-(e * (b / 2)) : ℝ) * Complex.I) := by
        rw [hw, ← Complex.exp_nat_mul, ← Complex.exp_add, he]; congr 1; push_cast; ring
      rw [polar, ← hq, mul_pow, ← a1]; unfold tm; push_cast; ring
    rw [e1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have p : 0 ≤ 1 / 500 * (1 / 2) ^ ds n m * Wm n q := by positivity
    by_cases c1 : m = n / 2
    · have e0 : e = 0 := by rw [c1, ← N_eq] at he; omega
      rw [if_pos c1, e0, c1]
      have : tm n q (n / 2) = Wm n q := by unfold tm Wm; rw [N_eq]
      rw [this]; norm_num; rw [c1] at p; norm_num at p ⊢; exact p
    · rw [if_neg c1]
      by_cases c2 : e ≤ 20
      · have c3 : 0 ≤ Real.cos (e * (b / 2)) := by
          have a1 : |(e : ℝ) * (b / 2)| ≤ 20 * (3 / 50) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg e), abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
            exact mul_le_mul (by exact_mod_cast c2) (by linarith) (by positivity) (by norm_num)
          have a2 := Real.pi_gt_three
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 a1).1], by linarith [(abs_le.1 a1).2]⟩
        have := mul_nonneg (t0 m) c3; linarith
      · have c3 := tm_small hmn q1 he (by omega)
        have c4 := Real.neg_one_le_cos ((e : ℝ) * (b / 2))
        nlinarith [t0 m]
  have h4 := sum_le_sum key
  rw [sum_sub_distrib, sum_ite_eq' , if_pos (mem_range.2 (by omega)), ← sum_mul, ← mul_sum, ← Complex.re_sum, ← mul_sum] at h4
  have h5 := geo_both n
  have h6 := (Complex.re_le_norm (w * T n (Complex.exp (b * Complex.I))))
  rw [norm_mul, w1, one_mul] at h6
  have h7 : ∑ m ∈ range (n + 1), (1 / 2 : ℝ) ^ ds n m ≤ 3 := h5
  unfold T at h6 ⊢
  nlinarith

theorem T_upper12 {n : ℕ} {b : ℝ} (hb : |b| ≤ 3 / 25) :
    ‖T n (Complex.exp (b * Complex.I))‖ ≤ 8 * Wm n ‖1 + Complex.exp (b * Complex.I)‖ := by
  obtain ⟨h1, h2, h3⟩ := q_facts hb
  obtain ⟨q, hq⟩ : ∃ q, q = ‖1 + Complex.exp (b * Complex.I)‖ := ⟨_, rfl⟩
  rw [← hq] at h1 ⊢
  have q1 : 199 / 100 ≤ q := by linarith
  have W0 : 0 ≤ Wm n q := by unfold Wm; positivity
  have key : ∀ m ∈ range (n + 1), ‖(n.choose m : ℂ) * 2 ^ (n - m) * (1 + Complex.exp (b * Complex.I)) ^ (m * (n - m))‖ ≤
      12 / 5 * (1 / 2) ^ ds n m * Wm n q := by
    intro m hm
    refine le_trans (le_of_eq ?_) (tm_le (show m ≤ n by have := mem_range.1 hm; omega) q1)
    rw [norm_mul, norm_mul, norm_pow, norm_pow, ← hq, Complex.norm_natCast, Complex.norm_ofNat]; rfl
  unfold T
  refine (norm_sum_le _ _).trans ((sum_le_sum key).trans ?_)
  rw [← sum_mul, ← mul_sum]
  have h7 : ∑ m ∈ range (n + 1), (1 / 2 : ℝ) ^ ds n m ≤ 3 := geo_both n
  nlinarith

end
end QGCR
#print axioms QGCR.T_lower12
#print axioms QGCR.T_upper12
