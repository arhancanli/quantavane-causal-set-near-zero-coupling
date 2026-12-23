import QGCDWeight
import QGCDEnd

/-! # Range |b| <= 1/100, step 7i: the numbers for the terms of one block -/

namespace QGCD
open Finset QGCW Filter
open scoped Classical
noncomputable section

theorem q_lowD {q : ℝ} (h : 2 * (1 - 12501 / 10 ^ 9) ≤ q) : (2 : ℝ) ^ (1 - 182 / 10 ^ 7 : ℝ) ≤ q := by
  refine le_trans ?_ h
  have g1 : Real.log 2 * (182 / 10 ^ 7) + 1 ≤ (2 : ℝ) ^ (182 / 10 ^ 7 : ℝ) := by
    rw [Real.rpow_def_of_pos two_pos]; exact Real.add_one_le_exp _
  have g2 := Real.log_two_gt_d9
  have g3 : (1 : ℝ) + 1261 / 10 ^ 8 ≤ (2 : ℝ) ^ (182 / 10 ^ 7 : ℝ) := by
    refine le_trans ?_ g1
    norm_num at g2 ⊢; linarith
  rw [Real.rpow_sub two_pos, Real.rpow_one, div_le_iff₀ (by positivity)]
  nlinarith

/-- The bound of `nineD` as one power of 2. -/
theorem num_nineD {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (a μ : ℝ), (k : ℝ) ≤ 68 / 10000 * n →
    C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k * (2 : ℝ) ^ (μ * k - 147 / 10000 * n * a) ≤
      (2 : ℝ) ^ (μ * k + 171 / 10 ^ 5 * ((n : ℝ) * k) + 1 / 10 ^ 6 * n - 147 / 10000 * n * a) := by
  filter_upwards [lin_exp C (ε := 1 / 10 ^ 6) (by norm_num), lin_exp 36 (ε := 1 / 10 ^ 6) (by norm_num), eventually_ge_atTop (10 ^ 7)]
    with n h1 h2 hn k a μ hk
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have e1 : (k : ℝ) * k ≤ 68 / 10000 * n * k := mul_le_mul_of_nonneg_right hk hk0
  have e2 : (10 : ℝ) ^ 7 * k ≤ n * k := mul_le_mul_of_nonneg_right hn' hk0
  have h1' : C ≤ (2 : ℝ) ^ (1 / 10 ^ 6 * (n : ℝ)) := le_trans (by nlinarith) h1
  refine (mm (mm (mm h1' le_rfl (by positivity)) (pw (E := 1 / 10 ^ 6 * ((n : ℝ) * k)) (by positivity) h2 (le_of_eq (by ring)))
    (by positivity)) le_rfl (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  rw [sq]; linarith

/-- Weights against the gain: one block has the factor `2^(-n k/200)`. -/
theorem num_blockD {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ (k x0 a μ : ℕ) (q : ℝ), 1 ≤ k → (k : ℝ) ≤ 68 / 10000 * n → x0 ≤ k →
    k ≤ 2 * a → μ ≤ n → (2 : ℝ) ^ (1 - 182 / 10 ^ 7 : ℝ) ≤ q →
    (2 : ℝ) ^ x0 * ((2 / q) ^ (4 * k * n) * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k *
      (2 : ℝ) ^ ((μ : ℝ) * k - 147 / 10000 * n * a)) + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n)) ≤
      (2 : ℝ) ^ (-((n : ℝ) * k / 200)) * q ^ (μ * k) := by
  filter_upwards [num_nineD hC, eventually_ge_atTop (10 ^ 7)] with n h hn k x0 a μ q hk1 hk hx ha hμ hq
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hx' : (x0 : ℝ) ≤ k := by exact_mod_cast hx
  have ha' : (k : ℝ) ≤ 2 * a := by exact_mod_cast ha
  have hμ' : (μ : ℝ) ≤ n := by exact_mod_cast hμ
  have e1 : (10 : ℝ) ^ 7 * k ≤ n * k := mul_le_mul_of_nonneg_right hn' (by linarith)
  have e2 : (n : ℝ) * k ≤ n * (2 * a) := mul_le_mul_of_nonneg_left ha' hn0
  have e3 : (μ : ℝ) * k ≤ n * k := mul_le_mul_of_nonneg_right hμ' (by linarith)
  have e4 : (n : ℝ) * 1 ≤ n * k := mul_le_mul_of_nonneg_left hk0 hn0
  have e5 : (0 : ℝ) ≤ μ * k := by positivity
  have a1 : 2 / q ≤ (2 : ℝ) ^ (182 / 10 ^ 7 : ℝ) := by
    rw [div_le_iff₀ hq0]
    calc (2 : ℝ) = (2 : ℝ) ^ (182 / 10 ^ 7 : ℝ) * (2 : ℝ) ^ (1 - 182 / 10 ^ 7 : ℝ) := by
          rw [← Real.rpow_add two_pos, show (182 / 10 ^ 7 + (1 - 182 / 10 ^ 7) : ℝ) = 1 by ring, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  have a2 : 1 / q ≤ (2 : ℝ) ^ (-(1 - 182 / 10 ^ 7) : ℝ) := by
    rw [Real.rpow_neg two_pos.le, one_div]; exact inv_anti₀ (by positivity) hq
  have t0 : (2 : ℝ) ^ x0 ≤ (2 : ℝ) ^ (k : ℝ) := pw (by norm_num) two_one.le (by linarith)
  have t1 := mm (pw (N := 4 * k * n) (E := 4 * (182 / 10 ^ 7) * ((n : ℝ) * k)) (by positivity) a1 (le_of_eq (by push_cast; ring)))
    (h k a μ hk) (by positivity)
  have t2 := mm (pw (N := 4 * k * n) (E := -(1 - 182 / 10 ^ 7) * (4 * ((n : ℝ) * k))) (by positivity) a2 (le_of_eq (by push_cast; ring)))
    (pw (b := 2) (N := 2 * k * n) (E := 2 * ((n : ℝ) * k)) (by norm_num) two_one.le (le_of_eq (by push_cast; ring))) (by positivity)
  have low : (2 : ℝ) ^ ((1 - 182 / 10 ^ 7) * ((μ : ℝ) * k)) ≤ q ^ (μ * k) := pwl hq (le_of_eq (by push_cast; ring))
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = -((n : ℝ) * k / 200) + (1 - 182 / 10 ^ 7) * ((μ : ℝ) * k) := ⟨_, rfl⟩
  have s1 := t1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ G - k - 1 by rw [hG]; linarith))
  have s2 := t2.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ G - k - 1 by rw [hG]; linarith))
  have s3 : (2 : ℝ) ^ (k : ℝ) * (2 * (2 : ℝ) ^ (G - k - 1)) = (2 : ℝ) ^ G := by
    rw [show G = (k : ℝ) + (1 + (G - k - 1)) by ring, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
    ring_nf
  calc _ ≤ (2 : ℝ) ^ (k : ℝ) * (2 * (2 : ℝ) ^ (G - k - 1)) := mul_le_mul t0 (by linarith) (by positivity) (by positivity)
    _ = (2 : ℝ) ^ G := s3
    _ = (2 : ℝ) ^ (-((n : ℝ) * k / 200)) * (2 : ℝ) ^ ((1 - 182 / 10 ^ 7) * ((μ : ℝ) * k)) := by rw [hG, Real.rpow_add two_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

/-- (A2) in numbers. -/
theorem num_lowD {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ (k x dd μ E : ℕ), (k : ℝ) ≤ 68 / 10000 * n → k ≤ 2 * x + dd →
    E + μ * k ≤ n ^ 2 / 4 → 16 / 10000 * (n : ℝ) - 1 ≤ dd →
    2 ^ E * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k *
      (2 : ℝ) ^ ((μ : ℝ) * k - 147 / 10000 * n * ((x + dd : ℕ) : ℝ))) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  filter_upwards [num_nineD hC, eventually_ge_atTop (10 ^ 7)] with n h hn k x dd μ E hk hkx hE hd
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) * k ≤ n * (2 * x + dd) := mul_le_mul_of_nonneg_left (by exact_mod_cast hkx) hn0
  have e2 : (n : ℝ) * (16 / 10000 * n - 1) ≤ n * dd := mul_le_mul_of_nonneg_left hd hn0
  have e3 : (0 : ℝ) ≤ n * x := by positivity
  have e4 : (10 : ℝ) ^ 7 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' hn0
  have e5 : (E : ℝ) + μ * k ≤ (n : ℝ) ^ 2 / 4 := by
    have h1 : (((E + μ * k : ℕ)) : ℝ) ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by exact_mod_cast hE
    have h2 := Nat.cast_div_le (α := ℝ) (m := n ^ 2) (n := 4)
    push_cast at h1 h2; linarith
  refine (mm (pw (E := (E : ℝ)) (by norm_num) two_one.le (by linarith)) (h k ((x + dd : ℕ) : ℝ) μ hk) (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  push_cast
  rw [sq] at e5 ⊢
  linarith

def btD : ℝ := (2 : ℝ) ^ (-(1 / 200 : ℝ))
theorem btD_pos : 0 < btD := by unfold btD; positivity
theorem btD_pow (n k : ℕ) : btD ^ (n * k) = (2 : ℝ) ^ (-((n : ℝ) * k / 200)) := by
  unfold btD
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring

/-- The sum over the exposed sets in numbers. -/
theorem num_endD : ∀ᶠ n : ℕ in atTop, ∀ (q : ℝ), 0 ≤ q →
    (((1 + 4 * btD ^ n) ^ n) ^ 3 - 1) * (56 * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) ≤
      (2 : ℝ) ^ (-((n : ℝ) / 300)) * (3 / 4 * (q ^ (n ^ 2 / 4) * ((n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2)))) := by
  filter_upwards [lin_exp 100 (ε := 1 / 1200) (by norm_num), eventually_ge_atTop 1] with n h1 hn q hq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (2 : ℝ) ^ (1 / 1200 * (n : ℝ)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (2 : ℝ) ^ (-((n : ℝ) / 300)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = btD ^ n := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact pow_pos btD_pos n
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg1 : g ≤ 1 := by rw [hg]; exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hbg : b * (p * p) = g := by
    rw [hb, hp, hg]; unfold btD
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  rw [← hp] at h1
  have h3 : b * ((100 * (n : ℝ)) * (100 * n)) ≤ g := by
    rw [← hbg]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h1 (by positivity) (by linarith)) hb0.le
  rw [← hb, ← hg]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 3 * n * (4 * b) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyn : 10000 * (n * y) ≤ 12 * g := by rw [hy]; linarith
  have hy1 : y ≤ 1 := by nlinarith
  have h4 : ((1 + 4 * b) ^ n) ^ 3 - 1 ≤ 2 * y := by
    have e1 : ((1 + 4 * b) ^ n) ^ 3 ≤ Real.exp y := by
      have : 1 + 4 * b ≤ Real.exp (4 * b) := by linarith [Real.add_one_le_exp (4 * b)]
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
  rw [← hB]
  have h6 : 2 * y * (56 * 2 ^ n) ≤ g * (3 / 4 * C) := by
    calc 2 * y * (56 * 2 ^ n) ≤ 2 * y * (56 * ((n + 1) * C)) := by gcongr
      _ ≤ 2 * y * (56 * ((2 * n) * C)) := by gcongr; linarith
      _ = 224 * (n * y) * C := by ring
      _ ≤ (3 / 4 * g) * C := mul_le_mul_of_nonneg_right (by linarith) hC0
      _ = _ := by ring
  calc _ ≤ 2 * y * (56 * 2 ^ n * B) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (2 * y * (56 * 2 ^ n)) * B := by ring
    _ ≤ g * (3 / 4 * C) * B := mul_le_mul_of_nonneg_right h6 hB0
    _ = _ := by rw [hB]; ring

/-- A real number of the size of "few" against `T`. -/
theorem num_vs_T : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 1 / 100 → (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2) ≤
    (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [eventually_ge_atTop (10 ^ 10)] with n hn b hb
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have e4 : (10 : ℝ) ^ 10 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  refine (mm (pw (E := 10 * (n : ℝ)) (by norm_num) two_one.le (le_of_eq (by push_cast; ring))) le_rfl (by positivity)).trans
    ((Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans (mml le_rfl (T_low2 hb n)))
  rw [sq]; linarith

end
end QGCD
#print axioms QGCD.num_blockD
#print axioms QGCD.num_lowD
#print axioms QGCD.num_endD
#print axioms QGCD.num_vs_T
