import QGCEBlk
import QGCDNumD
import QGCKTerms

/-! # Numbers: one block has the factor `2^(-n k/250)`; the sum over the exposed sets has `2^(-n/600)` -/

namespace QGCE
open Finset QGCW QGCD Filter
open scoped Classical
noncomputable section

theorem gG_le : gG ≤ (2 : ℝ) ^ (13 / 10 ^ 4 : ℝ) := by
  have g1 : Real.log 2 * (13 / 10 ^ 4) + 1 ≤ (2 : ℝ) ^ (13 / 10 ^ 4 : ℝ) := by
    rw [Real.rpow_def_of_pos two_pos]; exact Real.add_one_le_exp _
  have g2 := Real.log_two_gt_d9
  refine le_trans ?_ g1
  unfold gG; norm_num at g2 ⊢; linarith

/-- Weights against the gain, with the cost of the blocks. -/
theorem num_blockW {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ (k x0 d0 a μ : ℕ) (q : ℝ), 1 ≤ k → (k : ℝ) ≤ 68 / 10000 * n → x0 ≤ k →
    d0 ≤ k → x0 ≤ a → a ≤ k → k ≤ 2 * a → μ ≤ n → (2 : ℝ) ^ (1 - 182 / 10 ^ 7 : ℝ) ≤ q →
    (2 : ℝ) ^ x0 * (2 ^ d0 * (gG ^ (2 * x0 * n) * ((2 / q) ^ (4 * k * n) * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k *
      (2 : ℝ) ^ ((μ : ℝ) * k - 147 / 10000 * n * a)) + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n)))) ≤
      (2 : ℝ) ^ (-((n : ℝ) * k / 250)) * q ^ (μ * k) := by
  filter_upwards [num_nineD hC, eventually_ge_atTop (10 ^ 7)] with n h hn k x0 d0 a μ q hk1 hk hx hd hxa hak ha hμ hq
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hx' : (x0 : ℝ) ≤ k := by exact_mod_cast hx
  have hd' : (d0 : ℝ) ≤ k := by exact_mod_cast hd
  have hxa' : (x0 : ℝ) ≤ a := by exact_mod_cast hxa
  have hak' : (a : ℝ) ≤ k := by exact_mod_cast hak
  have ha' : (k : ℝ) ≤ 2 * a := by exact_mod_cast ha
  have hμ' : (μ : ℝ) ≤ n := by exact_mod_cast hμ
  have e6 : (n : ℝ) * x0 ≤ n * a := mul_le_mul_of_nonneg_left hxa' hn0
  have e7 : (n : ℝ) * a ≤ n * k := mul_le_mul_of_nonneg_left hak' hn0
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
  have t0' : (2 : ℝ) ^ d0 ≤ (2 : ℝ) ^ (k : ℝ) := pw (by norm_num) two_one.le (by linarith)
  have tg : gG ^ (2 * x0 * n) ≤ (2 : ℝ) ^ (26 / 10 ^ 4 * ((n : ℝ) * a)) := pw gG_pos.le gG_le (by push_cast; linarith)
  have t1 := mm (pw (N := 4 * k * n) (E := 4 * (182 / 10 ^ 7) * ((n : ℝ) * k)) (by positivity) a1 (le_of_eq (by push_cast; ring)))
    (h k a μ hk) (by positivity)
  have t2 := mm (pw (N := 4 * k * n) (E := -(1 - 182 / 10 ^ 7) * (4 * ((n : ℝ) * k))) (by positivity) a2 (le_of_eq (by push_cast; ring)))
    (pw (b := 2) (N := 2 * k * n) (E := 2 * ((n : ℝ) * k)) (by norm_num) two_one.le (le_of_eq (by push_cast; ring))) (by positivity)
  have low : (2 : ℝ) ^ ((1 - 182 / 10 ^ 7) * ((μ : ℝ) * k)) ≤ q ^ (μ * k) := pwl hq (le_of_eq (by push_cast; ring))
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = -((n : ℝ) * k / 250) + (1 - 182 / 10 ^ 7) * ((μ : ℝ) * k) := ⟨_, rfl⟩
  have s1 := t1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ G - k - k - 26 / 10 ^ 4 * ((n : ℝ) * a) - 1 by rw [hG]; linarith))
  have s2 := t2.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ G - k - k - 26 / 10 ^ 4 * ((n : ℝ) * a) - 1 by rw [hG]; linarith))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 26 / 10 ^ 4 * ((n : ℝ) * a) := ⟨_, rfl⟩
  rw [← hM] at s1 s2 tg
  have s3 : (2 : ℝ) ^ (k : ℝ) * ((2 : ℝ) ^ (k : ℝ) * ((2 : ℝ) ^ M * (2 * (2 : ℝ) ^ (G - k - k - M - 1)))) = (2 : ℝ) ^ G := by
    have e : G = (k : ℝ) + (k + (M + (1 + (G - k - k - M - 1)))) := by ring
    conv_rhs => rw [e]
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
  have hgg : 0 ≤ gG ^ (2 * x0 * n) := pow_nonneg gG_pos.le _
  calc _ ≤ (2 : ℝ) ^ (k : ℝ) * ((2 : ℝ) ^ (k : ℝ) * ((2 : ℝ) ^ M * (2 * (2 : ℝ) ^ (G - k - k - M - 1)))) := by
        refine mul_le_mul t0 (mul_le_mul t0' (mul_le_mul tg (by linarith) (by positivity) (by positivity)) ?_ (by positivity)) ?_ (by positivity)
        · exact mul_nonneg hgg (by positivity)
        · exact mul_nonneg (by positivity) (mul_nonneg hgg (by positivity))
    _ = (2 : ℝ) ^ G := s3
    _ = (2 : ℝ) ^ (-((n : ℝ) * k / 250)) * (2 : ℝ) ^ ((1 - 182 / 10 ^ 7) * ((μ : ℝ) * k)) := by rw [hG, Real.rpow_add two_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

/-- Many low or poor elements, in numbers. -/
theorem num_lowW {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ (k x dd μ E : ℕ), (k : ℝ) ≤ 68 / 10000 * n → k ≤ 2 * x + dd →
    E + μ * k ≤ n ^ 2 / 4 → 8 / 10000 * (n : ℝ) - 1 ≤ dd →
    2 ^ E * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k *
      (2 : ℝ) ^ ((μ : ℝ) * k - 147 / 10000 * n * ((x + dd : ℕ) : ℝ))) ≤ (2 : ℝ) ^ ((1 / 4 - 600 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  filter_upwards [num_nineD hC, eventually_ge_atTop (10 ^ 7)] with n h hn k x dd μ E hk hkx hE hd
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) * k ≤ n * (2 * x + dd) := mul_le_mul_of_nonneg_left (by exact_mod_cast hkx) hn0
  have e2 : (n : ℝ) * (8 / 10000 * n - 1) ≤ n * dd := mul_le_mul_of_nonneg_left hd hn0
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

def btW : ℝ := (2 : ℝ) ^ (-(1 / 250 : ℝ))
theorem btW_pos : 0 < btW := by unfold btW; positivity
theorem btW_pow (n k : ℕ) : btW ^ (n * k) = (2 : ℝ) ^ (-((n : ℝ) * k / 250)) := by
  unfold btW
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring

/-- `κ = 2^(-n/510)`: weight per exposed element in the last sum. -/
def kW (n : ℕ) : ℝ := (2 : ℝ) ^ (-((n : ℝ) / 510))
theorem kW_pos (n : ℕ) : 0 < kW n := Real.rpow_pos_of_pos (by norm_num) _
theorem kW_le (n : ℕ) : kW n ≤ 1 := by
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

theorem rho_leW : ∀ᶠ n : ℕ in atTop, 4 * btW ^ n ≤ kW n ^ 2 := by
  filter_upwards [eventually_ge_atTop (10 ^ 5)] with n hn
  have hn' : (10 : ℝ) ^ 5 ≤ n := by exact_mod_cast hn
  have g3 : btW ^ n ≤ (2 : ℝ) ^ (-(1 / 250) * (n : ℝ)) := pw btW_pos.le (le_of_eq rfl) le_rfl
  have g4 : kW n ^ 2 = (2 : ℝ) ^ (-((n : ℝ) / 510) * 2) := by
    unfold kW; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
  rw [g4]
  exact (mm h4 g3 (pow_pos btW_pos n).le).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

theorem kW_end : ∀ᶠ n : ℕ in atTop, ∀ (q : ℝ), 0 ≤ q →
    (((1 + kW n) ^ n) ^ 4 - 1) * (56 * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) ≤
      (2 : ℝ) ^ (-((n : ℝ) / 600)) * (3 / 4 * (q ^ (n ^ 2 / 4) * ((n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2)))) := by
  filter_upwards [lin_exp 40 (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num), eventually_ge_atTop 1] with n h1 hn q hq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have k0 := kW_pos n
  have c1 : 40 * (n : ℝ) * kW n ≤ 1 := by
    refine (mm h1 (le_of_eq rfl) k0.le).trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have c2 : (40 * (n : ℝ)) * ((40 * (n : ℝ)) * kW n) ≤ (2 : ℝ) ^ (-((n : ℝ) / 600)) := by
    refine (mm h1 (mm h1 (le_of_eq rfl) k0.le) (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have c3 : ((1 + kW n) ^ n) ^ 4 ≤ 1 + 8 * (n * kW n) := by
    rw [← pow_mul]
    have := pow_small (x := kW n) (M := n * 4) k0.le (by push_cast; nlinarith) (kW_le n)
    push_cast at this; linarith
  have c4 := choose_mid n
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (n.choose (n / 2) : ℝ) := ⟨_, rfl⟩
  rw [← hc] at c4 ⊢
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (2 : ℝ) ^ (-((n : ℝ) / 600)) := ⟨_, rfl⟩
  rw [← hg] at c2 ⊢
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have c5 : 8 * (n * kW n) * (56 * 2 ^ n) ≤ g * (3 / 4 * c) := by
    calc _ ≤ 8 * (n * kW n) * (56 * ((n + 1) * c)) := by gcongr
      _ ≤ 8 * (n * kW n) * (56 * ((2 * n) * c)) := by gcongr; linarith
      _ = 896 / 1600 * ((40 * (n : ℝ)) * ((40 * (n : ℝ)) * kW n)) * c := by ring
      _ ≤ 896 / 1600 * g * c := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (by rw [hg]; exact Real.rpow_nonneg (by norm_num) _ : (0 : ℝ) ≤ g) hc0]
  calc _ = (((1 + kW n) ^ n) ^ 4 - 1) * (56 * 2 ^ n) * P := by rw [hP]; ring
    _ ≤ 8 * (n * kW n) * (56 * 2 ^ n) * P := by gcongr; linarith
    _ ≤ g * (3 / 4 * c) * P := by gcongr
    _ = _ := by rw [hP]; ring

end
end QGCE
#print axioms QGCE.num_blockW
#print axioms QGCE.num_lowW
#print axioms QGCE.kW_end
