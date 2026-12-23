import QGCENum
import QGCUInv

/-! # Isomorphism classes, step 6: numbers (block factor `2^(-n k/500)`, `k ≤ 3a`), the sum over all permutations -/

namespace QGCU
open Finset QGCW QGCD QGCE Filter
open scoped Classical
noncomputable section

theorem num_nineU {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (a μ : ℝ), (k : ℝ) ≤ 69 / 10000 * n →
    C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k * (2 : ℝ) ^ (μ * k - 147 / 10000 * n * a) ≤
      (2 : ℝ) ^ (μ * k + 174 / 10 ^ 5 * ((n : ℝ) * k) + 1 / 10 ^ 6 * n - 147 / 10000 * n * a) := by
  filter_upwards [lin_exp C (ε := 1 / 10 ^ 6) (by norm_num), lin_exp 36 (ε := 1 / 10 ^ 6) (by norm_num), eventually_ge_atTop (10 ^ 7)]
    with n h1 h2 hn k a μ hk
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have e1 : (k : ℝ) * k ≤ 69 / 10000 * n * k := mul_le_mul_of_nonneg_right hk hk0
  have e2 : (10 : ℝ) ^ 7 * k ≤ n * k := mul_le_mul_of_nonneg_right hn' hk0
  have h1' : C ≤ (2 : ℝ) ^ (1 / 10 ^ 6 * (n : ℝ)) := le_trans (by nlinarith) h1
  refine (mm (mm (mm h1' le_rfl (by positivity)) (pw (E := 1 / 10 ^ 6 * ((n : ℝ) * k)) (by positivity) h2 (le_of_eq (by ring)))
    (by positivity)) le_rfl (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  rw [sq]; linarith

theorem num_blockU {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ (k x0 d0 a μ : ℕ) (q : ℝ), 1 ≤ k → (k : ℝ) ≤ 69 / 10000 * n → x0 ≤ k →
    d0 ≤ k → x0 ≤ a → a ≤ k → k ≤ 3 * a → μ ≤ n → (2 : ℝ) ^ (1 - 182 / 10 ^ 7 : ℝ) ≤ q →
    (2 : ℝ) ^ x0 * (2 ^ d0 * (gG ^ (2 * x0 * n) * ((2 / q) ^ (4 * k * n) * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k *
      (2 : ℝ) ^ ((μ : ℝ) * k - 147 / 10000 * n * a)) + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n)))) ≤
      (2 : ℝ) ^ (-((n : ℝ) * k / 500)) * q ^ (μ * k) := by
  filter_upwards [num_nineU hC, eventually_ge_atTop (10 ^ 7)] with n h hn k x0 d0 a μ q hk1 hk hx hd hxa hak ha hμ hq
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hx' : (x0 : ℝ) ≤ k := by exact_mod_cast hx
  have hd' : (d0 : ℝ) ≤ k := by exact_mod_cast hd
  have hxa' : (x0 : ℝ) ≤ a := by exact_mod_cast hxa
  have hak' : (a : ℝ) ≤ k := by exact_mod_cast hak
  have ha' : (k : ℝ) ≤ 3 * a := by exact_mod_cast ha
  have hμ' : (μ : ℝ) ≤ n := by exact_mod_cast hμ
  have e6 : (n : ℝ) * x0 ≤ n * a := mul_le_mul_of_nonneg_left hxa' hn0
  have e7 : (n : ℝ) * a ≤ n * k := mul_le_mul_of_nonneg_left hak' hn0
  have e1 : (10 : ℝ) ^ 7 * k ≤ n * k := mul_le_mul_of_nonneg_right hn' (by linarith)
  have e2 : (n : ℝ) * k ≤ n * (3 * a) := mul_le_mul_of_nonneg_left ha' hn0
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
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = -((n : ℝ) * k / 500) + (1 - 182 / 10 ^ 7) * ((μ : ℝ) * k) := ⟨_, rfl⟩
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
    _ = (2 : ℝ) ^ (-((n : ℝ) * k / 500)) * (2 : ℝ) ^ ((1 - 182 / 10 ^ 7) * ((μ : ℝ) * k)) := by rw [hG, Real.rpow_add two_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)


def btU : ℝ := (2 : ℝ) ^ (-(1 / 500 : ℝ))
theorem btU_pos : 0 < btU := by unfold btU; positivity
theorem btU_pow (n k : ℕ) : btU ^ (n * k) = (2 : ℝ) ^ (-((n : ℝ) * k / 500)) := by
  unfold btU
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring

/-- `κ = 2^(-n/1600)`: weight per exposed element. -/
def kU (n : ℕ) : ℝ := (2 : ℝ) ^ (-((n : ℝ) / 1600))
theorem kU_pos (n : ℕ) : 0 < kU n := Real.rpow_pos_of_pos (by norm_num) _
theorem kU_le (n : ℕ) : kU n ≤ 1 := by
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

theorem rho_leU : ∀ᶠ n : ℕ in atTop, 4 * btU ^ n ≤ kU n ^ 3 := by
  filter_upwards [eventually_ge_atTop (10 ^ 5)] with n hn
  have hn' : (10 : ℝ) ^ 5 ≤ n := by exact_mod_cast hn
  have g3 : btU ^ n ≤ (2 : ℝ) ^ (-(1 / 500) * (n : ℝ)) := pw btU_pos.le (le_of_eq rfl) le_rfl
  have g4 : kU n ^ 3 = (2 : ℝ) ^ (-((n : ℝ) / 1600) * 3) := by
    unfold kU; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
  rw [g4]
  exact (mm h4 g3 (pow_pos btU_pos n).le).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

/-- `n^3 κ` is small. -/
theorem kU_small : ∀ᶠ n : ℕ in atTop, 10 ^ 4 * (n : ℝ) ^ 3 * kU n ≤ (2 : ℝ) ^ (-((n : ℝ) / 1700)) := by
  filter_upwards [lin_exp 100 (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num), eventually_ge_atTop 1] with n h1 hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have k0 := kU_pos n
  have h2 := mm h1 (mm h1 (mm h1 (le_of_eq (rfl : kU n = _)) k0.le) (by positivity)) (by positivity)
  refine le_trans ?_ (h2.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
  have : 0 ≤ (n : ℝ) ^ 3 * kU n := by positivity
  nlinarith

theorem kU_end : ∀ᶠ n : ℕ in atTop, ∀ (q : ℝ), 0 ≤ q →
    ((1 + kU n) ^ n) ^ 4 * (56 * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) ≤
      300 * n * (3 / 4 * (q ^ (n ^ 2 / 4) * ((n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2)))) := by
  filter_upwards [kU_small, eventually_ge_atTop 1] with n h1 hn q hq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have k0 := kU_pos n
  have c0 : 10 ^ 4 * (n : ℝ) ^ 3 * kU n ≤ 1 := h1.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have c1 : 8 * ((n : ℝ) * kU n) ≤ 1 := by
    have : (n : ℝ) * kU n ≤ (n : ℝ) ^ 3 * kU n := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n : ℝ) - 1), mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hn')]) k0.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) k0.le]
  have c3 : ((1 + kU n) ^ n) ^ 4 ≤ 2 := by
    rw [← pow_mul]
    have := pow_small (x := kU n) (M := n * 4) k0.le (by push_cast; nlinarith) (kU_le n)
    push_cast at this; linarith
  have c4 := choose_mid n
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (n.choose (n / 2) : ℝ) := ⟨_, rfl⟩
  rw [← hc] at c4 ⊢
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have c5 : (2 : ℝ) * (56 * 2 ^ n) ≤ 225 * n * c := by nlinarith [mul_le_mul_of_nonneg_right hn' hc0]
  calc _ = ((1 + kU n) ^ n) ^ 4 * (56 * 2 ^ n * P) := by rw [hP]
    _ ≤ 2 * (56 * 2 ^ n * P) := mul_le_mul_of_nonneg_right c3 (by positivity)
    _ = 2 * (56 * 2 ^ n) * P := by ring
    _ ≤ 225 * n * c * P := mul_le_mul_of_nonneg_right c5 hP0
    _ = _ := by rw [hP]; ring

/-- The sum over the permutations, by the number of moved points. -/
theorem sum_alpha (n : ℕ) {κ : ℝ} (h0 : 0 ≤ κ) (h01 : κ ≤ 1) : ∑ α : Equiv.Perm (Fin n), κ ^ α.support.card ≤ (1 + n * κ) ^ n := by
  have h1 : ∀ α : Equiv.Perm (Fin n), κ ^ α.support.card = ∏ v, (if α v = v then 1 else κ) := fun α => by
    rw [prod_ite, prod_const_one, one_mul, prod_const]; congr 2
  have h2 : ∑ α : Equiv.Perm (Fin n), ∏ v, (if α v = v then 1 else κ) ≤ ∑ f : Fin n → Fin n, ∏ v, (if f v = v then 1 else κ) := by
    have e := sum_image (s := (univ : Finset (Equiv.Perm (Fin n)))) (g := fun α => (α : Fin n → Fin n)) (f := fun f => ∏ v, (if f v = v then (1 : ℝ) else κ))
      (DFunLike.coe_injective.injOn)
    rw [← e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ => prod_nonneg fun v _ => by split_ifs <;> [exact zero_le_one; exact h0]
  have h3 := prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin n))) (fun v u => if u = v then (1 : ℝ) else κ)
  rw [Fintype.piFinset_univ] at h3
  rw [sum_congr rfl fun α _ => h1 α]
  have h4 : ∀ v : Fin n, ∑ u : Fin n, (if u = v then (1 : ℝ) else κ) = 1 - κ + n * κ := fun v => by
    rw [sum_congr rfl fun u _ => (show (if u = v then (1 : ℝ) else κ) = (if u = v then 1 - κ else 0) + κ by split_ifs <;> ring),
      sum_add_distrib, sum_ite_eq' univ v, if_pos (mem_univ v), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [prod_congr rfl fun v _ => h4 v, prod_const, card_univ, Fintype.card_fin] at h3
  have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h0
  exact h2.trans (h3.symm.le.trans (pow_le_pow_left₀ (by linarith) (by linarith) n))

theorem sum_alpha_ne : ∀ᶠ n : ℕ in atTop, ∑ α ∈ (univ : Finset (Equiv.Perm (Fin n))).filter (· ≠ 1), kU n ^ α.support.card * (300 * n) ≤ (2 : ℝ) ^ (-((n : ℝ) / 1700)) := by
  filter_upwards [kU_small, eventually_ge_atTop 1] with n h1 hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have k0 := kU_pos n
  have c0 : 10 ^ 4 * (n : ℝ) ^ 3 * kU n ≤ 1 := h1.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have c2 : (n : ℝ) * (n * kU n) ≤ (n : ℝ) ^ 3 * kU n := by
    have : (n : ℝ) * n ≤ (n : ℝ) ^ 3 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) n)]
    nlinarith [mul_le_mul_of_nonneg_right this k0.le]
  have c3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 * kU n := by positivity
  have c4 : (n : ℝ) * kU n ≤ n * (n * kU n) := le_mul_of_one_le_left (by positivity) hn'
  have h2 := sum_alpha n k0.le (kU_le n)
  have h3 := pow_small (x := n * kU n) (M := n) (by positivity) (by nlinarith) (by nlinarith)
  have h4 : ∑ α ∈ (univ : Finset (Equiv.Perm (Fin n))).filter (· ≠ 1), kU n ^ α.support.card = ∑ α : Equiv.Perm (Fin n), kU n ^ α.support.card - 1 := by
    rw [filter_ne' univ (1 : Equiv.Perm (Fin n)), ← add_sum_erase univ _ (mem_univ (1 : Equiv.Perm (Fin n)))]
    simp
  rw [← sum_mul, h4]
  refine le_trans ?_ h1
  have h5 : ∑ α : Equiv.Perm (Fin n), kU n ^ α.support.card - 1 ≤ 2 * (n * (n * kU n)) := by linarith
  calc _ ≤ 2 * (n * (n * kU n)) * (300 * n) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = 600 * ((n : ℝ) ^ 3 * kU n) := by ring
    _ ≤ _ := by nlinarith

end
end QGCU
#print axioms QGCU.num_blockU
#print axioms QGCU.sum_alpha_ne
