import QGCWExp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The three-layer sum `T n z` near `z = 1` (Lemma 11, first half)

`T n z = ((1+z)/2)^⌊n²/4⌋ · T n 1 · (1 + O(|z-1|))`, uniformly in `n`: no cancellation. -/

namespace QGCW
open Finset Filter
noncomputable section

/-- The three-layer sum of the text. -/
def T (n : ℕ) (z : ℂ) : ℂ := ∑ m ∈ range (n + 1), (n.choose m : ℂ) * 2 ^ (n - m) * (1 + z) ^ (m * (n - m))

/-- Its terms at `z = 1`. -/
def A (n m : ℕ) : ℝ := (n.choose m : ℝ) * 2 ^ (n - m) * 2 ^ (m * (n - m))
def T1 (n : ℕ) : ℝ := ∑ m ∈ range (n + 1), A n m

theorem A_nonneg (n m : ℕ) : 0 ≤ A n m := by unfold A; positivity

theorem N_eq (n : ℕ) : n ^ 2 / 4 = (n / 2) * (n - n / 2) := by
  rcases Nat.even_or_odd' n with ⟨p, rfl | rfl⟩
  · have h1 : 2 * p / 2 = p := by omega
    have h2 : 2 * p - p = p := by omega
    have h3 : (2 * p) ^ 2 = 4 * (p * p) := by ring
    rw [h1, h2, h3]; omega
  · have h1 : (2 * p + 1) / 2 = p := by omega
    have h2 : 2 * p + 1 - p = p + 1 := by omega
    have h3 : (2 * p + 1) ^ 2 = 4 * (p * (p + 1)) + 1 := by ring
    rw [h1, h2, h3]; omega

theorem gap_lo {n m : ℕ} (h : m ≤ n / 2) : ∃ e, n ^ 2 / 4 = m * (n - m) + e ∧ (n / 2 - m) ^ 2 ≤ e := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * (m + d) + k := ⟨n - 2 * (m + d), by omega⟩
  have h1 : n - (m + d) = m + d + k := by omega
  have h2 : n - m = m + 2 * d + k := by omega
  have h3 : m + d - m = d := by omega
  rw [N_eq, hd, h1, h2, h3]
  exact ⟨d ^ 2 + d * k, by ring, Nat.le_add_right _ _⟩

theorem mul_le_N {a b n : ℕ} (h : a + b = n) : a * b ≤ n ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num), ← h]
  have := sq_nonneg ((a : ℤ) - b)
  zify; nlinarith

theorem e_bound (e : ℕ) : (e : ℝ) * (51 / 100) ^ e ≤ 6 * (6 / 10) ^ e := by
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 / 17 by norm_num) e
  have h2 : (6 / 10 : ℝ) ^ e = (51 / 100) ^ e * (1 + 3 / 17) ^ e := by rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) < (51 / 100) ^ e := by positivity
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le, mul_nonneg h3.le (Nat.cast_nonneg (α := ℝ) e)]

theorem four_bound {d e : ℕ} (h : d ^ 2 ≤ e) : (4 : ℝ) ^ d * (6 / 10) ^ e ≤ 12 / 5 := by
  have h1 : (6 / 10 : ℝ) ^ e ≤ (6 / 10) ^ (d ^ 2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rcases Nat.lt_or_ge d 3 with h2 | h2
  · interval_cases d <;> norm_num
  · have h3 : (6 / 10 : ℝ) ^ d ≤ (6 / 10) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    have h4 : (4 : ℝ) ^ d * (6 / 10) ^ (d ^ 2) = (4 * (6 / 10) ^ d) ^ d := by rw [mul_pow, ← pow_mul, sq]
    rw [h4]
    refine (pow_le_one₀ (by positivity) ?_).trans (by norm_num)
    norm_num at h3 ⊢; linarith

/-- One term against the middle term. -/
theorem term_bound {n m e : ℕ} (hm : m ≤ n) (he : n ^ 2 / 4 = m * (n - m) + e) :
    A n m * (e * (102 / 100) ^ e) ≤ 15 * A n (n / 2) * (1 / 2) ^ ((n / 2 - m) + (m - n / 2)) := by
  have hc : (n.choose m : ℝ) ≤ n.choose (n / 2) := by exact_mod_cast Nat.choose_le_middle m n
  have h1 : A n m * (e * (102 / 100) ^ e) = (n.choose m : ℝ) * 2 ^ (n ^ 2 / 4) * (2 ^ (n - m) * (e * (51 / 100) ^ e)) := by
    have : (102 / 100 : ℝ) ^ e = 2 ^ e * (51 / 100) ^ e := by rw [← mul_pow]; norm_num
    unfold A; rw [this, he, pow_add]; ring
  have h2 : 15 * A n (n / 2) * (1 / 2) ^ ((n / 2 - m) + (m - n / 2)) =
      (n.choose (n / 2) : ℝ) * 2 ^ (n ^ 2 / 4) * (2 ^ (n - n / 2) * (15 * (1 / 2) ^ ((n / 2 - m) + (m - n / 2)))) := by
    unfold A; rw [N_eq]; ring
  rw [h1, h2]
  refine mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) ?_ (by positivity) (by positivity)
  have h3 := e_bound e
  rcases le_total m (n / 2) with h | h
  · obtain ⟨e', he', hd⟩ := gap_lo h
    have hee : e' = e := by omega
    subst hee
    have h4 := four_bound hd
    have h5 : n - m = (n - n / 2) + (n / 2 - m) := by omega
    have h6 : m - n / 2 = 0 := by omega
    rw [h5, h6, add_zero, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 : (2 : ℝ) ^ (n / 2 - m) = 4 ^ (n / 2 - m) * (1 / 2) ^ (n / 2 - m) := by rw [← mul_pow]; norm_num
    have h8 : (0 : ℝ) < (1 / 2) ^ (n / 2 - m) := by positivity
    calc (2 : ℝ) ^ (n / 2 - m) * (e' * (51 / 100) ^ e')
        ≤ 2 ^ (n / 2 - m) * (6 * (6 / 10) ^ e') := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 6 * (4 ^ (n / 2 - m) * (6 / 10) ^ e') * (1 / 2) ^ (n / 2 - m) := by rw [h7]; ring
      _ ≤ 15 * (1 / 2) ^ (n / 2 - m) := mul_le_mul_of_nonneg_right (by linarith) h8.le
  · have h5 : n - n / 2 = (n - m) + (m - n / 2) := by omega
    have h6 : n / 2 - m = 0 := by omega
    rw [h5, h6, zero_add, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 : (2 : ℝ) ^ (m - n / 2) * (15 * (1 / 2) ^ (m - n / 2)) = 15 := by
      rw [mul_left_comm, ← mul_pow]; norm_num
    have h8 : (6 / 10 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [h7]; linarith

theorem geoA (p : ℕ) : ∑ m ∈ range p, (1 / 2 : ℝ) ^ (p - m) ≤ 1 - (1 / 2) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ]
    have h : ∑ m ∈ range p, (1 / 2 : ℝ) ^ (p + 1 - m) = (1 / 2) * ∑ m ∈ range p, (1 / 2 : ℝ) ^ (p - m) := by
      rw [mul_sum]; refine sum_congr rfl fun m hm => ?_
      have : p + 1 - m = (p - m) + 1 := by have := mem_range.1 hm; omega
      rw [this, pow_succ]; ring
    have h2 : p + 1 - p = 1 := by omega
    rw [h, h2, pow_one, pow_succ]; linarith

theorem geoB (k : ℕ) : ∑ j ∈ range k, (1 / 2 : ℝ) ^ j ≤ 2 - 2 * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; linarith

theorem geo_both (n : ℕ) : ∑ m ∈ range (n + 1), (1 / 2 : ℝ) ^ ((n / 2 - m) + (m - n / 2)) ≤ 3 := by
  have h0 : n + 1 = n / 2 + (n + 1 - n / 2) := by omega
  rw [h0, sum_range_add]
  have h1 : ∑ m ∈ range (n / 2), (1 / 2 : ℝ) ^ ((n / 2 - m) + (m - n / 2)) = ∑ m ∈ range (n / 2), (1 / 2 : ℝ) ^ (n / 2 - m) :=
    sum_congr rfl fun m hm => by
      have : m - n / 2 = 0 := by have := mem_range.1 hm; omega
      rw [this, add_zero]
  have h2 : ∀ k, ∑ j ∈ range k, (1 / 2 : ℝ) ^ ((n / 2 - (n / 2 + j)) + (n / 2 + j - n / 2)) = ∑ j ∈ range k, (1 / 2 : ℝ) ^ j :=
    fun k => sum_congr rfl fun j _ => by
      have : (n / 2 - (n / 2 + j)) + (n / 2 + j - n / 2) = j := by omega
      rw [this]
  rw [h1, h2]
  have h3 := geoA (n / 2)
  have h4 := geoB (n + 1 - n / 2)
  have h5 : (0 : ℝ) < (1 / 2) ^ (n / 2) := by positivity
  have h6 : (0 : ℝ) < (1 / 2) ^ (n + 1 - n / 2) := by positivity
  linarith

theorem pow_sub_one_bound {ρ : ℂ} (h : ‖ρ - 1‖ ≤ 1 / 200) (e : ℕ) :
    ‖ρ ^ e - 1‖ ≤ e * ‖ρ - 1‖ * (201 / 200) ^ e := by
  have hr : ‖ρ‖ ≤ 201 / 200 := by
    calc ‖ρ‖ = ‖(ρ - 1) + 1‖ := by ring_nf
      _ ≤ ‖ρ - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 201 / 200 := by rw [norm_one]; linarith
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : ρ ^ (e + 1) - 1 = ρ ^ e * (ρ - 1) + (ρ ^ e - 1) := by ring
    have h2 : ‖ρ ^ e * (ρ - 1)‖ ≤ (201 / 200) ^ e * ‖ρ - 1‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr e) (norm_nonneg _)
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add h2 ih).trans ?_)
    have h3 : (0 : ℝ) ≤ (201 / 200) ^ e * ‖ρ - 1‖ := by positivity
    have h4 : (0 : ℝ) ≤ e * ((201 / 200) ^ e * ‖ρ - 1‖) := by positivity
    push_cast; rw [pow_succ]; nlinarith

theorem pow_gap {ρ : ℂ} (h : ‖ρ - 1‖ ≤ 1 / 200) (g e : ℕ) :
    ‖ρ ^ g - ρ ^ (g + e)‖ ≤ ‖ρ‖ ^ (g + e) * (‖ρ - 1‖ * (e * (102 / 100) ^ e)) := by
  have hr : 199 / 200 ≤ ‖ρ‖ := by
    have : ‖(1 : ℂ)‖ ≤ ‖ρ‖ + ‖ρ - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖ρ - (ρ - 1)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_one] at this; linarith
  have h1 : ρ ^ g - ρ ^ (g + e) = -(ρ ^ g * (ρ ^ e - 1)) := by rw [pow_add]; ring
  rw [h1, norm_neg, norm_mul, norm_pow]
  have h2 : (201 / 200 : ℝ) ^ e ≤ (102 / 100 * ‖ρ‖) ^ e := pow_le_pow_left₀ (by norm_num) (by linarith) e
  calc ‖ρ‖ ^ g * ‖ρ ^ e - 1‖ ≤ ‖ρ‖ ^ g * (e * ‖ρ - 1‖ * (102 / 100 * ‖ρ‖) ^ e) :=
        mul_le_mul_of_nonneg_left ((pow_sub_one_bound h e).trans
          (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

theorem T_eq (n : ℕ) (z : ℂ) : T n z = ∑ m ∈ range (n + 1), (A n m : ℂ) * ((1 + z) / 2) ^ (m * (n - m)) := by
  unfold T A
  refine sum_congr rfl fun m _ => ?_
  push_cast; rw [div_pow]
  have : (2 : ℂ) ^ (m * (n - m)) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

theorem T_one (n : ℕ) : T n 1 = (T1 n : ℂ) := by
  rw [T_eq]; unfold T1; push_cast
  refine sum_congr rfl fun m _ => ?_
  norm_num

theorem T1_ge (n : ℕ) : A n (n / 2) ≤ T1 n :=
  single_le_sum (f := fun m => A n m) (fun m _ => A_nonneg n m) (mem_range.2 (by omega))

/-- **Lemma 11, no cancellation.** -/
theorem T_approx {n : ℕ} {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 100) :
    ‖T n z - ((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1‖ ≤ 23 * ‖z - 1‖ * (‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * T1 n) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 + z) / 2 := ⟨_, rfl⟩
  have h1 : ‖ρ - 1‖ = ‖z - 1‖ / 2 := by
    have : ρ - 1 = (z - 1) / 2 := by rw [hρ]; ring
    rw [this, norm_div]; norm_num
  have h2 : ‖ρ - 1‖ ≤ 1 / 200 := by rw [h1]; linarith
  have h3 : T n z - ρ ^ (n ^ 2 / 4) * T n 1 =
      ∑ m ∈ range (n + 1), (A n m : ℂ) * (ρ ^ (m * (n - m)) - ρ ^ (n ^ 2 / 4)) := by
    rw [T_eq, T_one]; unfold T1; push_cast
    rw [mul_sum, ← sum_sub_distrib, ← hρ]
    exact sum_congr rfl fun m _ => by ring
  rw [← hρ, h3]
  have h4 : ∀ m ∈ range (n + 1), ‖(A n m : ℂ) * (ρ ^ (m * (n - m)) - ρ ^ (n ^ 2 / 4))‖ ≤
      ‖ρ‖ ^ (n ^ 2 / 4) * ‖ρ - 1‖ * (15 * A n (n / 2)) * (1 / 2) ^ ((n / 2 - m) + (m - n / 2)) := by
    intro m hm
    have hmn : m ≤ n := by have := mem_range.1 hm; omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (mul_le_N (show m + (n - m) = n by omega))
    have h5 := term_bound hmn he
    have h6 := pow_gap h2 (m * (n - m)) e
    rw [← he] at h6
    rw [norm_mul, Complex.norm_of_nonneg (A_nonneg n m)]
    have h7 : (0 : ℝ) ≤ ‖ρ‖ ^ (n ^ 2 / 4) * ‖ρ - 1‖ := by positivity
    calc A n m * ‖ρ ^ (m * (n - m)) - ρ ^ (n ^ 2 / 4)‖
        ≤ A n m * (‖ρ‖ ^ (n ^ 2 / 4) * (‖ρ - 1‖ * (e * (102 / 100) ^ e))) :=
          mul_le_mul_of_nonneg_left h6 (A_nonneg n m)
      _ = ‖ρ‖ ^ (n ^ 2 / 4) * ‖ρ - 1‖ * (A n m * (e * (102 / 100) ^ e)) := by ring
      _ ≤ _ := by rw [mul_assoc _ (15 * A n (n / 2))]; exact mul_le_mul_of_nonneg_left h5 h7
  refine (norm_sum_le _ _).trans ((sum_le_sum h4).trans ?_)
  rw [← mul_sum]
  have h8 := geo_both n
  have h9 := T1_ge n
  have h10 := A_nonneg n (n / 2)
  have h11 : (0 : ℝ) ≤ ‖ρ‖ ^ (n ^ 2 / 4) * ‖ρ - 1‖ := by positivity
  calc ‖ρ‖ ^ (n ^ 2 / 4) * ‖ρ - 1‖ * (15 * A n (n / 2)) * ∑ m ∈ range (n + 1), (1 / 2 : ℝ) ^ ((n / 2 - m) + (m - n / 2))
      ≤ ‖ρ‖ ^ (n ^ 2 / 4) * ‖ρ - 1‖ * (15 * T1 n) * 3 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h11) h8 (by positivity) ?_
        exact mul_nonneg h11 (by linarith)
    _ = 45 / 2 * ‖z - 1‖ * (‖ρ‖ ^ (n ^ 2 / 4) * T1 n) := by rw [h1]; ring
    _ ≤ _ := by
        have h12 : (0 : ℝ) ≤ ‖z - 1‖ * (‖ρ‖ ^ (n ^ 2 / 4) * T1 n) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (by linarith))
        nlinarith

theorem choose_mid (n : ℕ) : (2 : ℝ) ^ n ≤ (n + 1) * n.choose (n / 2) := by
  have h : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
    rw [← Nat.sum_range_choose]
    refine (sum_le_sum fun m _ => Nat.choose_le_middle m n).trans ?_
    simp
  exact_mod_cast h

/-- Lower bound for the three-layer sum. -/
theorem T_lower {n : ℕ} {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 100) :
    3 / 4 * (‖1 + z‖ ^ (n ^ 2 / 4) * ((n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2))) ≤ ‖T n z‖ := by
  have h1 := T_approx (n := n) hz
  have h2 : ‖((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1‖ = ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * T1 n := by
    rw [T_one, norm_mul, norm_pow, Complex.norm_of_nonneg ((A_nonneg _ _).trans (T1_ge n))]
  have h3 : ‖((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1‖ ≤ ‖T n z‖ +
      ‖T n z - ((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1‖ := by
    have := norm_sub_le (T n z) (T n z - ((1 + z) / 2) ^ (n ^ 2 / 4) * T n 1)
    rwa [sub_sub_cancel] at this
  have h4 : ‖1 + z‖ ^ (n ^ 2 / 4) * ((n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2)) =
      ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * A n (n / 2) := by
    unfold A; rw [← N_eq, norm_div, div_pow]
    have : (2 : ℝ) ^ (n ^ 2 / 4) ≠ 0 := by positivity
    simp only [Complex.norm_ofNat]
    field_simp
  have h5 : ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * A n (n / 2) ≤ ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * T1 n :=
    mul_le_mul_of_nonneg_left (T1_ge n) (by positivity)
  have h6 : 0 ≤ ‖(1 + z) / 2‖ ^ (n ^ 2 / 4) * T1 n := (mul_nonneg (by positivity) (A_nonneg n (n / 2))).trans h5
  rw [h2] at h3; rw [h4]
  nlinarith

theorem T_ne_zero {n : ℕ} {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 100) : T n z ≠ 0 := by
  have h1 := T_lower (n := n) hz
  have h2 : 0 < ‖1 + z‖ := by
    have : ‖(2 : ℂ)‖ ≤ ‖1 + z‖ + ‖z - 1‖ := by
      calc ‖(2 : ℂ)‖ = ‖(1 + z) - (z - 1)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [Complex.norm_ofNat] at this; linarith
  have h3 : 0 < (n.choose (n / 2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h4 : 0 < ‖T n z‖ := lt_of_lt_of_le (by positivity) h1
  exact norm_pos_iff.1 h4

end
end QGCW
#print axioms QGCW.T_approx
#print axioms QGCW.T_lower
#print axioms QGCW.T_ne_zero
