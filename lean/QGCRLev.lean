import QGCWM
import QGCWComb
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The two end levels with the weight `q^(-τ |Θ0| |Θ3|)`, `τ = 1/50` (paper, Lemma "levsum", first half)

The text splits at `log² n` elements; here at the constant `1000`, which costs a factor `2^(n/10^4)` (harmless: the gain is `2^(-g k n)`). -/

namespace QGCR
open Finset Filter QGCW
open scoped Classical Topology
noncomputable section

/-- `x = q^(-1/50)` for `q >= 1.99`. -/
theorem tau_x {q : ℝ} (hq : 199 / 100 ≤ q) : 0 < q ^ (-(1 / 50) : ℝ) ∧ q ^ (-(1 / 50) : ℝ) ≤ 987 / 1000 ∧ (q ^ (-(1 / 50) : ℝ)) ^ 1000 ≤ 1 / 10 ^ 5 := by
  have q0 : 0 < q := by linarith
  have h1 : (q ^ (-(1 / 50) : ℝ)) ^ 50 = q⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_neg_one]; norm_num
  have h2 : q⁻¹ ≤ 100 / 199 := by rw [inv_le_comm₀ q0 (by norm_num)]; norm_num; linarith
  have h0 : 0 < q ^ (-(1 / 50) : ℝ) := Real.rpow_pos_of_pos q0 _
  refine ⟨h0, le_of_pow_le_pow_left₀ (show (50 : ℕ) ≠ 0 by norm_num) (by norm_num) (h1.le.trans (h2.trans (by norm_num))), ?_⟩
  have h3 : (q ^ (-(1 / 50) : ℝ)) ^ 1000 = q⁻¹ ^ 20 := by rw [← h1, ← pow_mul]
  rw [h3]
  exact (pow_le_pow_left₀ (inv_pos.2 q0).le h2 20).trans (by norm_num)

theorem few_sub {n : ℕ} (P : Finset (Fin n)) (d : ℕ) : ((P.powerset.filter fun L => L.card ≤ d).card : ℝ) ≤ 3 * ((n : ℝ) + 1) ^ d := by
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := small_sets P d (x := ((n : ℝ) + 1)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  rw [inv_inv] at h
  refine h.trans ?_
  have h1 : (1 + ((n : ℝ) + 1)⁻¹) ^ P.card ≤ 3 := by
    have a1 : 1 + ((n : ℝ) + 1)⁻¹ ≤ Real.exp (((n : ℝ) + 1)⁻¹) := by have := Real.add_one_le_exp (((n : ℝ) + 1)⁻¹); linarith
    have a2 : (P.card : ℝ) ≤ n := by have := card_le_univ P; rw [Fintype.card_fin] at this; exact_mod_cast this
    calc _ ≤ Real.exp (((n : ℝ) + 1)⁻¹) ^ P.card := pow_le_pow_left₀ (by positivity) a1 _
      _ = Real.exp (P.card * ((n : ℝ) + 1)⁻¹) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by rw [← div_eq_mul_inv, div_le_one n0]; linarith)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The three ranges of `|L|`. -/
theorem ends_split {n : ℕ} (P Q : Finset (Fin n)) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 987 / 1000) (h2 : x ^ 1000 ≤ 1 / 10 ^ 5) :
    ∑ L ∈ P.powerset, ∑ K ∈ Q.powerset, x ^ (L.card * K.card) ≤
      2 ^ Q.card + 3 * ((n : ℝ) + 1) ^ 1000 * (1987 / 1000) ^ Q.card + 2 ^ P.card * (1 + 1 / 10 ^ 5) ^ Q.card := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1987 / 1000) ^ Q.card := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + 1 / 10 ^ 5) ^ Q.card := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have a0 : (0 : ℝ) ≤ 2 ^ Q.card := by positivity
  have h3 : ∀ L ∈ P.powerset, ∑ K ∈ Q.powerset, x ^ (L.card * K.card) ≤
      (if L = ∅ then (2 : ℝ) ^ Q.card else 0) + (if L.card ≤ 1000 then b else 0) + c := by
    intro L _
    have e1 : ∑ K ∈ Q.powerset, x ^ (L.card * K.card) = (1 + x ^ L.card) ^ Q.card := by
      rw [← sum_pow_card]; exact sum_congr rfl fun K _ => pow_mul _ _ _
    have x1 : x ≤ 1 := h1.trans (by norm_num)
    rw [e1]
    by_cases k1 : L = ∅
    · have t1 : (if L.card ≤ 1000 then b else 0) = b := if_pos (by rw [k1, card_empty]; norm_num)
      have t2 : (1 + x ^ L.card) ^ Q.card = 2 ^ Q.card := by rw [k1, card_empty, pow_zero]; norm_num
      rw [if_pos k1, t1, t2]; linarith
    · have k2 : 1 ≤ L.card := card_pos.2 (nonempty_iff_ne_empty.2 k1)
      rw [if_neg k1]
      by_cases k3 : L.card ≤ 1000
      · have k4 : x ^ L.card ≤ 987 / 1000 := (pow_le_of_le_one h0.le x1 (by omega)).trans h1
        have k5 : (1 + x ^ L.card) ^ Q.card ≤ b := by rw [hb]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [if_pos k3]; linarith
      · have k4 : x ^ L.card ≤ 1 / 10 ^ 5 := (pow_le_pow_of_le_one h0.le x1 (by omega)).trans h2
        have k5 : (1 + x ^ L.card) ^ Q.card ≤ c := by rw [hc]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [if_neg k3]; linarith
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (empty_mem_powerset _), ← sum_filter, sum_const, sum_const, card_powerset,
    nsmul_eq_mul, nsmul_eq_mul]
  have h4 := mul_le_mul_of_nonneg_right (few_sub P 1000) b0
  rw [← hb, ← hc]
  push_cast
  generalize ((n : ℝ) + 1) ^ 1000 = p at h4 ⊢
  linarith

end
end QGCR
#print axioms QGCR.tau_x
#print axioms QGCR.ends_split
