import QGCUMain

/-! # Isomorphism classes, step 9: the sum over all permutations -/

namespace QGCU
open Finset QGCW QGCD QGCE Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- **The sum over all permutations is the term of the identity**, up to the relative error `2^(-n/1800)`. -/
theorem all_perm : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℂ, Wt 4 2 w → ∀ b : ℝ, |b| ≤ 1 / 100 →
    ‖∑ α : Equiv.Perm (Fin n), Zi α (Complex.exp (b * Complex.I)) w - Zi (1 : Equiv.Perm (Fin n)) (Complex.exp (b * Complex.I)) w‖ ≤
      (2 : ℝ) ^ (-((n : ℝ) / 1800)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [Zi_small, inv_few, few_vs_T, sum_alpha_ne, lin_exp 1 (show (0 : ℝ) < 1 / 10 ^ 9 by norm_num), eventually_ge_atTop (10 ^ 10)]
    with n h1 h2 h3 h4 h5 hn w hw b hb
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have f1 : (10 : ℝ) ^ 10 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  have h1 := h1 w hw b hb
  have h3 := h3 b hb
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (b * Complex.I) := ⟨_, rfl⟩
  rw [← hz] at h1 h3 ⊢
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  rw [← hp] at h3
  simp only [← hp] at h1
  have hT0 : 0 ≤ ‖T n z‖ := norm_nonneg _
  have each : ∀ α ∈ (univ : Finset (Equiv.Perm (Fin n))).filter (· ≠ 1), ‖Zi α z w‖ ≤ (kU n ^ α.support.card * (300 * n) + 8 * p) * ‖T n z‖ := by
    intro α hα
    have hne : α ≠ 1 := (mem_filter.1 hα).2
    have hc : 1 ≤ α.support.card := card_pos.2 (nonempty_iff_ne_empty.2 fun h => hne (Equiv.Perm.support_eq_empty_iff.1 h))
    rcases le_or_gt (α.support.card : ℝ) (n / 10 ^ 4) with hs | hs
    · exact h1 α hc hs
    · have a1 := h3 ((diags n).filter (Inv α)) (fun H => om w H) (fun H _ => by rw [om_norm hw]; exact one_le_pow₀ one_le_two) (h2 α hs)
      have a2 : Zi α z w = ∑ H ∈ (diags n).filter (Inv α), om w H * z ^ H.card := by
        unfold Zi; exact sum_congr rfl fun H _ => mul_comm _ _
      rw [a2]
      refine a1.trans (mul_le_mul_of_nonneg_right ?_ hT0)
      have : 0 ≤ kU n ^ α.support.card * (300 * (n : ℝ)) := by have := kU_pos n; positivity
      linarith
  have s1 : ∑ α : Equiv.Perm (Fin n), Zi α z w - Zi (1 : Equiv.Perm (Fin n)) z w = ∑ α ∈ (univ : Finset (Equiv.Perm (Fin n))).filter (· ≠ 1), Zi α z w := by
    rw [filter_ne' univ (1 : Equiv.Perm (Fin n)), ← add_sum_erase univ _ (mem_univ (1 : Equiv.Perm (Fin n)))]; ring
  rw [s1]
  refine (norm_sum_le _ _).trans ((sum_le_sum each).trans ?_)
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hT0
  have c1 : (((univ : Finset (Equiv.Perm (Fin n))).filter (· ≠ 1)).card : ℝ) ≤ (n : ℝ) ^ n := by
    have k1 := card_filter_le (univ : Finset (Equiv.Perm (Fin n))) (· ≠ 1)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at k1
    exact_mod_cast k1.trans (Nat.factorial_le_pow n)
  have c2 : (n : ℝ) ^ n ≤ (2 : ℝ) ^ (1 / 10 ^ 9 * (n : ℝ) * n) := pw (by positivity) (by rw [one_mul] at h5; exact h5) le_rfl
  have c3 : (8 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
    rw [show (2 : ℝ) ^ (3 : ℝ) = 2 ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast 2 3]; norm_num
  have c4 : (((univ : Finset (Equiv.Perm (Fin n))).filter (· ≠ 1)).card : ℝ) * (8 * p) ≤ (2 : ℝ) ^ (-((n : ℝ) / 1700)) := by
    refine (mul_le_mul_of_nonneg_right (c1.trans c2) (by positivity)).trans ((mm le_rfl (mm c3 (le_of_eq hp) hp0) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
    rw [sq]; linarith
  have c5 : 2 * (2 : ℝ) ^ (-((n : ℝ) / 1700)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 1800)) :=
    (mm two_one.le le_rfl (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  linarith

end
end QGCU
#print axioms QGCU.all_perm
