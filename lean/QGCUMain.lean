import QGCUTerms
import QGCUBig
import QGCEMain

/-! # Isomorphism classes, step 8: one permutation that moves between 1 and `n/10^4` points -/

namespace QGCU
open Finset QGCW QGCD QGCE Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Indicator of the invariant diagrams. -/
def ind (α : Equiv.Perm (Fin n)) (H : Finset (Fin n × Fin n)) : ℂ := if Inv α H then 1 else 0
theorem ind_mul (α : Equiv.Perm (Fin n)) (H : Finset (Fin n × Fin n)) (x : ℂ) : (if Inv α H then x else 0) = ind α H * x := by
  unfold ind; split_ifs <;> simp
theorem ind_norm (α : Equiv.Perm (Fin n)) (H : Finset (Fin n × Fin n)) (y : ℂ) : ‖ind α H * y‖ ≤ ‖y‖ := by
  unfold ind; split_ifs <;> simp

theorem Zi_ind (α : Equiv.Perm (Fin n)) (z : ℂ) (w : ℕ → ℂ) : Zi α z w = ∑ H ∈ diags n, ind α H * (z ^ H.card * om w H) := by
  unfold Zi; rw [sum_filter]; exact sum_congr rfl fun H _ => ind_mul _ _ _

theorem small_partU (α : Equiv.Perm (Fin n)) {w : ℕ → ℂ} (hw : Wt 4 2 w) (d k0 : ℕ) (z : ℂ) (B : Finset (Finset (Fin n)))
    (a b : Finset (Fin n) → Prop) [DecidablePred a] [DecidablePred b] {r1 r2 : ℝ}
    (h1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter a, ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset.filter (fun D => True ∧ b D), ‖termU α w d k0 z X t J Δ D‖ ≤ r1)
    (h2 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun _ => True), ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset.filter (fun D => True ∧ ¬ (a Δ ∧ b D)),
          ‖termU α w d k0 z X t J Δ D‖ ≤ r2) :
    ‖∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * (ind α H * (z ^ H.card * omR w (touch H X) t Xᶜ H))‖ ≤ r1 + r2 := by
  refine le_trans ?_ (add_le_add h1 h2)
  simp only [← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun X _ => (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_))
  have e := sum_omRU α hw d k0 z (X := X) (mem_Lev.1 ht).1
  have e' : ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * (ind α H * (z ^ H.card * omR w (touch H X) t Xᶜ H)) =
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset,
        ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset, termU α w d k0 z X t J Δ D := by
    rw [← e]; exact sum_congr rfl fun H _ => by rw [ind_mul]
  rw [e']
  refine (norm_sum_le _ _).trans (sum_le_sum fun J _ => ((norm_sum_le _ _).trans (sum_le_sum fun Δ _ => norm_sum_le _ _)).trans (le_of_eq ?_))
  have h := split1 Xᶜ.powerset (fun Δ => (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset) a b (fun _ _ => True) (fun Δ D => ‖termU α w d k0 z X t J Δ D‖)
  rw [← h]
  exact sum_congr rfl fun Δ _ => by rw [filter_true_of_mem fun _ _ => trivial]

set_option maxHeartbeats 1000000 in
/-- **One permutation that moves between 1 and `n/10^4` points.** -/
theorem Zi_small : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℂ, Wt 4 2 w → ∀ b : ℝ, |b| ≤ 1 / 100 → ∀ α : Equiv.Perm (Fin n), 1 ≤ α.support.card →
    (α.support.card : ℝ) ≤ n / 10 ^ 4 → ‖Zi α (Complex.exp (b * Complex.I)) w‖ ≤
      (kU n ^ α.support.card * (300 * n) + 8 * (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2))) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [small_termsU, low_termsU, hol_few, few_genE, few_vs_T, exc_few, X_manyD, num_vs_T, eventually_ge_atTop (10 ^ 10)]
    with n h1 h2 h0 h3 h4 h5 h6 h9 hn w hw b hb α hα1 hα2
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  obtain ⟨z1, z2, z3⟩ := phase_facts hb
  have h3 := h3 b hb
  have h4 := h4 b hb
  have h9 := h9 b hb
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (b * Complex.I) := ⟨_, rfl⟩
  rw [← hz] at z1 z2 z3 h3 h4 h9 ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = n / 1000 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 3 * n / 25 := ⟨_, rfl⟩
  have h1 := h1 w hw z z1 z2 z3 α k hα1 hα2
  have h2 := h2 w hw z z1 z3 α k
  rw [← hk, ← hd] at h5 h6
  rw [← hd] at h1 h2
  obtain ⟨B, hB⟩ : ∃ B, B = univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B, B = univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 26 / 10000 * n) := ⟨_, rfl⟩
  rw [← hB] at h1 h2
  have hsm := small_partU α hw d k z B (fun Δ => (Δ.card : ℝ) ≤ 8 / 10000 * n) (fun D => (D.card : ℝ) ≤ 8 / 10000 * n) h1 h2
  have nψ : ∀ (X : Finset (Fin n)) (t : Fin n → ℤ) (H : Finset (Fin n × Fin n)), ‖(psi d k X t H : ℂ)‖ ≤ 2 ^ n := fun X t H => by
    have g1 := psi_abs d k X t H
    have g2 : (2 : ℤ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ X)
    rw [Complex.norm_intCast]; exact_mod_cast g1.trans g2
  have hp0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by positivity
  -- the error of the reduced weight: only diagrams with holes
  have e2 := h3 B (fun X t H => ind α H * ((psi d k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H))) ((diags n).filter fun H => ¬ NF H)
    (fun _ _ => ∅) (filter_subset _ _) (fun _ _ => empty_subset _) (h0.trans (by linarith))
    (fun X _ t _ => by rw [card_empty, Nat.cast_zero]; positivity)
    (fun X t H => by
      show ‖ind α H * ((psi d k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H))‖ ≤ 2 * 2 ^ n
      refine (ind_norm _ _ _).trans ?_
      rw [norm_mul, mul_comm (2 : ℝ)]
      refine mul_le_mul (nψ X t H) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
      rw [om_norm hw, omR_norm hw]; norm_num)
    (fun X hX t ht H hH hno _ => by
      show ind α H * ((psi d k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H)) = 0
      by_cases h0 : psi d k X t H = 0
      · rw [h0]; simp
      have hR : Reg d X t H := by
        by_contra h; rw [psi_dep, if_neg h] at h0; exact h0 rfl
      have hF : NF H := by
        by_contra h; exact hno (mem_filter.2 ⟨hH, h⟩)
      rw [hB] at hX
      have hXc := (mem_filter.1 hX).2
      have hr := (mem_Lev.1 ht).1
      have hQ := (base_tight (Th := Xᶜ) (t := t) (le_trans (by norm_num) hn) (mem_diags.1 hH) hF (fun v _ => hr v)
        (fun u v e hu hv => hR.1 u v e (mem_compl.1 hu) (mem_compl.1 hv)) (by rw [compl_compl]; linarith)).1
      have hXn : X.card * 10000 ≤ 26 * n := by
        have : ((X.card * 10000 : ℕ) : ℝ) ≤ ((26 * n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [om_omR hw hr (mem_diags.1 hH) h0 (m := n / 20) (by omega) (QR_inn hQ), sub_self, mul_zero, mul_zero])
  -- many exceptional elements
  have e3 := h3 B' (fun X t H => ind α H * ((psi d k X t H : ℂ) * om w H)) ((diags n).filter (fun H => ¬ Good d k H) ∪ (diags n).filter (fun H => ¬ NF H))
    (fun X t => (diags n).filter fun H => (Good d k H ∧ NF H) ∧ psi d k X t H ≠ 0)
    (union_subset (filter_subset _ _) (filter_subset _ _)) (fun X t => filter_subset _ _)
    (by
      have a1 : ((((diags n).filter (fun H => ¬ Good d k H) ∪ (diags n).filter (fun H => ¬ NF H)).card : ℕ) : ℝ) ≤
          (((diags n).filter fun H => ¬ Good d k H).card : ℝ) + hol n := by unfold hol; exact_mod_cast card_union_le _ _
      linarith)
    (fun X hX t ht => by
      rw [hB'] at hX
      exact h6 X t (not_le.1 (mem_filter.1 hX).2))
    (fun X t H => by
      show ‖ind α H * ((psi d k X t H : ℂ) * om w H)‖ ≤ 2 * 2 ^ n
      refine (ind_norm _ _ _).trans ?_
      rw [norm_mul, om_norm hw, mul_one]
      have := nψ X t H; have : (0 : ℝ) ≤ 2 ^ n := by positivity
      linarith)
    (fun X hX t ht H hH hF hG => by
      show ind α H * ((psi d k X t H : ℂ) * om w H) = 0
      by_contra hne
      have hψ : psi d k X t H ≠ 0 := fun h0 => hne (by rw [h0]; simp)
      by_cases hg : Good d k H
      · by_cases hh : NF H
        · exact hG (mem_filter.2 ⟨hH, ⟨hg, hh⟩, hψ⟩)
        · exact hF (mem_union_right _ (mem_filter.2 ⟨hH, hh⟩))
      · exact hF (mem_union_left _ (mem_filter.2 ⟨hH, hg⟩)))
  -- exceptional diagrams
  have e4 := h4 ((diags n).filter fun H => ¬ Good d k H)
    (fun H => ind α H * ((1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ)) * om w H))
    (fun H _ => by
      show ‖ind α H * ((1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ)) * om w H)‖ ≤ 2 ^ (5 * n)
      refine (ind_norm _ _ _).trans ?_
      rw [norm_mul, om_norm hw, mul_one]
      exact coef_le (le_trans (by norm_num) hn) d k H) h5
  have hZ := Z_expandG d k n (fun H => ind α H * (z ^ H.card * om w H))
  rw [← Zi_ind, ← sum_filter_add_sum_filter_not univ (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n), ← hB, ← hB'] at hZ
  have r1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * (ind α H * (z ^ H.card * om w H)) =
      ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * (ind α H * (z ^ H.card * omR w (touch H X) t Xᶜ H)) +
      ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, ind α H * ((psi d k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H)) * z ^ H.card := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun X _ => sum_congr rfl fun t _ => sum_congr rfl fun H _ => by ring
  have r2 : ∑ X ∈ B', ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * (ind α H * (z ^ H.card * om w H)) =
      ∑ X ∈ B', ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, ind α H * ((psi d k X t H : ℂ) * om w H) * z ^ H.card :=
    sum_congr rfl fun X _ => sum_congr rfl fun t _ => sum_congr rfl fun H _ => by ring
  have r3 : ∑ H ∈ (diags n).filter (fun H => ¬ Good d k H),
      (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ)) * (ind α H * (z ^ H.card * om w H)) =
      ∑ H ∈ (diags n).filter (fun H => ¬ Good d k H),
      ind α H * ((1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ)) * om w H) * z ^ H.card := sum_congr rfl fun H _ => by ring
  rw [r1, r2, r3] at hZ
  have hT0 : 0 ≤ ‖T n z‖ := norm_nonneg _
  have hh : 3 * (2 ^ (8 * n) * (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n z‖ := by
    refine le_trans ?_ h9
    have a1 : (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have a2 : (3 : ℝ) * 2 ^ (8 * n) ≤ 2 ^ (10 * n) := by
      have a3 : (2 : ℝ) ^ (8 * n + 2) ≤ 2 ^ (10 * n) := pow_le_pow_right₀ one_le_two (by omega)
      rw [pow_add] at a3
      have a4 : (0 : ℝ) < 2 ^ (8 * n) := by positivity
      linarith
    rw [← mul_assoc]
    exact mul_le_mul a2 a1 (by positivity) (by positivity)
  have hh2 : (2 : ℝ) ^ (8 * n) * hol n ≤ 2 ^ (8 * n) * (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h0 (by positivity)
  have p6 : 0 ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n z‖ := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hT0
  rw [mul_add] at hsm
  rw [hZ, add_mul]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hsm e2)) e3)) e4).trans ?_)
  linarith

end
end QGCU
#print axioms QGCU.Zi_small
