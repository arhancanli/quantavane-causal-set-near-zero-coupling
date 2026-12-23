import QGCWxFew
import QGCWT
import QGCLowCount

/-! # Lemma 3 in the form used by the assembly (S6)

`few_sum`: a sum of `a H * z ^ |H|` over few diagrams, with coefficients at most `2 ^ (5 n)`, is at most
`2 ^ (-(c/2) n²) |T n z|` for `|z - 1| ≤ δ(c)`. `exc_rest`: this for the last term of `Z_expand` and `Z_total`. -/

namespace QGCW
open Finset Relation Filter QGCF
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem diag_card_le {H : Rel n} (h : IsDiag H) : H.card ≤ n ^ 2 / 4 := by
  have := QGCLow.links_card_le (isOrd_cl h)
  rwa [links_cl h] at this

theorem Lev_card {V : Type*} [Fintype V] [DecidableEq V] (O : Finset V) : (Lev O).card ≤ 4 ^ Fintype.card V := by
  unfold Lev
  refine (card_filter_le _ _).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, prod_const, card_univ]; simp

theorem Lev_card_le (O : Finset (Fin n)) : (Lev O).card ≤ 4 ^ n := by
  have := Lev_card O
  rwa [Fintype.card_fin] at this

/-- The coefficient of an exceptional diagram. -/
theorem coef_le (hn : 1 ≤ n) (d k0 : ℕ) (H : Rel n) :
    ‖(1 : ℂ) - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k0 X t H : ℂ)‖ ≤ 2 ^ (5 * n) := by
  have h1 : ∀ (X : Finset (Fin n)), ∀ t ∈ Lev Xᶜ, ‖(psi d k0 X t H : ℂ)‖ ≤ 2 ^ n := by
    intro X t _
    have h2 := psi_abs d k0 X t H
    have h3 : (2 : ℤ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by
      simpa using card_le_univ X)
    rw [Complex.norm_intCast]
    exact_mod_cast h2.trans h3
  have h2 : ‖∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k0 X t H : ℂ)‖ ≤ 2 ^ (4 * n) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((4 : ℝ) ^ n * 2 ^ n) fun X _ => ?_).trans (le_of_eq ?_))
    · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (h1 X)).trans ?_)
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Lev_card_le Xᶜ
    · rw [card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        ← pow_add]
      push_cast
      rw [← pow_add]; congr 1; ring
  have h3 : (2 : ℝ) ^ (5 * n) = 2 ^ (4 * n) * 2 ^ n := by rw [← pow_add]; congr 1; ring
  have h4 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have h5 : (1 : ℝ) ≤ 2 ^ (4 * n) := one_le_pow₀ (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, h3]
  nlinarith

/-- Few diagrams with coefficients at most `2 ^ (5 n)` are negligible against `T`. -/
theorem few_sum {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ δ →
    ∀ (F : Finset (Rel n)) (a : Rel n → ℂ), F ⊆ diags n → (∀ H ∈ F, ‖a H‖ ≤ 2 ^ (5 * n)) →
      (F.card : ℝ) ≤ 2 ^ ((1 / 4 - c) * (n : ℝ) ^ 2) →
      ‖∑ H ∈ F, a H * z ^ H.card‖ ≤ 2 ^ (-(c / 2 * (n : ℝ) ^ 2)) * ‖T n z‖ := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c / 100 := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; positivity
  have d1 : δ ≤ 1 / 100 := by rw [hδ]; linarith
  have hbase : 1 + δ ≤ 2 ^ c * ((2 - δ) / 2) := by
    have h1 : 1 + c / 2 ≤ (2 : ℝ) ^ c := by
      rw [Real.rpow_def_of_pos two_pos]
      have h2 := Real.add_one_le_exp (Real.log 2 * c)
      have h3 := Real.log_two_gt_d9
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ (2 - δ) / 2)
    refine le_trans ?_ h2
    rw [hδ]; nlinarith
  refine ⟨δ, d0, ?_⟩
  filter_upwards [ev_quad (c / 4) 5 (by positivity), eventually_ge_atTop 1] with n e1 hn z hz F a hF ha hFc
  obtain ⟨N, hN⟩ : ∃ N, N = n ^ 2 / 4 := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have : 4 * N ≤ n ^ 2 := by omega
    have : (4 : ℝ) * N ≤ (n : ℝ) ^ 2 := by exact_mod_cast this
    linarith
  have hN2 : (n : ℝ) ^ 2 / 4 - 1 ≤ N := by
    have : n ^ 2 ≤ 4 * N + 4 := by omega
    have : (n : ℝ) ^ 2 ≤ 4 * N + 4 := by exact_mod_cast this
    linarith
  have hz1 : ‖z‖ ≤ 1 + δ := by
    calc ‖z‖ = ‖1 + (z - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖z - 1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; linarith
  have hz2 : 2 - δ ≤ ‖1 + z‖ := by
    have : ‖(2 : ℂ)‖ ≤ ‖1 + z‖ + ‖z - 1‖ := by
      calc ‖(2 : ℂ)‖ = ‖(1 + z) - (z - 1)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [Complex.norm_ofNat] at this; linarith
  have hT : 3 / 4 * (2 - δ) ^ N ≤ ‖T n z‖ := by
    refine le_trans ?_ (T_lower (hz.trans d1))
    rw [← hN]
    have k1 : (1 : ℝ) ≤ (n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2) := by
      have a1 : 1 ≤ n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self _ _)
      have a2 : (1 : ℝ) ≤ n.choose (n / 2) := by exact_mod_cast a1
      have a3 : (1 : ℝ) ≤ 2 ^ (n - n / 2) := one_le_pow₀ (by norm_num)
      nlinarith
    have k2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 - δ) hz2 N
    have k3 : (0 : ℝ) ≤ ‖1 + z‖ ^ N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left k1 k3]
  have hterm : ∀ H ∈ F, ‖a H * z ^ H.card‖ ≤ 2 ^ (5 * n) * (1 + δ) ^ N := by
    intro H hH
    rw [norm_mul, norm_pow]
    refine mul_le_mul (ha H hH) ?_ (by positivity) (by positivity)
    have h1 : H.card ≤ N := by rw [hN]; exact diag_card_le (mem_diags.1 (hF hH))
    exact (pow_le_pow_left₀ (norm_nonneg _) hz1 _).trans (pow_le_pow_right₀ (by linarith) h1)
  have hsum : ‖∑ H ∈ F, a H * z ^ H.card‖ ≤ 2 ^ ((1 / 4 - c) * (n : ℝ) ^ 2) * (2 ^ (5 * n) * (1 + δ) ^ N) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hterm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hFc (by positivity)
  have hp : (1 + δ) ^ N ≤ 2 ^ (c * N - N) * (2 - δ) ^ N := by
    refine (pow_le_pow_left₀ (by linarith) hbase N).trans (le_of_eq ?_)
    rw [mul_pow, div_pow, ← Real.rpow_natCast (2 ^ c) N, ← Real.rpow_mul two_pos.le, Real.rpow_sub two_pos,
      Real.rpow_natCast]
    ring
  have hg : (0 : ℝ) < (2 - δ) ^ N := pow_pos (by linarith) _
  have hexp : (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2) * (2 ^ (5 * n) * 2 ^ (c * N - N)) ≤
      2 ^ (-(c / 2 * (n : ℝ) ^ 2)) * (1 / 2) := by
    rw [show (2 : ℝ) ^ (5 * n) = 2 ^ (5 * (n : ℝ)) by
      rw [← Real.rpow_natCast]; push_cast; rfl, show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_left hN1 hc.le
    nlinarith
  calc _ ≤ _ := hsum
    _ ≤ 2 ^ ((1 / 4 - c) * (n : ℝ) ^ 2) * (2 ^ (5 * n) * (2 ^ (c * N - N) * (2 - δ) ^ N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = (2 ^ ((1 / 4 - c) * (n : ℝ) ^ 2) * (2 ^ (5 * n) * 2 ^ (c * N - N))) * (2 - δ) ^ N := by ring
    _ ≤ (2 ^ (-(c / 2 * (n : ℝ) ^ 2)) * (1 / 2)) * (2 - δ) ^ N := mul_le_mul_of_nonneg_right hexp hg.le
    _ = 2 ^ (-(c / 2 * (n : ℝ) ^ 2)) * (1 / 2 * (2 - δ) ^ N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (by linarith) hT) (by positivity)

/-- **The last term of `Z_expand` and `Z_total`** is exponentially small of order `n²` against `T`. -/
theorem exc_rest {η0 : ℝ} (h0 : 0 < η0) (h1 : η0 ≤ 1 / 100000) : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ z : ℂ, ‖z - 1‖ ≤ δ →
      ‖∑ H ∈ (diags n).filter (fun H => ¬ Good (n / 100) ⌊η0 * n⌋₊ H),
        (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi (n / 100) ⌊η0 * n⌋₊ X t H : ℂ)) * z ^ H.card‖ ≤
      2 ^ (-(c * (n : ℝ) ^ 2)) * ‖T n z‖ := by
  obtain ⟨c0, hc0, e0⟩ := exc_few h0 h1
  obtain ⟨c, hc⟩ : ∃ c, c = min c0 1 := ⟨_, rfl⟩
  have c1 : 0 < c := by rw [hc]; exact lt_min hc0 one_pos
  obtain ⟨δ, hδ, e1⟩ := few_sum c1 (by rw [hc]; exact min_le_right _ _)
  refine ⟨c / 2, by positivity, δ, hδ, ?_⟩
  filter_upwards [e0, e1, eventually_ge_atTop 1] with n k0 k1 hn z hz
  refine k1 z hz _ _ (filter_subset _ _) (fun H _ => coef_le hn _ _ H) (k0.trans ?_)
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have : c ≤ c0 := by rw [hc]; exact min_le_left _ _
  linarith

/-- The value of `η₀` in PLAN.md is admissible. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (((diags n).filter fun H => ¬ Good (n / 100) ⌊(5 / 10 ^ 23 : ℝ) * n⌋₊ H).card : ℝ) ≤ 2 ^ ((1 / 4 - c) * (n : ℝ) ^ 2) :=
  exc_few (by norm_num) (by norm_num)

end
end QGCW
#print axioms QGCW.few_sum
#print axioms QGCW.exc_rest
