import QGCKMainG

/-! # The theorem of the paper for every `K`, and the corollaries for actions `∑ c_j N_j`, in particular `d = 2` and `d = 4` -/

namespace QGCW
open Finset Filter Topology QGCF
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The path sum of the paper: `∑_P z^(N_0) ∏_{1 ≤ j < K} w_j^(N_j)` over all labelled orders on `n` points. -/
def Zw (K n : ℕ) (z : ℂ) (w : ℕ → ℂ) : ℂ := ∑ r ∈ orders n, z ^ Nj r 0 * ∏ j ∈ Ico 1 K, w j ^ Nj r j

def cut (K : ℕ) (w : ℕ → ℂ) (j : ℕ) : ℂ := if 1 ≤ j ∧ j < K then w j else 1

theorem om_links {K : ℕ} (w : ℕ → ℂ) {r : Rel n} (hr : IsOrd r) : om (cut K w) (links r) = ∏ j ∈ Ico 1 K, w j ^ Nj r j := by
  have h1 : r = cl (links r) := links_inj hr (isOrd_cl (isDiag_links hr)) (links_cl (isDiag_links hr)).symm
  have h2 : ∀ a b, Rp (links r) a b ↔ (a, b) ∈ r := fun a b => by
    constructor
    · exact Rp_links hr
    · intro h; rw [h1] at h; exact mem_cl.1 h
  have h3 : ∀ p : Fin n × Fin n, Fac (cut K w) (links r) p =
      if p ∈ r then (if (btw r p.1 p.2).card ∈ Ico 1 K then w (btw r p.1 p.2).card else 1) else 1 := fun p => by
    have e : Btw (links r) p.1 p.2 = btw r p.1 p.2 := by
      ext m
      rw [mem_Btw, h2, h2]
      unfold QGCF.btw
      simp only [mem_filter, mem_univ, true_and]
    unfold Fac
    by_cases g : p ∈ r
    · rw [if_pos ((h2 p.1 p.2).2 g), if_pos g, e]; unfold cut; simp only [mem_Ico]
    · rw [if_neg (fun k => g ((h2 _ _).1 k)), if_neg g]
  have h4 : ∀ j, w j ^ Nj r j = ∏ p ∈ r, if (btw r p.1 p.2).card = j then w j else 1 := fun j => by
    unfold Nj; rw [← prod_filter, prod_const]
  unfold om
  rw [prod_congr rfl fun p _ => h3 p, prod_ite_mem, univ_inter, Finset.prod_congr rfl fun j _ => h4 j, Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  first
    | exact (Finset.prod_ite_eq _ _ _).symm
    | simp [Finset.prod_ite_eq]

theorem Zw_eq (K n : ℕ) (z : ℂ) (w : ℕ → ℂ) : Zw K n z w = ∑ H ∈ diags n, z ^ H.card * om (cut K w) H := by
  refine sum_bij (fun r _ => links r) (fun r hr => mem_diags.2 (isDiag_links (mem_orders.1 hr)))
    (fun r hr r' hr' h => links_inj (mem_orders.1 hr) (mem_orders.1 hr') h)
    (fun H hH => ⟨cl H, mem_orders.2 (isOrd_cl (mem_diags.1 hH)), links_cl (mem_diags.1 hH)⟩)
    (fun r hr => by rw [Nj_zero, om_links w (mem_orders.1 hr)])

theorem cut_wt {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {w : ℕ → ℂ} (h : ∀ j, 1 ≤ j → j < K → ‖w j‖ = 1 ∧ ‖w j - 1‖ ≤ δ) : Wt K δ (cut K w) where
  zero := by simp [cut]
  big := fun j hj => if_neg (by omega)
  one := fun j => by
    unfold cut; split_ifs with g
    · exact (h j g.1 g.2).1
    · exact norm_one
  near := fun j => by
    unfold cut; split_ifs with g
    · exact (h j g.1 g.2).2
    · rw [sub_self, norm_zero]; exact hδ

/-- **Theorem 1 of the paper, every `K`.** -/
theorem mainK (K : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ δ → ∀ w : ℕ → ℂ,
    (∀ j, 1 ≤ j → j < K → ‖w j‖ = 1 ∧ ‖w j - 1‖ ≤ δ) → ‖Zw K n z w - T n z‖ ≤ (2 : ℝ) ^ (-(c * (n : ℝ))) * ‖T n z‖ := by
  obtain ⟨δ, hδ, c, hc, h⟩ := mainG K
  refine ⟨δ, hδ, c, hc, ?_⟩
  filter_upwards [h] with n h1 z hz w hw
  rw [Zw_eq]; exact h1 _ (cut_wt hδ.le hw) z hz

/-- **Theorem 1 of the paper, every `K`**, with the same constant `c = 1/10000` for every `K`. -/
theorem mainK_c (K : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ δ → ∀ w : ℕ → ℂ,
    (∀ j, 1 ≤ j → j < K → ‖w j‖ = 1 ∧ ‖w j - 1‖ ≤ δ) → ‖Zw K n z w - T n z‖ ≤ (2 : ℝ) ^ (-(1 / 10000 * (n : ℝ))) * ‖T n z‖ := by
  obtain ⟨δ, hδ, h⟩ := mainG_c K
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with n h1 z hz w hw
  rw [Zw_eq]; exact h1 _ (cut_wt hδ.le hw) z hz

/-- No zeros of `Z_n(z, w)` near `z = w = 1`. -/
theorem no_zerosK (K : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ δ → ∀ w : ℕ → ℂ,
    (∀ j, 1 ≤ j → j < K → ‖w j‖ = 1 ∧ ‖w j - 1‖ ≤ δ) → Zw K n z w ≠ 0 := by
  obtain ⟨δ, hδ, c, hc, h⟩ := mainK K
  refine ⟨min δ (1 / 100), lt_min hδ (by norm_num), ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h1 hn z hz w hw h0
  have h2 := h1 z (hz.trans (min_le_left _ _)) w fun j a b => ⟨(hw j a b).1, (hw j a b).2.trans (min_le_left _ _)⟩
  have h3 : 0 < ‖T n z‖ := norm_pos_iff.2 (T_ne_zero (hz.trans (min_le_right _ _)))
  rw [h0, zero_sub, norm_neg] at h2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (2 : ℝ) ^ (-(c * (n : ℝ))) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  nlinarith

/-! ## Actions `S = ∑_{j < K} c_j N_j` with real couplings -/

/-- `Z_n(b) = ∑_P exp(i b S(P))`. -/
def Zact (K n : ℕ) (c : ℕ → ℝ) (b : ℝ) : ℂ := ∑ r ∈ orders n, Complex.exp (((b * ∑ j ∈ range K, c j * (Nj r j : ℝ) : ℝ) : ℂ) * Complex.I)

theorem Zact_eq {K : ℕ} (hK : 0 < K) (n : ℕ) (c : ℕ → ℝ) (b : ℝ) : Zact K n c b =
    Zw K n (Complex.exp (((b * c 0 : ℝ) : ℂ) * Complex.I)) (fun j => Complex.exp (((b * c j : ℝ) : ℂ) * Complex.I)) := by
  refine sum_congr rfl fun r _ => ?_
  have h1 : Complex.exp (((b * c 0 : ℝ) : ℂ) * Complex.I) ^ Nj r 0 * ∏ j ∈ Ico 1 K, Complex.exp (((b * c j : ℝ) : ℂ) * Complex.I) ^ Nj r j =
      ∏ j ∈ range K, Complex.exp (((b * c j : ℝ) : ℂ) * Complex.I) ^ Nj r j := by
    have h0 := prod_eq_prod_Ico_succ_bot hK (fun j => Complex.exp (((b * c j : ℝ) : ℂ) * Complex.I) ^ Nj r j)
    rw [range_eq_Ico]; exact h0.symm
  have h2 : ∏ j ∈ range K, Complex.exp (((b * c j : ℝ) : ℂ) * Complex.I) ^ Nj r j =
      ∏ j ∈ range K, Complex.exp ((Nj r j : ℂ) * (((b * c j : ℝ) : ℂ) * Complex.I)) :=
    prod_congr rfl fun j _ => (Complex.exp_nat_mul _ _).symm
  refine Eq.trans ?_ h1.symm
  rw [h2, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem act_main {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) : ∃ b0 : ℝ, 0 < b0 ∧ ∃ c' : ℝ, 0 < c' ∧
    (∀ b : ℝ, |b| ≤ b0 → ‖Complex.exp (((b * c 0 : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 1 / 100) ∧ ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ b0 →
      ‖Zact K n c b - T n (Complex.exp (((b * c 0 : ℝ) : ℂ) * Complex.I))‖ ≤
        (2 : ℝ) ^ (-(c' * (n : ℝ))) * ‖T n (Complex.exp (((b * c 0 : ℝ) : ℂ) * Complex.I))‖ := by
  obtain ⟨δ, hδ, c', hc', h⟩ := mainK K
  obtain ⟨b1, hb1, h1⟩ := exp_near (lt_min hδ (show (0 : ℝ) < 1 / 100 by norm_num))
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ j ∈ range K, |c j| := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact sum_nonneg fun _ _ => abs_nonneg _
  have hb : ∀ b : ℝ, |b| ≤ b1 / (1 + s) → ∀ j < K, ‖Complex.exp (((b * c j : ℝ) : ℂ) * Complex.I) - 1‖ ≤ min δ (1 / 100) := by
    intro b hb j hj
    refine h1 _ ?_
    have a1 : |c j| ≤ s := by rw [hs]; exact single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) (mem_range.2 hj)
    rw [abs_mul]
    rw [le_div_iff₀ (by linarith)] at hb
    have a2 := mul_le_mul_of_nonneg_left a1 (abs_nonneg b)
    have := abs_nonneg b
    nlinarith
  refine ⟨b1 / (1 + s), by positivity, c', hc', fun b h2 => (hb b h2 0 hK).trans (min_le_right _ _), ?_⟩
  filter_upwards [h] with n h2 b h3
  rw [Zact_eq hK]
  exact h2 _ ((hb b h3 0 hK).trans (min_le_left _ _)) _ fun j _ hj =>
    ⟨Complex.norm_exp_ofReal_mul_I _, (hb b h3 j hj).trans (min_le_left _ _)⟩

/-- **Corollary (limit).** For every action `∑_{j<K} c_j N_j` and every real `b` with `|b| ≤ b0` the limit of `n^-2 log2 |Z_n(b)|` exists. -/
theorem limit_act {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) : ∃ b0 : ℝ, 0 < b0 ∧ ∀ b : ℝ, |b| ≤ b0 →
    Tendsto (fun n : ℕ => Real.logb 2 ‖Zact K n c b‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (((b * c 0 : ℝ) : ℂ) * Complex.I)‖)) := by
  obtain ⟨b0, hb0, c', hc', h1, h2⟩ := act_main hK c
  refine ⟨b0, hb0, fun b hb => limit_of (h1 b hb) hc' ?_⟩
  filter_upwards [h2] with n h3
  exact h3 b hb

/-- **Corollary (size).** `|Z_n(b)|` is between two constants times `n^(-1/2) 2^(3n/2) |1 + e^(i b c_0)|^⌊n²/4⌋`, uniformly in `|b| ≤ b0`. -/
theorem size_act {K : ℕ} (hK : 0 < K) (c : ℕ → ℝ) : ∃ b0 : ℝ, 0 < b0 ∧ ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ b0 →
    1 / 8 * ((n : ℝ) ^ (-(1 / 2) : ℝ) * 2 ^ (3 / 2 * (n : ℝ)) * ‖1 + Complex.exp (((b * c 0 : ℝ) : ℂ) * Complex.I)‖ ^ (n ^ 2 / 4)) ≤ ‖Zact K n c b‖ ∧
    ‖Zact K n c b‖ ≤ 224 * ((n : ℝ) ^ (-(1 / 2) : ℝ) * 2 ^ (3 / 2 * (n : ℝ)) * ‖1 + Complex.exp (((b * c 0 : ℝ) : ℂ) * Complex.I)‖ ^ (n ^ 2 / 4)) := by
  obtain ⟨b0, hb0, c', hc', h1, h2⟩ := act_main hK c
  refine ⟨b0, hb0, ?_⟩
  filter_upwards [h2, eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / c')] with n h3 hn hnc b hb
  obtain ⟨t1, t2⟩ := T_theta hn (h1 b hb)
  have h4 := h3 b hb
  have hcn : 1 ≤ c' * n := by rw [div_le_iff₀ hc'] at hnc; linarith
  have e1 : (2 : ℝ) ^ (-(c' * (n : ℝ))) ≤ 1 / 2 := by
    rw [half_neg]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e2 := h4.trans (mul_le_mul_of_nonneg_right e1 (norm_nonneg _))
  obtain ⟨F, hF⟩ : ∃ F, F = Zact K n c b := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = T n (Complex.exp (((b * c 0 : ℝ) : ℂ) * Complex.I)) := ⟨_, rfl⟩
  rw [← hF] at e2 ⊢
  rw [← hT'] at e2 t1 t2
  have b1 : ‖F‖ ≤ 2 * ‖T'‖ := by
    have := norm_add_le (F - T') T'
    rw [sub_add_cancel] at this; linarith [norm_nonneg T']
  have b2 : ‖T'‖ ≤ 2 * ‖F‖ := by
    have := norm_sub_le F (F - T')
    rw [sub_sub_cancel] at this; linarith
  constructor <;> linarith

/-- Coefficients of the Benincasa-Dowker-Glaser action, up to sign, scale and a constant: `d = 2`: `N_0 - 2 N_1 + N_2`. -/
def cd2 : ℕ → ℝ | 0 => 1 | 1 => -2 | 2 => 1 | _ => 0
/-- `d = 4`: `N_0 - 9 N_1 + 16 N_2 - 8 N_3`. -/
def cd4 : ℕ → ℝ | 0 => 1 | 1 => -9 | 2 => 16 | 3 => -8 | _ => 0

theorem limit_d2 : ∃ b0 : ℝ, 0 < b0 ∧ ∀ b : ℝ, |b| ≤ b0 →
    Tendsto (fun n : ℕ => Real.logb 2 ‖∑ r ∈ orders n, Complex.exp (((b * ((Nj r 0 : ℝ) - 2 * Nj r 1 + Nj r 2) : ℝ) : ℂ) * Complex.I)‖ /
      (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp ((b : ℂ) * Complex.I)‖)) := by
  obtain ⟨b0, h0, h⟩ := limit_act (K := 3) (by norm_num) cd2
  refine ⟨b0, h0, fun b hb => ?_⟩
  have h1 := h b hb
  have e : ∀ n, Zact 3 n cd2 b = ∑ r ∈ orders n, Complex.exp (((b * ((Nj r 0 : ℝ) - 2 * Nj r 1 + Nj r 2) : ℝ) : ℂ) * Complex.I) := fun n =>
    sum_congr rfl fun r _ => by
      have : ∑ j ∈ range 3, cd2 j * (Nj r j : ℝ) = (Nj r 0 : ℝ) - 2 * Nj r 1 + Nj r 2 := by
        simp only [sum_range_succ, sum_range_zero, cd2]; ring
      rw [this]
  have e0 : b * cd2 0 = b := by simp [cd2]
  simp only [e, e0] at h1
  exact h1

theorem limit_d4 : ∃ b0 : ℝ, 0 < b0 ∧ ∀ b : ℝ, |b| ≤ b0 →
    Tendsto (fun n : ℕ => Real.logb 2 ‖∑ r ∈ orders n, Complex.exp (((b * ((Nj r 0 : ℝ) - 9 * Nj r 1 + 16 * Nj r 2 - 8 * Nj r 3) : ℝ) : ℂ) *
      Complex.I)‖ / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp ((b : ℂ) * Complex.I)‖)) := by
  obtain ⟨b0, h0, h⟩ := limit_act (K := 4) (by norm_num) cd4
  refine ⟨b0, h0, fun b hb => ?_⟩
  have h1 := h b hb
  have e : ∀ n, Zact 4 n cd4 b = ∑ r ∈ orders n, Complex.exp (((b * ((Nj r 0 : ℝ) - 9 * Nj r 1 + 16 * Nj r 2 - 8 * Nj r 3) : ℝ) : ℂ) *
      Complex.I) := fun n => sum_congr rfl fun r _ => by
      have : ∑ j ∈ range 4, cd4 j * (Nj r j : ℝ) = (Nj r 0 : ℝ) - 9 * Nj r 1 + 16 * Nj r 2 - 8 * Nj r 3 := by
        simp only [sum_range_succ, sum_range_zero, cd4]; ring
      rw [this]
  have e0 : b * cd4 0 = b := by simp [cd4]
  simp only [e, e0] at h1
  exact h1

end
end QGCW
#print axioms QGCW.Zw_eq
#print axioms QGCW.mainK
#print axioms QGCW.no_zerosK
#print axioms QGCW.limit_act
#print axioms QGCW.size_act
#print axioms QGCW.limit_d2
#print axioms QGCW.limit_d4
#print axioms QGCW.mainK_c
#print axioms QGCW.act_main
