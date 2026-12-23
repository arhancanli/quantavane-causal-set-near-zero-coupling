import QGCLowPoisson

/-! # The Poisson inequality: change of variables and Fatou's lemma -/

namespace QGCLow
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Real

/-- Change of variables `θ = 2 arctan (x / y) + π`. -/
theorem circle_to_line {y : ℝ} (hy : 0 < y) (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo 0 (2 * π), g θ =
      ∫⁻ x : ℝ, ENNReal.ofReal (2 * y / (x ^ 2 + y ^ 2)) * g (2 * Real.arctan (x / y) + π) := by
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt (fun x : ℝ => 2 * Real.arctan (x / y) + π)
      (2 * y / (x ^ 2 + y ^ 2)) univ x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => Real.arctan (x / y)) (1 / (1 + (x / y) ^ 2) * (1 / y)) x :=
      ((hasDerivAt_id' x).div_const y).arctan
    have h2 : HasDerivAt (fun x : ℝ => 2 * Real.arctan (x / y) + π)
        (2 * (1 / (1 + (x / y) ^ 2) * (1 / y))) x := (h1.const_mul 2).add_const π
    have h3 : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    have h4 : (1 : ℝ) + (x / y) ^ 2 ≠ 0 := by positivity
    have e : 2 * y / (x ^ 2 + y ^ 2) = 2 * (1 / (1 + (x / y) ^ 2) * (1 / y)) := by
      have h5 : 1 + (x / y) ^ 2 = (x ^ 2 + y ^ 2) / y ^ 2 := by field_simp; try ring
      rw [h5, one_div_div]
      field_simp
    rw [e]
    exact h2.hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => 2 * Real.arctan (x / y) + π) univ := by
    intro a _ b _ h
    have h1 : Real.arctan (a / y) = Real.arctan (b / y) := by
      have : 2 * Real.arctan (a / y) + π = 2 * Real.arctan (b / y) + π := h
      linarith
    have h2 := Real.arctan_injective h1
    rwa [div_left_inj' hy.ne'] at h2
  have himg : (fun x : ℝ => 2 * Real.arctan (x / y) + π) '' univ = Ioo 0 (2 * π) := by
    ext θ
    constructor
    · rintro ⟨x, -, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan (x / y)
      have h2 := Real.arctan_lt_pi_div_two (x / y)
      constructor <;> simp only <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨y * Real.tan ((θ - π) / 2), mem_univ _, ?_⟩
      simp only
      rw [mul_div_cancel_left₀ _ hy.ne', Real.arctan_tan (by linarith) (by linarith)]
      ring
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hinj,
    Measure.restrict_univ]
  refine lintegral_congr fun x => ?_
  rw [abs_of_nonneg (by positivity)]

/-- `s_k = 1 / (k + 2) → 0`. -/
noncomputable def sk (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

theorem sk_pos (k : ℕ) : 0 < sk k := by unfold sk; positivity
theorem sk_lt (k : ℕ) : sk k < 1 := by
  unfold sk; rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
theorem sk_lim : Tendsto sk atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine h.inv_tendsto_atTop.congr fun k => ?_
  show ((k : ℝ) + 2)⁻¹ = 1 / ((k : ℝ) + 2)
  rw [one_div]

theorem psi_lim {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Tendsto (fun k => psi y (sk k) x) atTop (𝓝 (x : ℂ)) := by
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h0 : Tendsto (fun k => ((sk k : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp sk_lim
    rw [Complex.ofReal_zero] at this
    exact this
  have h1 : Tendsto (fun k => (y : ℂ) * (x + (sk k : ℂ) * y * Complex.I)) atTop
      (𝓝 ((y : ℂ) * (x + 0 * y * Complex.I))) :=
    (((h0.mul_const _).mul_const _).const_add _).const_mul _
  have h2 : Tendsto (fun k => (y : ℂ) - (sk k : ℂ) * x * Complex.I) atTop
      (𝓝 ((y : ℂ) - 0 * x * Complex.I)) := ((h0.mul_const _).mul_const _).const_sub _
  have h3 := h1.div h2 (by simpa using hyc)
  have e : (y : ℂ) * (x + 0 * y * Complex.I) / ((y : ℂ) - 0 * x * Complex.I) = x := by
    simp only [zero_mul, add_zero, sub_zero]; field_simp
  rw [e] at h3
  exact h3

/-- The Poisson inequality with `∫⁻`. -/
theorem poisson_lintegral {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A y : ℝ} (hA : 1 ≤ A) (hy : 0 < y)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ A) (h0 : f (y * Complex.I) ≠ 0) :
    ∫⁻ x : ℝ, ENNReal.ofReal (2 * y / (x ^ 2 + y ^ 2)) *
        ENNReal.ofReal (Real.log A - Real.log ‖f x‖) ≤
      ENNReal.ofReal (2 * π * (Real.log A - Real.log ‖f (y * Complex.I)‖)) := by
  have hstep : ∀ k : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (2 * y / (x ^ 2 + y ^ 2)) *
        ENNReal.ofReal (Real.log A - Real.log ‖f (psi y (sk k) x)‖) ≤
      ENNReal.ofReal (2 * π * (Real.log A - Real.log ‖f (y * Complex.I)‖)) := by
    intro k
    have h1 := sk_pos k
    have h2 := sk_lt k
    have h3 := disc_bound (ρ := (1 - sk k) / (1 + sk k)) hf hA hy hb h0
      (div_pos (by linarith) (by linarith)) (by rw [div_lt_one (by linarith)]; linarith)
    rw [circle_to_line hy] at h3
    simp only [mob_psi hy h1] at h3
    exact h3
  have hmeas : ∀ k : ℕ, Measurable fun x : ℝ => ENNReal.ofReal (2 * y / (x ^ 2 + y ^ 2)) *
        ENNReal.ofReal (Real.log A - Real.log ‖f (psi y (sk k) x)‖) := by
    intro k
    have h1 : Measurable fun x : ℝ => psi y (sk k) x := by unfold psi; fun_prop
    have h2 : Measurable fun x : ℝ => f (psi y (sk k) x) := hf.continuous.measurable.comp h1
    have h3 : Measurable fun x : ℝ => Real.log ‖f (psi y (sk k) x)‖ :=
      Real.measurable_log.comp h2.norm
    exact (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (2 * y / (x ^ 2 + y ^ 2))).mul
      (measurable_const.sub h3).ennreal_ofReal
  have hlc : liminf (fun _ : ℕ => ENNReal.ofReal (2 * π * (Real.log A - Real.log ‖f (y * Complex.I)‖)))
      atTop = ENNReal.ofReal (2 * π * (Real.log A - Real.log ‖f (y * Complex.I)‖)) := liminf_const _
  refine le_trans (lintegral_mono fun x => ?_) ((lintegral_liminf_le hmeas).trans
    ((liminf_le_liminf (Eventually.of_forall hstep)).trans hlc.le))
  have hl := (hf.continuous.tendsto (x : ℂ)).comp (psi_lim hy x)
  by_cases hz : f x = 0
  · rw [hz, norm_zero, Real.log_zero, sub_zero]
    rw [hz] at hl
    have h4 : ∀ᶠ k in atTop, ‖f (psi y (sk k) x)‖ < 1 := by
      have := hl.norm
      rw [norm_zero] at this
      exact this.eventually_lt_const one_pos
    refine le_liminf_of_le (by isBoundedDefault) (h4.mono fun k hk => ?_)
    gcongr
    have := Real.log_nonpos (norm_nonneg _) hk.le
    linarith
  · have h4 : Tendsto (fun k => Real.log A - Real.log ‖f (psi y (sk k) x)‖) atTop
        (𝓝 (Real.log A - Real.log ‖f x‖)) :=
      (hl.norm.log (norm_ne_zero_iff.2 hz)).const_sub _
    have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * y / (x ^ 2 + y ^ 2)))
      (ENNReal.tendsto_ofReal h4) (Or.inr ENNReal.ofReal_ne_top)
    exact h5.liminf_eq.ge

theorem log_gap_nonneg {A u : ℝ} (hA : 1 ≤ A) (hu : 0 ≤ u) (h : u ≤ A) :
    0 ≤ Real.log A - Real.log u := by
  rcases hu.eq_or_lt with h3 | h3
  · rw [← h3, Real.log_zero, sub_zero]; exact Real.log_nonneg hA
  · exact sub_nonneg.2 (Real.log_le_log h3 h)

/-- **The Poisson inequality** for `log A - log |f| ≥ 0` in the upper half-plane. -/
theorem poisson_ineq {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A y : ℝ} (hA : 1 ≤ A) (hy : 0 < y)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ A) (h0 : f (y * Complex.I) ≠ 0) :
    Integrable (fun x : ℝ => y / (x ^ 2 + y ^ 2) * (Real.log A - Real.log ‖f x‖)) ∧
    1 / π * ∫ x : ℝ, y / (x ^ 2 + y ^ 2) * (Real.log A - Real.log ‖f x‖) ≤
      Real.log A - Real.log ‖f (y * Complex.I)‖ := by
  have hL := poisson_lintegral hf hA hy hb h0
  have hgap : ∀ x : ℝ, 0 ≤ Real.log A - Real.log ‖f x‖ := fun x =>
    log_gap_nonneg hA (norm_nonneg _) (hb x (by simp))
  have hgap' : 0 ≤ Real.log A - Real.log ‖f (y * Complex.I)‖ :=
    log_gap_nonneg hA (norm_nonneg _) (hb _ (by simp [hy.le]))
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun x : ℝ =>
    2 * y / (x ^ 2 + y ^ 2) * (Real.log A - Real.log ‖f x‖) := ⟨_, rfl⟩
  have hG0 : ∀ x, 0 ≤ G x := fun x => by rw [hG]; exact mul_nonneg (by positivity) (hgap x)
  have hGm : Measurable G := by
    rw [hG]
    have h2 : Measurable fun x : ℝ => f x :=
      hf.continuous.measurable.comp Complex.measurable_ofReal
    exact (by fun_prop : Measurable fun x : ℝ => 2 * y / (x ^ 2 + y ^ 2)).mul
      (measurable_const.sub (Real.measurable_log.comp h2.norm))
  have hGl : ∫⁻ x : ℝ, ENNReal.ofReal (G x) ≤
      ENNReal.ofReal (2 * π * (Real.log A - Real.log ‖f (y * Complex.I)‖)) := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hL
    rw [hG, ENNReal.ofReal_mul (by positivity)]
  have hGi : Integrable G := by
    refine (lintegral_ofReal_ne_top_iff_integrable hGm.aestronglyMeasurable
      (Eventually.of_forall hG0)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGl)
  have hGe : (fun x : ℝ => y / (x ^ 2 + y ^ 2) * (Real.log A - Real.log ‖f x‖)) =
      fun x => 1 / 2 * G x := by
    rw [hG]; funext x; ring
  have hGb : ∫ x, G x ≤ 2 * π * (Real.log A - Real.log ‖f (y * Complex.I)‖) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG0) hGm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hGl
  rw [hGe]
  refine ⟨hGi.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hpi := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi]
  linarith

end QGCLow
#print axioms QGCLow.poisson_ineq
