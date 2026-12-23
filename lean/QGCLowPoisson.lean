import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! # The Poisson inequality for `log |f|` in the upper half-plane

For an entire function `f` with `|f| ≤ A` on the closed upper half-plane and `f (i y) ≠ 0`:
`(1/π) ∫ y / (x² + y²) (log A - log |f x|) dx ≤ log A - log |f (i y)|`.
Jensen's formula on the discs `|w| ≤ ρ < 1`, moved to the half-plane by a Moebius map, then Fatou's lemma for `ρ → 1`.
`Real.log 0 = 0` in Lean; the proof covers the zeros of `f` on the real line with this convention. -/

namespace QGCLow
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Real

/-- Jensen's inequality for an analytic function on a disc. -/
theorem jensen_ineq {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hf : AnalyticOnNhd ℂ f (closedBall 0 ρ))
    (h0 : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) 0 ρ := by
  have hf' : AnalyticOnNhd ℂ f (closedBall 0 |ρ|) := by rwa [abs_of_pos hρ]
  rw [AnalyticOnNhd.circleAverage_log_norm hρ.ne' hf' h0, le_add_iff_nonneg_left]
  refine finsum_nonneg fun u => ?_
  by_cases hu : u ∈ closedBall (0 : ℂ) |ρ|
  · have h1 : 0 ≤ MeromorphicOn.divisor f (closedBall 0 |ρ|) u :=
      MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf' u
    have h2 : 0 ≤ Real.log (ρ * ‖(0 : ℂ) - u‖⁻¹) := by
      rw [zero_sub, norm_neg]
      by_cases hz : u = 0
      · simp [hz]
      · have h3 : 0 < ‖u‖ := norm_pos_iff.2 hz
        have h4 : ‖u‖ ≤ ρ := by rwa [mem_closedBall_zero_iff, abs_of_pos hρ] at hu
        refine Real.log_nonneg ?_
        rw [← div_eq_mul_inv, le_div_iff₀ h3]; linarith
    exact mul_nonneg (by exact_mod_cast h1) h2
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp

/-- The Moebius map from the disc to the half-plane, `0 ↦ i y`, `1 ↦ ∞`. -/
noncomputable def mob (y : ℝ) (w : ℂ) : ℂ := y * Complex.I * (1 + w) / (1 - w)

theorem mob_im {y : ℝ} (hy : 0 < y) {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (mob y w).im := by
  have h1 : w.re * w.re + w.im * w.im ≤ 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at this
    rw [this]; nlinarith [norm_nonneg w]
  unfold mob
  rw [Complex.div_im, ← sub_div]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith

/-- Jensen on the disc of radius `ρ < 1`, as an integral over the circle. -/
theorem disc_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A y ρ : ℝ} (hA : 1 ≤ A) (hy : 0 < y)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ A) (h0 : f (y * Complex.I) ≠ 0) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∫⁻ θ in Ioo 0 (2 * π), ENNReal.ofReal
        (Real.log A - Real.log ‖f (mob y (circleMap 0 ρ θ))‖) ≤
      ENNReal.ofReal (2 * π * (Real.log A - Real.log ‖f (y * Complex.I)‖)) := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => f (mob y w) := ⟨_, rfl⟩
  have hg0 : g 0 = f (y * Complex.I) := by rw [hg]; simp [mob]
  have han : AnalyticOnNhd ℂ g (closedBall 0 ρ) := by
    intro w hw
    have h1 : ‖w‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw) hρ1
    have h2 : (1 : ℂ) - w ≠ 0 := by
      intro h
      have : w = 1 := by linear_combination -h
      rw [this] at h1; simp at h1
    have h3 : AnalyticAt ℂ (mob y) w := by
      unfold mob
      exact (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
        (analyticAt_const.sub analyticAt_id) h2
    rw [hg]
    exact (hf.analyticAt _).comp h3
  have hJ := jensen_ineq hρ han (by rwa [hg0])
  have hci : CircleIntegrable (fun z => Real.log ‖g z‖) 0 ρ := by
    refine MeromorphicOn.circleIntegrable_log_norm ?_
    exact (han.mono (by rw [abs_of_pos hρ]; exact sphere_subset_closedBall)).meromorphicOn
  have hH : ∀ θ : ℝ, 0 ≤ Real.log A - Real.log ‖g (circleMap 0 ρ θ)‖ := by
    intro θ
    have h1 : ‖circleMap 0 ρ θ‖ ≤ 1 := by
      rw [norm_circleMap_zero, abs_of_pos hρ]; exact hρ1.le
    have h2 : ‖g (circleMap 0 ρ θ)‖ ≤ A := by rw [hg]; exact hb _ (mob_im hy h1)
    rcases (norm_nonneg (g (circleMap 0 ρ θ))).eq_or_lt with h3 | h3
    · rw [← h3, Real.log_zero, sub_zero]; exact Real.log_nonneg hA
    · exact sub_nonneg.2 (Real.log_le_log h3 h2)
  have hci' : IntervalIntegrable (fun θ => Real.log A - Real.log ‖g (circleMap 0 ρ θ)‖) volume
      0 (2 * π) := intervalIntegrable_const.sub hci
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have hint : ∫ θ in Ioo 0 (2 * π), (Real.log A - Real.log ‖g (circleMap 0 ρ θ)‖) =
      2 * π * (Real.log A - Real.circleAverage (fun z => Real.log ‖g z‖) 0 ρ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi,
      intervalIntegral.integral_sub intervalIntegrable_const hci, Real.circleAverage,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hion : IntegrableOn (fun θ => Real.log A - Real.log ‖g (circleMap 0 ρ θ)‖)
      (Ioo 0 (2 * π)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).1 hci').mono_set Ioo_subset_Ioc_self
  have h5 := ofReal_integral_eq_lintegral_ofReal hion (Eventually.of_forall hH)
  rw [hint] at h5
  rw [hg] at h5 hJ
  rw [← h5]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hpi)
  have h6 : mob y 0 = y * Complex.I := by simp [mob]
  simp only [h6] at hJ
  linarith

/-- The point of the half-plane under `x`: `y (t + i s) / (1 - i s t)` with `t = x / y`. -/
noncomputable def psi (y s x : ℝ) : ℂ :=
  y * (x + s * y * Complex.I) / (y - s * x * Complex.I)

theorem exp_arctan (t : ℝ) :
    Complex.exp (((2 * Real.arctan t : ℝ) : ℂ) * Complex.I) = (1 + t * Complex.I) / (1 - t * Complex.I) := by
  have h1 : (1 : ℂ) - t * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hc := Real.cos_arctan_pos t
  have hs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    have := Real.tan_arctan t
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at this; exact this
  have h2 : Real.cos (Real.arctan t) ^ 2 * (1 + t ^ 2) = 1 := by
    rw [Real.cos_sq_arctan]; field_simp
  have h2' : (Real.cos (Real.arctan t) : ℂ) ^ 2 * (1 + (t : ℂ) ^ 2) = 1 := by exact_mod_cast h2
  have e1 : ((2 * Real.arctan t : ℝ) : ℂ) * Complex.I =
      (Real.arctan t : ℂ) * Complex.I + (Real.arctan t : ℂ) * Complex.I := by push_cast; ring
  rw [e1, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs,
    eq_div_iff h1, Complex.ofReal_mul]
  linear_combination (1 + (t : ℂ) * Complex.I) * h2' -
    (Real.cos (Real.arctan t) : ℂ) ^ 2 * (t : ℂ) ^ 2 * (1 + (t : ℂ) * Complex.I) * Complex.I_sq

theorem mob_psi {y s : ℝ} (hy : 0 < y) (hs : 0 < s) (x : ℝ) :
    mob y (circleMap 0 ((1 - s) / (1 + s)) (2 * Real.arctan (x / y) + π)) = psi y s x := by
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hsc : (1 : ℂ) + s ≠ 0 := by
    have : (1 + s : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have h1 : (y : ℂ) - x * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hy.ne' this
  have h2 : (y : ℂ) - s * x * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hy.ne' this
  have h3 : circleMap 0 ((1 - s) / (1 + s)) (2 * Real.arctan (x / y) + π) =
      -((1 - s) * (y + x * Complex.I) / ((1 + s) * (y - x * Complex.I))) := by
    have e : ((2 * Real.arctan (x / y) + π : ℝ) : ℂ) * Complex.I =
        ((2 * Real.arctan (x / y) : ℝ) : ℂ) * Complex.I + π * Complex.I := by push_cast; ring
    have h4 : (1 : ℂ) - ((x / y : ℝ) : ℂ) * Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [circleMap, zero_add, e, Complex.exp_add, Complex.exp_pi_mul_I, exp_arctan]
    have h5 : (1 + ((x / y : ℝ) : ℂ) * Complex.I) / (1 - ((x / y : ℝ) : ℂ) * Complex.I) =
        (y + x * Complex.I) / (y - x * Complex.I) := by
      rw [div_eq_div_iff h4 h1]; push_cast; field_simp; try ring
    rw [h5]; push_cast; field_simp
  have h6 : (1 : ℂ) - circleMap 0 ((1 - s) / (1 + s)) (2 * Real.arctan (x / y) + π) =
      2 * (y - s * x * Complex.I) / ((1 + s) * (y - x * Complex.I)) := by
    rw [h3]; field_simp; ring
  have h7 : (1 : ℂ) + circleMap 0 ((1 - s) / (1 + s)) (2 * Real.arctan (x / y) + π) =
      2 * (s * y - x * Complex.I) / ((1 + s) * (y - x * Complex.I)) := by
    rw [h3]; field_simp; ring
  unfold mob psi
  have h8 : ∀ P Q R : ℂ, P ≠ 0 → Q ≠ 0 → (y : ℂ) * Complex.I * (2 * R / ((1 + s) * P)) /
      (2 * Q / ((1 + s) * P)) = y * Complex.I * R / Q := by
    intro P Q R hP hQ; field_simp
  rw [h6, h7, h8 _ _ _ h1 h2]
  congr 1
  linear_combination -(x : ℂ) * y * Complex.I_sq

end QGCLow
