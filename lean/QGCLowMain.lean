import QGCLowSum

/-! # Theorem 1, inequality (1), and its consequences for one `n` -/

namespace QGCLow
open Finset QGCF MeasureTheory
open scoped Classical Real
noncomputable section

variable {n : ℕ}

theorem norm_Z_le (Ω : Finset (Rel n)) (c : ℕ → ℝ) (b : ℝ) : ‖Z Ω c b‖ ≤ (Ω.card : ℝ) := by
  unfold Z
  refine (norm_sum_le _ _).trans ?_
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun r _ => ?_
  have h : Complex.I * b * S c r = ((b * S c r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I, Nat.cast_one]

theorem cont_Z (Ω : Finset (Rel n)) (c : ℕ → ℝ) : Continuous (Z Ω c) := by
  unfold Z; fun_prop

theorem meas_F (Ω : Finset (Rel n)) (c : ℕ → ℝ) : Measurable (F Ω c) := by
  unfold F Real.logb
  exact ((Real.measurable_log.comp (cont_Z Ω c).norm.measurable).div_const _).div_const _

theorem gap_eq (Ω : Finset (Rel n)) (c : ℕ → ℝ) (b : ℝ) :
    kap Ω - F Ω c b = 1 / (Real.log 2 * (n : ℝ) ^ 2) *
      (Real.log (Ω.card : ℝ) - Real.log ‖Z Ω c b‖) := by
  unfold kap F Real.logb; ring

theorem gap_nonneg {Ω : Finset (Rel n)} (hne : Ω.Nonempty) (c : ℕ → ℝ) (b : ℝ) :
    0 ≤ kap Ω - F Ω c b := by
  have hcard : (1 : ℝ) ≤ (Ω.card : ℝ) := by exact_mod_cast card_pos.2 hne
  rw [gap_eq]
  exact mul_nonneg (by positivity) (log_gap_nonneg hcard (norm_nonneg _) (norm_Z_le Ω c b))

/-- `Ω` dominates the orders of height two up to the factor `W`, at every imaginary coupling. -/
def Dom (W : ℝ) (Ω : Finset (Rel n)) : Prop := ∀ (c : ℕ → ℝ) (y D : ℝ),
  ∑ r ∈ bip n, Real.exp (-(y * (S c r + D))) ≤ W * ∑ r ∈ Ω, Real.exp (-(y * (S c r + D)))

/-- If `Ω` contains the orders of height two, then `W = 1`. -/
theorem dom_one {Ω : Finset (Rel n)} (hΩ : bip n ⊆ Ω) : Dom 1 Ω := fun c y D => by
  rw [one_mul]
  exact sum_le_sum_of_subset_of_nonneg hΩ fun r _ _ => (Real.exp_pos _).le

/-- `2^⌊n²/4⌋ ≤ W |Ω|`. -/
theorem kap_ge (hn : 1 ≤ n) {Ω : Finset (Rel n)} (hne : Ω.Nonempty) {W : ℝ} (hW : 0 < W) (hd : Dom W Ω) :
    1 / 4 - 1 / (4 * (n : ℝ) ^ 2) ≤ kap Ω + Real.logb 2 W / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast card_pos.2 hne
  have h1 := hd (fun _ => 0) 0 0
  simp only [zero_mul, neg_zero, Real.exp_zero, sum_const, nsmul_eq_mul, mul_one] at h1
  rw [bip, card_powerset, card_box] at h1
  have h2 : (2 : ℝ) ^ ((n ^ 2 / 4 : ℕ) : ℝ) ≤ W * (Ω.card : ℝ) := by
    rw [Real.rpow_natCast]; push_cast at h1; exact h1
  have h3 : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ Real.logb 2 (W * (Ω.card : ℝ)) :=
    (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 h2
  rw [Real.logb_mul hW.ne' hcard.ne'] at h3
  have h4 := N_ge n
  unfold kap
  rw [← add_div, le_div_iff₀ (by positivity)]
  have h5 : (1 / 4 - 1 / (4 * (n : ℝ) ^ 2)) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / 4 - 1 / 4 := by
    field_simp
  linarith

theorem S_neg (c : ℕ → ℝ) (r : Rel n) : S (fun j => -c j) r = -S c r := by
  unfold S; rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring

/-- Inequality (1) with the term `log₂ W / n²`. -/
theorem main_ineq_w (hn : 1 ≤ n) {Ω : Finset (Rel n)} (hne : Ω.Nonempty) {W : ℝ} (hW : 0 < W)
    (hd : Dom W Ω) {c : ℕ → ℝ} (hc : 0 ≤ c 0) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x)) ∧
    1 / π * ∫ x : ℝ, y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x) ≤
      kap' Ω + Real.logb 2 W / (n : ℝ) ^ 2 + Cn Ω c * y / Real.log 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨D1, hD1⟩ : ∃ D, D = sSup ((fun r => -S c r) '' (Ω : Set (Rel n))) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D, D = sSup ((fun r => S c r) '' (Ω : Set (Rel n))) := ⟨_, rfl⟩
  have h1 : ∀ r ∈ Ω, -S c r ≤ D1 := fun r hr => by
    rw [hD1]
    exact le_csSup ((Ω.finite_toSet.image _).bddAbove) (Set.mem_image_of_mem _ (mem_coe.2 hr))
  have h2 : ∀ r ∈ Ω, -S (fun j => -c j) r ≤ D2 := fun r hr => by
    rw [hD2, S_neg, neg_neg]
    exact le_csSup ((Ω.finite_toSet.image _).bddAbove)
      (Set.mem_image_of_mem (fun r => S c r) (mem_coe.2 hr))
  have hbip : ∀ (c : ℕ → ℝ) (D : ℝ), ∑ r ∈ bip n, Real.exp (-(y * (c 0 * (r.card : ℝ) + D))) ≤
      W * ∑ r ∈ Ω, Real.exp (-(y * (S c r + D))) := fun c D =>
    le_trans (le_of_eq (sum_congr rfl fun r hr => by rw [S_bip c hr])) (hd c y D)
  obtain ⟨a1, a2⟩ := core hne (S c) (c 0) D1 y hW hy (hbip c D1) h1
  have b2 := (core hne (S fun j => -c j) (-c 0) D2 y hW hy (hbip (fun j => -c j) D2) h2).2
  have hconj : ∀ x : ℝ, ‖∑ r ∈ Ω, Complex.exp (Complex.I * x * ((S (fun j => -c j) r : ℝ) : ℂ))‖ =
      ‖∑ r ∈ Ω, Complex.exp (Complex.I * x * S c r)‖ := by
    intro x
    rw [← Complex.norm_conj, map_sum]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [← Complex.exp_conj, S_neg]
    simp
  simp only [hconj] at b2
  obtain ⟨P, hP⟩ : ∃ P, P = 1 / π * ∫ x : ℝ, y / (x ^ 2 + y ^ 2) * (Real.log (Ω.card : ℝ) -
      Real.log ‖∑ r ∈ Ω, Complex.exp (Complex.I * x * S c r)‖) := ⟨_, rfl⟩
  rw [← hP] at a2 b2
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((n ^ 2 / 4 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN1 := N_le n
  have hN2 := N_ge n
  rw [← hN] at a2 b2 hN1 hN2
  obtain ⟨M, hM⟩ : ∃ M, M = min D1 (D2 - c 0 * N) := ⟨_, rfl⟩
  have hPM : P ≤ Real.log (Ω.card : ℝ) - N * Real.log 2 + M * y + c 0 * N * y / 2 + Real.log W := by
    rcases min_choice D1 (D2 - c 0 * N) with h | h
    · rw [hM, h]; linarith
    · rw [hM, h]; nlinarith
  have hfun : (fun x : ℝ => y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x)) = fun x : ℝ =>
      1 / (Real.log 2 * (n : ℝ) ^ 2) * (y / (x ^ 2 + y ^ 2) * (Real.log (Ω.card : ℝ) -
      Real.log ‖∑ r ∈ Ω, Complex.exp (Complex.I * x * S c r)‖)) := by
    funext x; rw [gap_eq, Z]; ring
  rw [hfun]
  refine ⟨a1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have h3 : 1 / π * (1 / (Real.log 2 * (n : ℝ) ^ 2) * ∫ x : ℝ, y / (x ^ 2 + y ^ 2) *
      (Real.log (Ω.card : ℝ) - Real.log ‖∑ r ∈ Ω, Complex.exp (Complex.I * x * S c r)‖)) =
      1 / (Real.log 2 * (n : ℝ) ^ 2) * P := by rw [hP]; ring
  rw [h3]
  have h4 : kap' Ω + Real.logb 2 W / (n : ℝ) ^ 2 + Cn Ω c * y / Real.log 2 = 1 / (Real.log 2 * (n : ℝ) ^ 2) *
      (Real.log (Ω.card : ℝ) - ((n : ℝ) ^ 2 / 4 - 1 / 4) * Real.log 2 + M * y +
        c 0 * ((n : ℝ) ^ 2 / 4) * y / 2 + Real.log W) := by
    unfold kap' Cn En kap Real.logb
    rw [← hD1, ← hD2, ← hN, ← hM]
    field_simp
    ring
  rw [h4]
  refine mul_le_mul_of_nonneg_left (hPM.trans ?_) (by positivity)
  have h5 := mul_le_mul_of_nonneg_right hN2 hl2.le
  have h6 := mul_le_mul_of_nonneg_left hN1 (mul_nonneg hc hy.le)
  nlinarith

/-- **Theorem 1, inequality (1).** For every `n ≥ 1`, every `y > 0` and all real `c_j` with `c₀ ≥ 0`:
`(1/π) ∫ y / (x² + y²) (κ_n - F_n(x)) dx ≤ κ'_n + C_n y / ln 2`, and the integral exists.
`Ω` is any set of labelled orders that contains the orders of height two, as `orders n` and `nats n`. -/
theorem main_ineq (hn : 1 ≤ n) {Ω : Finset (Rel n)} (hΩ : bip n ⊆ Ω) {c : ℕ → ℝ} (hc : 0 ≤ c 0)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ => y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x)) ∧
    1 / π * ∫ x : ℝ, y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x) ≤
      kap' Ω + Cn Ω c * y / Real.log 2 := by
  have h := main_ineq_w hn ⟨∅, hΩ (empty_bip n)⟩ one_pos (dom_one hΩ) hc hy
  rwa [Real.logb_one, zero_div, add_zero] at h

/-- **Theorem 1 (a), (b), for one `n`**: the integral of `κ_n - F_n ≥ 0` over `[-φ, φ]`, for every `y > 0`. -/
theorem mean_bound (hn : 1 ≤ n) {Ω : Finset (Rel n)} (hne : Ω.Nonempty) {W : ℝ} (hW : 0 < W)
    (hd : Dom W Ω) {c : ℕ → ℝ} (hc : 0 ≤ c 0) {y φ : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => kap Ω - F Ω c x) (Set.Icc (-φ) φ) ∧
    ∫ x in Set.Icc (-φ) φ, (kap Ω - F Ω c x) ≤
      π * (φ ^ 2 + y ^ 2) / y * (kap' Ω + Real.logb 2 W / (n : ℝ) ^ 2 + Cn Ω c * y / Real.log 2) := by
  obtain ⟨h1, h2⟩ := main_ineq_w hn hne hW hd hc hy
  have hg := gap_nonneg hne c
  have hk : ∀ x ∈ Set.Icc (-φ) φ, kap Ω - F Ω c x ≤
      (φ ^ 2 + y ^ 2) / y * (y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x)) := by
    intro x hx
    have h3 : x ^ 2 ≤ φ ^ 2 := sq_le_sq' hx.1 hx.2
    have h4 : (φ ^ 2 + y ^ 2) / y * (y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x)) =
        (φ ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x) := by field_simp
    rw [h4]
    refine le_mul_of_one_le_left (hg x) ?_
    rw [one_le_div (by positivity)]; linarith
  have h5 : IntegrableOn (fun x => (φ ^ 2 + y ^ 2) / y * (y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x)))
      (Set.Icc (-φ) φ) := (h1.const_mul _).integrableOn
  have h6 : IntegrableOn (fun x => kap Ω - F Ω c x) (Set.Icc (-φ) φ) := by
    refine Integrable.mono' h5 (measurable_const.sub (meas_F Ω c)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
    rw [Real.norm_of_nonneg (hg x)]; exact hk x hx
  refine ⟨h6, (setIntegral_mono_on h6 h5 measurableSet_Icc hk).trans ?_⟩
  have h7 : ∫ x in Set.Icc (-φ) φ, (φ ^ 2 + y ^ 2) / y * (y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x)) ≤
      ∫ x, (φ ^ 2 + y ^ 2) / y * (y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x)) :=
    setIntegral_le_integral (h1.const_mul _) (Filter.Eventually.of_forall fun x =>
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (hg x)))
  refine h7.trans ?_
  rw [integral_const_mul]
  have hpi := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi, one_mul] at h2
  calc (φ ^ 2 + y ^ 2) / y * ∫ x : ℝ, y / (x ^ 2 + y ^ 2) * (kap Ω - F Ω c x)
      ≤ (φ ^ 2 + y ^ 2) / y * ((kap' Ω + Real.logb 2 W / (n : ℝ) ^ 2 + Cn Ω c * y / Real.log 2) * π) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- The couplings in `[-φ, φ]` at which the sum is smaller than `2 ^ ((1/4 - η) n²)`. -/
def Bad (Ω : Finset (Rel n)) (c : ℕ → ℝ) (φ η : ℝ) : Set ℝ :=
  {b | b ∈ Set.Icc (-φ) φ ∧ ‖Z Ω c b‖ < (2 : ℝ) ^ ((1 / 4 - η) * (n : ℝ) ^ 2)}

theorem meas_Bad (Ω : Finset (Rel n)) (c : ℕ → ℝ) (φ η : ℝ) : MeasurableSet (Bad Ω c φ η) :=
  measurableSet_Icc.inter ((isOpen_lt (cont_Z Ω c).norm continuous_const).measurableSet)

/-- **The measure of the bad set, for one `n`** and every `y > 0`. -/
theorem bad_bound (hn : 1 ≤ n) {Ω : Finset (Rel n)} (hne : Ω.Nonempty) {W : ℝ} (hW : 0 < W)
    (hd : Dom W Ω) {c : ℕ → ℝ} (hc : 0 ≤ c 0) {y φ η : ℝ} (hy : 0 < y) (hη : η ≤ 1 / 4) :
    (η - 1 / (4 * (n : ℝ) ^ 2) - Real.logb 2 W / (n : ℝ) ^ 2) * volume.real (Bad Ω c φ η) ≤
      π * (φ ^ 2 + y ^ 2) / y * (kap' Ω + Real.logb 2 W / (n : ℝ) ^ 2 + Cn Ω c * y / Real.log 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := mean_bound (φ := φ) hn hne hW hd hc hy
  have hsub : Bad Ω c φ η ⊆ Set.Icc (-φ) φ := fun b hb => hb.1
  have hfin : volume (Bad Ω c φ η) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hsub)
  have hkap := kap_ge hn hne hW hd
  have h3 : ∀ b ∈ Bad Ω c φ η, η - 1 / (4 * (n : ℝ) ^ 2) - Real.logb 2 W / (n : ℝ) ^ 2 ≤ kap Ω - F Ω c b := by
    intro b hb
    rcases (norm_nonneg (Z Ω c b)).eq_or_lt with h4 | h4
    · have : F Ω c b = 0 := by unfold F; rw [← h4]; simp
      rw [this]; linarith
    · have h5 : F Ω c b < 1 / 4 - η := by
        unfold F
        rw [div_lt_iff₀ (by positivity)]
        exact (Real.logb_lt_iff_lt_rpow one_lt_two h4).2 hb.2
      linarith
  calc (η - 1 / (4 * (n : ℝ) ^ 2) - Real.logb 2 W / (n : ℝ) ^ 2) * volume.real (Bad Ω c φ η)
      = ∫ _ in Bad Ω c φ η, (η - 1 / (4 * (n : ℝ) ^ 2) - Real.logb 2 W / (n : ℝ) ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Bad Ω c φ η, (kap Ω - F Ω c x) :=
        setIntegral_mono_on (integrableOn_const hfin) (h1.mono_set hsub) (meas_Bad Ω c φ η) h3
    _ ≤ ∫ x in Set.Icc (-φ) φ, (kap Ω - F Ω c x) :=
        setIntegral_mono_set h1 (Filter.Eventually.of_forall (gap_nonneg hne c))
          (Filter.Eventually.of_forall hsub)
    _ ≤ _ := h2

end

end QGCLow
#print axioms QGCLow.main_ineq
#print axioms QGCLow.mean_bound
#print axioms QGCLow.bad_bound
