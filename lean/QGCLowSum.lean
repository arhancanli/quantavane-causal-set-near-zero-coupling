import QGCFLinks
import QGCLowFatou
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The path sum over partial orders: the inequality (1) of Theorem 1

`Ω` is any set of labelled orders that contains all orders of height two between the first and the second half,
for example `orders n` (all labelled partial orders) or `nats n` (the naturally labelled ones). -/

namespace QGCLow
open Finset QGCF MeasureTheory
open scoped Classical Real
noncomputable section

variable {n : ℕ}

/-- The action `S = ∑ c_j N_j` (`N_j = 0` for `j ≥ n`). -/
def S (c : ℕ → ℝ) (r : Rel n) : ℝ := ∑ j ∈ range n, c j * (Nj r j : ℝ)
/-- The path sum `Z(b) = ∑_{P ∈ Ω} exp (i b S(P))`. -/
def Z (Ω : Finset (Rel n)) (c : ℕ → ℝ) (b : ℝ) : ℂ :=
  ∑ r ∈ Ω, Complex.exp (Complex.I * b * S c r)
/-- `F_n(b) = log₂ |Z(b)| / n²`. -/
def F (Ω : Finset (Rel n)) (c : ℕ → ℝ) (b : ℝ) : ℝ := Real.logb 2 ‖Z Ω c b‖ / (n : ℝ) ^ 2
/-- `κ_n = log₂ |Ω| / n²`. -/
def kap (Ω : Finset (Rel n)) : ℝ := Real.logb 2 (Ω.card : ℝ) / (n : ℝ) ^ 2
/-- `κ'_n = κ_n - 1/4 + 1/(4 n²)`. -/
def kap' (Ω : Finset (Rel n)) : ℝ := kap Ω - 1 / 4 + 1 / (4 * (n : ℝ) ^ 2)
/-- `E_n = n⁻² min { max (-S), max S - c₀ N }`, `N = ⌊n²/4⌋`. -/
def En (Ω : Finset (Rel n)) (c : ℕ → ℝ) : ℝ :=
  min (sSup ((fun r => -S c r) '' (Ω : Set (Rel n))))
    (sSup ((fun r => S c r) '' (Ω : Set (Rel n))) - c 0 * ((n ^ 2 / 4 : ℕ) : ℝ)) / (n : ℝ) ^ 2
/-- `C_n = c₀/8 + E_n`. -/
def Cn (Ω : Finset (Rel n)) (c : ℕ → ℝ) : ℝ := c 0 / 8 + En Ω c

/-! ## Orders of height two -/

/-- The first half of the points. -/
def half (n : ℕ) : Finset (Fin n) := univ.filter fun v => v.val < n / 2
/-- All relations from the first half to the second half. -/
def bip (n : ℕ) : Finset (Rel n) := (half n ×ˢ (half n)ᶜ).powerset

theorem card_half (n : ℕ) : (half n).card = n / 2 := by
  have : (half n).image Fin.val = range (n / 2) := by
    ext i
    rw [mem_image, mem_range, half]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (mem_filter.1 hv).2
    · exact fun h => ⟨⟨i, by omega⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
  rw [← card_image_of_injective (half n) Fin.val_injective, this, card_range]

theorem card_box (n : ℕ) : (half n ×ˢ (half n)ᶜ).card = n ^ 2 / 4 := by
  rw [card_product, card_compl, Fintype.card_fin, card_half]
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have e1 : n / 2 = k := by omega
    have e2 : n - n / 2 = k := by omega
    have e3 : n ^ 2 = 4 * (k * k) := by rw [hk]; ring
    rw [e2, e1, e3]; omega
  · have e1 : n / 2 = k := by omega
    have e2 : n - n / 2 = k + 1 := by omega
    have e3 : n ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
    rw [e2, e1, e3]; omega

theorem N_le (n : ℕ) : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
  have h : 4 * (n ^ 2 / 4) ≤ n ^ 2 := by omega
  have h' : (4 : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h
  linarith

theorem N_ge (n : ℕ) : (n : ℝ) ^ 2 / 4 - 1 / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
  have h : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 1 := by
    have h1 := card_box n
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · have e3 : n ^ 2 = 4 * (k * k) := by rw [hk]; ring
      omega
    · have e3 : n ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
      omega
  have h' : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast h
  linarith

theorem bip_nats (n : ℕ) : bip n ⊆ nats n := by
  intro r hr
  have hs := mem_powerset.1 hr
  refine mem_filter.2 ⟨mem_orders.2 ⟨fun a ha => ?_, fun a b c h1 h2 => ?_⟩, fun a b hab => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 (hs ha)
    exact (mem_compl.1 h2) h1
  · exact absurd (mem_product.1 (hs h2)).1 (mem_compl.1 (mem_product.1 (hs h1)).2)
  · obtain ⟨h1, h2⟩ := mem_product.1 (hs hab)
    have h3 : a.val < n / 2 := (mem_filter.1 h1).2
    have h4 : ¬b.val < n / 2 := fun h => (mem_compl.1 h2) (mem_filter.2 ⟨mem_univ _, h⟩)
    exact Fin.lt_def.2 (by omega)

theorem bip_orders (n : ℕ) : bip n ⊆ orders n := (bip_nats n).trans (filter_subset _ _)

theorem empty_bip (n : ℕ) : ∅ ∈ bip n := empty_mem_powerset _

/-- On an order of height two every relation is a link. -/
theorem S_bip (c : ℕ → ℝ) {r : Rel n} (hr : r ∈ bip n) : S c r = c 0 * (r.card : ℝ) := by
  have hs := mem_powerset.1 hr
  have hb : ∀ p ∈ r, (btw r p.1 p.2).card = 0 := by
    intro p hp
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨h1, h2⟩ := mem_btw.1 hz
    exact (mem_compl.1 (mem_product.1 (hs h1)).2) (mem_product.1 (hs h2)).1
  have h0 : Nj r 0 = r.card := by
    unfold Nj; rw [filter_true_of_mem hb]
  have hj : ∀ j, j ≠ 0 → Nj r j = 0 := by
    intro j hj
    unfold Nj
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p hp h
    rw [hb p hp] at h; exact hj h.symm
  unfold S
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : r = ∅ := eq_empty_of_isEmpty r
    rw [this]; simp
  · rw [sum_eq_single 0, h0]
    · intro j _ h; rw [hj j h]; simp
    · intro h; exact absurd (mem_range.2 hn) h

/-! ## The value at an imaginary point -/

theorem two_exp_le (u : ℝ) : 2 * Real.exp (-u / 2) ≤ 1 + Real.exp (-u) := by
  have h : Real.exp (-u) = Real.exp (-u / 2) * Real.exp (-u / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith [sq_nonneg (Real.exp (-u / 2) - 1)]

theorem sum_bip_ge (c0 D y : ℝ) :
    ((n ^ 2 / 4 : ℕ) : ℝ) * Real.log 2 - D * y - c0 * ((n ^ 2 / 4 : ℕ) : ℝ) * y / 2 ≤
      Real.log (∑ r ∈ bip n, Real.exp (-(y * (c0 * (r.card : ℝ) + D)))) := by
  have h1 : ∑ r ∈ bip n, Real.exp (-(y * (c0 * (r.card : ℝ) + D))) =
      Real.exp (-(y * D)) * (Real.exp (-(y * c0)) + 1) ^ (n ^ 2 / 4) := by
    rw [← card_box n, ← sum_pow_mul_eq_add_pow, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have h2 : Real.exp (-(y * D)) * (2 * Real.exp (-(y * c0) / 2)) ^ (n ^ 2 / 4) ≤
      ∑ r ∈ bip n, Real.exp (-(y * (c0 * (r.card : ℝ) + D))) := by
    rw [h1]
    have := two_exp_le (y * c0)
    gcongr
    linarith
  refine le_trans (le_of_eq ?_) (Real.log_le_log (by positivity) h2)
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
    Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- The Poisson inequality for a sum of phases `exp (i x T(r))` over `Ω`. `W` compares `Ω` with the orders of height
two: `W = 1` if `Ω` contains them, `W = n!` for representatives of the isomorphism classes. -/
theorem core {Ω : Finset (Rel n)} (hne : Ω.Nonempty) (T : Rel n → ℝ) (c0 D y : ℝ) {W : ℝ} (hW : 0 < W)
    (hy : 0 < y) (hle : ∑ r ∈ bip n, Real.exp (-(y * (c0 * (r.card : ℝ) + D))) ≤
      W * ∑ r ∈ Ω, Real.exp (-(y * (T r + D)))) (hD : ∀ r ∈ Ω, -T r ≤ D) :
    Integrable (fun x : ℝ => y / (x ^ 2 + y ^ 2) * (Real.log (Ω.card : ℝ) -
      Real.log ‖∑ r ∈ Ω, Complex.exp (Complex.I * x * T r)‖)) ∧
    1 / π * ∫ x : ℝ, y / (x ^ 2 + y ^ 2) * (Real.log (Ω.card : ℝ) -
      Real.log ‖∑ r ∈ Ω, Complex.exp (Complex.I * x * T r)‖) ≤
    Real.log (Ω.card : ℝ) - (((n ^ 2 / 4 : ℕ) : ℝ) * Real.log 2 - D * y -
      c0 * ((n ^ 2 / 4 : ℕ) : ℝ) * y / 2) + Real.log W := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun z => ∑ r ∈ Ω, Complex.exp (Complex.I * z * (T r + D)) :=
    ⟨_, rfl⟩
  have hcard : (1 : ℝ) ≤ (Ω.card : ℝ) := by exact_mod_cast card_pos.2 hne
  have hfd : Differentiable ℂ f := by rw [hf]; fun_prop
  have hfb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ (Ω.card : ℝ) := by
    intro z hz
    rw [hf]
    refine (norm_sum_le _ _).trans ?_
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun r hr => ?_
    rw [Complex.norm_exp, Nat.cast_one]
    refine Real.exp_le_one_iff.2 ?_
    have h1 := hD r hr
    have h2 : (Complex.I * z * ((T r : ℂ) + D)).re = -(z.im * (T r + D)) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [h2]
    have := mul_nonneg hz (by linarith : 0 ≤ T r + D)
    linarith
  have hfr : ∀ x : ℝ, ‖f x‖ = ‖∑ r ∈ Ω, Complex.exp (Complex.I * x * T r)‖ := by
    intro x
    have h1 : f x = Complex.exp ((x * D : ℝ) * Complex.I) *
        ∑ r ∈ Ω, Complex.exp (Complex.I * x * T r) := by
      rw [hf, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hfi : f (y * Complex.I) = ((∑ r ∈ Ω, Real.exp (-(y * (T r + D))) : ℝ) : ℂ) := by
    rw [hf]
    push_cast
    refine sum_congr rfl fun r _ => ?_
    congr 1
    linear_combination (y : ℂ) * (T r + D) * Complex.I_sq
  have hpos : 0 < ∑ r ∈ bip n, Real.exp (-(y * (c0 * (r.card : ℝ) + D))) :=
    sum_pos (fun r _ => Real.exp_pos _) ⟨∅, empty_bip n⟩
  have hpos' : 0 < ∑ r ∈ Ω, Real.exp (-(y * (T r + D))) := sum_pos (fun r _ => Real.exp_pos _) hne
  have hnorm : ‖f (y * Complex.I)‖ = ∑ r ∈ Ω, Real.exp (-(y * (T r + D))) := by
    rw [hfi, Complex.norm_real, Real.norm_of_nonneg hpos'.le]
  have h0 : f (y * Complex.I) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]; exact hpos'.ne'
  obtain ⟨h1, h2⟩ := poisson_ineq hfd hcard hy hfb h0
  simp only [hfr] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  rw [hnorm]
  have h3 := (sum_bip_ge (n := n) c0 D y).trans (Real.log_le_log hpos hle)
  rw [Real.log_mul hW.ne' hpos'.ne'] at h3
  linarith

end

end QGCLow
