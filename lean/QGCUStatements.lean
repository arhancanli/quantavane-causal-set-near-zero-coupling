import QGCUPerm

/-! # The theorem for isomorphism classes of partial orders ("unlabelled causal sets"), in elementary words

Everything is defined from Mathlib only. From earlier files: `LinkPhase.StrictOrd` (strict partial order on `n` elements), `LinkPhase.threeLayer`
(three-layer sum), `IntervalAction.intervalNumber r j` (number of pairs `a < b` with exactly `j` elements between),
`IntervalAction.weightedSum` (sum over all labelled orders). New here: isomorphism of orders, the set of isomorphism classes, sums over classes. -/

namespace OrderClasses
open Finset Filter Topology LinkPhase IntervalAction

/-- Two orders on `n` elements have the same shape: a permutation of the elements maps one to the other. -/
def SameShape {n : ℕ} (r s : Finset (Fin n × Fin n)) : Prop := ∃ σ : Equiv.Perm (Fin n), ∀ a b, (a, b) ∈ r ↔ (σ a, σ b) ∈ s

/-- Isomorphism as an equivalence relation on the strict partial orders on `n` elements. -/
def isoSetoid (n : ℕ) : Setoid {r : Finset (Fin n × Fin n) // StrictOrd r} where
  r x y := SameShape x.1 y.1
  iseqv := ⟨fun _ => ⟨1, fun _ _ => Iff.rfl⟩, fun {x y} ⟨σ, h⟩ => ⟨σ.symm, fun a b => by
      rw [h (σ.symm a) (σ.symm b), σ.apply_symm_apply, σ.apply_symm_apply]⟩,
    fun ⟨σ, h⟩ ⟨τ, k⟩ => ⟨σ.trans τ, fun a b => (h a b).trans (k _ _)⟩⟩

/-- The sum over all isomorphism classes of orders on `n` elements of a function that depends on the class only. -/
noncomputable def classTotal {n : ℕ} (f : Finset (Fin n × Fin n) → ℂ) (hf : ∀ r s, SameShape r s → f r = f s) : ℂ := by
  classical exact ∑ c : Quotient (isoSetoid n), Quotient.lift (fun x : {r : Finset (Fin n × Fin n) // StrictOrd r} => f x.1) (fun x y h => hf x.1 y.1 h) c

theorem intervalNumber_shape {n : ℕ} {r s : Finset (Fin n × Fin n)} (h : SameShape r s) (j : ℕ) : intervalNumber r j = intervalNumber s j := by
  obtain ⟨σ, h⟩ := h
  have h1 : ∀ a b, (univ.filter fun c => (a, c) ∈ r ∧ (c, b) ∈ r).card = (univ.filter fun c => (σ a, c) ∈ s ∧ (c, σ b) ∈ s).card := fun a b =>
    card_equiv σ fun c => by simp only [mem_filter, mem_univ, true_and]; rw [h a c, h c b]
  refine card_equiv (σ.prodCongr σ) fun ⟨a, b⟩ => ?_
  simp only [mem_filter, Equiv.prodCongr_apply, Prod.map]
  rw [h a b, h1 a b]

/-- The weight `exp(i b N_0) w_1^N_1 w_2^N_2 w_3^N_3` of an order. -/
noncomputable def weight {n : ℕ} (b : ℝ) (w1 w2 w3 : ℂ) (r : Finset (Fin n × Fin n)) : ℂ :=
  Complex.exp (Complex.I * (b * intervalNumber r 0)) * (w1 ^ intervalNumber r 1 * w2 ^ intervalNumber r 2 * w3 ^ intervalNumber r 3)

theorem weight_shape {n : ℕ} (b : ℝ) (w1 w2 w3 : ℂ) (r s : Finset (Fin n × Fin n)) (h : SameShape r s) : weight b w1 w2 w3 r = weight b w1 w2 w3 s := by
  unfold weight; rw [intervalNumber_shape h 0, intervalNumber_shape h 1, intervalNumber_shape h 2, intervalNumber_shape h 3]

/-- `U_n`: the sum of the weights over the isomorphism classes. -/
noncomputable def classSum (n : ℕ) (b : ℝ) (w1 w2 w3 : ℂ) : ℂ := classTotal (n := n) (weight b w1 w2 w3) (weight_shape b w1 w2 w3)

/-- `U_n` for the link action `b N_0`. -/
noncomputable def classLink (n : ℕ) (b : ℝ) : ℂ := classTotal (n := n) (fun r => Complex.exp (Complex.I * (b * intervalNumber r 0)))
  fun r s h => by rw [intervalNumber_shape h 0]

/-- `U_n` for the action `N_0 - 2 N_1 + N_2` (dimension 2). -/
noncomputable def classPath2 (n : ℕ) (b : ℝ) : ℂ := classTotal (n := n)
  (fun r => Complex.exp (Complex.I * (b * ((intervalNumber r 0 : ℝ) - 2 * intervalNumber r 1 + intervalNumber r 2 : ℝ))))
  fun r s h => by simp only [intervalNumber_shape h]

/-- `U_n` for the action `N_0 - 9 N_1 + 16 N_2 - 8 N_3` (dimension 4). -/
noncomputable def classPath4 (n : ℕ) (b : ℝ) : ℂ := classTotal (n := n)
  (fun r => Complex.exp (Complex.I * (b * ((intervalNumber r 0 : ℝ) - 9 * intervalNumber r 1 + 16 * intervalNumber r 2 - 8 * intervalNumber r 3 : ℝ))))
  fun r s h => by simp only [intervalNumber_shape h]

/-! ## The orbit formula -/

open scoped Classical in
/-- `n!` times the sum over the classes: every labelled order counts with the number of its automorphisms. -/
theorem classTotal_aut {n : ℕ} (f : Finset (Fin n × Fin n) → ℂ) (hf : ∀ r s, SameShape r s → f r = f s) :
    (n.factorial : ℂ) * classTotal f hf = ∑ r ∈ (univ : Finset (Finset (Fin n × Fin n))).filter StrictOrd,
      ((univ.filter fun σ : Equiv.Perm (Fin n) => ∀ a b, (a, b) ∈ r ↔ (σ a, σ b) ∈ r).card : ℂ) * f r := by
  have h := QGCU.orbit_sum (isoSetoid n) (fun x y => Iff.rfl) (Quotient.lift (fun x : {r : Finset (Fin n × Fin n) // StrictOrd r} => f x.1) (fun x y h => hf x.1 y.1 h))
  unfold classTotal
  refine h.trans ?_
  rw [sum_comm, sum_subtype ((univ : Finset (Finset (Fin n × Fin n))).filter StrictOrd) (p := StrictOrd) (fun x => by simp)]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine congrArg₂ (· * ·) (congrArg Nat.cast (congrArg card (Finset.ext fun σ => ?_))) rfl
  simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl

open scoped Classical in
theorem classSum_perm (n : ℕ) (b : ℝ) (w1 w2 w3 : ℂ) : (n.factorial : ℂ) * classSum n b w1 w2 w3 =
    ∑ α : Equiv.Perm (Fin n), QGCU.Zi α (Complex.exp (b * Complex.I)) (QGCW.cut 4 (wseq w1 w2 w3)) := by
  have h := QGCU.orbit_sum (isoSetoid n) (fun x y => Iff.rfl)
    (Quotient.lift (fun x : {r : Finset (Fin n × Fin n) // StrictOrd r} => weight b w1 w2 w3 x.1) (fun x y h => weight_shape b w1 w2 w3 x.1 y.1 h))
  unfold classSum classTotal
  refine h.trans (sum_congr rfl fun α _ => ?_)
  rw [← QGCU.Zi_eq, sum_filter, sum_subtype (QGCF.orders n) (p := StrictOrd) (fun x => QGCF.mem_orders)]
  refine sum_congr rfl fun x _ => ?_
  show (if QGCU.Inv α x.1 then weight b w1 w2 w3 x.1 else 0) = _
  refine if_congr Iff.rfl ?_ rfl
  have e : ∀ j, intervalNumber x.1 j = QGCF.Nj x.1 j := fun j => rfl
  unfold weight
  rw [← Complex.exp_nat_mul, ← e, show (Ico 1 4 : Finset ℕ) = {1, 2, 3} from rfl, prod_insert (by decide), prod_insert (by decide), prod_singleton,
    ← e, ← e, ← e]
  simp only [wseq]
  rw [show Complex.I * ((b : ℂ) * (intervalNumber x.1 0 : ℂ)) = (intervalNumber x.1 0 : ℂ) * ((b : ℂ) * Complex.I) by ring]
  ring

theorem weight_shift {n : ℕ} (b : ℝ) (k : ℤ) (w1 w2 w3 : ℂ) (r : Finset (Fin n × Fin n)) : weight b w1 w2 w3 r = weight (b - 2 * Real.pi * k) w1 w2 w3 r := by
  unfold weight
  have h : ∀ (c : ℝ) (m : ℕ), Complex.exp (Complex.I * (c * m)) = Complex.exp (c * Complex.I) ^ m := fun c m => by rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [h, h, phase_shift b k]

theorem classTotal_congr {n : ℕ} {f g : Finset (Fin n × Fin n) → ℂ} {hf : ∀ r s, SameShape r s → f r = f s} {hg : ∀ r s, SameShape r s → g r = g s}
    (h : ∀ r, f r = g r) : classTotal f hf = classTotal g hg := by
  have : f = g := funext h
  subst this; rfl

/-! ## The theorem -/

/-- **Theorem.** There is `n0` such that for all `n ≥ n0`, every real `b` within `1/100` of a multiple of `2π` and all complex `w1, w2, w3` of
modulus 1: `n!` times the sum over the isomorphism classes is the three-layer sum up to the relative error `2^(-n/2000)`, and the sum over the
labelled orders up to `2^(-n/1800)`. -/
theorem classes : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 1 / 100 → ∀ w1 w2 w3 : ℂ, ‖w1‖ = 1 → ‖w2‖ = 1 → ‖w3‖ = 1 →
    ‖(n.factorial : ℂ) * classSum n b w1 w2 w3 - threeLayer n b‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 2000)) * ‖threeLayer n b‖ ∧
    ‖(n.factorial : ℂ) * classSum n b w1 w2 w3 - weightedSum n b w1 w2 w3‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 1800)) * ‖threeLayer n b‖ := by
  obtain ⟨n1, h1⟩ := all_weights
  obtain ⟨n2, h2⟩ := eventually_atTop.1 QGCU.all_perm
  refine ⟨max (max n1 n2) (10 ^ 5), fun n hn b k hb w1 w2 w3 g1 g2 g3 => ?_⟩
  have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : (10 : ℝ) ^ 5 ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have a1 := h1 n hn1 b k hb w1 w2 w3 g1 g2 g3
  have a2 : ‖(n.factorial : ℂ) * classSum n b w1 w2 w3 - weightedSum n b w1 w2 w3‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 1800)) * ‖threeLayer n b‖ := by
    have e : classSum n b w1 w2 w3 = classSum n (b - 2 * Real.pi * k) w1 w2 w3 := classTotal_congr (weight_shift b k w1 w2 w3)
    rw [e, classSum_perm, weightedSum_shift n b k, weightedSum_eq, QGCW.Zw_eq, ← QGCU.Zi_one, threeLayer_eq, phase_shift b k]
    exact h2 n hn2 _ (wt_seq g1 g2 g3) _ hb
  refine ⟨?_, a2⟩
  have hT := norm_nonneg (threeLayer n b)
  have c0 : ∀ {x : ℝ}, x ≤ -((n : ℝ) / 2000) - 1 → (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (-((n : ℝ) / 2000)) / 2 := fun {x} hx => by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two hx).trans (le_of_eq ?_)
    rw [Real.rpow_sub two_pos, Real.rpow_one]
  have c1 := mul_le_mul_of_nonneg_right (c0 (x := -((n : ℝ) / 700)) (by linarith)) hT
  have c2 := mul_le_mul_of_nonneg_right (c0 (x := -((n : ℝ) / 1800)) (by linarith)) hT
  calc _ = ‖((n.factorial : ℂ) * classSum n b w1 w2 w3 - weightedSum n b w1 w2 w3) + (weightedSum n b w1 w2 w3 - threeLayer n b)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- **No zeros.** -/
theorem classes_ne_zero : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 1 / 100 → ∀ w1 w2 w3 : ℂ, ‖w1‖ = 1 → ‖w2‖ = 1 → ‖w3‖ = 1 →
    classSum n b w1 w2 w3 ≠ 0 := by
  obtain ⟨n0, h⟩ := classes
  refine ⟨n0 + 1, fun n hn b k hb w1 w2 w3 g1 g2 g3 h0 => ?_⟩
  have h1 := (h n (by omega) b k hb w1 w2 w3 g1 g2 g3).1
  have h2 : threeLayer n b ≠ 0 := by
    rw [threeLayer_eq, phase_shift b k]
    exact QGCW.T_ne_zero (QGCD.phase_facts hb).2.1
  have h3 : 0 < ‖threeLayer n b‖ := norm_pos_iff.2 h2
  rw [h0, mul_zero, zero_sub, norm_neg] at h1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h4 : (2 : ℝ) ^ (-((n : ℝ) / 2000)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  nlinarith

theorem log_factorial : Tendsto (fun n : ℕ => Real.logb 2 (n.factorial : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 1 / (Real.log 2 * (n : ℝ) + 0)) atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop (Real.log 2) 0 1 (Real.log_pos one_lt_two).ne').comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h1
  · exact div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.one_le_iff_ne_zero.2 n.factorial_ne_zero)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hl := Real.log_pos one_lt_two
    have h2 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast Nat.factorial_le_pow n)
    rw [Real.logb, div_div, div_le_div_iff₀ (by positivity) (by positivity), pow_one, add_zero]
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ Real.log 2 * (n : ℝ) by positivity)
    calc _ ≤ _ := h3
      _ = _ := by ring

/-- **Growth constant** of the sum over the isomorphism classes, for weights that may depend on `n`. -/
theorem classes_limit (b : ℝ) (k : ℤ) (hb : |b - 2 * Real.pi * k| ≤ 1 / 100) (w1 w2 w3 : ℕ → ℂ) (h1 : ∀ n, ‖w1 n‖ = 1)
    (h2 : ∀ n, ‖w2 n‖ = 1) (h3 : ∀ n, ‖w3 n‖ = 1) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖classSum n b (w1 n) (w2 n) (w3 n)‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) := by
  obtain ⟨n0, h⟩ := classes
  obtain ⟨n1, g⟩ := classes_ne_zero
  have a1 : Tendsto (fun n : ℕ => Real.logb 2 ‖(n.factorial : ℂ) * classSum n b (w1 n) (w2 n) (w3 n)‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) := by
    rw [mul_comm Complex.I, phase_shift b k]
    refine QGCW.limit_of (F := fun n => (n.factorial : ℂ) * classSum n b (w1 n) (w2 n) (w3 n)) (QGCD.phase_facts hb).2.1 (c := 1 / 2000) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop n0] with n hn
    have e := (h n hn b k hb _ _ _ (h1 n) (h2 n) (h3 n)).1
    rw [threeLayer_eq, phase_shift b k] at e
    refine e.trans (le_of_eq ?_)
    congr 2; ring
  have a2 := a1.sub log_factorial
  rw [sub_zero] at a2
  refine a2.congr' ?_
  filter_upwards [eventually_ge_atTop n1] with n hn
  have e1 : ‖classSum n b (w1 n) (w2 n) (w3 n)‖ ≠ 0 := norm_ne_zero_iff.2 (g n hn b k hb _ _ _ (h1 n) (h2 n) (h3 n))
  have e2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [norm_mul, Complex.norm_natCast, Real.logb_mul e2 e1]; ring

/-! ## Link action, dimension 2, dimension 4 -/

theorem classLink_eq (n : ℕ) (b : ℝ) : classLink n b = classSum n b 1 1 1 := classTotal_congr fun r => by unfold weight; simp

theorem classPath2_eq (n : ℕ) (b : ℝ) : classPath2 n b =
    classSum n b (Complex.exp (((-2 * b : ℝ) : ℂ) * Complex.I)) (Complex.exp ((b : ℂ) * Complex.I)) (Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) :=
  classTotal_congr fun r => by
    unfold weight
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring

theorem classPath4_eq (n : ℕ) (b : ℝ) : classPath4 n b = classSum n b (Complex.exp (((-9 * b : ℝ) : ℂ) * Complex.I))
    (Complex.exp (((16 * b : ℝ) : ℂ) * Complex.I)) (Complex.exp (((-8 * b : ℝ) : ℂ) * Complex.I)) :=
  classTotal_congr fun r => by
    unfold weight
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring

/-- **Link action, `d = 2`, `d = 4`**: three-layer sum and no zeros, with one `n0`. -/
theorem classes_actions : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 1 / 100 →
    (‖(n.factorial : ℂ) * classLink n b - threeLayer n b‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 2000)) * ‖threeLayer n b‖ ∧ classLink n b ≠ 0) ∧
    (‖(n.factorial : ℂ) * classPath2 n b - threeLayer n b‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 2000)) * ‖threeLayer n b‖ ∧ classPath2 n b ≠ 0) ∧
    (‖(n.factorial : ℂ) * classPath4 n b - threeLayer n b‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 2000)) * ‖threeLayer n b‖ ∧ classPath4 n b ≠ 0) := by
  obtain ⟨n1, h1⟩ := classes
  obtain ⟨n2, h2⟩ := classes_ne_zero
  refine ⟨max n1 n2, fun n hn b k hb => ?_⟩
  have hn1 := (le_max_left n1 n2).trans hn
  have hn2 := (le_max_right n1 n2).trans hn
  rw [classLink_eq, classPath2_eq, classPath4_eq]
  exact ⟨⟨(h1 n hn1 b k hb _ _ _ norm_one norm_one norm_one).1, h2 n hn2 b k hb _ _ _ norm_one norm_one norm_one⟩,
    ⟨(h1 n hn1 b k hb _ _ _ (unit_exp _) (unit_exp _) (unit_exp _)).1, h2 n hn2 b k hb _ _ _ (unit_exp _) (unit_exp _) (unit_exp _)⟩,
    ⟨(h1 n hn1 b k hb _ _ _ (unit_exp _) (unit_exp _) (unit_exp _)).1, h2 n hn2 b k hb _ _ _ (unit_exp _) (unit_exp _) (unit_exp _)⟩⟩

/-- Growth constant for the three actions. -/
theorem classes_actions_limit (b : ℝ) (k : ℤ) (hb : |b - 2 * Real.pi * k| ≤ 1 / 100) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖classLink n b‖ / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) ∧
    Tendsto (fun n : ℕ => Real.logb 2 ‖classPath2 n b‖ / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) ∧
    Tendsto (fun n : ℕ => Real.logb 2 ‖classPath4 n b‖ / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) := by
  simp only [classLink_eq, classPath2_eq, classPath4_eq]
  exact ⟨classes_limit b k hb _ _ _ (fun _ => norm_one) (fun _ => norm_one) fun _ => norm_one,
    classes_limit b k hb _ _ _ (fun _ => unit_exp _) (fun _ => unit_exp _) fun _ => unit_exp _,
    classes_limit b k hb _ _ _ (fun _ => unit_exp _) (fun _ => unit_exp _) fun _ => unit_exp _⟩

end OrderClasses

-- sanity of the definition: 2 classes on 2 elements, 5 classes on 3 elements
#eval (((Finset.univ : Finset (Finset (Fin 2 × Fin 2))).filter LinkPhase.StrictOrd).image fun r =>
  (Finset.univ : Finset (Finset (Fin 2 × Fin 2))).filter fun s => ∃ σ : Equiv.Perm (Fin 2), ∀ a b, (a, b) ∈ r ↔ (σ a, σ b) ∈ s).card
#eval (((Finset.univ : Finset (Finset (Fin 3 × Fin 3))).filter LinkPhase.StrictOrd).image fun r =>
  (Finset.univ : Finset (Finset (Fin 3 × Fin 3))).filter fun s => ∃ σ : Equiv.Perm (Fin 3), ∀ a b, (a, b) ∈ r ↔ (σ a, σ b) ∈ s).card

#check @OrderClasses.classes
#check @OrderClasses.classes_ne_zero
#check @OrderClasses.classes_limit
#check @OrderClasses.classes_actions
#check @OrderClasses.classes_actions_limit
#print axioms OrderClasses.classTotal_aut
#print axioms OrderClasses.classes
#print axioms OrderClasses.classes_ne_zero
#print axioms OrderClasses.classes_limit
#print axioms OrderClasses.classes_actions
#print axioms OrderClasses.classes_actions_limit
