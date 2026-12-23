import QGCDMain

/-! # The theorem in elementary terms

Everything is defined here from Mathlib only: labelled strict partial orders on `n` elements, links (relations without an element
strictly between), the path sum with the link action `b * (number of links)`, the three-layer sum. -/

namespace LinkPhase
open Finset Filter Topology

/-- `r` is a strict partial order on `n` labelled elements. -/
def StrictOrd {n : ℕ} (r : Finset (Fin n × Fin n)) : Prop :=
  (∀ a, (a, a) ∉ r) ∧ ∀ a b c, (a, b) ∈ r → (b, c) ∈ r → (a, c) ∈ r

instance {n : ℕ} : DecidablePred (StrictOrd (n := n)) := fun r => by unfold StrictOrd; infer_instance

/-- Number of links: pairs `a < b` without `c` such that `a < c < b`. -/
def linkNumber {n : ℕ} (r : Finset (Fin n × Fin n)) : ℕ := (r.filter fun p => ∀ c, ¬ ((p.1, c) ∈ r ∧ (c, p.2) ∈ r)).card

/-- The path sum over all labelled orders on `n` elements, link action with coupling `b`. -/
noncomputable def pathSum (n : ℕ) (b : ℝ) : ℂ :=
  ∑ r ∈ (univ : Finset (Finset (Fin n × Fin n))).filter StrictOrd, Complex.exp (Complex.I * (b * linkNumber r))

/-- The three-layer sum: `m` elements in the middle, every other element above or below. -/
noncomputable def threeLayer (n : ℕ) (b : ℝ) : ℂ :=
  ∑ m ∈ range (n + 1), (n.choose m : ℂ) * 2 ^ (n - m) * (1 + Complex.exp (Complex.I * b)) ^ (m * (n - m))

theorem linkNumber_eq {n : ℕ} (r : Finset (Fin n × Fin n)) : linkNumber r = QGCF.Nj r 0 := by
  rw [QGCW.Nj_zero]
  unfold linkNumber
  congr 1
  ext ⟨a, b⟩
  simp only [QGCF.links, QGCF.btw, mem_filter, eq_empty_iff_forall_notMem, mem_univ, true_and]

theorem pathSum_eq (n : ℕ) (b : ℝ) : pathSum n b = QGCW.Z n (Complex.exp (b * Complex.I)) := by
  unfold pathSum QGCW.Z
  refine sum_congr ?_ fun r _ => ?_
  · ext r; simp only [QGCF.orders, mem_filter, mem_univ, true_and]; exact Iff.rfl
  · rw [← Complex.exp_nat_mul, linkNumber_eq]; congr 1; ring

theorem threeLayer_eq (n : ℕ) (b : ℝ) : threeLayer n b = QGCW.T n (Complex.exp (b * Complex.I)) := by
  unfold threeLayer QGCW.T
  rw [mul_comm (Complex.I)]

theorem phase_shift (b : ℝ) (k : ℤ) : Complex.exp (b * Complex.I) = Complex.exp (((b - 2 * Real.pi * k : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨k, by push_cast; ring⟩

/-- **Theorem.** There is `n0` such that for all `n ≥ n0` and every real `b` within `1/100` of a multiple of `2π`
`|Z_n(b) - T_n(b)| ≤ 2^(-n/400) |T_n(b)|`. -/
theorem link_action_phase : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 1 / 100 →
    ‖pathSum n b - threeLayer n b‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 400)) * ‖threeLayer n b‖ := by
  obtain ⟨n0, h⟩ := QGCD.main_n0
  refine ⟨n0, fun n hn b k hb => ?_⟩
  rw [pathSum_eq, threeLayer_eq, phase_shift b k]
  exact h n hn _ hb

/-- **Growth constant.** `n^-2 log2 |Z_n(b)| → (1/4) log2 |1 + e^{ib}|`. -/
theorem link_action_limit (b : ℝ) (k : ℤ) (hb : |b - 2 * Real.pi * k| ≤ 1 / 100) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖pathSum n b‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) := by
  simp only [pathSum_eq]
  rw [mul_comm Complex.I, phase_shift b k]
  exact QGCD.limit _ hb

/-- **No zeros.** For `n ≥ n0` the path sum does not vanish for these `b`. -/
theorem link_action_ne_zero : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 1 / 100 → pathSum n b ≠ 0 := by
  obtain ⟨n0, h⟩ := link_action_phase
  refine ⟨n0 + 1, fun n hn b k hb h0 => ?_⟩
  have h1 := h n (by omega) b k hb
  have h2 : threeLayer n b ≠ 0 := by
    rw [threeLayer_eq, phase_shift b k]
    exact QGCW.T_ne_zero (QGCD.phase_facts hb).2.1
  have h3 : 0 < ‖threeLayer n b‖ := norm_pos_iff.2 h2
  rw [h0, zero_sub, norm_neg] at h1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h4 : (2 : ℝ) ^ (-((n : ℝ) / 400)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  nlinarith

end LinkPhase

-- sanity of the definitions: numbers of labelled orders 1, 1, 3, 19 (OEIS A001035), and of links for n = 3
#eval (List.range 4).map fun n => ((Finset.univ : Finset (Finset (Fin n × Fin n))).filter LinkPhase.StrictOrd).card
#eval (List.range 4).map fun j => (((Finset.univ : Finset (Finset (Fin 3 × Fin 3))).filter LinkPhase.StrictOrd).filter
  fun r => LinkPhase.linkNumber r = j).card
#check @LinkPhase.link_action_phase
#check @LinkPhase.link_action_limit
#check @LinkPhase.link_action_ne_zero
#print axioms LinkPhase.link_action_phase
#print axioms LinkPhase.link_action_limit
#print axioms LinkPhase.link_action_ne_zero
