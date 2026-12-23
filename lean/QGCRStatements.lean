import QGCRD7
import QGCDStatements

/-! # The theorem for the link action in the range |b - 2 pi k| <= 3/25, in elementary terms

Everything is defined here from Mathlib only: labelled strict partial orders on `n` elements, links (relations without an element
strictly between), the path sum with the link action `b * (number of links)`, the three-layer sum. The definitions are those of
`QGCDStatements.lean` (range 1/100), see `pathSum_same`, `threeLayer_same`. -/

namespace LinkPhase12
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

theorem pathSum_same (n : ℕ) (b : ℝ) : pathSum n b = LinkPhase.pathSum n b := by
  unfold pathSum LinkPhase.pathSum
  refine sum_congr ?_ fun r _ => rfl
  ext r; simp only [mem_filter]; exact Iff.rfl
theorem threeLayer_same (n : ℕ) (b : ℝ) : threeLayer n b = LinkPhase.threeLayer n b := rfl

/-- **Theorem.** There is `n0` such that for all `n ≥ n0` and every real `b` within `3/25` of a multiple of `2π`
`|Z_n(b) - T_n(b)| ≤ 2^(-n/1000) |T_n(b)|`. -/
theorem link_action_phase : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 3 / 25 →
    ‖pathSum n b - threeLayer n b‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 1000)) * ‖threeLayer n b‖ := by
  obtain ⟨n0, h⟩ := eventually_atTop.1 QGCR.main12_link
  refine ⟨n0, fun n hn b k hb => ?_⟩
  rw [pathSum_same, threeLayer_same, LinkPhase.pathSum_eq, LinkPhase.threeLayer_eq, LinkPhase.phase_shift b k]
  exact h n hn _ hb

/-- **Growth constant.** `n^-2 log2 |Z_n(b)| → (1/4) log2 |1 + e^{ib}|`. -/
theorem link_action_limit (b : ℝ) (k : ℤ) (hb : |b - 2 * Real.pi * k| ≤ 3 / 25) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖pathSum n b‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) := by
  simp only [pathSum_same, LinkPhase.pathSum_eq]
  rw [mul_comm Complex.I, LinkPhase.phase_shift b k]
  exact QGCR.limit12_link _ hb

/-- **No zeros.** For `n ≥ n0` neither the path sum nor the three-layer sum vanishes for these `b`. -/
theorem link_action_ne_zero : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 3 / 25 → pathSum n b ≠ 0 ∧ threeLayer n b ≠ 0 := by
  obtain ⟨n0, h⟩ := link_action_phase
  refine ⟨n0 + 1, fun n hn b k hb => ?_⟩
  have h1 := h n (by omega) b k hb
  have h3 : 0 < ‖threeLayer n b‖ := by
    rw [threeLayer_same, LinkPhase.threeLayer_eq, LinkPhase.phase_shift b k]
    refine lt_of_lt_of_le ?_ (QGCR.T_low_gen (l := 64985 / 10 ^ 8) hb (by norm_num) (by norm_num) (QGCR.q_low12 hb) n)
    positivity
  refine ⟨fun h0 => ?_, norm_pos_iff.1 h3⟩
  rw [h0, zero_sub, norm_neg] at h1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h4 : (2 : ℝ) ^ (-((n : ℝ) / 1000)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  nlinarith

end LinkPhase12

-- sanity of the definitions: numbers of labelled orders 1, 1, 3, 19 (OEIS A001035), and of links for n = 3
#eval (List.range 4).map fun n => ((Finset.univ : Finset (Finset (Fin n × Fin n))).filter LinkPhase12.StrictOrd).card
#eval (List.range 4).map fun j => (((Finset.univ : Finset (Finset (Fin 3 × Fin 3))).filter LinkPhase12.StrictOrd).filter
  fun r => LinkPhase12.linkNumber r = j).card
#check @LinkPhase12.link_action_phase
#check @LinkPhase12.link_action_limit
#check @LinkPhase12.link_action_ne_zero
#print axioms LinkPhase12.link_action_phase
#print axioms LinkPhase12.link_action_limit
#print axioms LinkPhase12.link_action_ne_zero
