import QGCEMain
import QGCDStatements
import QGCKThm

/-! # The theorem for the actions with up to four terms, in elementary words

Everything is defined from Mathlib only (`LinkPhase.StrictOrd`, `LinkPhase.threeLayer` are in `QGCDStatements`). `intervalNumber r j` is the
number of related pairs `a < b` with exactly `j` elements strictly between. -/

namespace IntervalAction
open Finset Filter Topology LinkPhase

/-- `N_j`: number of pairs `a < b` with exactly `j` elements `c`, `a < c < b`. -/
def intervalNumber {n : ℕ} (r : Finset (Fin n × Fin n)) (j : ℕ) : ℕ :=
  (r.filter fun p => (univ.filter fun c => (p.1, c) ∈ r ∧ (c, p.2) ∈ r).card = j).card

/-- `∑_P exp(i b N_0) w_1^N_1 w_2^N_2 w_3^N_3` over all labelled strict partial orders on `n` elements. -/
noncomputable def weightedSum (n : ℕ) (b : ℝ) (w1 w2 w3 : ℂ) : ℂ := ∑ r ∈ (univ : Finset (Finset (Fin n × Fin n))).filter StrictOrd,
  Complex.exp (Complex.I * (b * intervalNumber r 0)) * (w1 ^ intervalNumber r 1 * w2 ^ intervalNumber r 2 * w3 ^ intervalNumber r 3)

/-- Path sum with the action `N_0 - 2 N_1 + N_2` (dimension 2, up to sign, scale and a constant). -/
noncomputable def pathSum2 (n : ℕ) (b : ℝ) : ℂ := ∑ r ∈ (univ : Finset (Finset (Fin n × Fin n))).filter StrictOrd,
  Complex.exp (Complex.I * (b * ((intervalNumber r 0 : ℝ) - 2 * intervalNumber r 1 + intervalNumber r 2 : ℝ)))

/-- Path sum with the action `N_0 - 9 N_1 + 16 N_2 - 8 N_3` (dimension 4). -/
noncomputable def pathSum4 (n : ℕ) (b : ℝ) : ℂ := ∑ r ∈ (univ : Finset (Finset (Fin n × Fin n))).filter StrictOrd,
  Complex.exp (Complex.I * (b * ((intervalNumber r 0 : ℝ) - 9 * intervalNumber r 1 + 16 * intervalNumber r 2 - 8 * intervalNumber r 3 : ℝ)))

/-- The weights as a sequence. -/
noncomputable def wseq (w1 w2 w3 : ℂ) : ℕ → ℂ | 1 => w1 | 2 => w2 | 3 => w3 | _ => 1

theorem weightedSum_eq (n : ℕ) (b : ℝ) (w1 w2 w3 : ℂ) :
    weightedSum n b w1 w2 w3 = QGCW.Zw 4 n (Complex.exp (b * Complex.I)) (wseq w1 w2 w3) := by
  unfold weightedSum QGCW.Zw
  refine sum_congr ?_ fun r _ => ?_
  · ext r; simp only [QGCF.orders, mem_filter, mem_univ, true_and]; exact Iff.rfl
  · have e : ∀ j, intervalNumber r j = QGCF.Nj r j := fun j => rfl
    rw [← Complex.exp_nat_mul, ← e, show (Ico 1 4 : Finset ℕ) = {1, 2, 3} from rfl, prod_insert (by decide), prod_insert (by decide), prod_singleton,
      ← e, ← e, ← e]
    simp only [wseq]
    have e0 : Complex.I * ((b : ℂ) * (intervalNumber r 0 : ℂ)) = (intervalNumber r 0 : ℂ) * ((b : ℂ) * Complex.I) := by ring
    rw [e0]; ring

theorem wt_seq {w1 w2 w3 : ℂ} (h1 : ‖w1‖ = 1) (h2 : ‖w2‖ = 1) (h3 : ‖w3‖ = 1) : QGCW.Wt 4 2 (QGCW.cut 4 (wseq w1 w2 w3)) := by
  refine QGCW.cut_wt (by norm_num) fun j a b => ?_
  have h : ‖wseq w1 w2 w3 j‖ = 1 := by
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with h | h | h <;> subst h
    exacts [h1, h2, h3]
  exact ⟨h, (norm_sub_le _ _).trans (by rw [h, norm_one]; norm_num)⟩

theorem main_sum : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ b : ℝ, |b| ≤ 1 / 100 → ∀ w1 w2 w3 : ℂ, ‖w1‖ = 1 → ‖w2‖ = 1 → ‖w3‖ = 1 →
    ‖weightedSum n b w1 w2 w3 - QGCW.T n (Complex.exp (b * Complex.I))‖ ≤
      (2 : ℝ) ^ (-((n : ℝ) / 700)) * ‖QGCW.T n (Complex.exp (b * Complex.I))‖ := by
  obtain ⟨n0, h⟩ := eventually_atTop.1 QGCE.mainE
  refine ⟨n0, fun n hn b hb w1 w2 w3 h1 h2 h3 => ?_⟩
  rw [weightedSum_eq, QGCW.Zw_eq]
  exact h n hn _ (wt_seq h1 h2 h3) b hb

theorem weightedSum_shift (n : ℕ) (b : ℝ) (k : ℤ) (w1 w2 w3 : ℂ) : weightedSum n b w1 w2 w3 = weightedSum n (b - 2 * Real.pi * k) w1 w2 w3 := by
  rw [weightedSum_eq, weightedSum_eq, phase_shift b k]

/-- **Theorem.** There is `n0` such that for all `n ≥ n0`, every real `b` within `1/100` of a multiple of `2π` and ALL complex numbers
`w1, w2, w3` of modulus 1 the path sum is the three-layer sum up to the relative error `2^(-n/700)`. -/
theorem all_weights : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 1 / 100 →
    ∀ w1 w2 w3 : ℂ, ‖w1‖ = 1 → ‖w2‖ = 1 → ‖w3‖ = 1 →
    ‖weightedSum n b w1 w2 w3 - threeLayer n b‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 700)) * ‖threeLayer n b‖ := by
  obtain ⟨n0, h⟩ := main_sum
  refine ⟨n0, fun n hn b k hb w1 w2 w3 h1 h2 h3 => ?_⟩
  rw [weightedSum_shift n b k, threeLayer_eq, phase_shift b k]
  exact h n hn _ hb w1 w2 w3 h1 h2 h3

/-- **No zeros**, uniformly in the weights. -/
theorem all_weights_ne_zero : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 1 / 100 →
    ∀ w1 w2 w3 : ℂ, ‖w1‖ = 1 → ‖w2‖ = 1 → ‖w3‖ = 1 → weightedSum n b w1 w2 w3 ≠ 0 := by
  obtain ⟨n0, h⟩ := all_weights
  refine ⟨n0 + 1, fun n hn b k hb w1 w2 w3 g1 g2 g3 h0 => ?_⟩
  have h1 := h n (by omega) b k hb w1 w2 w3 g1 g2 g3
  have h2 : threeLayer n b ≠ 0 := by
    rw [threeLayer_eq, phase_shift b k]
    exact QGCW.T_ne_zero (QGCD.phase_facts hb).2.1
  have h3 : 0 < ‖threeLayer n b‖ := norm_pos_iff.2 h2
  rw [h0, zero_sub, norm_neg] at h1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h4 : (2 : ℝ) ^ (-((n : ℝ) / 700)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  nlinarith

/-- **Growth constant**, for weights that may depend on `n`. -/
theorem all_weights_limit (b : ℝ) (k : ℤ) (hb : |b - 2 * Real.pi * k| ≤ 1 / 100) (w1 w2 w3 : ℕ → ℂ) (h1 : ∀ n, ‖w1 n‖ = 1)
    (h2 : ∀ n, ‖w2 n‖ = 1) (h3 : ∀ n, ‖w3 n‖ = 1) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖weightedSum n b (w1 n) (w2 n) (w3 n)‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) := by
  rw [mul_comm Complex.I, phase_shift b k]
  refine QGCW.limit_of (F := fun n => weightedSum n b (w1 n) (w2 n) (w3 n)) (QGCD.phase_facts hb).2.1 (c := 1 / 700) (by norm_num) ?_
  obtain ⟨n0, h⟩ := main_sum
  filter_upwards [eventually_ge_atTop n0] with n hn
  rw [weightedSum_shift n b k]
  refine (h n hn _ hb _ _ _ (h1 n) (h2 n) (h3 n)).trans (le_of_eq ?_)
  congr 2; ring

theorem unit_exp (x : ℝ) : ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem pathSum2_eq (n : ℕ) (b : ℝ) : pathSum2 n b =
    weightedSum n b (Complex.exp (((-2 * b : ℝ) : ℂ) * Complex.I)) (Complex.exp ((b : ℂ) * Complex.I)) (Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) := by
  unfold pathSum2 weightedSum
  refine sum_congr rfl fun r _ => ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem pathSum4_eq (n : ℕ) (b : ℝ) : pathSum4 n b = weightedSum n b (Complex.exp (((-9 * b : ℝ) : ℂ) * Complex.I))
    (Complex.exp (((16 * b : ℝ) : ℂ) * Complex.I)) (Complex.exp (((-8 * b : ℝ) : ℂ) * Complex.I)) := by
  unfold pathSum4 weightedSum
  refine sum_congr rfl fun r _ => ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Dimension 2 and dimension 4**: three-layer sum, no zeros, for the same `n0`. -/
theorem d2_d4 : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (b : ℝ) (k : ℤ), |b - 2 * Real.pi * k| ≤ 1 / 100 →
    (‖pathSum2 n b - threeLayer n b‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 700)) * ‖threeLayer n b‖ ∧ pathSum2 n b ≠ 0) ∧
    (‖pathSum4 n b - threeLayer n b‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 700)) * ‖threeLayer n b‖ ∧ pathSum4 n b ≠ 0) := by
  obtain ⟨n1, h1⟩ := all_weights
  obtain ⟨n2, h2⟩ := all_weights_ne_zero
  refine ⟨max n1 n2, fun n hn b k hb => ?_⟩
  have hn1 := (le_max_left n1 n2).trans hn
  have hn2 := (le_max_right n1 n2).trans hn
  rw [pathSum2_eq, pathSum4_eq]
  exact ⟨⟨h1 n hn1 b k hb _ _ _ (unit_exp _) (unit_exp _) (unit_exp _), h2 n hn2 b k hb _ _ _ (unit_exp _) (unit_exp _) (unit_exp _)⟩,
    ⟨h1 n hn1 b k hb _ _ _ (unit_exp _) (unit_exp _) (unit_exp _), h2 n hn2 b k hb _ _ _ (unit_exp _) (unit_exp _) (unit_exp _)⟩⟩

theorem d2_limit (b : ℝ) (k : ℤ) (hb : |b - 2 * Real.pi * k| ≤ 1 / 100) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖pathSum2 n b‖ / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) := by
  simp only [pathSum2_eq]
  exact all_weights_limit b k hb _ _ _ (fun _ => unit_exp _) (fun _ => unit_exp _) fun _ => unit_exp _

theorem d4_limit (b : ℝ) (k : ℤ) (hb : |b - 2 * Real.pi * k| ≤ 1 / 100) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖pathSum4 n b‖ / (n : ℝ) ^ 2) atTop (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (Complex.I * b)‖)) := by
  simp only [pathSum4_eq]
  exact all_weights_limit b k hb _ _ _ (fun _ => unit_exp _) (fun _ => unit_exp _) fun _ => unit_exp _

end IntervalAction

-- sanity of the definition: over the 19 labelled orders on 3 elements the pairs with 0 and with 1 element between
#eval ((Finset.univ : Finset (Finset (Fin 3 × Fin 3))).filter LinkPhase.StrictOrd).sum fun r => IntervalAction.intervalNumber r 0
#eval ((Finset.univ : Finset (Finset (Fin 3 × Fin 3))).filter LinkPhase.StrictOrd).sum fun r => IntervalAction.intervalNumber r 1
#check @IntervalAction.all_weights
#check @IntervalAction.all_weights_ne_zero
#check @IntervalAction.all_weights_limit
#check @IntervalAction.d2_d4
#check @IntervalAction.d2_limit
#check @IntervalAction.d4_limit
#print axioms IntervalAction.all_weights
#print axioms IntervalAction.all_weights_ne_zero
#print axioms IntervalAction.all_weights_limit
#print axioms IntervalAction.d2_d4
#print axioms IntervalAction.d2_limit
#print axioms IntervalAction.d4_limit
