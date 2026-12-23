import QGCDDens
import QGCWM
import QGCWComb

/-! # Range |b| <= 1/100, step 7b: number of possible rows of an element (section 4, "Entropy of an attachment")

A row is the pair (upper, lower neighbours in `Th`). Non-standard part: two sets with together at most `M` elements, at most
`2^(j M + 2 |T| / q)` choices if `(1 + 2^-j)^q <= 2`. Standard part: subsets of one side. -/

namespace QGCD
open Finset QGCW
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pairs of subsets with together at most `M` elements. -/
def prs (T : Finset V) (M : ℕ) : Finset (Finset V × Finset V) := (T.powerset ×ˢ T.powerset).filter fun r => r.1.card + r.2.card ≤ M

theorem prs_count (T : Finset V) (M : ℕ) {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    ((prs T M).card : ℝ) ≤ y⁻¹ ^ M * ((1 + y) ^ T.card) ^ 2 := by
  have hy : 1 ≤ y⁻¹ := (one_le_inv₀ h0).2 h1
  have h2 : ∀ r ∈ prs T M, (1 : ℝ) ≤ y⁻¹ ^ M * (y ^ r.1.card * y ^ r.2.card) := fun r hr => by
    rw [← pow_add]
    calc (1 : ℝ) = y⁻¹ ^ (r.1.card + r.2.card) * y ^ (r.1.card + r.2.card) := by rw [← mul_pow, inv_mul_cancel₀ h0.ne', one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy (mem_filter.1 hr).2) (by positivity)
  calc ((prs T M).card : ℝ) = ∑ _r ∈ prs T M, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ r ∈ prs T M, y⁻¹ ^ M * (y ^ r.1.card * y ^ r.2.card) := sum_le_sum h2
    _ ≤ ∑ r ∈ T.powerset ×ˢ T.powerset, y⁻¹ ^ M * (y ^ r.1.card * y ^ r.2.card) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = _ := by
        have e : ∑ r ∈ T.powerset ×ˢ T.powerset, y ^ r.1.card * y ^ r.2.card =
            (∑ U ∈ T.powerset, y ^ U.card) * ∑ L ∈ T.powerset, y ^ L.card := by rw [sum_mul_sum, sum_product]
        rw [← mul_sum, e, sum_pow_card]; ring

theorem two_rpow_ge {x : ℝ} (hx : 0 ≤ x) {p q : ℕ} (hq : 0 < q) (h : x ^ q ≤ 2 ^ p) : x ≤ (2 : ℝ) ^ ((p : ℝ) / q) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine le_of_pow_le_pow_left₀ hq.ne' (by positivity) (h.trans (le_of_eq ?_))
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((p : ℝ) / q)), ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hq', Real.rpow_natCast]

theorem prs_two (T : Finset V) (M : ℕ) {j q : ℕ} (hq : 0 < q) (h : (1 + 1 / 2 ^ j : ℝ) ^ q ≤ 2) :
    ((prs T M).card : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * M + 2 * (T.card : ℝ) / q) := by
  refine (prs_count T M (y := 1 / 2 ^ j) (by positivity) (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two)).trans ?_
  have h1 := two_rpow_ge (x := 1 + 1 / 2 ^ j) (by positivity) (p := 1) hq (by rw [pow_one]; exact h)
  rw [Real.rpow_add two_pos]
  refine mul_le_mul (le_of_eq ?_) ?_ (by positivity) (by positivity)
  · rw [one_div, inv_inv, ← pow_mul, ← Nat.cast_mul, Real.rpow_natCast]
  · rw [← pow_mul]
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (((1 : ℕ) : ℝ) / q)), ← Real.rpow_mul two_pos.le]
    congr 1; push_cast; ring

/-- Subsets of `S` with at most `s` elements: exponent `27/17 s + 5/12 |S|` (exact at `s = |S| / 4` up to 1 per cent). -/
theorem third_sets (S : Finset V) (s : ℕ) :
    ((S.powerset.filter fun A => A.card ≤ s).card : ℝ) ≤ (2 : ℝ) ^ (27 / 17 * (s : ℝ) + 5 / 12 * (S.card : ℝ)) := by
  refine (small_sets S s (x := 1 / 3) (by norm_num) (by norm_num)).trans ?_
  have h1 := two_rpow_ge (x := 3) (by norm_num) (p := 27) (q := 17) (by norm_num) (by norm_num)
  have h2 := two_rpow_ge (x := 4 / 3) (by norm_num) (p := 5) (q := 12) (by norm_num) (by norm_num)
  rw [Real.rpow_add two_pos]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [show (1 / 3 : ℝ)⁻¹ = 3 by norm_num, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h1) _
  · rw [show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num, Real.rpow_mul two_pos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h2) _

/-- Standard neighbours in a row. -/
def StS (t : V → ℤ) (Th : Finset V) (i : ℤ) (r : Finset V × Finset V) : Finset V := Th.filter fun w => StdR t i r w

/-- Rows with disjoint parts, at most `M` non-standard and at most `s` standard neighbours, none of the latter in `B`. -/
def rowD (t : V → ℤ) (Th : Finset V) (i : ℤ) (M s : ℕ) (B : Finset V) : Finset (Finset V × Finset V) :=
  (Th.powerset ×ˢ Th.powerset).filter fun r => Disjoint r.1 r.2 ∧
    (Th.filter fun w => (w ∈ r.1 ∧ t w ≠ i + 1) ∨ (w ∈ r.2 ∧ t w ≠ i - 1)).card ≤ M ∧ (StS t Th i r).card ≤ s ∧
      ∀ w ∈ B, ¬ StdR t i r w

theorem rowD_count (t : V → ℤ) (Th : Finset V) (i : ℤ) (M s : ℕ) (B : Finset V) :
    (rowD t Th i M s B).card ≤ (((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B).powerset.filter fun A => A.card ≤ s).card * (prs Th M).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun r => (StS t Th i r, (r.1.filter fun w => t w ≠ i + 1, r.2.filter fun w => t w ≠ i - 1)))
    (fun r hr => ?_) (fun r hr r' hr' e => ?_)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mem_filter.1 (mem_coe.1 hr)
    obtain ⟨g1, g2⟩ := mem_product.1 h1
    have g1 := mem_powerset.1 g1; have g2 := mem_powerset.1 g2
    refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 fun w hw => ?_, h4⟩, mem_filter.2 ⟨mem_product.2
      ⟨mem_powerset.2 ((filter_subset _ _).trans g1), mem_powerset.2 ((filter_subset _ _).trans g2)⟩, ?_⟩⟩)
    · obtain ⟨w1, w2⟩ := mem_filter.1 hw
      refine Finset.mem_sdiff.2 ⟨mem_union.2 (w2.imp (fun k => mem_Lv.2 ⟨w1, k.2⟩) fun k => mem_Lv.2 ⟨w1, k.2⟩), fun k => h5 w k w2⟩
    · dsimp only
      rw [← card_union_of_disjoint (h2.mono (filter_subset _ _) (filter_subset _ _))]
      refine (card_le_card fun w hw => ?_).trans h3
      rcases mem_union.1 hw with k | k
      · exact mem_filter.2 ⟨g1 (mem_filter.1 k).1, Or.inl (mem_filter.1 k)⟩
      · exact mem_filter.2 ⟨g2 (mem_filter.1 k).1, Or.inr (mem_filter.1 k)⟩
  · obtain ⟨h1, h2, -⟩ := mem_filter.1 (mem_coe.1 hr)
    obtain ⟨h1', h2', -⟩ := mem_filter.1 (mem_coe.1 hr')
    have g1 := mem_powerset.1 (mem_product.1 h1).1; have g2 := mem_powerset.1 (mem_product.1 h1).2
    have g1' := mem_powerset.1 (mem_product.1 h1').1; have g2' := mem_powerset.1 (mem_product.1 h1').2
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    have st : ∀ {ρ : Finset V × Finset V} {w : V}, ρ.1 ⊆ Th → ρ.2 ⊆ Th → (w ∈ StS t Th i ρ ↔ StdR t i ρ w) := fun {ρ w} k1 k2 =>
      ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨h.elim (fun k => k1 k.1) fun k => k2 k.1, h⟩⟩
    have es : ∀ w, StdR t i r w ↔ StdR t i r' w := fun w => by rw [← st g1 g2, ← st g1' g2', e1]
    refine Prod.ext (Finset.ext fun w => ?_) (Finset.ext fun w => ?_)
    · by_cases k : t w = i + 1
      · have := es w; unfold StdR at this
        have k' : ¬ i + 1 = i - 1 := by omega
        simp only [k, k', and_true, and_false, or_false] at this; exact this
      · have := congrArg (fun S => w ∈ S) e2
        simp only [mem_filter, eq_iff_iff] at this
        have k2 : t w ≠ i + 1 := k
        simpa [k2] using this
    · by_cases k : t w = i - 1
      · have := es w; unfold StdR at this
        have k' : ¬ i - 1 = i + 1 := by omega
        simp only [k, k', and_true, and_false, false_or] at this; exact this
      · have := congrArg (fun S => w ∈ S) e3
        simp only [mem_filter, eq_iff_iff] at this
        have k2 : t w ≠ i - 1 := k
        simpa [k2] using this

/-! ## The numbers (units of `N`) -/

theorem h710 : (1 + 1 / 2 ^ 10 : ℝ) ^ 710 ≤ 2 := by
  have h : (1 + 1 / 2 ^ 10 : ℝ) ^ 71 ≤ 107177 / 100000 := by norm_num
  calc (1 + 1 / 2 ^ 10 : ℝ) ^ 710 = ((1 + 1 / 2 ^ 10 : ℝ) ^ 71) ^ 10 := by rw [← pow_mul]
    _ ≤ (107177 / 100000) ^ 10 := pow_le_pow_left₀ (by positivity) h 10
    _ ≤ 2 := by norm_num

/-- High type: at most `0.002 N` non-standard neighbours, loss `0.0229 N`. -/
theorem prs_high {T : Finset V} {M : ℕ} {N : ℝ} (hT : (T.card : ℝ) ≤ N) (hM : (M : ℝ) ≤ 2 / 1000 * N) (hN : 0 ≤ N) :
    ((prs T M).card : ℝ) ≤ (2 : ℝ) ^ (229 / 10000 * N) := by
  refine (prs_two T M (j := 10) (q := 710) (by norm_num) h710).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  push_cast; linarith

/-- Middle type: at most `0.0047 N` non-standard neighbours, loss `0.049 N`. -/
theorem prs_mid {T : Finset V} {M : ℕ} {N : ℝ} (hT : (T.card : ℝ) ≤ N) (hM : (M : ℝ) ≤ 47 / 10000 * N) (hN : 0 ≤ N) :
    ((prs T M).card : ℝ) ≤ (2 : ℝ) ^ (49 / 1000 * N) := by
  refine (prs_two T M (j := 8) (q := 177) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  push_cast; linarith

/-- Low type: at most `0.06 N` neighbours, at most `2^(0.391 N)` rows. -/
theorem prs_low {T : Finset V} {M : ℕ} {N : ℝ} (hT : (T.card : ℝ) ≤ N) (hM : (M : ℝ) ≤ 6 / 100 * N) (hN : 0 ≤ N) :
    ((prs T M).card : ℝ) ≤ (2 : ℝ) ^ (391 / 1000 * N) := by
  refine (prs_two T M (j := 5) (q := 22) (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  push_cast; linarith

end
end QGCD
#print axioms QGCD.rowD_count
#print axioms QGCD.prs_high
