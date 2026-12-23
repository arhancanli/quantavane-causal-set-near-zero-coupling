import QGCWReason
import Mathlib.Combinatorics.Pigeonhole

/-! # Counting tools for Lemma 9 and for the absolute terms

`indep`: partners can be separated on a third of the elements. `seq_count`: rows chosen one after the other.
`small_sets`: few sets with at most `d` elements. `row_count`: neighbourhoods of one element which are standard for the
level `i` up to `M` neighbours and avoid a set `B`. -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A map without fixed points on `A` has a set of a third of `A` that contains no image of its elements. -/
theorem indep (f : V → V) : ∀ (N : ℕ) (A : Finset V), A.card ≤ N → (∀ x ∈ A, f x ≠ x) →
    ∃ I ⊆ A, A.card ≤ 3 * I.card ∧ ∀ x ∈ I, f x ∉ I := by
  intro N
  induction N with
  | zero => exact fun A hA _ => ⟨∅, empty_subset _, by omega, by simp⟩
  | succ N ih =>
    intro A hA hf
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    obtain ⟨x0, hx0, hpre⟩ := exists_card_fiber_le_of_card_le_mul (f := f) (s := A) (n := 1) hne (by omega)
    obtain ⟨A', hA'⟩ : ∃ A', A' = A \ (insert x0 (insert (f x0) (A.filter fun x => f x = x0))) := ⟨_, rfl⟩
    have h1 : (insert x0 (insert (f x0) (A.filter fun x => f x = x0))).card ≤ 3 :=
      (card_insert_le _ _).trans (by have := card_insert_le (f x0) (A.filter fun x => f x = x0); omega)
    have h2 : A.card ≤ A'.card + 3 := by
      have := card_le_card_sdiff_add_card (s := A)
        (t := insert x0 (insert (f x0) (A.filter fun x => f x = x0)))
      rw [← hA'] at this; omega
    have h3 : A'.card < A.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hA' ▸ sdiff_subset, fun h => by
      have h4 := hx0; rw [← h, hA'] at h4; exact (mem_sdiff.1 h4).2 (mem_insert_self _ _)⟩)
    have hsub : A' ⊆ A := hA' ▸ sdiff_subset
    obtain ⟨I, hI, hc, hind⟩ := ih A' (by omega) fun x hx => hf x (hsub hx)
    have hnot : ∀ x ∈ I, x ≠ x0 ∧ x ≠ f x0 ∧ f x ≠ x0 := fun x hx => by
      have h4 := hI hx
      rw [hA', mem_sdiff, mem_insert, mem_insert, mem_filter] at h4
      tauto
    have hx0I : x0 ∉ I := fun h => (hnot x0 h).1 rfl
    refine ⟨insert x0 I, insert_subset hx0 (hI.trans hsub), by rw [card_insert_of_notMem hx0I]; omega, fun x hx => ?_⟩
    rw [mem_insert, not_or]
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨hf x hx0, fun h => (hnot _ h).2.1 rfl⟩
    · exact ⟨(hnot x hx).2.2, hind x hx⟩

/-- Sequential counting: rows outside `I` first, then the rows in `I`, whose choice depends on the former. -/
theorem seq_count {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R] [Inhabited R] (𝓕 : Finset (ι → R))
    (I : Finset ι) (𝓑 : ι → Finset R) (𝓒 : (ι → R) → ι → Finset R)
    (hloc : ∀ r r', (∀ j, j ∉ I → r j = r' j) → 𝓒 r = 𝓒 r')
    (h1 : ∀ r ∈ 𝓕, ∀ j, j ∉ I → r j ∈ 𝓑 j) (h2 : ∀ r ∈ 𝓕, ∀ j ∈ I, r j ∈ 𝓒 r j) (b c : ι → ℝ)
    (hc0 : ∀ j ∈ I, 0 ≤ c j) (hb : ∀ j, j ∉ I → ((𝓑 j).card : ℝ) ≤ b j) (hc : ∀ r, ∀ j ∈ I, ((𝓒 r j).card : ℝ) ≤ c j) :
    (𝓕.card : ℝ) ≤ ∏ j, if j ∈ I then c j else b j := by
  obtain ⟨P0, hP0⟩ : ∃ P0, P0 = Fintype.piFinset fun j => if j ∈ I then ({default} : Finset R) else 𝓑 j := ⟨_, rfl⟩
  have hsub : 𝓕 ⊆ P0.biUnion fun r0 => Fintype.piFinset fun j => if j ∈ I then 𝓒 r0 j else {r0 j} := by
    intro r hr
    refine mem_biUnion.2 ⟨fun j => if j ∈ I then default else r j, ?_, ?_⟩
    · rw [hP0]; refine Fintype.mem_piFinset.2 fun j => ?_
      by_cases hj : j ∈ I
      · simp [hj]
      · simp only [hj, if_false]; exact h1 r hr j hj
    · refine Fintype.mem_piFinset.2 fun j => ?_
      by_cases hj : j ∈ I
      · simp only [hj, if_true]
        rw [← hloc r _ fun j hj => by simp [hj]]; exact h2 r hr j hj
      · simp [hj]
  have e1 : (𝓕.card : ℝ) ≤ ∑ r0 ∈ P0, ((Fintype.piFinset fun j => if j ∈ I then 𝓒 r0 j else {r0 j}).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have e2 : ∀ r0 ∈ P0, ((Fintype.piFinset fun j => if j ∈ I then 𝓒 r0 j else {r0 j}).card : ℝ) ≤
      ∏ j, if j ∈ I then c j else 1 := fun r0 _ => by
    rw [Fintype.card_piFinset]; push_cast
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    by_cases hj : j ∈ I
    · simp only [hj, if_true]; exact hc r0 j hj
    · simp [hj]
  have e3 : (P0.card : ℝ) ≤ ∏ j, if j ∈ I then 1 else b j := by
    rw [hP0, Fintype.card_piFinset]; push_cast
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    by_cases hj : j ∈ I
    · simp [hj]
    · simp only [hj, if_false]; exact hb j hj
  have e4 : 0 ≤ ∏ j, if j ∈ I then c j else 1 := prod_nonneg fun j _ => by
    by_cases hj : j ∈ I
    · simp only [hj, if_true]; exact hc0 j hj
    · simp [hj]
  refine e1.trans ((sum_le_sum e2).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right e3 e4).trans (le_of_eq ?_)
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I <;> simp [hj]

/-- Few small sets. -/
theorem small_sets {α : Type*} [DecidableEq α] (Q : Finset α) (d : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ((Q.powerset.filter fun A => A.card ≤ d).card : ℝ) ≤ x⁻¹ ^ d * (1 + x) ^ Q.card := by
  rw [← sum_pow_card Q x, mul_sum, card_eq_sum_ones]; push_cast
  refine (sum_le_sum fun A hA => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
  have h2 := pow_le_pow_of_le_one h0.le h1 (mem_filter.1 hA).2
  calc (1 : ℝ) = x⁻¹ ^ d * x ^ d := by rw [← mul_pow, inv_mul_cancel₀ h0.ne', one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## Rows -/

/-- `w` has the right level for the row `r = (upper, lower neighbours)` at level `i`. -/
def StdR (t : V → ℤ) (i : ℤ) (r : Finset V × Finset V) (w : V) : Prop :=
  (w ∈ r.1 ∧ t w = i + 1) ∨ (w ∈ r.2 ∧ t w = i - 1)

/-- Rows in `Th` standard for `i` up to `M` elements, whose standard part avoids `B`. -/
def rows (t : V → ℤ) (Th : Finset V) (i : ℤ) (M : ℕ) (B : Finset V) : Finset (Finset V × Finset V) :=
  (Th.powerset ×ˢ Th.powerset).filter fun r =>
    (Th.filter fun w => (w ∈ r.1 ∧ t w ≠ i + 1) ∨ (w ∈ r.2 ∧ t w ≠ i - 1)).card ≤ M ∧ ∀ w ∈ B, ¬ StdR t i r w

theorem row_count (t : V → ℤ) (Th : Finset V) (i : ℤ) (M : ℕ) (B : Finset V) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ((rows t Th i M B).card : ℝ) ≤
      2 ^ ((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B).card * (x⁻¹ ^ M * (1 + x) ^ Th.card) ^ 2 := by
  obtain ⟨SM, hSM⟩ : ∃ SM, SM = Th.powerset.filter fun A => A.card ≤ M := ⟨_, rfl⟩
  have hS := small_sets Th M h0 h1
  rw [← hSM] at hS
  have h2 : (rows t Th i M B).card ≤ (((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B).powerset ×ˢ (SM ×ˢ SM)).card := by
    refine card_le_card_of_injOn (fun r => (Th.filter (StdR t i r), (r.1.filter fun w => t w ≠ i + 1,
      r.2.filter fun w => t w ≠ i - 1))) (fun r hr => ?_) (fun r hr r' hr' h => ?_)
    · obtain ⟨h3, h4, h5⟩ := mem_filter.1 (mem_coe.1 hr)
      obtain ⟨h6, h7⟩ := mem_product.1 h3
      rw [mem_powerset] at h6 h7
      refine mem_coe.2 (mem_product.2 ⟨mem_powerset.2 fun w hw => ?_, mem_product.2 ⟨?_, ?_⟩⟩)
      · obtain ⟨g1, g2⟩ := mem_filter.1 hw
        refine mem_sdiff.2 ⟨?_, fun hB => h5 w hB g2⟩
        rw [mem_union, mem_Lv, mem_Lv]
        exact g2.imp (fun g => ⟨g1, g.2⟩) fun g => ⟨g1, g.2⟩
      · rw [hSM]
        refine mem_filter.2 ⟨mem_powerset.2 ((filter_subset _ _).trans h6), (card_le_card fun w hw => ?_).trans h4⟩
        obtain ⟨g1, g2⟩ := mem_filter.1 hw
        exact mem_filter.2 ⟨h6 g1, Or.inl ⟨g1, g2⟩⟩
      · rw [hSM]
        refine mem_filter.2 ⟨mem_powerset.2 ((filter_subset _ _).trans h7), (card_le_card fun w hw => ?_).trans h4⟩
        obtain ⟨g1, g2⟩ := mem_filter.1 hw
        exact mem_filter.2 ⟨h7 g1, Or.inr ⟨g1, g2⟩⟩
    · obtain ⟨h3, -⟩ := mem_filter.1 (mem_coe.1 hr)
      obtain ⟨h3', -⟩ := mem_filter.1 (mem_coe.1 hr')
      obtain ⟨h6, h7⟩ := mem_product.1 h3
      obtain ⟨h6', h7'⟩ := mem_product.1 h3'
      rw [mem_powerset] at h6 h7 h6' h7'
      simp only [Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3⟩ := h
      have g1 : ∀ w, w ∈ Th → (StdR t i r w ↔ StdR t i r' w) := fun w hw => by
        have := Finset.ext_iff.1 e1 w; simpa [hw] using this
      have g2 : ∀ w, t w ≠ i + 1 → (w ∈ r.1 ↔ w ∈ r'.1) := fun w hw => by
        have := Finset.ext_iff.1 e2 w; simpa [hw] using this
      have g3 : ∀ w, t w ≠ i - 1 → (w ∈ r.2 ↔ w ∈ r'.2) := fun w hw => by
        have := Finset.ext_iff.1 e3 w; simpa [hw] using this
      unfold StdR at g1
      refine Prod.ext (Finset.ext fun w => ?_) (Finset.ext fun w => ?_)
      · by_cases hw : t w = i + 1
        · have hw' : t w ≠ i - 1 := by omega
          constructor
          · intro h; exact (((g1 w (h6 h)).1 (Or.inl ⟨h, hw⟩)).resolve_right fun g => hw' g.2).1
          · intro h; exact (((g1 w (h6' h)).2 (Or.inl ⟨h, hw⟩)).resolve_right fun g => hw' g.2).1
        · exact g2 w hw
      · by_cases hw : t w = i - 1
        · have hw' : t w ≠ i + 1 := by omega
          constructor
          · intro h; exact (((g1 w (h7 h)).1 (Or.inr ⟨h, hw⟩)).resolve_left fun g => hw' g.2).1
          · intro h; exact (((g1 w (h7' h)).2 (Or.inr ⟨h, hw⟩)).resolve_left fun g => hw' g.2).1
        · exact g3 w hw
  have h3 : ((rows t Th i M B).card : ℝ) ≤ 2 ^ ((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B).card * ((SM.card : ℝ) * SM.card) := by
    rw [card_product, card_product, card_powerset] at h2; exact_mod_cast h2
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sq]; exact mul_le_mul hS hS (by positivity) (by positivity)

end
end QGCW
#print axioms QGCW.indep
#print axioms QGCW.seq_count
#print axioms QGCW.small_sets
#print axioms QGCW.row_count
