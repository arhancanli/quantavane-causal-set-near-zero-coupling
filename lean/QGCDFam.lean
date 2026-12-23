import QGCDRow
import QGCWNine

/-! # Range |b| <= 1/100, step 7d: number of families of rows over one base (the counting step of Lemma 8)

Type `τ v` of an element: 0 in the base, 1 all neighbours standard, 2 standard and at most `s`, 3 at most `K` neighbours, 4 at most `M1`
non-standard and at most `s` standard ones, 5 at most `M2` non-standard ones and an outer level or a partner `y v` that forbids `β` standard ones.
Gain against `2^(μ k)`: `0.0147 N` for each element of type `>= 2` (type 5: the partner is known for an independent third). -/

namespace QGCD
open Finset QGCW
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem prs_zero (T : Finset V) : (prs T 0).card ≤ 1 := by
  refine card_le_one.2 fun a ha b hb => ?_
  have h1 := (mem_filter.1 ha).2; have h2 := (mem_filter.1 hb).2
  have k : ∀ r : Finset V × Finset V, r.1.card + r.2.card ≤ 0 → r = (∅, ∅) := fun r h =>
    Prod.ext (card_eq_zero.1 (by omega)) (card_eq_zero.1 (by omega))
  rw [k a h1, k b h2]

/-- Rows whose standard part avoids `B`, a set in the side of `i`. -/
theorem rowD_side {t : V → ℤ} {Th B : Finset V} {i : ℤ} (hB : B ⊆ side t Th i) (M s : ℕ) {μ : ℝ} (hμ : ((side t Th i).card : ℝ) ≤ μ) :
    ((rowD t Th i M s B).card : ℝ) ≤ (2 : ℝ) ^ (μ - B.card) * (prs Th M).card := by
  have h1 := rowD_count t Th i M s B
  have h2 := side_gain hB le_rfl
  have h3 : ((rowD t Th i M s B).card : ℝ) ≤ 2 ^ ((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B).card * (prs Th M).card := by
    refine (Nat.cast_le.2 h1).trans ?_
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine (Nat.cast_le.2 (card_le_card (filter_subset _ _))).trans (le_of_eq ?_)
    rw [card_powerset]; push_cast; rfl
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have h4 : ((((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B).card : ℕ) : ℝ) + B.card ≤ (side t Th i).card := by exact_mod_cast h2
  linarith

theorem rowD_few {t : V → ℤ} {Th : Finset V} {i : ℤ} (M s : ℕ) {μ : ℝ} (hμ : ((side t Th i).card : ℝ) ≤ μ) :
    ((rowD t Th i M s ∅).card : ℝ) ≤ (2 : ℝ) ^ (27 / 17 * (s : ℝ) + 5 / 12 * μ) * (prs Th M).card := by
  have h1 := rowD_count t Th i M s ∅
  have h2 := side_gain (t := t) (Th := Th) (i := i) (empty_subset _) le_rfl
  rw [card_empty, add_zero] at h2
  refine (Nat.cast_le.2 h1).trans ?_
  push_cast
  refine mul_le_mul_of_nonneg_right ((third_sets _ s).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)) (Nat.cast_nonneg _)
  have h3 : ((((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ ∅).card : ℕ) : ℝ) ≤ (side t Th i).card := by exact_mod_cast h2
  linarith

/-- An outer level of size `β` forbids `β` standard neighbours. -/
def BigL (t : V → ℤ) (Th : Finset V) (β : ℕ) (i : ℤ) : Prop := β ≤ (Lv t Th (i - 3)).card ∨ β ≤ (Lv t Th (i + 3)).card

theorem rowD_big {t : V → ℤ} {Th : Finset V} {i : ℤ} {β : ℕ} (h : BigL t Th β i) (M s : ℕ) {μ : ℝ}
    (hμ : ((side t Th i).card : ℝ) ≤ μ) : ((rowD t Th i M s ∅).card : ℝ) ≤ (2 : ℝ) ^ (μ - β) * (prs Th M).card := by
  have key : ∀ j : ℤ, (j = i - 3 ∨ j = i + 3) → β ≤ (Lv t Th j).card →
      ((rowD t Th i M s ∅).card : ℝ) ≤ (2 : ℝ) ^ (μ - β) * (prs Th M).card := by
    intro j hj hc
    have hB : Lv t Th j ⊆ side t Th i := fun w hw => by
      obtain ⟨h1, h2⟩ := mem_Lv.1 hw
      refine mem_filter.2 ⟨h1, ?_⟩
      rw [Int.odd_iff]; omega
    have hs : rowD t Th i M s ∅ ⊆ rowD t Th i M s (Lv t Th j) := fun r hr => by
      obtain ⟨h1, h2, h3, h4, -⟩ := mem_filter.1 hr
      refine mem_filter.2 ⟨h1, h2, h3, h4, fun w hw k => ?_⟩
      have := (mem_Lv.1 hw).2
      rcases k with k | k <;> have := k.2 <;> omega
    refine (Nat.cast_le.2 (card_le_card hs)).trans ((rowD_side hB M s hμ).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (Nat.cast_nonneg _)))
    have : (β : ℝ) ≤ (Lv t Th j).card := Nat.cast_le.2 hc
    linarith
  exact h.elim (key _ (Or.inl rfl)) (key _ (Or.inr rfl))

/-- The set known from the partner's row. -/
def Kn (r : Finset V × Finset V) : Finset V := r.1 ∪ r.2

/-- Families of rows with given types, indices, partners. -/
structure Fam (t : V → ℤ) (Th : Finset V) (s K M1 M2 β : ℕ) (τ : V → Fin 6) (i : V → ℤ) (y : V → V)
    (r : V → Finset V × Finset V) : Prop where
  f0 : ∀ v, τ v = 0 → r v = (∅, ∅)
  f1 : ∀ v, τ v = 1 → r v ∈ rowD t Th (i v) 0 Th.card ∅
  f2 : ∀ v, τ v = 2 → r v ∈ rowD t Th (i v) 0 s ∅
  f3 : ∀ v, τ v = 3 → r v ∈ prs Th K
  f4 : ∀ v, τ v = 4 → r v ∈ rowD t Th (i v) M1 s ∅
  f5 : ∀ v, τ v = 5 → r v ∈ rowD t Th (i v) M2 Th.card ∅
  f6 : ∀ v, τ v = 5 → ¬ BigL t Th β (i v) → y v ≠ v ∧ β ≤ (Kn (r (y v))).card ∧ Kn (r (y v)) ⊆ side t Th (i v) ∧
    ∀ w ∈ Kn (r (y v)), ¬ StdR t (i v) (r v) w

set_option maxHeartbeats 1000000 in
theorem fam_count {t : V → ℤ} {Th : Finset V} {s K M1 M2 β : ℕ} {τ : V → Fin 6} {i : V → ℤ} {y : V → V} {N μ : ℝ} (hN : 0 ≤ N)
    (hT : (Th.card : ℝ) ≤ N) (hμ : ∀ i, ((side t Th i).card : ℝ) ≤ μ) (hμ1 : 48 / 100 * N ≤ μ) (hs : (s : ℝ) ≤ 3 / 25 * N)
    (hK : (K : ℝ) ≤ 6 / 100 * N) (hM1 : (M1 : ℝ) ≤ 47 / 10000 * N) (hM2 : (M2 : ℝ) ≤ 2 / 1000 * N) (hβ : 113 / 1000 * N ≤ β) :
    ((univ.filter (Fam t Th s K M1 M2 β τ i y)).card : ℝ) ≤
      (2 : ℝ) ^ (μ * (univ.filter fun v => τ v ≠ 0).card - 147 / 10000 * N * (univ.filter fun v => τ v ≠ 0 ∧ τ v ≠ 1).card) := by
  obtain ⟨Bg, hBg⟩ : ∃ Bg : Finset V, Bg = univ.filter fun v => τ v = 5 ∧ BigL t Th β (i v) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset V, A = univ.filter fun v => τ v = 5 ∧ ¬ BigL t Th β (i v) ∧ y v ≠ v := ⟨_, rfl⟩
  obtain ⟨I, hIA, hI3, hI⟩ := indep y A.card A le_rfl fun x hx => by rw [hA] at hx; exact (mem_filter.1 hx).2.2.2
  have mI : ∀ {v}, v ∈ I → τ v = 5 ∧ ¬ BigL t Th β (i v) ∧ y v ≠ v := fun hv => by
    have := hIA hv; rw [hA] at this; exact (mem_filter.1 this).2
  -- without a family there is nothing to prove, so all elements of type 5 without large outer level are in `A`
  by_cases hne : ∃ r, Fam t Th s K M1 M2 β τ i y r
  swap
  · rw [filter_eq_empty_iff.2 fun r _ h => hne ⟨r, h⟩, card_empty, Nat.cast_zero]; positivity
  obtain ⟨r0, hr0⟩ := hne
  have cov5 : (univ.filter fun v => τ v = 5).card ≤ Bg.card + 3 * I.card := by
    have h1 : (univ.filter fun v => τ v = 5) ⊆ Bg ∪ A := fun v hv => by
      have h5 := (mem_filter.1 hv).2
      by_cases hb : BigL t Th β (i v)
      · exact mem_union_left _ (by rw [hBg]; exact mem_filter.2 ⟨mem_univ _, h5, hb⟩)
      · exact mem_union_right _ (by rw [hA]; exact mem_filter.2 ⟨mem_univ _, h5, hb, (hr0.f6 v h5 hb).1⟩)
    have := (card_le_card h1).trans (card_union_le _ _); omega
  have dBI : Disjoint Bg I := disjoint_left.2 fun v h1 h2 => (mI h2).2.1 (by rw [hBg] at h1; exact (mem_filter.1 h1).2.2)
  obtain ⟨φ, hφ⟩ : ∃ φ : V → ℝ, φ = fun v => (if τ v ≠ 0 then μ else 0) - (if τ v ≠ 0 ∧ τ v ≠ 1 then 4 / 100 * N else 0) +
      (if τ v = 5 then 629 / 10000 * N else 0) - if v ∈ Bg ∪ I then (β : ℝ) else 0 := ⟨_, rfl⟩
  have nB : ∀ v, τ v ≠ 5 → v ∉ Bg ∪ I := fun v h5 k => (mem_union.1 k).elim
    (fun k => h5 (by rw [hBg] at k; exact (mem_filter.1 k).2.1)) fun k => h5 (mI k).1
  have φ0 : ∀ v, τ v = 0 → φ v = 0 := fun v h => by
    have h5 := nB v (by rw [h]; decide)
    rw [hφ]; simp [h, h5]
  have φ1 : ∀ v, τ v = 1 → φ v = μ := fun v h => by
    have h5 := nB v (by rw [h]; decide)
    rw [hφ]; simp [h, h5]
  have φ2 : ∀ v, τ v ≠ 0 → τ v ≠ 1 → τ v ≠ 5 → φ v = μ - 4 / 100 * N := fun v h0 h1 h => by
    have h5 := nB v h
    rw [hφ]; simp only [ne_eq, h0, h1, h, h5, not_false_eq_true, and_self, if_true, if_false]; ring
  have φ5 : ∀ v, τ v = 5 → φ v = μ + 229 / 10000 * N - if v ∈ Bg ∪ I then (β : ℝ) else 0 := fun v h => by
    have h0 : τ v ≠ 0 := by rw [h]; decide
    have h1 : τ v ≠ 1 := by rw [h]; decide
    rw [hφ]; dsimp only; rw [if_pos h0, if_pos ⟨h0, h1⟩, if_pos h]; ring
  obtain ⟨𝓑, h𝓑⟩ : ∃ 𝓑 : V → Finset (Finset V × Finset V), 𝓑 = fun v => if τ v = 0 then {(∅, ∅)} else
      if τ v = 1 then rowD t Th (i v) 0 Th.card ∅ else if τ v = 2 then rowD t Th (i v) 0 s ∅ else if τ v = 3 then prs Th K else
      if τ v = 4 then rowD t Th (i v) M1 s ∅ else rowD t Th (i v) M2 Th.card ∅ := ⟨_, rfl⟩
  obtain ⟨𝓒, h𝓒⟩ : ∃ 𝓒 : (V → Finset V × Finset V) → V → Finset (Finset V × Finset V), 𝓒 = fun r v =>
      if y v ∉ I ∧ β ≤ (Kn (r (y v))).card ∧ Kn (r (y v)) ⊆ side t Th (i v) then rowD t Th (i v) M2 Th.card (Kn (r (y v))) else ∅ :=
    ⟨_, rfl⟩
  have last : ∀ {v}, τ v ≠ 0 → τ v ≠ 1 → τ v ≠ 2 → τ v ≠ 3 → τ v ≠ 4 → τ v = 5 := fun {v} h0 h1 h2 h3 h4 => by
    generalize τ v = a at *; revert a; decide
  have p0 : ((prs Th 0).card : ℝ) ≤ 1 := by exact_mod_cast prs_zero Th
  have mulr : ∀ {a b c : ℝ} {P : ℝ}, P ≤ (2 : ℝ) ^ b → a + b ≤ c → (2 : ℝ) ^ a * P ≤ (2 : ℝ) ^ c := fun {a b c P} h1 h2 =>
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by
      rw [← Real.rpow_add two_pos]; exact Real.rpow_le_rpow_of_exponent_le one_le_two h2)
  have p0' : ((prs Th 0).card : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; exact p0
  have hseq := seq_count (univ.filter (Fam t Th s K M1 M2 β τ i y)) I 𝓑 𝓒 (fun r r' h => by
      rw [h𝓒]; funext v; dsimp only
      by_cases hy : y v ∈ I
      · rw [if_neg fun k => k.1 hy, if_neg fun k => k.1 hy]
      · rw [h _ hy])
    (fun r hr v _ => by
      have hr := (mem_filter.1 hr).2
      rw [h𝓑]; dsimp only
      split_ifs with h0 h1 h2 h3 h4
      · rw [hr.f0 v h0]; exact mem_singleton_self _
      · exact hr.f1 v h1
      · exact hr.f2 v h2
      · exact hr.f3 v h3
      · exact hr.f4 v h4
      · exact hr.f5 v (last h0 h1 h2 h3 h4))
    (fun r hr v hv => by
      have hr := (mem_filter.1 hr).2
      obtain ⟨g1, g2, g3⟩ := mI hv
      obtain ⟨k1, k2, k3, k4⟩ := hr.f6 v g1 g2
      rw [h𝓒]; dsimp only
      rw [if_pos ⟨hI v hv, k2, k3⟩]
      obtain ⟨a1, a2, a3, a4, -⟩ := mem_filter.1 (hr.f5 v g1)
      exact mem_filter.2 ⟨a1, a2, a3, a4, k4⟩)
    (fun v => (2 : ℝ) ^ φ v) (fun v => (2 : ℝ) ^ φ v) (fun v _ => by positivity)
    (fun v hv => by
      by_cases h0 : τ v = 0
      · rw [φ0 v h0, h𝓑]; dsimp only
        rw [if_pos h0, card_singleton, Nat.cast_one, Real.rpow_zero]
      by_cases h1 : τ v = 1
      · rw [φ1 v h1, h𝓑]; dsimp only
        rw [if_neg h0, if_pos h1]
        exact (rowD_side (empty_subset _) 0 _ (hμ _)).trans (mulr p0' (by rw [card_empty, Nat.cast_zero]; linarith))
      by_cases h2 : τ v = 2
      · rw [φ2 v h0 h1 (by rw [h2]; decide), h𝓑]; dsimp only
        rw [if_neg h0, if_neg h1, if_pos h2]
        exact (rowD_few 0 s (hμ _)).trans (mulr p0' (by linarith))
      by_cases h3 : τ v = 3
      · rw [φ2 v h0 h1 (by rw [h3]; decide), h𝓑]; dsimp only
        rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
        exact (prs_low hT hK hN).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
      by_cases h4 : τ v = 4
      · rw [φ2 v h0 h1 (by rw [h4]; decide), h𝓑]; dsimp only
        rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
        exact (rowD_few M1 s (hμ _)).trans (mulr (prs_mid hT hM1 hN) (by linarith))
      have h5 := last h0 h1 h2 h3 h4
      rw [φ5 v h5, h𝓑]; dsimp only
      rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      by_cases hb : BigL t Th β (i v)
      · rw [if_pos (mem_union_left _ (by rw [hBg]; exact mem_filter.2 ⟨mem_univ _, h5, hb⟩))]
        exact (rowD_big hb M2 _ (hμ _)).trans (mulr (prs_high hT hM2 hN) (by linarith))
      · rw [if_neg fun k => (mem_union.1 k).elim (fun k => hb (by rw [hBg] at k; exact (mem_filter.1 k).2.2)) hv]
        exact (rowD_side (empty_subset _) M2 _ (hμ _)).trans (mulr (prs_high hT hM2 hN) (by rw [card_empty, Nat.cast_zero]; linarith)))
    (fun r v hv => by
      obtain ⟨g1, g2, g3⟩ := mI hv
      rw [φ5 v g1, if_pos (mem_union_right _ hv), h𝓒]; dsimp only
      split_ifs with h
      · refine (rowD_side h.2.2 M2 Th.card (hμ _)).trans (mulr (prs_high hT hM2 hN) ?_)
        have : (β : ℝ) ≤ (Kn (r (y v))).card := Nat.cast_le.2 h.2.1
        linarith
      · rw [card_empty, Nat.cast_zero]; positivity)
  refine hseq.trans ?_
  simp only [ite_self]
  rw [← Real.rpow_sum_of_pos two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [hφ]
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have e1 : (univ.filter fun v => v ∈ Bg ∪ I).card = Bg.card + I.card := by
    rw [filter_mem_eq_inter, univ_inter, card_union_of_disjoint dBI]
  have e2 : ((univ.filter fun v => τ v = 5).card : ℝ) ≤ Bg.card + 3 * I.card := by exact_mod_cast cov5
  have e3 : ((univ.filter fun v => τ v = 5).card : ℝ) ≤ (univ.filter fun v => τ v ≠ 0 ∧ τ v ≠ 1).card :=
    Nat.cast_le.2 (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, by rw [(mem_filter.1 hv).2]; decide⟩)
  rw [e1]; push_cast
  generalize ((univ.filter fun v => τ v = 5).card : ℝ) = c5 at *
  generalize ((univ.filter fun v => τ v ≠ 0 ∧ τ v ≠ 1).card : ℝ) = l at *
  have b0 : (0 : ℝ) ≤ Bg.card := Nat.cast_nonneg _
  have b1 : 113 / 1000 * N * ((Bg.card : ℝ) + I.card) ≤ β * ((Bg.card : ℝ) + I.card) := mul_le_mul_of_nonneg_right hβ (by positivity)
  have b2 : N * c5 ≤ N * (Bg.card + 3 * I.card) := mul_le_mul_of_nonneg_left e2 hN
  have b3 : N * c5 ≤ N * l := mul_le_mul_of_nonneg_left e3 hN
  have b4 : 0 ≤ N * (Bg.card : ℝ) := mul_nonneg hN b0
  have b5 : 0 ≤ N * (I.card : ℝ) := mul_nonneg hN (Nat.cast_nonneg _)
  nlinarith

end
end QGCD
#print axioms QGCD.fam_count
