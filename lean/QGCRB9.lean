import QGCRB1
import QGCRB8
import QGCDCore

/-! # Range |b| <= 3/25, Lemma "exc": all but few diagrams have a core, and its levels are unique -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- **Two cores** have the same levels on their intersection. -/
theorem cores_eqv12 {H : Rel n} {A : Finset (Fin n)} {d : ℕ} (hn : 100000 ≤ n) (hd : 1139 / 10 ^ 4 * (n : ℝ) ≤ d)
    (hA : 4736 / 10 ^ 4 * (n : ℝ) ≤ A.card) (hA' : 4736 / 10 ^ 4 * (n : ℝ) ≤ Aᶜ.card) (hG : NoHole H A (691 / 10 ^ 6 * (n : ℝ) ^ 2))
    {s s' : Fin n → ℤ} {W W' : Finset (Fin n)}
    (h : Core d (77 * n / 10 ^ 4) H s W) (h' : Core d (77 * n / 10 ^ 4) H s' W') : Eqv (W ∩ W') s s' := by
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  by_contra hne
  obtain ⟨U, hU⟩ : ∃ U, U = W ∩ W' := ⟨_, rfl⟩
  rw [← hU] at hne
  have mU : ∀ {v}, v ∈ U → v ∈ W ∧ v ∈ W' := fun hv => by rw [hU] at hv; exact mem_inter.1 hv
  have hUc : Uᶜ.card ≤ 2 * (77 * n / 10 ^ 4) := by
    rw [hU, compl_inter]; have := card_union_le Wᶜ W'ᶜ; have := h.size; have := h'.size; omega
  have hUR : (Uᶜ.card : ℝ) ≤ 154 / 10 ^ 4 * n := by
    have : 10 ^ 4 * Uᶜ.card ≤ 154 * n := by omega
    have : (10 : ℝ) ^ 4 * Uᶜ.card ≤ 154 * n := by exact_mod_cast this
    linarith
  have hUn : U.Nonempty := by
    by_contra k
    rw [not_nonempty_iff_eq_empty] at k
    exact hne ⟨0, fun v hv => by rw [k] at hv; exact absurd hv (notMem_empty v)⟩
  obtain ⟨v0, hv0⟩ := hUn
  obtain ⟨C, hC⟩ : ∃ C, C = U.filter fun v => s v - s' v = s v0 - s' v0 := ⟨_, rfl⟩
  have mC : ∀ {v}, v ∈ C ↔ v ∈ U ∧ s v - s' v = s v0 - s' v0 := fun {v} => by rw [hC, mem_filter]
  have CU : C ⊆ U := by rw [hC]; exact filter_subset _ _
  have hC2 : (U \ C).Nonempty := by
    by_contra k
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at k
    exact hne ⟨s v0 - s' v0, fun v hv => by have := (mC.1 (k hv)).2; omega⟩
  have hdeg : ∀ u ∈ U, d - Uᶜ.card ≤ (nb H u ∩ U).card := fun u hu => by
    have h1 := h.deg u (mU hu).1
    have h2 : (nb H u).card ≤ (nb H u ∩ U).card + Uᶜ.card := (card_le_card fun w hw => by
      by_cases k : w ∈ U
      · exact mem_union_left _ (mem_inter.2 ⟨hw, k⟩)
      · exact mem_union_right _ (mem_compl.2 k)).trans (card_union_le _ _)
    omega
  have hcl : ∀ u v, (u, v) ∈ H → u ∈ U → v ∈ U → (u ∈ C ↔ v ∈ C) ∧ s v = s u + 1 := fun u v e hu hv => by
    have h1 := h.lay.std u v e (mU hu).1 (mU hv).1
    have h2 := h'.lay.std u v e (mU hu).2 (mU hv).2
    refine ⟨?_, h1⟩
    rw [mC, mC]
    exact ⟨fun k => ⟨hv, by omega⟩, fun k => ⟨hu, by omega⟩⟩
  have hle : Uᶜ.card ≤ d := by
    have : (Uᶜ.card : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have dR : 985 / 10 ^ 4 * (n : ℝ) ≤ ((d - Uᶜ.card : ℕ) : ℝ) := by rw [Nat.cast_sub hle]; linarith
  have hD1 : 1 ≤ d - Uᶜ.card := by
    have : (0 : ℝ) < ((d - Uᶜ.card : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have b1 := comp_big hdeg hD1 hcl CU ⟨v0, mC.2 ⟨hv0, rfl⟩⟩
  have b2 := comp_big (C := U \ C) hdeg hD1 (fun u v e hu hv => ⟨by
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    have := (hcl u v e hu hv).1; tauto, (hcl u v e hu hv).2⟩) sdiff_subset hC2
  obtain ⟨B, -, -, -, -, -, hT⟩ := transfer12 (Th := U) (s := s) hn0 hA hA' (by linarith) (fun u v e hu hv => (hcl u v e hu hv).2) hG
  have q5 : ((d - Uᶜ.card : ℕ) : ℝ) ≤ (C.filter fun v => Even (s v)).card := Nat.cast_le.2 b1.1
  have q6 : ((d - Uᶜ.card : ℕ) : ℝ) ≤ ((U \ C).filter fun v => ¬ Even (s v)).card := Nat.cast_le.2 b2.2
  obtain ⟨a, ha, b, hb, e⟩ := hT (C.filter fun v => Even (s v)) (filter_subset_filter _ CU)
    ((U \ C).filter fun v => ¬ Even (s v)) (filter_subset_filter _ sdiff_subset) (by linarith) (by linarith)
    (prod_ge (c := 968 / 10 ^ 4) hn0.le (by norm_num) (by norm_num) (by linarith) (by linarith))
  have a1 := (mem_filter.1 ha).1
  obtain ⟨b3, b4⟩ := Finset.mem_sdiff.1 (mem_filter.1 hb).1
  rcases e with e | e
  · exact b4 ((hcl a b e (CU a1) b3).1.1 a1)
  · exact b4 ((hcl b a e b3 (CU a1)).1.2 a1)

/-- **Lemma "exc"** for every degree threshold `d` from `0.1139 n` to `0.114 n + 1`. -/
theorem exc12_gen : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1139 / 10 ^ 4 * (n : ℝ) ≤ d → (d : ℝ) < 114 / 1000 * n + 1 →
    (((diags n).filter fun H => ¬ Good d (77 * n / 10 ^ 4) H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [good_frame12, eventually_ge_atTop 100000] with n h1 hn d hd hd'
  refine (Nat.cast_le.2 (card_le_card fun H hH => ?_)).trans h1
  obtain ⟨a1, a2⟩ := mem_filter.1 hH
  refine mem_filter.2 ⟨a1, ?_⟩
  rintro ⟨σ, A, hup, hA, hA', hN, hG⟩
  have hD := mem_diags.1 a1
  obtain ⟨S, Th, s, -, hB⟩ := base_of12 hn hD hup hA hA' hN hG
  exact a2 ⟨core_of_base12 hn hd' hD hB, fun s W s' W' h h' => cores_eqv12 hn hd hA hA' hN h h'⟩

/-- **Lemma "exc"** for `|b| <= 3/25`: `d = ⌈0.114 n⌉`, `k0 = ⌊0.0077 n⌋`. -/
theorem exc12 : ∀ᶠ n : ℕ in atTop, (((diags n).filter fun H => ¬ Good ⌈114 / 1000 * (n : ℝ)⌉₊ (77 * n / 10 ^ 4) H).card : ℝ) ≤
    (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [exc12_gen] with n h
  exact h _ (by have := Nat.le_ceil (114 / 1000 * (n : ℝ)); have := Nat.cast_nonneg (α := ℝ) n; linarith) (Nat.ceil_lt_add_one (by positivity))

end
end QGCR
#print axioms QGCR.exc12
#print axioms QGCR.cores_eqv12
