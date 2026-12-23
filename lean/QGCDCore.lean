import QGCDLev
import QGCWxTwo

/-! # Range |b| <= 1/100, step 6b: all but few diagrams have a core, and its levels are unique (Lemma C)

Core as in the small-coupling proof: at most `n / 1000` elements outside, every element of the core has at least `3 n / 25` neighbours in
the whole diagram. The conflicts are removed at once by a maximal matching. -/

namespace QGCD
open Finset Filter QGCF QGCW Relation
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- **Lemma C, existence.** -/
theorem core_of_base {H : Rel n} {S Th : Finset (Fin n)} {s : Fin n → ℤ} (hn : 1000000 ≤ n) (hD : IsDiag H) (hB : Base H S Th s) :
    ∃ s' W, Core (3 * n / 25) (n / 1000) H s' W := by
  have hnR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨oS, oT, E0, s', hE0, hrng, conf⟩ := level_data hn hD hB
  -- low degrees
  obtain ⟨Lo, hLo⟩ : ∃ Lo : Finset (Fin n), Lo = univ.filter fun v => (nb H v).card < 3 * n / 25 := ⟨_, rfl⟩
  have mLo : ∀ {v}, v ∈ Lo ↔ (nb H v).card < 3 * n / 25 := fun {v} => by rw [hLo]; simp
  have dLo : ∀ v ∈ Lo, ∀ O : Finset (Fin n), 62 / 125 * (n : ℝ) ≤ O.card → (dg H v O : ℝ) ≤ 1 / 4 * O.card := by
    intro v hv O hO
    have k1 : dg H v O ≤ (nb H v).card := card_le_card fun w hw => mem_nb.2 (mem_filter.1 hw).2
    have k2 : 25 * dg H v O ≤ 3 * n := by have := mLo.1 hv; omega
    have k3 : 25 * (dg H v O : ℝ) ≤ 3 * n := by exact_mod_cast k2
    linarith
  have l1 : ((Lo ∩ S).card : ℝ) ≤ 109 / 10 ^ 6 * n := by
    have k := hB.gf.quarter.low (Y := Lo ∩ S) (O := Sᶜ) inter_subset_right subset_rfl fun u hu => dLo u (mem_inter.1 hu).1 _ hB.c2
    have := div_aux (c := 62 / 125) (by norm_num) hn0 (Nat.cast_nonneg _) hB.c2 (by rw [mul_comm]; exact k.le)
    norm_num at this; linarith
  have l2 : ((Lo ∩ Sᶜ).card : ℝ) ≤ 109 / 10 ^ 6 * n := by
    have k := hB.gf.quarter.compl.low (Y := Lo ∩ Sᶜ) (O := S) inter_subset_right (by rw [compl_compl])
      fun u hu => dLo u (mem_inter.1 hu).1 _ hB.c1
    have := div_aux (c := 62 / 125) (by norm_num) hn0 (Nat.cast_nonneg _) hB.c1 (by rw [mul_comm]; exact k.le)
    norm_num at this; linarith
  obtain ⟨W0, hW0⟩ : ∃ W0 : Finset (Fin n), W0 = E0ᶜ := ⟨_, rfl⟩
  have mW0 : ∀ {v}, v ∈ W0 ↔ v ∉ E0 := fun {v} => by rw [hW0, mem_compl]
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈68 / 10 ^ 6 * (n : ℝ)⌉₊ := ⟨_, rfl⟩
  have L1 : 68 / 10 ^ 6 * (n : ℝ) ≤ L := by rw [hL]; exact Nat.le_ceil _
  have L2 : (L : ℝ) < 68 / 10 ^ 6 * n + 1 := by rw [hL]; exact Nat.ceil_lt_add_one (by positivity)
  have cost : ∀ {O : Finset (Fin n)}, 443 / 1000 * (n : ℝ) ≤ O.card → 3 / 10 ^ 5 * (n : ℝ) ^ 2 ≤ (L : ℝ) * O.card := fun {O} h => by
    have := mul_le_mul L1 h (by positivity) (by positivity)
    nlinarith [sq_nonneg (n : ℝ)]
  obtain ⟨C1, c1, d1⟩ := few_pairs hB.gf.pairs (Y := W0 ∩ S) (O := Sᶜ ∩ Th) inter_subset_right inter_subset_left (cost oT) (Confl H s')
    fun u hu v hv e => (conf u v (mW0.1 (mem_inter.1 hu).1) (mW0.1 (mem_inter.1 hv).1) e).2 _ inter_subset_right oT
  obtain ⟨C2, c2, d2⟩ := few_pairs hB.gf.pairs' (Y := W0 ∩ Sᶜ) (O := S ∩ Th) inter_subset_right
    (by rw [compl_compl]; exact inter_subset_left) (cost oS) (Confl H s')
    fun u hu v hv e => (conf u v (mW0.1 (mem_inter.1 hu).1) (mW0.1 (mem_inter.1 hv).1) e).2 _ inter_subset_right oS
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin n), W = univ.filter fun v => v ∉ E0 ∧ v ∉ Lo ∧ v ∉ C1 ∧ v ∉ C2 := ⟨_, rfl⟩
  have mW : ∀ {v}, v ∈ W ↔ v ∉ E0 ∧ v ∉ Lo ∧ v ∉ C1 ∧ v ∉ C2 := fun {v} => by rw [hW]; simp
  have nc : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ¬ Confl H s' u v := by
    intro u hu v hv hne e
    obtain ⟨u1, -, u2, u3⟩ := mW.1 hu
    obtain ⟨v1, -, v2, v3⟩ := mW.1 hv
    have hS := (conf u v u1 v1 e).1
    by_cases h : u ∈ S
    · exact d1 u (mem_inter.2 ⟨mW0.2 u1, h⟩) v (mem_inter.2 ⟨mW0.2 v1, hS.1 h⟩) u2 v2 hne e
    · exact d2 u (mem_inter.2 ⟨mW0.2 u1, mem_compl.2 h⟩) v (mem_inter.2 ⟨mW0.2 v1, mem_compl.2 fun k => h (hS.2 k)⟩) u3 v3 hne e
  refine ⟨s', W, ?_, ⟨0, fun v hv => ?_⟩, fun u hu => not_lt.1 fun k => (mW.1 hu).2.1 (mLo.2 k), ?_, ?_, ?_⟩
  · have e1 : Wᶜ ⊆ E0 ∪ ((Lo ∩ S ∪ Lo ∩ Sᶜ) ∪ (C1 ∪ C2)) := by
      intro v hv
      have hv' := fun h => (mem_compl.1 hv) (mW.2 h)
      simp only [mem_union, mem_inter, mem_compl]
      tauto
    have a1 := card_le_add e1
    have a3 := card_le_add (subset_refl ((Lo ∩ S ∪ Lo ∩ Sᶜ) ∪ (C1 ∪ C2)))
    have a4 := card_le_add (subset_refl (Lo ∩ S ∪ Lo ∩ Sᶜ))
    have a5 := card_le_add (subset_refl (C1 ∪ C2))
    have a6 : (C1.card : ℝ) ≤ 2 * L := by exact_mod_cast c1
    have a7 : (C2.card : ℝ) ≤ 2 * L := by exact_mod_cast c2
    have a8 : (Wᶜ.card : ℝ) + 1 ≤ n / 1000 := by linarith
    have a9 : ((1000 * (Wᶜ.card + 1) : ℕ) : ℝ) ≤ n := by push_cast; linarith
    have : 1000 * (Wᶜ.card + 1) ≤ n := by exact_mod_cast a9
    omega
  · have := hrng v (mW.1 hv).1
    omega
  · intro u v e hu hv
    by_contra k
    have hne : u ≠ v := fun h => hD.1 u (.single (by rw [← h] at e; exact e))
    rcases lt_or_gt_of_ne k with h | h
    · exact nc u hu v hv hne (Or.inl ⟨.single e, by omega⟩)
    · exact nc u hu v hv hne (Or.inr (Or.inr (Or.inl ⟨by omega, u, v, e, .refl, .refl⟩)))
  · intro x hx y hy p
    by_contra k
    have p' := Rp_mono (touch_sub _ _) p
    have hne : x ≠ y := fun h => hD.1 x (by rw [← h] at p'; exact p')
    exact nc x hx y hy hne (Or.inl ⟨p', not_lt.1 k⟩)
  · intro x hx y hy p q e h1 h2
    by_contra k
    have hne : x ≠ y := fun h => by rw [h] at k; omega
    exact nc x hx y hy hne (Or.inr (Or.inr (Or.inl ⟨not_lt.1 k, p, q, touch_sub _ _ e, Rs_mono (touch_sub _ _) h1,
      Rs_mono (touch_sub _ _) h2⟩)))

/-- **Lemma C, uniqueness**: two cores have the same levels on their intersection. -/
theorem cores_eqv {H : Rel n} {A : Finset (Fin n)} (hn : 1000000 ≤ n) (hA : 62 / 125 * (n : ℝ) ≤ A.card)
    (hA' : 62 / 125 * (n : ℝ) ≤ Aᶜ.card) (hG : NoHole H A (1 / 10 ^ 5 * (n : ℝ) ^ 2)) {s s' : Fin n → ℤ} {W W' : Finset (Fin n)}
    (h : Core (3 * n / 25) (n / 1000) H s W) (h' : Core (3 * n / 25) (n / 1000) H s' W') : Eqv (W ∩ W') s s' := by
  have hnR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  by_contra hne
  obtain ⟨U, hU⟩ : ∃ U, U = W ∩ W' := ⟨_, rfl⟩
  rw [← hU] at hne
  have mU : ∀ {v}, v ∈ U → v ∈ W ∧ v ∈ W' := fun hv => by rw [hU] at hv; exact mem_inter.1 hv
  have hUc : Uᶜ.card ≤ 2 * (n / 1000) := by
    rw [hU, compl_inter]; have := card_union_le Wᶜ W'ᶜ; have := h.size; have := h'.size; omega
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
  have hdeg : ∀ u ∈ U, 3 * n / 25 - 2 * (n / 1000) ≤ (nb H u ∩ U).card := fun u hu => by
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
  have hD1 : 1 ≤ 3 * n / 25 - 2 * (n / 1000) := by omega
  have b1 := comp_big hdeg hD1 hcl CU ⟨v0, mC.2 ⟨hv0, rfl⟩⟩
  have b2 := comp_big (C := U \ C) hdeg hD1 (fun u v e hu hv => ⟨by
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    have := (hcl u v e hu hv).1; tauto, (hcl u v e hu hv).2⟩) sdiff_subset hC2
  have dR : 117 / 1000 * (n : ℝ) ≤ ((3 * n / 25 - 2 * (n / 1000) : ℕ) : ℝ) := by
    have : 117 * n ≤ 1000 * (3 * n / 25 - 2 * (n / 1000)) := by omega
    have : 117 * (n : ℝ) ≤ 1000 * ((3 * n / 25 - 2 * (n / 1000) : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  obtain ⟨B, hBA, p1, p2, -⟩ := tight_of_noHole (Th := U) (s := s) hn0 hA hA' (by
      have : ((Uᶜ.card : ℕ) : ℝ) ≤ 2 * ((n / 1000 : ℕ) : ℝ) := by exact_mod_cast hUc
      have k : ((n / 1000 : ℕ) : ℝ) ≤ n / 1000 := by exact_mod_cast (Nat.cast_div_le : ((n / 1000 : ℕ) : ℝ) ≤ (n : ℝ) / (1000 : ℕ))
      linarith) (fun u v e hu hv => (hcl u v e hu hv).2) hG
  have hG' : NoHole H B (1 / 10 ^ 5 * (n : ℝ) ^ 2) := by
    rcases hBA with rfl | rfl
    · exact hG
    · exact hG.compl
  have q1 := split_A (C.filter fun v => Even (s v)) B
  have q2 := split_A ((U \ C).filter fun v => ¬ Even (s v)) B
  have q3 : (((C.filter fun v => Even (s v)) ∩ Bᶜ).card : ℝ) ≤ (Pev s U ∩ Bᶜ).card :=
    card_mono_real (inter_subset_inter_right (filter_subset_filter _ CU))
  have q4 : ((((U \ C).filter fun v => ¬ Even (s v)) ∩ B).card : ℝ) ≤ (Pod s U ∩ B).card :=
    card_mono_real (inter_subset_inter_right (filter_subset_filter _ sdiff_subset))
  have q5 : ((3 * n / 25 - 2 * (n / 1000) : ℕ) : ℝ) ≤ (C.filter fun v => Even (s v)).card := Nat.cast_le.2 b1.1
  have q6 : ((3 * n / 25 - 2 * (n / 1000) : ℕ) : ℝ) ≤ ((U \ C).filter fun v => ¬ Even (s v)).card := Nat.cast_le.2 b2.2
  obtain ⟨a, ha, b, hb, e⟩ := hG' ((C.filter fun v => Even (s v)) ∩ B) inter_subset_right
    (((U \ C).filter fun v => ¬ Even (s v)) ∩ Bᶜ) inter_subset_right
    (prod_ge (c := 1 / 10) hn0.le (by norm_num) (by norm_num) (by linarith) (by linarith))
  have a1 := (mem_filter.1 (mem_inter.1 ha).1).1
  obtain ⟨b3, b4⟩ := Finset.mem_sdiff.1 (mem_filter.1 (mem_inter.1 hb).1).1
  rcases e with e | e
  · exact b4 ((hcl a b e (CU a1) b3).1.1 a1)
  · exact b4 ((hcl b a e b3 (CU a1)).1.2 a1)

/-- **Lemma C.** All but few diagrams have a core, with unique levels. -/
theorem exc_few : ∀ᶠ n : ℕ in atTop, (((diags n).filter fun H => ¬ Good (3 * n / 25) (n / 1000) H).card : ℝ) ≤
    (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  filter_upwards [good_frame, rough_base, eventually_ge_atTop 1000000] with n h1 h2 hn
  refine (Nat.cast_le.2 (card_le_card fun H hH => ?_)).trans h1
  obtain ⟨a1, a2⟩ := mem_filter.1 hH
  refine mem_filter.2 ⟨a1, ?_⟩
  rintro ⟨σ, A, hup, hA, hA', hG⟩
  have hD := mem_diags.1 a1
  obtain ⟨S, Th, s, hB⟩ := h2 σ A H hD hup hA hA' hG
  exact a2 ⟨core_of_base hn hD hB, fun s W s' W' h h' => cores_eqv hn hA hA' hG.hole h h'⟩

end
end QGCD
#print axioms QGCD.exc_few
