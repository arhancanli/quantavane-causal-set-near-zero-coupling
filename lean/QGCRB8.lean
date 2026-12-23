import QGCRB7

/-! # Range |b| <= 3/25: a diagram with a rough base has a core

The conflicts are removed by two matchings: first the edges that are not standard, then the other conflicts; every size is stopped at `0.0077 n`. -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD Relation
open scoped Classical
noncomputable section
variable {n : ℕ} {H : Rel n} {s : Fin n → ℤ} {A Th : Finset (Fin n)}

theorem confl_cf {t : Fin n → ℤ} {x y : Fin n} (h : Confl H t x y) : Cf1 H x y (t x) (t y) ∨ Cf1 H y x (t y) (t x) := by
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- An edge that is not standard is a conflict. -/
theorem nonstd_confl {t : Fin n → ℤ} {u v : Fin n} (e : Aj H u v) (h : ¬ Sd H t (t u) u v) : Confl H t u v := by
  rcases e with e | e
  · have h1 : t v ≠ t u + 1 := fun k => h (Or.inl ⟨e, k⟩)
    rcases lt_or_gt_of_ne h1 with k | k
    · exact Or.inl ⟨.single e, by omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, u, v, e, .refl, .refl⟩))
  · have h1 : t v ≠ t u - 1 := fun k => h (Or.inr ⟨e, k⟩)
    rcases lt_or_gt_of_ne h1 with k | k
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, v, u, e, .refl, .refl⟩))
    · exact Or.inr (Or.inl ⟨.single e, by omega⟩)

/-- Levels for all elements with enough neighbours in the base. -/
theorem index12 (hn : 0 < n) (hD : IsDiag H) (hB : Base12 H A Th s) : ∃ (T1 : Finset (Fin n)) (i : Fin n → ℤ),
    (∀ v ∈ T1, (v ∈ A ∧ (((Th ∩ Aᶜ).filter fun w => Aj H v w).card : ℝ) ≤ 492 / 10 ^ 4 * n) ∨
      (v ∉ A ∧ (((Th ∩ A).filter fun w => Aj H v w).card : ℝ) ≤ 413 / 10 ^ 4 * n)) ∧
    ∀ v, v ∉ T1 → (v ∈ A → (i v = 0 ∨ i v = 2 ∨ i v = 4) ∧ 456 / 10 ^ 4 * (n : ℝ) ≤ ((Th ∩ Aᶜ).filter fun w => Sd H s (i v) v w).card ∧
        (((Th ∩ Aᶜ).filter fun w => Aj H v w ∧ ¬ Sd H s (i v) v w).card : ℝ) ≤ 36 / 10 ^ 4 * n) ∧
      (v ∉ A → (i v = 1 ∨ i v = 3) ∧ 384 / 10 ^ 4 * (n : ℝ) ≤ ((Th ∩ A).filter fun w => Sd H s (i v) v w).card) := by
  obtain ⟨T1, hT⟩ : ∃ T1 : Finset (Fin n), T1 = univ.filter fun v => (v ∈ A ∧ (((Th ∩ Aᶜ).filter fun w => Aj H v w).card : ℝ) ≤ 492 / 10 ^ 4 * n) ∨
      (v ∉ A ∧ (((Th ∩ A).filter fun w => Aj H v w).card : ℝ) ≤ 413 / 10 ^ 4 * n) := ⟨_, rfl⟩
  have sp : ∀ (O : Finset (Fin n)) (v : Fin n) (j : ℤ), ((O.filter fun w => Aj H v w).card : ℝ) ≤ (O.filter fun w => Sd H s j v w).card +
      (O.filter fun w => Aj H v w ∧ ¬ Sd H s j v w).card := fun O v j => card_le_add fun w hw => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    by_cases k : Sd H s j v w
    · exact mem_union_left _ (mem_filter.2 ⟨h1, k⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨h1, h2, k⟩)
  have key : ∀ v, ∃ j : ℤ, v ∉ T1 → (v ∈ A → (j = 0 ∨ j = 2 ∨ j = 4) ∧ 456 / 10 ^ 4 * (n : ℝ) ≤ ((Th ∩ Aᶜ).filter fun w => Sd H s j v w).card ∧
        (((Th ∩ Aᶜ).filter fun w => Aj H v w ∧ ¬ Sd H s j v w).card : ℝ) ≤ 36 / 10 ^ 4 * n) ∧
      (v ∉ A → (j = 1 ∨ j = 3) ∧ 384 / 10 ^ 4 * (n : ℝ) ≤ ((Th ∩ A).filter fun w => Sd H s j v w).card) := by
    intro v
    by_cases hv : v ∈ T1
    · exact ⟨0, fun k => absurd hv k⟩
    · have hv' := hv
      rw [hT, mem_filter] at hv
      push Not at hv
      obtain ⟨h1, h2⟩ := hv (mem_univ _)
      by_cases hA : v ∈ A
      · obtain ⟨j, hj, h3⟩ := (attach12 hn hD hB v).1 (h1 hA).le
        refine ⟨j, fun _ => ⟨fun _ => ⟨by simpa using hj, ?_, h3⟩, fun k => absurd hA k⟩⟩
        linarith [sp (Th ∩ Aᶜ) v j, h1 hA]
      · obtain ⟨j, hj, h3⟩ := (attach12 hn hD hB v).2 (h2 hA).le
        refine ⟨j, fun _ => ⟨fun k => absurd k hA, fun _ => ⟨by simpa using hj, ?_⟩⟩⟩
        linarith [sp (Th ∩ A) v j, h2 hA]
  choose i hi using key
  exact ⟨T1, i, fun v hv => by rw [hT] at hv; exact (mem_filter.1 hv).2, hi⟩

/-- Elements of different parts with enough standard neighbours in the base are no conflict. -/
theorem same_part (hD : IsDiag H) (hB : Base12 H A Th s) {x y : Fin n} {i j : ℤ} (hc : Cf1 H x y i j ∨ Cf1 H y x j i)
    (hx : 456 / 10 ^ 4 * (n : ℝ) ≤ ((Th ∩ Aᶜ).filter fun w => Sd H s i x w).card)
    (hy : 384 / 10 ^ 4 * (n : ℝ) ≤ ((Th ∩ A).filter fun w => Sd H s j y w).card) : False := by
  obtain ⟨b, hb, a, ha, e⟩ := hB.nh ((Th ∩ A).filter fun w => Sd H s j y w) ((filter_subset _ _).trans inter_subset_right)
    ((Th ∩ Aᶜ).filter fun w => Sd H s i x w) ((filter_subset _ _).trans inter_subset_right) (by
      have := mul_le_mul hy hx (by positivity) (Nat.cast_nonneg _)
      nlinarith [sq_nonneg (n : ℝ)])
  obtain ⟨a1, a2⟩ := mem_filter.1 ha
  obtain ⟨b1, b2⟩ := mem_filter.1 hb
  have a3 := (mem_inter.1 a1).1; have b3 := (mem_inter.1 b1).1
  rcases hc with hc | hc
  · exact cf_edge hD hc a2 b2 (fun k => hB.std _ _ k a3 b3) (fun k => hB.std _ _ k b3 a3) (Aj.symm e)
  · exact cf_edge hD hc b2 a2 (fun k => hB.std _ _ k b3 a3) (fun k => hB.std _ _ k a3 b3) e

/-- **Lemma "exc", existence**: a diagram with a rough base has a core. -/
theorem core_of_base12 (hn : 100000 ≤ n) {d : ℕ} (hd : (d : ℝ) < 114 / 1000 * n + 1) (hD : IsDiag H) (hB : Base12 H A Th s) :
    ∃ s' W, Core d (77 * n / 10 ^ 4) H s' W := by
  obtain ⟨T1, i, t1, t2⟩ := index12 (by omega) hD hB
  obtain ⟨l, e, c, hl, hl', he, hle, hr⟩ : ∃ l e c : ℤ, (l = 1 ∨ l = 3) ∧ 146 / 1000 * (n : ℝ) ≤ (Lv s Th l).card ∧ (e = 0 ∨ e = 4) ∧
      (l ≠ e + 1 ∧ l ≠ e - 1) ∧ ∀ m : ℤ, 0 ≤ m → m ≤ 4 → m ≠ e → c ≤ m ∧ m ≤ c + 3 := by
    have h1 := hB.c13.trans (card_le_add (subset_refl _))
    by_cases h : 146 / 1000 * (n : ℝ) ≤ (Lv s Th 1).card
    · exact ⟨1, 4, 0, Or.inl rfl, h, Or.inr rfl, by omega, fun m _ _ _ => by omega⟩
    · exact ⟨3, 0, 1, Or.inr rfl, by linarith [not_le.1 h], Or.inl rfl, by omega, fun m _ _ _ => by omega⟩
  obtain ⟨R, hRd⟩ : ∃ R : Finset (Fin n), R = univ.filter fun v => v ∈ T1 ∨ (v ∉ T1 ∧ v ∈ A ∧ i v = e) ∨ (nb H v).card < d := ⟨_, rfl⟩
  have mR : ∀ {v}, v ∈ R ↔ v ∈ T1 ∨ (v ∉ T1 ∧ v ∈ A ∧ i v = e) ∨ (nb H v).card < d := fun {v} => by rw [hRd]; simp
  have hR : ∀ v ∈ R, Row H A Th s l v := by
    intro v hv
    rcases mR.1 hv with h | ⟨h1, h2, h3⟩ | h
    · exact (t1 v h).imp id Or.inl
    · refine Or.inr (Or.inr (Or.inl ⟨h2, le_trans (card_mono_real fun w hw => ?_) ((t2 v h1).1 h2).2.2⟩))
      obtain ⟨w1, w2⟩ := mem_filter.1 hw
      obtain ⟨w3, w4⟩ := mem_Lv.1 w1
      refine mem_filter.2 ⟨mem_inter.2 ⟨w3, mem_compl.2 fun k => ?_⟩, w2, ?_⟩
      · have := (hB.mid w w3).2 k; omega
      · rintro (⟨-, k⟩ | ⟨-, k⟩) <;> omega
    · have : (nb H v).card + 1 ≤ d := h
      have : ((nb H v).card : ℝ) + 1 ≤ d := by exact_mod_cast this
      exact Or.inr (Or.inr (Or.inr (by linarith)))
  have rT : ∀ {v}, v ∉ R → v ∉ T1 := fun h k => h (mR.2 (Or.inl k))
  have part : ∀ x y, x ∉ R → y ∉ R → Confl H i x y → (x ∈ A ↔ y ∈ A) := by
    intro x y hx hy h
    have hx' := t2 x (rT hx); have hy' := t2 y (rT hy)
    by_cases k1 : x ∈ A <;> by_cases k2 : y ∈ A
    · exact iff_of_true k1 k2
    · exact (same_part hD hB (confl_cf h) (hx'.1 k1).2.1 (hy'.2 k2).2).elim
    · exact (same_part hD hB (confl_cf h).symm (hy'.1 k2).2.1 (hx'.2 k1).2).elim
    · exact iff_of_false k1 k2
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 = 77 * n / 10 ^ 4 := ⟨_, rfl⟩
  -- step A: the rows
  have hRk : R.card ≤ k0 := by
    by_contra k
    obtain ⟨R', h1, h2⟩ := exists_subset_card_eq (show k0 + 1 ≤ R.card by omega)
    have := exc_cost hn hB hl hl' (R := R') (Z := ∅) (g := id) (fun v hv => hR v (h1 hv)) (by simp) (by simp) (by simp) (by simp)
      (by rw [card_empty]; omega)
    rw [card_empty] at this; omega
  -- step B: edges that are not standard
  obtain ⟨Z1, g1, p1, p2, p3, p4⟩ := match_upto (fun u v => u ∉ R ∧ v ∉ R ∧ Aj H u v ∧ ¬ Sd H i (i u) u v) ((k0 + 2 - R.card) / 2)
  have c1 : R.card + 2 * Z1.card ≤ k0 := by
    rw [hk0]
    exact exc_cost hn hB hl hl' hR (fun u hu k => (p2 u k).1.1 hu) p3
      (fun u hu => ⟨(p2 u hu).1.2.1, (p2 u hu).2, (part u (g1 u) (p2 u hu).1.1 (p2 u hu).1.2.1
        (nonstd_confl (p2 u hu).1.2.2.1 (p2 u hu).1.2.2.2)).symm⟩)
      (fun u hu t _ _ _ _ k => no_tri hD (p2 u hu).1.2.2.1 k.1 k.2) (by omega)
  have p4 := p4 (by omega)
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = Z1 ∪ Z1.image g1 := ⟨_, rfl⟩
  have m1 : ∀ {v}, v ∈ X1 ↔ v ∈ Z1 ∨ ∃ z ∈ Z1, g1 z = v := fun {v} => by rw [hX1, mem_union, mem_image]
  have irr : ∀ {u v}, Aj H u v → u ≠ v := fun {u v} h k => by
    subst k; exact hD.1 _ (.single (h.elim id id))
  have std2 : ∀ u v, u ∉ R → u ∉ X1 → v ∉ R → v ∉ X1 → Aj H u v → Sd H i (i u) u v := by
    intro u v h1 h2 h3 h4 h5
    by_contra h6
    exact (p4 u v ⟨h1, h3, h5, h6⟩ (irr h5)).elim (fun k => h2 (m1.2 k)) fun k => h4 (m1.2 k)
  -- step C: the other conflicts
  obtain ⟨Z2, g2, r1, r2, r3, r4⟩ := match_upto (fun u v => (u ∉ R ∧ u ∉ X1) ∧ (v ∉ R ∧ v ∉ X1) ∧ Confl H i u v)
    ((k0 + 2 - (R.card + 2 * Z1.card)) / 2)
  have z12 : ∀ {z}, z ∈ Z2 → z ∉ Z1 := fun {z} h k => (r2 z h).1.1.2 (m1.2 (Or.inl k))
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin n, g = fun z => if z ∈ Z1 then g1 z else g2 z := ⟨_, rfl⟩
  have gg1 : ∀ {z}, z ∈ Z1 → g z = g1 z := fun h => by rw [hg]; simp only [if_pos h]
  have gg2 : ∀ {z}, z ∈ Z2 → g z = g2 z := fun h => by rw [hg]; simp only [if_neg (z12 h)]
  have cZ : (Z1 ∪ Z2).card = Z1.card + Z2.card := card_union_of_disjoint (disjoint_left.2 fun z h k => z12 k h)
  have g21 : ∀ u ∈ Z2, ∀ z ∈ Z1, g2 u ≠ g1 z := fun u hu z hz k => (r2 u hu).1.2.1.2 (m1.2 (Or.inr ⟨z, hz, k.symm⟩))
  have c2 : R.card + 2 * (Z1 ∪ Z2).card ≤ k0 := by
    rw [hk0]
    refine exc_cost hn hB hl hl' hR (g := g) (fun u hu k => ?_) (fun u hu v hv k => ?_) (fun u hu => ?_) (fun u hu t _ t1' t2' t3' k => ?_) (by omega)
    · exact (mem_union.1 k).elim (fun k => (p2 u k).1.1 hu) fun k => (r2 u k).1.1.1 hu
    · rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
      · rw [gg1 hu, gg1 hv] at k; exact p3 u hu v hv k
      · rw [gg1 hu, gg2 hv] at k; exact absurd k.symm (g21 v hv u hu)
      · rw [gg2 hu, gg1 hv] at k; exact absurd k (g21 u hu v hv)
      · rw [gg2 hu, gg2 hv] at k; exact r3 u hu v hv k
    · rcases mem_union.1 hu with hu | hu
      · rw [gg1 hu]
        exact ⟨(p2 u hu).1.2.1, fun k => (mem_union.1 k).elim (p2 u hu).2 fun k => (r2 _ k).1.1.2 (m1.2 (Or.inr ⟨u, hu, rfl⟩)),
          (part u (g1 u) (p2 u hu).1.1 (p2 u hu).1.2.1 (nonstd_confl (p2 u hu).1.2.2.1 (p2 u hu).1.2.2.2)).symm⟩
      · rw [gg2 hu]
        exact ⟨(r2 u hu).1.2.1.1, fun k => (mem_union.1 k).elim (fun k => (r2 u hu).1.2.1.2 (m1.2 (Or.inl k))) (r2 u hu).2,
          (part u (g2 u) (r2 u hu).1.1.1 (r2 u hu).1.2.1.1 (r2 u hu).1.2.2).symm⟩
    · rcases mem_union.1 hu with hu | hu
      · rw [gg1 hu] at k; exact no_tri hD (p2 u hu).1.2.2.1 k.1 k.2
      · rw [gg2 hu] at k
        have tX : t ∉ X1 := fun h => (m1.1 h).elim (fun h => t2' (mem_union_left _ h)) fun ⟨z, h1, h2⟩ =>
          t3' z (mem_union_left _ h1) ((gg1 h1).trans h2)
        obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := (r2 u hu).1
        have b1 := std2 u t a1 a2 t1' tX k.1
        have b2 := std2 (g2 u) t a3 a4 t1' tX k.2
        rcases confl_cf a5 with h | h
        · exact cf_common hD h b1 b2
        · exact cf_common hD h b2 b1
  have r4 := r4 (by omega)
  obtain ⟨X2, hX2⟩ : ∃ X2, X2 = Z2 ∪ Z2.image g2 := ⟨_, rfl⟩
  have m2 : ∀ {v}, v ∈ X2 ↔ v ∈ Z2 ∨ ∃ z ∈ Z2, g2 z = v := fun {v} => by rw [hX2, mem_union, mem_image]
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin n), W = univ.filter fun v => v ∉ R ∧ v ∉ X1 ∧ v ∉ X2 := ⟨_, rfl⟩
  have mW : ∀ {v}, v ∈ W ↔ v ∉ R ∧ v ∉ X1 ∧ v ∉ X2 := fun {v} => by rw [hW]; simp
  have nc : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ¬ Confl H i u v := by
    intro u hu v hv hne h
    obtain ⟨u1, u2, u3⟩ := mW.1 hu
    obtain ⟨v1, v2, v3⟩ := mW.1 hv
    exact (r4 u v ⟨⟨u1, u2⟩, ⟨v1, v2⟩, h⟩ hne).elim (fun k => u3 (m2.2 k)) fun k => v3 (m2.2 k)
  refine ⟨i, W, ?_, ⟨c, fun v hv => ?_⟩, fun u hu => not_lt.1 fun k => (mW.1 hu).1 (mR.2 (Or.inr (Or.inr k))), ?_, ?_, ?_⟩
  · have e1 : Wᶜ ⊆ R ∪ (X1 ∪ X2) := by
      intro v hv
      have hv' := fun h => (mem_compl.1 hv) (mW.2 h)
      simp only [mem_union]; tauto
    have a1 := (card_le_card e1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have a2 : X1.card ≤ 2 * Z1.card := by
      rw [hX1]; exact (card_union_le _ _).trans (by have := card_image_le (s := Z1) (f := g1); omega)
    have a3 : X2.card ≤ 2 * Z2.card := by
      rw [hX2]; exact (card_union_le _ _).trans (by have := card_image_le (s := Z2) (f := g2); omega)
    omega
  · obtain ⟨v1, -, -⟩ := mW.1 hv
    have h := t2 v (rT v1)
    by_cases k : v ∈ A
    · have h1 := (h.1 k).1
      exact hr _ (by omega) (by omega) fun h2 => v1 (mR.2 (Or.inr (Or.inl ⟨rT v1, k, h2⟩)))
    · have h1 := (h.2 k).1
      exact hr _ (by omega) (by omega) (by omega)
  · intro u v e hu hv
    by_contra k
    have hne : u ≠ v := irr (Or.inl e)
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

end
end QGCR
#print axioms QGCR.core_of_base12
