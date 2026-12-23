import QGCWNine

/-! # Lemma 9, quasi-random case: from the diagrams to the rows -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The diagrams that occur in the terms `(X, t, D, Y)` of the expansion. -/
structure Adm (d k0 : ℕ) (X D Y : Finset V) (t : V → ℤ) (H : Finset (V × V)) : Prop where
  diag : IsDiag H
  std : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1
  coef : psiJ d k0 X t (touch H X) ≠ 0
  par : Yp d k0 X t (touch H X) = Y
  low : ∀ u ∈ D, (nb H u).card < d
  kept : ∀ u ∈ Y, d ≤ (nb H u).card

/-- Edges inside `W`. -/
def inn (H : Finset (V × V)) (W : Finset V) : Finset (V × V) := H.filter fun e => e.1 ∈ W ∧ e.2 ∈ W

theorem mem_inn {H : Finset (V × V)} {W : Finset V} {a b : V} : (a, b) ∈ inn H W ↔ (a, b) ∈ H ∧ a ∈ W ∧ b ∈ W := by
  simp [inn]

/-- Upper and lower neighbours in `Th` of the elements outside `Th`. -/
def rowf (H : Finset (V × V)) (Th : Finset V) (v : V) : Finset V × Finset V :=
  if v ∈ Th then (∅, ∅) else (Th.filter fun w => (v, w) ∈ H, Th.filter fun w => (w, v) ∈ H)

theorem rowf_out {H : Finset (V × V)} {Th : Finset V} {v : V} (hv : v ∉ Th) :
    rowf H Th v = (Th.filter fun w => (v, w) ∈ H, Th.filter fun w => (w, v) ∈ H) := if_neg hv

theorem adm_data {d k0 m : ℕ} {X D Y Th : Finset V} {t : V → ℤ} {H : Finset (V × V)} (h : Adm d k0 X D Y t H)
    (hTh : Thᶜ = X ∪ (Y ∪ D)) (hB : Bal t Th m) (hQ : QR (inn H Th) t Th m) (hd : Thᶜ.card + 10 * m ≤ d) :
    ∃ (i : V → ℤ) (L : Finset V) (y : V → V), (∀ v, v ∉ Th → i v ∈ Icc (-1 : ℤ) 4) ∧ (∀ v ∈ Th, i v = 0) ∧
      L ⊆ X ∪ D ∧ (∀ v ∈ Th, y v = v) ∧ FamP t Th m d Thᶜ.card (X ∪ D) i L y (rowf H Th) := by
  have hQ' : QR H t Th m := fun l A hA B hB' h1 h2 => by
    obtain ⟨a, ha, b, hb, e⟩ := hQ l A hA B hB' h1 h2
    exact ⟨a, ha, b, hb, (mem_inn.1 e).1⟩
  have hin : ∀ {v}, v ∈ X ∪ (Y ∪ D) → v ∉ Th := fun {v} hv => mem_compl.1 (hTh ▸ hv)
  have hThX : Th ⊆ Xᶜ := fun v hv => mem_compl.2 fun hx => hin (mem_union_left _ hx) hv
  have hnb : ∀ v, v ∉ Th → (rowf H Th v).1 ∪ (rowf H Th v).2 = nb H v ∩ Th := fun v hv => by
    rw [rowf_out hv]; ext w; simp only [mem_union, mem_filter, mem_inter, mem_nb]; tauto
  have point : ∀ v, ∃ p : ℤ × V, (v ∉ Th → p.1 ∈ Icc (-1 : ℤ) 4) ∧ (v ∈ Th → p.1 = 0 ∧ p.2 = v) ∧
      (v ∉ Th → (Th.filter fun w => ((v, w) ∈ H ∧ t w ≠ p.1 + 1) ∨ ((w, v) ∈ H ∧ t w ≠ p.1 - 1)).card ≤ 8 * m) ∧
      (v ∈ X ∪ D → d ≤ (nb H v).card → ¬ Big t Th d Thᶜ.card p.1 →
        p.2 ≠ v ∧ Gam t Th d Thᶜ.card p.1 (rowf H Th p.2) (rowf H Th v)) := by
    intro v
    by_cases hv : v ∈ Th
    · refine ⟨(0, v), fun h => absurd hv h, fun _ => ⟨rfl, rfl⟩, fun h => absurd hv h, fun h => ?_⟩
      exact absurd hv (hin (by rcases mem_union.1 h with h | h
                               · exact mem_union_left _ h
                               · exact mem_union_right _ (mem_union_right _ h)))
    by_cases hx : v ∈ X ∧ d ≤ (nb H v).card
    · rcases reason h.diag h.std h.coef hThX hB hQ' (by rw [h.par]; exact h.kept) le_rfl hd hx.1 with g | ⟨i, g1, g2, g3, g4⟩
      · exact absurd hx.2 (not_le.2 g)
      rcases g4 with g4 | ⟨y, hy, hyv, e1, e2, e3⟩
      · exact ⟨(i, v), fun _ => mem_Icc.2 ⟨g1, g2⟩, fun h => absurd h hv, fun _ => g3, fun _ _ hn => absurd g4 hn⟩
      · refine ⟨(i, y), fun _ => mem_Icc.2 ⟨g1, g2⟩, fun h => absurd h hv, fun _ => g3, fun _ _ _ => ⟨hyv, ?_⟩⟩
        have hyT : y ∉ Th := hin (by
          rw [h.par] at hy
          rcases mem_union.1 hy with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_union_left _ h))
        unfold Gam
        simp only [hnb y hyT]
        refine ⟨e1, fun w hw => ⟨(mem_inter.1 hw).2, e2 w hw⟩, fun w hw hs => e3 w hw ?_⟩
        rw [rowf_out hv] at hs
        exact hs.imp (fun g => ⟨(mem_filter.1 (show w ∈ Th.filter (fun w => (v, w) ∈ H) from g.1)).2, g.2⟩)
          fun g => ⟨(mem_filter.1 (show w ∈ Th.filter (fun w => (w, v) ∈ H) from g.1)).2, g.2⟩
    · obtain ⟨i, g1, g2, g3⟩ := attach h.diag hB hQ' v
      refine ⟨(i, v), fun _ => mem_Icc.2 ⟨g1, g2⟩, fun h => absurd h hv, fun _ => g3, fun h1 h2 => ?_⟩
      rcases mem_union.1 h1 with h1 | h1
      · exact absurd ⟨h1, h2⟩ hx
      · exact absurd h2 (not_le.2 (h.low v h1))
  choose p p1 p2 p3 p4 using point
  refine ⟨fun v => (p v).1, (X ∪ D).filter fun v => (nb H v).card < d, fun v => (p v).2, p1, fun v hv => (p2 v hv).1,
    filter_subset _ _, fun v hv => (p2 v hv).2, fun v hv => if_pos hv, fun v hv => ?_, fun x hx => ?_,
    fun x hx hxL hnB => p4 x hx (not_lt.1 fun g => hxL (mem_filter.2 ⟨hx, g⟩)) hnB⟩
  · rw [rowf_out hv]
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 (filter_subset _ _), mem_powerset.2 (filter_subset _ _)⟩,
      (card_le_card fun w hw => ?_).trans (p3 v hv), fun w hw => absurd hw (notMem_empty _)⟩
    obtain ⟨g1, g2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨g1, g2.imp (fun g => ⟨(mem_filter.1 (show w ∈ Th.filter (fun w => (v, w) ∈ H) from g.1)).2, g.2⟩)
          fun g => ⟨(mem_filter.1 (show w ∈ Th.filter (fun w => (w, v) ∈ H) from g.1)).2, g.2⟩⟩
  · obtain ⟨g1, g2⟩ := mem_filter.1 hx
    have hxT : x ∉ Th := hin (by
      rcases mem_union.1 g1 with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_union_right _ h))
    rw [rowf_out hxT]
    exact ⟨(card_le_card fun w hw => mem_nb.2 (Or.inl (mem_filter.1 hw).2)).trans g2.le,
      (card_le_card fun w hw => mem_nb.2 (Or.inr (mem_filter.1 hw).2)).trans g2.le⟩

/-- A diagram is determined by its edges inside `Th`, inside `Thᶜ`, and its rows. -/
theorem rowf_inj {H H' : Finset (V × V)} {Th : Finset V} (h1 : inn H Th = inn H' Th) (h2 : inn H Thᶜ = inn H' Thᶜ)
    (h3 : rowf H Th = rowf H' Th) : H = H' := by
  ext ⟨a, b⟩
  by_cases ha : a ∈ Th <;> by_cases hb : b ∈ Th
  · have := Finset.ext_iff.1 h1 (a, b); rw [mem_inn, mem_inn] at this; tauto
  · have e := congrArg Prod.snd (congrFun h3 b)
    rw [rowf_out hb, rowf_out hb] at e
    have := Finset.ext_iff.1 e a; simp only [mem_filter] at this; tauto
  · have e := congrArg Prod.fst (congrFun h3 a)
    rw [rowf_out ha, rowf_out ha] at e
    have := Finset.ext_iff.1 e b; simp only [mem_filter] at this; tauto
  · have := Finset.ext_iff.1 h2 (a, b); rw [mem_inn, mem_inn, mem_compl, mem_compl] at this; tauto

/-- **Lemma 9, quasi-random case.** The number of admissible diagrams over one quasi-random base `S`. -/
theorem nine_QR {d k0 m μ : ℕ} {X D Y Th : Finset V} {t : V → ℤ} {S : Finset (V × V)}
    (hTh : Thᶜ = X ∪ (Y ∪ D)) (hB : Bal t Th m) (hQ : QR S t Th m) (hd : Thᶜ.card + 10 * m ≤ d)
    (hμ : ∀ i, (side t Th i).card ≤ μ) {σ x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1)
    (hσ : (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2 ≤ σ)
    (hlow : ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) ^ 2 ≤ 2 ^ μ * σ * (1 / 2) ^ (d - Thᶜ.card)) :
    ((univ.filter fun H => Adm d k0 X D Y t H ∧ inn H Th = S).card : ℝ) ≤
      2 ^ (Thᶜ.card * Thᶜ.card) * (12 * (Fintype.card V : ℝ)) ^ Thᶜ.card *
        ((2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - Thᶜ.card)) ^ (((X ∪ D).card + 2) / 3)) := by
  have hA : X ∪ D ⊆ Thᶜ := by
    rw [hTh]; exact union_subset subset_union_left (subset_union_right.trans subset_union_right)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - Thᶜ.card)) ^ (((X ∪ D).card + 2) / 3) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2).trans hσ
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  rw [← hR]
  obtain ⟨Is, hIs⟩ : ∃ Is : Finset (V → ℤ), Is = Fintype.piFinset fun v => if v ∈ Thᶜ then Icc (-1 : ℤ) 4 else {0} := ⟨_, rfl⟩
  obtain ⟨Ys, hYs⟩ : ∃ Ys : Finset (V → V), Ys = Fintype.piFinset fun v => if v ∈ Thᶜ then univ else {v} := ⟨_, rfl⟩
  have cI : Is.card = 6 ^ Thᶜ.card := by
    rw [hIs, Fintype.card_piFinset]
    have : ∀ v, (if v ∈ Thᶜ then Icc (-1 : ℤ) 4 else {0}).card = if v ∈ Thᶜ then 6 else 1 := fun v => by
      split_ifs <;> simp
    simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]
  have cY : Ys.card = Fintype.card V ^ Thᶜ.card := by
    rw [hYs, Fintype.card_piFinset]
    have : ∀ v, (if v ∈ Thᶜ then (univ : Finset V) else {v}).card = if v ∈ Thᶜ then Fintype.card V else 1 := fun v => by
      split_ifs <;> simp
    simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = (Thᶜ ×ˢ Thᶜ).powerset ×ˢ (Is ×ˢ ((X ∪ D).powerset ×ˢ Ys)) := ⟨_, rfl⟩
  have hsub : (univ.filter fun H => Adm d k0 X D Y t H ∧ inn H Th = S) ⊆ Q.biUnion fun q =>
      univ.filter fun H => inn H Th = S ∧ inn H Thᶜ = q.1 ∧ FamP t Th m d Thᶜ.card (X ∪ D) q.2.1 q.2.2.1 q.2.2.2 (rowf H Th) := by
    intro H hH
    obtain ⟨g1, g2⟩ := (mem_filter.1 hH).2
    obtain ⟨i, L, y, i1, i2, l1, y1, hF⟩ := adm_data g1 hTh hB (by rw [g2]; exact hQ) hd
    refine mem_biUnion.2 ⟨(inn H Thᶜ, (i, (L, y))), ?_, mem_filter.2 ⟨mem_univ _, g2, rfl, hF⟩⟩
    rw [hQd]
    refine mem_product.2 ⟨mem_powerset.2 fun ⟨a, b⟩ e => mem_product.2 (mem_inn.1 e).2, mem_product.2 ⟨?_,
      mem_product.2 ⟨mem_powerset.2 l1, ?_⟩⟩⟩
    · rw [hIs]; refine Fintype.mem_piFinset.2 fun v => ?_
      by_cases hv : v ∈ Th
      · simp [hv, i2 v hv]
      · simp only [mem_compl, hv, not_false_eq_true, if_true]; exact i1 v hv
    · rw [hYs]; refine Fintype.mem_piFinset.2 fun v => ?_
      by_cases hv : v ∈ Th
      · simp [hv, y1 v hv]
      · simp [hv]
  have hone : ∀ q ∈ Q, ((univ.filter fun H => inn H Th = S ∧ inn H Thᶜ = q.1 ∧
      FamP t Th m d Thᶜ.card (X ∪ D) q.2.1 q.2.2.1 q.2.2.2 (rowf H Th)).card : ℝ) ≤ R := by
    intro q hq
    rw [hQd] at hq
    have hL := mem_powerset.1 (mem_product.1 (mem_product.1 (mem_product.1 hq).2).2).1
    rw [hR]
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (t := univ.filter (FamP t Th m d Thᶜ.card (X ∪ D) q.2.1 q.2.2.1 q.2.2.2))
      (fun H => rowf H Th) (fun H hH => ?_) (fun H hH H' hH' e => ?_)))
      (rows_family (i := q.2.1) (y := q.2.2.2) hA hL hμ h0 h1 hσ hlow)
    · obtain ⟨-, -, -, g⟩ := mem_filter.1 (mem_coe.1 hH)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, g⟩)
    · obtain ⟨-, g1, g2, -⟩ := mem_filter.1 (mem_coe.1 hH)
      obtain ⟨-, g1', g2', -⟩ := mem_filter.1 (mem_coe.1 hH')
      exact rowf_inj (g1.trans g1'.symm) (g2.trans g2'.symm) e
  have hsum : ((univ.filter fun H => Adm d k0 X D Y t H ∧ inn H Th = S).card : ℝ) ≤ ∑ _q ∈ Q, R := by
    refine le_trans ?_ (sum_le_sum hone)
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hsum.trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hR0
  have c1 : Q.card ≤ 2 ^ (Thᶜ.card * Thᶜ.card) * (12 * Fintype.card V) ^ Thᶜ.card := by
    rw [hQd, card_product, card_product, card_product, card_powerset, card_product, card_powerset, cI, cY]
    have e1 : 2 ^ (X ∪ D).card ≤ 2 ^ Thᶜ.card := Nat.pow_le_pow_right (by norm_num) (card_le_card hA)
    calc _ ≤ 2 ^ (Thᶜ.card * Thᶜ.card) * (6 ^ Thᶜ.card * (2 ^ Thᶜ.card * Fintype.card V ^ Thᶜ.card)) := by gcongr
      _ = _ := by rw [mul_pow, show (12 : ℕ) = 6 * 2 by norm_num, mul_pow]; ring
  exact_mod_cast c1

end
end QGCW
#print axioms QGCW.adm_data
#print axioms QGCW.nine_QR
