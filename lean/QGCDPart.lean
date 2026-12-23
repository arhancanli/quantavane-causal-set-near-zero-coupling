import QGCDAtt

/-! # Range |b| <= 1/100, step 7a: one partner for each exceptional element (section 7, "Partners")

The index `ix` of `x` is determined by the edges at `X` alone (fewest non-standard neighbours in `Xᶜ`), so one partner per element is
enough: `|Yq| <= |X|` (the small-coupling proof used `8 |X|`). -/

namespace QGCD
open Finset Relation QGCW
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ix_ex (J : Finset (V × V)) (t : V → ℤ) (O : Finset V) (x : V) : ∃ i ∈ Icc (-1 : ℤ) 4, ∀ j ∈ Icc (-1 : ℤ) 4,
    (Ns J t O x i).card ≤ (Ns J t O x j).card :=
  exists_min_image _ (fun i => (Ns J t O x i).card) ⟨0, by decide⟩

/-- The index of `x` with respect to its neighbours in `O`. -/
def ix (J : Finset (V × V)) (t : V → ℤ) (O : Finset V) (x : V) : ℤ := (ix_ex J t O x).choose
theorem ix_mem (J : Finset (V × V)) (t : V → ℤ) (O : Finset V) (x : V) : -1 ≤ ix J t O x ∧ ix J t O x ≤ 4 :=
  mem_Icc.1 (ix_ex J t O x).choose_spec.1
theorem ix_min (J : Finset (V × V)) (t : V → ℤ) (O : Finset V) (x : V) {j : ℤ} (h1 : -1 ≤ j) (h2 : j ≤ 4) :
    (Ns J t O x (ix J t O x)).card ≤ (Ns J t O x j).card := (ix_ex J t O x).choose_spec.2 j (mem_Icc.2 ⟨h1, h2⟩)

/-- The levels `i` and `s y` are too far apart for a level map. -/
def Far (s : V → ℤ) (i : ℤ) (y : V) : Prop := s y + 4 ≤ i ∨ i + 4 ≤ s y

/-- Condition for the partner `y` of `x`. -/
def Qy (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) (x y : V) : Prop :=
  y ∈ (wit d k0 X t J x).2 ∧ (Far (wit d k0 X t J x).1 (ix J t Xᶜ x) y ∨
    ((∀ v ∈ (wit d k0 X t J x).2, ¬ Far (wit d k0 X t J x).1 (ix J t Xᶜ x) v) ∧
      Confl J (Function.update (wit d k0 X t J x).1 x (ix J t Xᶜ x)) x y))

/-- The partners outside `X`. -/
def Yq (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) : Finset V := (X.biUnion fun x => pick (Qy d k0 X t J x)) ∩ Xᶜ
theorem Yq_sub (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) : Yq d k0 X t J ⊆ Xᶜ := inter_subset_right
theorem Yq_empty (d k0 : ℕ) (t : V → ℤ) (J : Finset (V × V)) : Yq d k0 ∅ t J = ∅ := by simp [Yq]
theorem Yq_card (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) : (Yq d k0 X t J).card ≤ X.card := by
  refine (card_le_card inter_subset_left).trans ((card_biUnion_le_card_mul _ _ 1 fun x _ => pick_card _).trans (by omega))

theorem Ns_mono {H : Finset (V × V)} {t : V → ℤ} {Th O : Finset V} (h : Th ⊆ O) (x : V) (i : ℤ) : Ns H t Th x i ⊆ Ns H t O x i :=
  filter_subset_filter _ h

theorem Ns_touch {H : Finset (V × V)} {t : V → ℤ} {X O : Finset V} {x : V} (hx : x ∈ X) (i : ℤ) :
    Ns (touch H X) t O x i = Ns H t O x i :=
  filter_congr fun w _ => by rw [mem_touch, mem_touch]; tauto

/-- The index found in the base is the index `ix`. -/
theorem ix_eq {H : Finset (V × V)} (hD : IsDiag H) {t : V → ℤ} {X Th : Finset V} (hTh : Th ⊆ Xᶜ) {x : V} (hx : x ∈ X) {i : ℤ}
    (h1 : -1 ≤ i) (h2 : i ≤ 4) {M k : ℕ} (hM : (Ns H t Th x i).card ≤ M) (hk : Thᶜ.card ≤ k) (hN : 2 * M + k < (nb H x ∩ Th).card) :
    ix (touch H X) t Xᶜ x = i := by
  have a1 := ix_min (touch H X) t Xᶜ x h1 h2
  rw [Ns_touch hx, Ns_touch hx] at a1
  have a2 : (Ns H t Xᶜ x i).card ≤ (Ns H t Th x i).card + Thᶜ.card := (card_le_card fun w hw => by
    by_cases h : w ∈ Th
    · exact mem_union_left _ (mem_filter.2 ⟨h, (mem_filter.1 hw).2⟩)
    · exact mem_union_right _ (mem_compl.2 h)).trans (card_union_le _ _)
  have a3 := card_le_card (Ns_mono (H := H) (t := t) hTh x (ix (touch H X) t Xᶜ x))
  exact index_unique (s := t) (Th := Th) (v := x) hD (by omega)

set_option maxHeartbeats 2000000 in
/-- **Partners.** An element `x` of `X` has fewer than `d` neighbours, or an index `i` with at most `M` non-standard neighbours in the
base and: one outer level contains `d - k` elements, or there is a partner `y` whose `>= d - k` neighbours in the base are on the
side of `x` and are not standard neighbours of `x`. `D`: the number of neighbours in the base that gives an index. -/
theorem reasonD {d k0 m k M D : ℕ} {X Th : Finset V} {t : V → ℤ} {H : Finset (V × V)} (hD : IsDiag H)
    (hO : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) (h0 : psiJ d k0 X t (touch H X) ≠ 0)
    (hTh : Th ⊆ Xᶜ) (hB : Bal t Th m) (hQ : QR H t Th m)
    (hat : ∀ v, D ≤ (nb H v ∩ Th).card → ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ (Ns H t Th v i).card ≤ M)
    (hY : ∀ y ∈ Yq d k0 X t (touch H X), d ≤ (nb H y).card) (hk : Thᶜ.card ≤ k) (hd1 : D + k ≤ d) (hd2 : 2 * M + k < D)
    (hd3 : 2 * m + M ≤ D) {x : V} (hx : x ∈ X) : (nb H x).card < d ∨ ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ (Ns H t Th x i).card ≤ M ∧
      ((d ≤ (Lv t Th (i - 3)).card + k ∨ d ≤ (Lv t Th (i + 3)).card + k) ∨
        ∃ y ∈ X ∪ Yq d k0 X t (touch H X), y ≠ x ∧ d ≤ (nb H y ∩ Th).card + k ∧
          (∀ w ∈ nb H y ∩ Th, Odd (t w - i)) ∧ ∀ w ∈ nb H y ∩ Th, ¬ Std H t x i w) := by
  by_cases hlow : (nb H x).card < d
  · exact Or.inl hlow
  right
  rw [not_lt] at hlow
  have hm := hB.pos
  have hin : ∀ v, d ≤ (nb H v).card → d ≤ (nb H v ∩ Th).card + k := fun v h1 => by
    have h2 := card_sdiff_add_card_inter (nb H v) Th
    have h3 : (nb H v \ Th).card ≤ Thᶜ.card := card_le_card fun a ha => mem_compl.2 (Finset.mem_sdiff.1 ha).2
    omega
  have hxT := hin x hlow
  obtain ⟨i, hi1, hi2, hNS⟩ := hat x (by omega)
  have hix := ix_eq hD hTh hx hi1 hi2 hNS hk (by omega)
  refine ⟨i, hi1, hi2, hNS, ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = touch H X := ⟨_, rfl⟩
  rw [← hJ] at h0 hY hix ⊢
  have hJH : J ⊆ H := hJ ▸ touch_sub _ _
  have hJD : IsDiag J := hD.sub hJH
  have hW : Wit d k0 X t J x (wit d k0 X t J x) := Classical.epsilon_spec (exists_wit h0 hx)
  obtain ⟨s, hs⟩ : ∃ s, s = (wit d k0 X t J x).1 := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = (wit d k0 X t J x).2 := ⟨_, rfl⟩
  obtain ⟨hc, hxW, hWX, hst, -⟩ := id hW
  rw [← hs] at hc hst; rw [← hWd] at hc hxW hWX
  have hpick : (∃ y, Qy d k0 X t J x y) → ∃ y ∈ X ∪ Yq d k0 X t J, y ∈ W ∧ (Far s i y ∨ ((∀ v ∈ W, ¬ Far s i v) ∧
      Confl J (Function.update s x i) x y)) := fun h => by
    obtain ⟨y, hy, h3⟩ := pick_spec h
    refine ⟨y, ?_, ?_⟩
    · by_cases h : y ∈ X
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.2 ⟨mem_biUnion.2 ⟨x, hx, hy⟩, mem_compl.2 h⟩)
    · unfold Qy at h3; rwa [hix, ← hs, ← hWd] at h3
  have hOW : Xᶜ ⊆ W := sub_of_compl hWX
  have hTW : Th ⊆ W := hTh.trans hOW
  have hTX : ∀ {w}, w ∈ Th → w ∉ X := fun hw => mem_compl.1 (hTh hw)
  have hsT : ∀ {w}, w ∈ Th → s w = t w := fun hw => hst _ (hTX hw)
  have hstd : ∀ u v, (u, v) ∈ H → u ∈ W → v ∈ W → s v = s u + 1 := by
    intro u v e hu hv
    by_cases h : u ∈ X ∨ v ∈ X
    · exact hc.lay.std u v (hJ ▸ mem_touch.2 ⟨e, h⟩) hu hv
    · rw [not_or] at h; rw [hst u h.1, hst v h.2]; exact hO u v e h.1 h.2
  have hdeg : ∀ y ∈ X ∪ Yq d k0 X t J, y ∈ W → d ≤ (nb H y ∩ Th).card + k := by
    intro y hy hyW
    refine hin y ?_
    by_cases h : y ∈ X
    · have := hc.deg y hyW h; rwa [hJ, nb_touch h] at this
    · exact hY y ((mem_union.1 hy).resolve_left h)
  -- standard neighbours of `x`
  have hS : 2 * m ≤ (Th.filter fun w => Std H t x i w).card := by
    have h4 : (nb H x ∩ Th).card ≤ (Th.filter fun w => Std H t x i w).card + (Ns H t Th x i).card := by
      refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
      obtain ⟨h5, h6⟩ := mem_inter.1 ha
      rw [mem_nb] at h5
      unfold Ns
      rw [mem_union, mem_filter, mem_filter]; unfold Std
      by_cases h7 : t a = i + 1 <;> by_cases h8 : t a = i - 1 <;> tauto
    omega
  obtain ⟨m0, hm0⟩ := hc.lev
  by_cases hfar : ∃ v ∈ W, Far s i v
  · -- an element of `W` whose level is too far away
    left
    obtain ⟨v, hv, hvf⟩ := hfar
    obtain ⟨y, hy, hyW, hyf⟩ := hpick ⟨v, by rw [← hWd]; exact hv, Or.inl (by rw [hix, ← hs]; exact hvf)⟩
    have hyf := hyf.resolve_right fun h => h.1 v hv hvf
    obtain ⟨w0, hw0⟩ := card_pos.1 (lt_of_lt_of_le (by omega : 0 < 2 * m) hS)
    obtain ⟨w1, w2⟩ := mem_filter.1 hw0
    have w3 := hm0 w0 (hTW w1); rw [hsT w1] at w3
    have w4 : t w0 = i + 1 ∨ t w0 = i - 1 := w2.imp (fun h => h.2) fun h => h.2
    have y3 := hm0 y hyW
    have h1 := hdeg y hy hyW
    have lev : ∀ w ∈ nb H y ∩ Th, w ∈ Th ∧ (t w = s y + 1 ∨ t w = s y - 1) ∧ m0 ≤ t w ∧ t w ≤ m0 + 3 := fun w hw => by
      obtain ⟨g1, g2⟩ := mem_inter.1 hw
      have g3 := hm0 w (hTW g2); rw [hsT g2] at g3
      refine ⟨g2, ?_, g3⟩
      rcases mem_nb.1 g1 with e | e
      · have := hstd y w e hyW (hTW g2); rw [hsT g2] at this; exact Or.inl this
      · have := hstd w y e (hTW g2) hyW; rw [hsT g2] at this; exact Or.inr (by omega)
    rcases hyf with g | g
    · exact Or.inl (h1.trans (Nat.add_le_add_right (card_le_card fun w hw => by
        obtain ⟨g1, g2, g3⟩ := lev w hw
        exact mem_Lv.2 ⟨g1, by omega⟩) _))
    · exact Or.inr (h1.trans (Nat.add_le_add_right (card_le_card fun w hw => by
        obtain ⟨g1, g2, g3⟩ := lev w hw
        exact mem_Lv.2 ⟨g1, by omega⟩) _))
  · right
    push Not at hfar
    obtain ⟨c, hw, hc1, hc2⟩ : ∃ c : ℤ, (∀ v ∈ W, c ≤ s v ∧ s v ≤ c + 3) ∧ c ≤ i ∧ i ≤ c + 3 := by
      by_cases hne : W.Nonempty
      · obtain ⟨u, hu, hmin⟩ := exists_min_image W s hne
        have f1 : ∀ v ∈ W, i < s v + 4 ∧ s v < i + 4 := fun v hv => by
          have := hfar v hv; unfold Far at this; push Not at this; exact this
        refine ⟨min (s u) i, fun v hv => ?_, min_le_right _ _, ?_⟩
        · have g1 := hmin v hv; have g2 := f1 v hv; have g3 := hm0 v hv; have g4 := hm0 u hu
          rcases min_cases (s u) i with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
        · have g2 := f1 u hu
          rcases min_cases (s u) i with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
      · rw [not_nonempty_iff_eq_empty] at hne
        exact ⟨i, fun v hv => by rw [hne] at hv; exact absurd hv (notMem_empty v), le_rfl, by omega⟩
    have hdJ : d ≤ (nb J x).card := by rw [hJ, nb_touch hx]; exact hlow
    obtain ⟨y0, hy0, hcf0⟩ := partner hJD hW hdJ (by rw [← hs, ← hWd]; exact hw) ⟨hc1, hc2⟩
    obtain ⟨y, hy, hyW, hcf⟩ := hpick ⟨y0, hy0, Or.inr ⟨by rw [hix, ← hs, ← hWd]; exact hfar, by rw [hix]; exact hcf0⟩⟩
    have hcf := (hcf.resolve_left (hfar y hyW)).2
    have hyx : y ≠ x := fun h => hxW (h ▸ hyW)
    obtain ⟨r, hr⟩ : ∃ r : V → ℤ, r = fun v => Function.update s x i v - c := ⟨_, rfl⟩
    have r1 : r x = i - c := by rw [hr]; simp
    have r2 : ∀ v, v ≠ x → r v = s v - c := fun v hv => by rw [hr]; simp [hv]
    have r3 : ∀ v ∈ Th, r v = t v + -c := fun v hv => by
      rw [r2 v fun h => hxW (h ▸ hTW hv), hsT hv]; ring
    have r4 : ∀ v ∈ Th, 0 ≤ r v ∧ r v ≤ 3 := fun v hv => by
      have := hw v (hTW hv); rw [r3 v hv, ← hsT hv]; omega
    have hSx : ∀ w, w ∈ Th → Std H t x i w → w ∈ SN H r Th x := fun w h1 h => by
      rw [SN, mem_union, mem_Nu, mem_Nd, r1, r3 w h1]
      exact h.imp (fun h => ⟨⟨h1, by rw [h.2]; ring⟩, h.1⟩) fun h => ⟨⟨h1, by rw [h.2]; ring⟩, h.1⟩
    have hSy : ∀ w, w ∈ nb H y ∩ Th → w ∈ SN H r Th y := fun w hw => by
      obtain ⟨g1, g2⟩ := mem_inter.1 hw
      rw [SN, mem_union, mem_Nu, mem_Nd, r3 w g2, r2 y hyx, ← hsT g2]
      rcases mem_nb.1 g1 with e | e
      · exact Or.inl ⟨⟨g2, by have := hstd y w e hyW (hTW g2); omega⟩, e⟩
      · exact Or.inr ⟨⟨g2, by have := hstd w y e (hTW g2) hyW; omega⟩, e⟩
    have cx : 2 * m ≤ (SN H r Th x).card := hS.trans (card_le_card fun w hw => hSx w (mem_filter.1 hw).1 (mem_filter.1 hw).2)
    have cy : 2 * m ≤ (SN H r Th y).card := by
      have h1 := hdeg y hy hyW
      have h2 := card_le_card (fun w hw => hSy w hw : nb H y ∩ Th ⊆ SN H r Th y)
      omega
    have hcf' : Confl H r x y := by
      rw [hr]
      rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, p, q, e, h3, h4⟩ | ⟨h2, p, q, e, h3, h4⟩
      · exact Or.inl ⟨Rp_mono hJH h1, by (try dsimp only); omega⟩
      · exact Or.inr (Or.inl ⟨Rp_mono hJH h1, by (try dsimp only); omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by (try dsimp only); omega, p, q, hJH e, Rs_mono hJH h3, Rs_mono hJH h4⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by (try dsimp only); omega, p, q, hJH e, Rs_mono hJH h3, Rs_mono hJH h4⟩))
    obtain ⟨e1, e2⟩ := conflict6 hD (hQ.shift r3) (hB.shift r3 r4) (by omega) (by have := hw y hyW; rw [r2 y hyx]; omega) cx cy hcf'
    refine ⟨y, hy, hyx, hdeg y hy hyW, fun w hw => ?_, fun w hw hstdw =>
      disjoint_left.1 e2 (hSx w (mem_inter.1 hw).2 hstdw) (hSy w hw)⟩
    obtain ⟨g1, g2⟩ := mem_inter.1 hw
    rw [r1, r2 y hyx, Int.even_iff] at e1
    rw [Int.odd_iff, ← hsT g2]
    rcases mem_nb.1 g1 with e | e
    · have := hstd y w e hyW (hTW g2); omega
    · have := hstd w y e (hTW g2) hyW; omega

end
end QGCD
#print axioms QGCD.reasonD
