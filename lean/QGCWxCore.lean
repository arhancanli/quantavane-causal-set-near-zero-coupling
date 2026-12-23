import QGCWExp
import QGCFLayers
import QGCWxPair

/-! # Lemma 3, no core: the structure

Layers `L1, M, L3` with levels 1, 2, 3. Every non-standard edge and every conflict is a pair of elements of one side without a
common neighbour on the other side. A maximal set of disjoint such pairs meets all of them. If it is small and few
elements have small degree, its complement carries a core. -/

namespace QGCW
open Finset Relation QGCF
open scoped Classical
noncomputable section

/-- A maximal set of disjoint `F`-pairs in `S`; its elements meet every `F`-pair. -/
theorem matching {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (F : V → V → Prop) (L : ℕ)
    (hL : ¬ ∃ (Ys : Finset V) (g : V → V), L ≤ Ys.card ∧ (Ys ⊆ S ∧ (∀ u ∈ Ys, g u ∈ S ∧ g u ∉ Ys) ∧
      Set.InjOn g (Ys : Set V)) ∧ ∀ u ∈ Ys, F u (g u)) :
    ∃ C : Finset V, C.card ≤ 2 * L ∧ ∀ u ∈ S, ∀ v ∈ S, u ∉ C → v ∉ C → u ≠ v → ¬ F u v := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Finset V × (V → V)), T = univ.filter fun q => (q.1 ⊆ S ∧
    (∀ u ∈ q.1, q.2 u ∈ S ∧ q.2 u ∉ q.1) ∧ Set.InjOn q.2 (q.1 : Set V)) ∧ ∀ u ∈ q.1, F u (q.2 u) := ⟨_, rfl⟩
  have hTm : ∀ (Ys : Finset V) (g : V → V), (Ys, g) ∈ T ↔ (Ys ⊆ S ∧ (∀ u ∈ Ys, g u ∈ S ∧ g u ∉ Ys) ∧
      Set.InjOn g (Ys : Set V)) ∧ ∀ u ∈ Ys, F u (g u) := by
    intro Ys g; rw [hT, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨Ys, g⟩, hm, hmax⟩ := exists_max_image T (fun q => q.1.card)
    ⟨(∅, id), (hTm ∅ id).2 ⟨⟨empty_subset _, by simp, by simp⟩, by simp⟩⟩
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (hTm Ys g).1 hm
  have hlt : Ys.card < L := by
    by_contra hc
    exact hL ⟨Ys, g, not_lt.1 hc, ⟨h1, h2, h3⟩, h4⟩
  refine ⟨Ys ∪ Ys.image g, ?_, fun u hu v hv huC hvC huv hF => ?_⟩
  · have := card_union_le Ys (Ys.image g)
    have := card_image_le (s := Ys) (f := g)
    omega
  · rw [mem_union, not_or] at huC hvC
    have hu1 : ∀ x ∈ Ys, x ≠ u := fun x hx e => huC.1 (e ▸ hx)
    have hu2 : ∀ x ∈ Ys, g x ≠ u := fun x hx e => huC.2 (mem_image.2 ⟨x, hx, e⟩)
    have hv2 : ∀ x ∈ Ys, g x ≠ v := fun x hx e => hvC.2 (mem_image.2 ⟨x, hx, e⟩)
    have hk : (insert u Ys, Function.update g u v) ∈ T := by
      refine (hTm _ _).2 ⟨⟨insert_subset hu h1, fun x hx => ?_, fun x hx y hy e => ?_⟩, fun x hx => ?_⟩
      · rcases mem_insert.1 hx with rfl | hx
        · rw [Function.update_self, mem_insert, not_or]
          exact ⟨hv, huv.symm, hvC.1⟩
        · rw [Function.update_of_ne (hu1 x hx), mem_insert, not_or]
          exact ⟨(h2 x hx).1, hu2 x hx, (h2 x hx).2⟩
      · rcases mem_insert.1 (mem_coe.1 hx) with hx | hx <;> rcases mem_insert.1 (mem_coe.1 hy) with hy | hy
        · rw [hx, hy]
        · rw [hx, Function.update_self, Function.update_of_ne (hu1 y hy)] at e
          exact absurd e.symm (hv2 y hy)
        · rw [hy, Function.update_self, Function.update_of_ne (hu1 x hx)] at e
          exact absurd e (hv2 x hx)
        · rw [Function.update_of_ne (hu1 x hx), Function.update_of_ne (hu1 y hy)] at e
          exact h3 (mem_coe.2 hx) (mem_coe.2 hy) e
      · rcases mem_insert.1 hx with rfl | hx
        · rw [Function.update_self]; exact hF
        · rw [Function.update_of_ne (hu1 x hx)]; exact h4 x hx
    have h5 : (insert u Ys).card ≤ Ys.card := hmax _ hk
    rw [card_insert_of_notMem huC.1] at h5
    omega

variable {n : ℕ}

theorem ed_adj {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {r : Rel n} {u w : Fin n} (h : ed σ u w ∈ Rout A r) :
    (u, w) ∈ links r ∨ (w, u) ∈ links r := by
  unfold ed at h
  split_ifs at h
  · exact Or.inl (mem_Rout.1 h).1
  · exact Or.inr (mem_Rout.1 h).1

/-- Same level: a common neighbour on another level gives a bypass. -/
theorem no_common_eq {r : Rel n} {s : Fin n → ℤ} {u v w : Fin n}
    (hm : ∀ a b, (a, b) ∈ r → a ∈ ({u, v, w} : Finset (Fin n)) → b ∈ ({u, v, w} : Finset (Fin n)) → s a ≤ s b)
    (h : (u, v) ∈ r) (hs : s u = s v) (hw : s w ≠ s u) :
    ¬ (((u, w) ∈ links r ∨ (w, u) ∈ links r) ∧ ((v, w) ∈ links r ∨ (w, v) ∈ links r)) := by
  have hu : u ∈ ({u, v, w} : Finset (Fin n)) := by simp
  have hv : v ∈ ({u, v, w} : Finset (Fin n)) := by simp
  have hw' : w ∈ ({u, v, w} : Finset (Fin n)) := by simp
  rintro ⟨h1 | h1, h2 | h2⟩
  · exact (mem_links.1 h1).2 v ⟨h, (mem_links.1 h2).1⟩
  · have a := hm u w (mem_links.1 h1).1 hu hw'
    have b := hm w v (mem_links.1 h2).1 hw' hv
    omega
  · have a := hm w u (mem_links.1 h1).1 hw' hu
    have b := hm v w (mem_links.1 h2).1 hv hw'
    omega
  · exact (mem_links.1 h2).2 u ⟨(mem_links.1 h1).1, h⟩

/-- **Structure for (iii), (iv).** -/
theorem core_of_layers {K : ℕ} {σ : Equiv.Perm (Fin n)} {A L1 M L3 : Finset (Fin n)} (hL : Layers K σ A L1 M L3)
    {r : Rel n} (hr : IsOrd r) (hσ : LinExt σ r) {L d k0 : ℕ}
    (hP1 : ¬ BadP σ M (L1 ∪ L3) L (Rout A r)) (hP2 : ¬ BadP σ (L1 ∪ L3) M L (Rout A r))
    (hL1 : ¬ BadL σ M (L1 ∪ L3) L (Rout A r)) (hL2 : ¬ BadL σ (L1 ∪ L3) M L (Rout A r))
    (hd1 : 4 * d ≤ (L1 ∪ L3).card) (hd2 : 4 * d ≤ M.card) (hk : (L1 ∪ M ∪ L3)ᶜ.card + 6 * L ≤ k0) :
    ∃ s W, Core d k0 (links r) s W := by
  have f1 : ∀ a ∈ L1, ∀ b ∈ M, σ a < σ b := fun a ha b hb => (mem_cross.1 (hL.h1M (mem_product.2 ⟨ha, hb⟩))).1
  have f2 : ∀ a ∈ M, ∀ b ∈ L3, σ a < σ b := fun a ha b hb => (mem_cross.1 (hL.hM3 (mem_product.2 ⟨ha, hb⟩))).1
  have f3 := hL.h13
  obtain ⟨s, hs⟩ : ∃ s : Fin n → ℤ, s = fun v => if v ∈ L1 then 1 else if v ∈ M then 2 else 3 := ⟨_, rfl⟩
  have s1 : ∀ v ∈ L1, s v = 1 := fun v hv => by rw [hs]; simp [hv]
  have s2 : ∀ v ∈ M, s v = 2 := fun v hv => by
    have : v ∉ L1 := fun k => lt_irrefl _ (f1 v k v hv)
    rw [hs]; simp [hv, this]
  have s3 : ∀ v ∈ L3, s v = 3 := fun v hv => by
    have k1 : v ∉ L1 := fun k => lt_irrefl _ (f3 v k v hv)
    have k2 : v ∉ M := fun k => lt_irrefl _ (f2 v k v hv)
    rw [hs]; simp [k1, k2]
  obtain ⟨W0, hW0⟩ : ∃ W0, W0 = L1 ∪ M ∪ L3 := ⟨_, rfl⟩
  have tab : ∀ v ∈ W0, (v ∈ L1 ∧ s v = 1) ∨ (v ∈ M ∧ s v = 2) ∨ (v ∈ L3 ∧ s v = 3) := fun v hv => by
    rw [hW0, mem_union, mem_union] at hv
    rcases hv with (h | h) | h
    · exact Or.inl ⟨h, s1 v h⟩
    · exact Or.inr (Or.inl ⟨h, s2 v h⟩)
    · exact Or.inr (Or.inr ⟨h, s3 v h⟩)
  have i1 : L1 ⊆ W0 := by rw [hW0]; exact subset_union_left.trans subset_union_left
  have i2 : M ⊆ W0 := by rw [hW0]; exact subset_union_right.trans subset_union_left
  have i3 : L3 ⊆ W0 := by rw [hW0]; exact subset_union_right
  have i13 : L1 ∪ L3 ⊆ W0 := union_subset i1 i3
  have mono : ∀ a b, (a, b) ∈ r → a ∈ W0 → b ∈ W0 → s a ≤ s b := by
    intro a b hab ha hb
    have h0 := hσ a b hab
    rcases tab a ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases tab b hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first
      | omega
      | exact absurd h0 (lt_asymm (f1 b b1 a a1))
      | exact absurd h0 (lt_asymm (f2 b b1 a a1))
      | exact absurd h0 (lt_asymm (f3 b b1 a a1))
  have s13 : ∀ v ∈ L1 ∪ L3, s v = 1 ∨ s v = 3 := fun v hv =>
    (mem_union.1 hv).elim (fun h => Or.inl (s1 v h)) fun h => Or.inr (s3 v h)
  -- the pairs without a common neighbour
  obtain ⟨C1, c1, m1⟩ := matching M (fun u v => ∀ w ∈ L1 ∪ L3, ¬ (ed σ u w ∈ Rout A r ∧ ed σ v w ∈ Rout A r)) L hP1
  obtain ⟨C2, c2, m2⟩ := matching (L1 ∪ L3) (fun u v => ∀ w ∈ M, ¬ (ed σ u w ∈ Rout A r ∧ ed σ v w ∈ Rout A r)) L hP2
  -- the elements of small degree
  have low : ∀ S O : Finset (Fin n), ¬ BadL σ S O L (Rout A r) → 4 * d ≤ O.card →
      (S.filter fun u => (nb (links r) u).card < d).card ≤ L := by
    intro S O hb hO
    by_contra hc
    refine hb ⟨_, (not_le.1 hc).le, filter_subset _ _, fun u hu => ?_⟩
    have h1 := (mem_filter.1 hu).2
    have h2 : (O.filter fun w => ed σ u w ∈ Rout A r).card ≤ (nb (links r) u).card :=
      card_le_card fun w hw => mem_nb.2 (ed_adj (mem_filter.1 hw).2)
    omega
  have l1 := low M (L1 ∪ L3) hL1 hd1
  have l2 := low (L1 ∪ L3) M hL2 hd2
  generalize hD1 : (M.filter fun u => (nb (links r) u).card < d) = D1 at l1
  generalize hD2 : ((L1 ∪ L3).filter fun u => (nb (links r) u).card < d) = D2 at l2
  obtain ⟨X, hX⟩ : ∃ X, X = W0ᶜ ∪ (C1 ∪ (C2 ∪ (D1 ∪ D2))) := ⟨_, rfl⟩
  have hXc : X.card ≤ k0 := by
    have e1 := card_union_le W0ᶜ (C1 ∪ (C2 ∪ (D1 ∪ D2)))
    have e2 := card_union_le C1 (C2 ∪ (D1 ∪ D2))
    have e3 := card_union_le C2 (D1 ∪ D2)
    have e4 := card_union_le D1 D2
    rw [← hW0] at hk
    rw [hX]; omega
  have hW : ∀ v ∈ Xᶜ, v ∈ W0 ∧ v ∉ C1 ∧ v ∉ C2 ∧ v ∉ D1 ∧ v ∉ D2 := by
    intro v hv
    have h1 := mem_compl.1 hv
    rw [hX, mem_union, mem_union, mem_union, mem_union, mem_compl] at h1
    tauto
  -- two elements of one level
  have K1 : ∀ u ∈ Xᶜ, ∀ v ∈ Xᶜ, (u, v) ∈ r → s u = s v → False := by
    intro u hu v hv huv e
    obtain ⟨u0, u1, u2, -, -⟩ := hW u hu
    obtain ⟨v0, v1, v2, -, -⟩ := hW v hv
    have hne : u ≠ v := fun k => hr.1 v (by rw [k] at huv; exact huv)
    have hcom : ∀ w ∈ W0, s w ≠ s u → ¬ (ed σ u w ∈ Rout A r ∧ ed σ v w ∈ Rout A r) := by
      intro w hw hsw ⟨k1, k2⟩
      refine no_common_eq (s := s) (fun a b hab ha hb => mono a b hab ?_ ?_) huv e hsw ⟨ed_adj k1, ed_adj k2⟩
      · simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      · simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> assumption
    rcases tab u u0 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases tab v v0 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      try (exfalso; omega)
    · exact m2 u (mem_union_left _ a1) v (mem_union_left _ b1) u2 v2 hne fun w hw =>
        hcom w (i2 hw) (by have := s2 w hw; omega)
    · exact m1 u a1 v b1 u1 v1 hne fun w hw => hcom w (i13 hw) (by have := s13 w hw; omega)
    · exact m2 u (mem_union_right _ a1) v (mem_union_right _ b1) u2 v2 hne fun w hw =>
        hcom w (i2 hw) (by have := s2 w hw; omega)
  -- levels 1 and 3 below and above the ends of an edge
  have K2 : ∀ u ∈ Xᶜ, ∀ v ∈ Xᶜ, s u + 2 ≤ s v → ∀ p q, (p, q) ∈ links r → (p = u ∨ (p, u) ∈ r) → (v = q ∨ (v, q) ∈ r) →
      False := by
    intro u hu v hv e p q hpq hp hq
    obtain ⟨u0, u1, u2, -, -⟩ := hW u hu
    obtain ⟨v0, v1, v2, -, -⟩ := hW v hv
    have hu1 : u ∈ L1 ∧ s u = 1 := by
      rcases tab u u0 with h | h | h <;> rcases tab v v0 with k | k | k <;> first | exact h | (exfalso; omega)
    have hv3 : v ∈ L3 ∧ s v = 3 := by
      rcases tab u u0 with h | h | h <;> rcases tab v v0 with k | k | k <;> first | exact k | (exfalso; omega)
    have hne : u ≠ v := fun k => by rw [k] at e; omega
    refine m2 u (mem_union_left _ hu1.1) v (mem_union_right _ hv3.1) u2 v2 hne fun w hw ⟨k1, k2⟩ => ?_
    have hw2 := s2 w hw
    have g1 : (u, w) ∈ r := by
      rcases ed_adj k1 with h | h
      · exact (mem_links.1 h).1
      · have := mono w u (mem_links.1 h).1 (i2 hw) u0; omega
    have g2 : (w, v) ∈ r := by
      rcases ed_adj k2 with h | h
      · have := mono v w (mem_links.1 h).1 v0 (i2 hw); omega
      · exact (mem_links.1 h).1
    refine (mem_links.1 hpq).2 w ⟨?_, ?_⟩
    · rcases hp with rfl | hp
      · exact g1
      · exact hr.2 _ _ _ hp g1
    · rcases hq with rfl | hq
      · exact g2
      · exact hr.2 _ _ _ g2 hq
  have hsub : touch (links r) Xᶜᶜ ⊆ links r := touch_sub _ _
  refine ⟨s, Xᶜ, by rw [compl_compl]; exact hXc, ⟨1, fun v hv => ?_⟩, fun u hu => ?_, fun u v huv hu hv => ?_,
    fun x hx y hy hxy => ?_, fun x hx y hy p q hpq hp hq => ?_⟩
  · rcases tab v (hW v hv).1 with h | h | h <;> omega
  · obtain ⟨u0, -, -, u3, u4⟩ := hW u hu
    by_contra hc
    rcases tab u u0 with h | h | h
    · exact u4 (by rw [← hD2]; exact mem_filter.2 ⟨mem_union_left _ h.1, not_le.1 hc⟩)
    · exact u3 (by rw [← hD1]; exact mem_filter.2 ⟨h.1, not_le.1 hc⟩)
    · exact u4 (by rw [← hD2]; exact mem_filter.2 ⟨mem_union_right _ h.1, not_le.1 hc⟩)
  · have h1 := (mem_links.1 huv).1
    have h2 := mono u v h1 (hW u hu).1 (hW v hv).1
    by_contra hc
    by_cases h3 : s u = s v
    · exact K1 u hu v hv h1 h3
    · exact K2 u hu v hv (by omega) u v huv (Or.inl rfl) (Or.inl rfl)
  · have h1 := Rp_links hr (Rp_mono hsub hxy)
    exact lt_of_le_of_ne (mono x y h1 (hW x hx).1 (hW y hy).1) fun e => K1 x hx y hy h1 e
  · by_contra hc
    refine K2 x hx y hy (not_lt.1 hc) p q (hsub hpq) ?_ ?_
    · exact (Rs_cases hp).imp id fun k => Rp_links hr (Rp_mono hsub k)
    · exact (Rs_cases hq).imp id fun k => Rp_links hr (Rp_mono hsub k)

end
end QGCW
#print axioms QGCW.core_of_layers
