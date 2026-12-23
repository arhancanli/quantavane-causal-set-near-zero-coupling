import QGCWLow
import QGCWStruct

/-! # Partners, and the reason why an element is exceptional

`Yp X t J`: the set of partners (at most `8 |X|` elements of `[n] \ X`, read off from `J`). `reason`: every `x ∈ X` with
nonzero coefficient has few neighbours, or its standard neighbours avoid a set of `d - k` elements of the same side which is
a level of `Th` or the neighbourhood of another element of `X ∪ Yp`. This is the input of Lemma 9. -/

namespace QGCW
open Finset Relation
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conflict between two elements, types (I) and (II) in both orders. -/
def Confl (H : Finset (V × V)) (s : V → ℤ) (x y : V) : Prop :=
  (Rp H x y ∧ s y ≤ s x) ∨ (Rp H y x ∧ s x ≤ s y) ∨
  (s x + 2 ≤ s y ∧ ∃ p q, (p, q) ∈ H ∧ Rs H p x ∧ Rs H y q) ∨
  (s y + 2 ≤ s x ∧ ∃ p q, (p, q) ∈ H ∧ Rs H p y ∧ Rs H x q)

/-- A core of `J` without `x`, equal to `t` outside `X`, which cannot be enlarged by `x`. -/
def Wit (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) (x : V) (p : (V → ℤ) × Finset V) : Prop :=
  JCore d k0 X J p.1 p.2 ∧ x ∉ p.2 ∧ p.2ᶜ ⊆ X ∧ (∀ v, v ∉ X → p.1 v = t v) ∧
    ∀ i, ¬ JCore d k0 X J (Function.update p.1 x i) (insert x p.2)

theorem JCore.shift {d k0 : ℕ} {X : Finset V} {J : Finset (V × V)} {s s' : V → ℤ} {W : Finset V} (c : ℤ)
    (h : JCore d k0 X J s W) (hs : ∀ v ∈ W, s' v = s v + c) : JCore d k0 X J s' W := by
  obtain ⟨m, hm⟩ := h.lev
  refine ⟨h.size, ⟨m + c, fun v hv => by have := hm v hv; rw [hs v hv]; omega⟩, h.deg, ⟨fun u v e hu hv => ?_, ?_⟩⟩
  · rw [hs u hu, hs v hv, h.lay.std u v e hu hv]; ring
  · exact noConf_eqv ⟨-c, fun v hv => by rw [hs v hv]; ring⟩ h.lay.conf

theorem exists_wit {d k0 : ℕ} {X : Finset V} {t : V → ℤ} {J : Finset (V × V)} (h : psiJ d k0 X t J ≠ 0) {x : V}
    (hx : x ∈ X) : ∃ p, Wit d k0 X t J x p := by
  obtain ⟨U, hU, ⟨s, W, hc, hW, ⟨c, he⟩⟩, hn⟩ := alt_ne
    (fun U U' hs ⟨s, W, hc, hW, he⟩ => ⟨s, W, hc, hW.trans hs, he⟩) h hx
  have hWU : ∀ a, a ∉ W → a ≠ x → a ∈ U := fun a ha hne =>
    (mem_insert.1 (hW (mem_compl.2 ha))).resolve_left hne
  refine ⟨(fun v => s v - c, W), hc.shift (-c) fun v _ => by ring, fun hxW => hn ⟨s, W, hc, fun a ha => ?_, c, he⟩,
    hW.trans (insert_subset hx (hU.trans (erase_subset _ _))), fun v hv => by
      show s v - c = t v
      rw [he v (mem_compl.2 hv)]; ring, fun i hi => hn ⟨_, _, hi, fun a ha => ?_, 0, fun v hv => ?_⟩⟩
  · exact hWU a (mem_compl.1 ha) fun h1 => mem_compl.1 ha (h1 ▸ hxW)
  · have h1 := mem_compl.1 ha
    rw [mem_insert, not_or] at h1
    exact hWU a h1.2 h1.1
  · have hvx : v ≠ x := fun h1 => mem_compl.1 hv (h1 ▸ hx)
    rw [Function.update_of_ne hvx]
    show s v - c = t v + 0
    rw [he v hv]; ring

/-- If `x` has enough neighbours and a possible level `i`, it has a partner. -/
theorem partner {d k0 : ℕ} {X : Finset V} {t : V → ℤ} {J : Finset (V × V)} (hJ : IsDiag J) {x : V}
    {p : (V → ℤ) × Finset V} (h : Wit d k0 X t J x p) (hd : d ≤ (nb J x).card) {i m : ℤ}
    (hw : ∀ v ∈ p.2, m ≤ p.1 v ∧ p.1 v ≤ m + 3) (hi : m ≤ i ∧ i ≤ m + 3) :
    ∃ y ∈ p.2, Confl J (Function.update p.1 x i) x y := by
  obtain ⟨s, W⟩ := p
  obtain ⟨hc, hxW, hWX, -, hmax⟩ := h
  simp only at hc hxW hWX hmax hw ⊢
  obtain ⟨s', hs'⟩ : ∃ s', s' = Function.update s x i := ⟨_, rfl⟩
  have e0 : s' x = i := by rw [hs']; exact Function.update_self ..
  have e1 : ∀ v ∈ W, s' v = s v := fun v hv => by
    rw [hs']; exact Function.update_of_ne (fun h => hxW (by rw [← h]; exact hv)) ..
  have hsub : touch J (insert x W)ᶜ ⊆ touch J Wᶜ := fun ⟨a, b⟩ h => by
    rw [mem_touch, mem_compl, mem_compl, mem_insert, mem_insert] at h
    rw [mem_touch, mem_compl, mem_compl]; tauto
  by_contra hcon
  have hno : ∀ y ∈ W, ¬ Confl J s' x y := fun y hy h => hcon ⟨y, hy, by rw [← hs']; exact h⟩
  refine hmax i ?_
  rw [← hs']
  refine ⟨(card_le_card (compl_subset_compl.2 (subset_insert _ _))).trans hc.size, ⟨m, fun v hv => ?_⟩,
    fun u hu hux => ?_, ⟨fun u v e hu hv => ?_, fun a ha b hb r => ?_, fun a ha b hb p q e r1 r2 => ?_⟩⟩
  · rcases mem_insert.1 hv with rfl | hv
    · rw [e0]; exact hi
    · rw [e1 v hv]; exact hw v hv
  · rcases mem_insert.1 hu with rfl | hu
    · exact hd
    · exact hc.deg u hu hux
  · rcases mem_insert.1 hu with rfl | hu' <;> rcases mem_insert.1 hv with rfl | hv'
    · exact absurd (TransGen.single e) (hJ.1 _)
    · by_contra hne
      rcases lt_or_ge (s' v) (s' u + 1) with h1 | h1
      · exact hno v hv' (Or.inl ⟨.single e, by omega⟩)
      · exact hno v hv' (Or.inr (Or.inr (Or.inl ⟨by omega, u, v, e, .refl, .refl⟩)))
    · by_contra hne
      rcases lt_or_ge (s' v) (s' u + 1) with h1 | h1
      · exact hno u hu' (Or.inr (Or.inl ⟨.single e, by omega⟩))
      · exact hno u hu' (Or.inr (Or.inr (Or.inr ⟨by omega, u, v, e, .refl, .refl⟩)))
    · rw [e1 u hu', e1 v hv']; exact hc.lay.std u v e hu' hv'
  · have r' := Rp_mono (touch_sub _ _) r
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact absurd r' (hJ.1 _)
    · by_contra hne; exact hno b hb' (Or.inl ⟨r', by omega⟩)
    · by_contra hne; exact hno a ha' (Or.inr (Or.inl ⟨r', by omega⟩))
    · rw [e1 a ha', e1 b hb']; exact hc.lay.conf.1 a ha' b hb' (Rp_mono hsub r)
  · have r1' := Rs_mono (touch_sub _ _) r1
    have r2' := Rs_mono (touch_sub _ _) r2
    have e' := touch_sub _ _ e
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · omega
    · by_contra hne; exact hno b hb' (Or.inr (Or.inr (Or.inl ⟨by omega, p, q, e', r1', r2'⟩)))
    · by_contra hne; exact hno a ha' (Or.inr (Or.inr (Or.inr ⟨by omega, p, q, e', r1', r2'⟩)))
    · rw [e1 a ha', e1 b hb']; exact hc.lay.conf.2 a ha' b hb' p q (hsub e) (Rs_mono hsub r1) (Rs_mono hsub r2)

/-! ## The set of partners -/

/-- One chosen element with property `P`, or nothing. -/
def pick (P : V → Prop) : Finset V := if h : ∃ y, P y then {h.choose} else ∅

theorem pick_card (P : V → Prop) : (pick P).card ≤ 1 := by unfold pick; split_ifs <;> simp

theorem pick_spec {P : V → Prop} (h : ∃ y, P y) : ∃ y ∈ pick P, P y := by
  unfold pick; rw [dif_pos h]; exact ⟨_, mem_singleton_self _, h.choose_spec⟩

/-- The chosen core for `x`. -/
def wit (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) (x : V) : (V → ℤ) × Finset V :=
  Classical.epsilon (Wit d k0 X t J x)

/-- The chosen elements for `x`: partners for the levels `-1..4`, an element of lowest and one of highest level. -/
def Yx (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) (x : V) : Finset V :=
  ((Icc (-1 : ℤ) 4).biUnion fun i => pick fun y => y ∈ (wit d k0 X t J x).2 ∧
      Confl J (Function.update (wit d k0 X t J x).1 x i) x y) ∪
    (pick (fun u => u ∈ (wit d k0 X t J x).2 ∧ ∀ v ∈ (wit d k0 X t J x).2, (wit d k0 X t J x).1 u ≤ (wit d k0 X t J x).1 v) ∪
      pick (fun u => u ∈ (wit d k0 X t J x).2 ∧ ∀ v ∈ (wit d k0 X t J x).2, (wit d k0 X t J x).1 v ≤ (wit d k0 X t J x).1 u))

def Yp (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) : Finset V := (X.biUnion (Yx d k0 X t J)) ∩ Xᶜ

theorem Yp_sub (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) : Yp d k0 X t J ⊆ Xᶜ := inter_subset_right
theorem Yp_empty (d k0 : ℕ) (t : V → ℤ) (J : Finset (V × V)) : Yp d k0 ∅ t J = ∅ := by simp [Yp]

theorem Yp_card (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) : (Yp d k0 X t J).card ≤ 8 * X.card := by
  refine (card_le_card inter_subset_left).trans ((card_biUnion_le_card_mul _ _ 8 fun x _ => ?_).trans (by rw [mul_comm]))
  unfold Yx
  refine (card_union_le _ _).trans ?_
  have h1 := card_biUnion_le_card_mul (Icc (-1 : ℤ) 4) (fun i => pick fun y => y ∈ (wit d k0 X t J x).2 ∧
      Confl J (Function.update (wit d k0 X t J x).1 x i) x y) 1 fun i _ => pick_card _
  rw [Int.card_Icc] at h1
  have h2 := card_union_le (pick (fun u => u ∈ (wit d k0 X t J x).2 ∧ ∀ v ∈ (wit d k0 X t J x).2, (wit d k0 X t J x).1 u ≤ (wit d k0 X t J x).1 v))
      (pick (fun u => u ∈ (wit d k0 X t J x).2 ∧ ∀ v ∈ (wit d k0 X t J x).2, (wit d k0 X t J x).1 v ≤ (wit d k0 X t J x).1 u))
  have h3 := pick_card (fun u => u ∈ (wit d k0 X t J x).2 ∧ ∀ v ∈ (wit d k0 X t J x).2, (wit d k0 X t J x).1 u ≤ (wit d k0 X t J x).1 v)
  have h4 := pick_card (fun u => u ∈ (wit d k0 X t J x).2 ∧ ∀ v ∈ (wit d k0 X t J x).2, (wit d k0 X t J x).1 v ≤ (wit d k0 X t J x).1 u)
  norm_num at h1
  omega

/-! ## Numbering of the levels -/

theorem Lv_shift {s s' : V → ℤ} {Th : Finset V} {c : ℤ} (h : ∀ v ∈ Th, s' v = s v + c) (l : ℤ) :
    Lv s' Th l = Lv s Th (l - c) := by
  ext v; rw [mem_Lv, mem_Lv]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by have := h v h1; omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by have := h v h1; omega⟩

theorem QR.shift {H : Finset (V × V)} {s s' : V → ℤ} {Th : Finset V} {m : ℕ} {c : ℤ} (hQ : QR H s Th m)
    (h : ∀ v ∈ Th, s' v = s v + c) : QR H s' Th m := by
  intro l A hA B hB
  rw [Lv_shift h] at hA hB
  exact hQ (l - c) A hA B (by rwa [show l + 1 - c = l - c + 1 by ring] at hB)

theorem Bal.shift {s s' : V → ℤ} {Th : Finset V} {m : ℕ} {c : ℤ} (hB : Bal s Th m) (h : ∀ v ∈ Th, s' v = s v + c)
    (hr : ∀ v ∈ Th, 0 ≤ s' v ∧ s' v ≤ 3) : Bal s' Th m := by
  have hm := hB.pos
  have z1 : ∀ l : ℤ, (l < 0 ∨ 3 < l ∨ l + c < 0 ∨ 3 < l + c) → (Lv s Th l).card = 0 := by
    intro l hl
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨h1, h2⟩ := mem_Lv.1 hv
    have h3 := hB.rng v h1; have h4 := hr v h1; have h5 := h v h1
    omega
  have e := hB.even; have o := hB.odd; have en := hB.ends
  have hc : -3 ≤ c ∧ c ≤ 3 := by
    have : (Lv s Th 0).card ≠ 0 ∨ (Lv s Th 2).card ≠ 0 := by omega
    rcases this with h1 | h1
    · obtain ⟨v, hv⟩ := card_pos.1 (Nat.pos_of_ne_zero h1)
      obtain ⟨h2, h3⟩ := mem_Lv.1 hv
      have := hr v h2; have := h v h2; omega
    · obtain ⟨v, hv⟩ := card_pos.1 (Nat.pos_of_ne_zero h1)
      obtain ⟨h2, h3⟩ := mem_Lv.1 hv
      have := hr v h2; have := h v h2; omega
  have hmm : 0 < m * m := Nat.mul_pos hm hm
  obtain ⟨c1, c2⟩ := hc
  refine ⟨hr, ?_, ?_, ?_⟩ <;> simp only [Lv_shift h] <;> interval_cases c
  all_goals
    have a0 := z1 0; have a1 := z1 1; have a2 := z1 2; have a3 := z1 3
    norm_num at a0 a1 a2 a3 ⊢
    first
      | omega
      | (simp only [z1 (-1) (by norm_num), z1 (-2) (by norm_num), z1 (-3) (by norm_num), z1 4 (by norm_num),
          z1 5 (by norm_num), z1 6 (by norm_num), a0, a1, a2, a3] at *; norm_num at *; first | omega | simp_all)
      | simp_all

/-! ## The reason for an exceptional element -/

/-- `w` is a neighbour of `x` of the right level for `x` at level `i`. -/
def Std (H : Finset (V × V)) (t : V → ℤ) (x : V) (i : ℤ) (w : V) : Prop :=
  ((x, w) ∈ H ∧ t w = i + 1) ∨ ((w, x) ∈ H ∧ t w = i - 1)

set_option maxHeartbeats 2000000 in
theorem reason {d k0 m k : ℕ} {X Th : Finset V} {t : V → ℤ} {H : Finset (V × V)} (hD : IsDiag H)
    (hO : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) (h0 : psiJ d k0 X t (touch H X) ≠ 0)
    (hTh : Th ⊆ Xᶜ) (hB : Bal t Th m) (hQ : QR H t Th m)
    (hY : ∀ y ∈ Yp d k0 X t (touch H X), d ≤ (nb H y).card) (hk : Thᶜ.card ≤ k) (hd : k + 10 * m ≤ d)
    {x : V} (hx : x ∈ X) : (nb H x).card < d ∨ ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧
      (Th.filter fun w => ((x, w) ∈ H ∧ t w ≠ i + 1) ∨ ((w, x) ∈ H ∧ t w ≠ i - 1)).card ≤ 8 * m ∧
      ((d ≤ (Lv t Th (i - 3)).card + k ∨ d ≤ (Lv t Th (i + 3)).card + k) ∨
        ∃ y ∈ X ∪ Yp d k0 X t (touch H X), y ≠ x ∧ d ≤ (nb H y ∩ Th).card + k ∧
          (∀ w ∈ nb H y ∩ Th, Odd (t w - i)) ∧ ∀ w ∈ nb H y ∩ Th, ¬ Std H t x i w) := by
  by_cases hlow : (nb H x).card < d
  · exact Or.inl hlow
  right
  rw [not_lt] at hlow
  have hm := hB.pos
  obtain ⟨J, hJ⟩ : ∃ J, J = touch H X := ⟨_, rfl⟩
  rw [← hJ] at h0 hY ⊢
  have hJH : J ⊆ H := hJ ▸ touch_sub _ _
  have hJD : IsDiag J := hD.sub hJH
  have hW : Wit d k0 X t J x (wit d k0 X t J x) := Classical.epsilon_spec (exists_wit h0 hx)
  obtain ⟨s, hs⟩ : ∃ s, s = (wit d k0 X t J x).1 := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = (wit d k0 X t J x).2 := ⟨_, rfl⟩
  obtain ⟨hc, hxW, hWX, hst, -⟩ := id hW
  have hYx : ∀ y ∈ Yx d k0 X t J x, y ∈ X ∪ Yp d k0 X t J := fun y hy => by
    by_cases h : y ∈ X
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_inter.2 ⟨mem_biUnion.2 ⟨x, hx, hy⟩, mem_compl.2 h⟩)
  have hpar : ∀ i : ℤ, -1 ≤ i → i ≤ 4 → (∃ y, y ∈ W ∧ Confl J (Function.update s x i) x y) →
      ∃ y ∈ X ∪ Yp d k0 X t J, y ∈ W ∧ Confl J (Function.update s x i) x y := fun i h1 h2 h => by
    rw [hs, hWd] at h ⊢
    obtain ⟨y, hy, h3⟩ := pick_spec h
    exact ⟨y, hYx y (mem_union_left _ (mem_biUnion.2 ⟨i, mem_Icc.2 ⟨h1, h2⟩, hy⟩)), h3⟩
  have hlo : (∃ u, u ∈ W ∧ ∀ v ∈ W, s u ≤ s v) → ∃ u ∈ X ∪ Yp d k0 X t J, u ∈ W ∧ ∀ v ∈ W, s u ≤ s v := fun h => by
    rw [hs, hWd] at h ⊢
    obtain ⟨y, hy, h3⟩ := pick_spec h
    exact ⟨y, hYx y (mem_union_right _ (mem_union_left _ hy)), h3⟩
  have hhi : (∃ u, u ∈ W ∧ ∀ v ∈ W, s v ≤ s u) → ∃ u ∈ X ∪ Yp d k0 X t J, u ∈ W ∧ ∀ v ∈ W, s v ≤ s u := fun h => by
    rw [hs, hWd] at h ⊢
    obtain ⟨y, hy, h3⟩ := pick_spec h
    exact ⟨y, hYx y (mem_union_right _ (mem_union_right _ hy)), h3⟩
  rw [← hs] at hc hst; rw [← hWd] at hc hxW hWX
  have hOW : Xᶜ ⊆ W := sub_of_compl hWX
  have hTW : Th ⊆ W := hTh.trans hOW
  have hTX : ∀ {w}, w ∈ Th → w ∉ X := fun hw => mem_compl.1 (hTh hw)
  have hsT : ∀ {w}, w ∈ Th → s w = t w := fun hw => hst _ (hTX hw)
  -- all edges of `H` inside `W` are standard
  have hstd : ∀ u v, (u, v) ∈ H → u ∈ W → v ∈ W → s v = s u + 1 := by
    intro u v e hu hv
    by_cases h : u ∈ X ∨ v ∈ X
    · exact hc.lay.std u v (hJ ▸ mem_touch.2 ⟨e, h⟩) hu hv
    · rw [not_or] at h; rw [hst u h.1, hst v h.2]; exact hO u v e h.1 h.2
  -- elements of `W` in `X ∪ Yp` have many neighbours in `Th`
  have hdeg : ∀ y ∈ X ∪ Yp d k0 X t J, y ∈ W → d ≤ (nb H y ∩ Th).card + k := by
    intro y hy hyW
    have h1 : d ≤ (nb H y).card := by
      by_cases h : y ∈ X
      · have := hc.deg y hyW h; rwa [hJ, nb_touch h] at this
      · exact hY y ((mem_union.1 hy).resolve_left h)
    have h2 := card_sdiff_add_card_inter (nb H y) Th
    have h3 : (nb H y \ Th).card ≤ Thᶜ.card := card_le_card fun a ha => mem_compl.2 (mem_sdiff.1 ha).2
    omega
  obtain ⟨i, hi1, hi2, hNS⟩ := attach hD hB hQ x
  refine ⟨i, hi1, hi2, hNS, ?_⟩
  -- standard neighbours of `x`
  have hS : 2 * m ≤ (Th.filter fun w => Std H t x i w).card := by
    have h2 := card_sdiff_add_card_inter (nb H x) Th
    have h3 : (nb H x \ Th).card ≤ Thᶜ.card := card_le_card fun a ha => mem_compl.2 (mem_sdiff.1 ha).2
    have h4 : (nb H x ∩ Th).card ≤ (Th.filter fun w => Std H t x i w).card +
        (Th.filter fun w => ((x, w) ∈ H ∧ t w ≠ i + 1) ∨ ((w, x) ∈ H ∧ t w ≠ i - 1)).card := by
      refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
      obtain ⟨h5, h6⟩ := mem_inter.1 ha
      rw [mem_nb] at h5
      rw [mem_union, mem_filter, mem_filter]; unfold Std
      by_cases h7 : t a = i + 1 <;> by_cases h8 : t a = i - 1 <;> tauto
    omega
  by_cases hwin : ∃ c : ℤ, (∀ v ∈ W, c ≤ s v ∧ s v ≤ c + 3) ∧ c ≤ i ∧ i ≤ c + 3
  · right
    obtain ⟨c, hw, hc1, hc2⟩ := hwin
    have hdJ : d ≤ (nb J x).card := by rw [hJ, nb_touch hx]; exact hlow
    obtain ⟨y0, hy0, hcf0⟩ := partner hJD hW hdJ (by rw [← hs, ← hWd]; exact hw) ⟨hc1, hc2⟩
    rw [← hWd] at hy0; rw [← hs] at hcf0
    obtain ⟨y, hy, hyW, hcf⟩ := hpar i hi1 hi2 ⟨y0, hy0, hcf0⟩
    have hyx : y ≠ x := fun h => hxW (h ▸ hyW)
    -- levels moved into `0..3`
    obtain ⟨r, hr⟩ : ∃ r : V → ℤ, r = fun v => if v = x then i - c else s v - c := ⟨_, rfl⟩
    have r1 : r x = i - c := by rw [hr]; simp
    have r2 : ∀ v, v ≠ x → r v = s v - c := fun v hv => by rw [hr]; simp [hv]
    have r3 : ∀ v ∈ Th, r v = t v + -c := fun v hv => by
      rw [r2 v fun h => hxW (h ▸ hTW hv), hsT hv]; ring
    have r4 : ∀ v ∈ Th, 0 ≤ r v ∧ r v ≤ 3 := fun v hv => by
      have := hw v (hTW hv); rw [r3 v hv, ← hsT hv]; omega
    have hB' := hB.shift r3 r4
    have hQ' := hQ.shift r3
    have hrx : 0 ≤ r x ∧ r x ≤ 3 := by omega
    have hry : 0 ≤ r y ∧ r y ≤ 3 := by have := hw y hyW; rw [r2 y hyx]; omega
    have hSx : ∀ w, w ∈ SN H r Th x ↔ w ∈ Th ∧ Std H t x i w := fun w => by
      simp only [SN, mem_union, mem_Nu, mem_Nd, Std, r1]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · rw [r3 w h1] at h2; exact ⟨h1, Or.inl ⟨h3, by omega⟩⟩
        · rw [r3 w h1] at h2; exact ⟨h1, Or.inr ⟨h3, by omega⟩⟩
      · rintro ⟨h1, ⟨h3, h2⟩ | ⟨h3, h2⟩⟩
        · exact Or.inl ⟨⟨h1, by rw [r3 w h1]; omega⟩, h3⟩
        · exact Or.inr ⟨⟨h1, by rw [r3 w h1]; omega⟩, h3⟩
    have hSy : ∀ w, w ∈ SN H r Th y ↔ w ∈ nb H y ∩ Th := fun w => by
      simp only [SN, mem_union, mem_Nu, mem_Nd, mem_inter, mem_nb]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        exacts [⟨Or.inl h3, h1⟩, ⟨Or.inr h3, h1⟩]
      · rintro ⟨h3 | h3, h1⟩
        · refine Or.inl ⟨⟨h1, ?_⟩, h3⟩
          have := hstd y w h3 hyW (hTW h1); rw [r3 w h1, r2 y hyx, ← hsT h1]; omega
        · refine Or.inr ⟨⟨h1, ?_⟩, h3⟩
          have := hstd w y h3 (hTW h1) hyW; rw [r3 w h1, r2 y hyx, ← hsT h1]; omega
    have cx : 2 * m ≤ (SN H r Th x).card := hS.trans (card_le_card fun w hw => (hSx w).2 (mem_filter.1 hw))
    have cy : 2 * m ≤ (SN H r Th y).card := by
      have h1 := hdeg y hy hyW
      have h2 : SN H r Th y = nb H y ∩ Th := ext hSy
      rw [h2]; omega
    have u1 : Function.update s x i x = i := Function.update_self ..
    have u2 : Function.update s x i y = s y := Function.update_of_ne hyx ..
    have hfin : Even (r x - r y) ∧ Disjoint (SN H r Th x) (SN H r Th y) := by
      have ry := r2 y hyx
      rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, p, q, e, h3, h4⟩ | ⟨h2, p, q, e, h3, h4⟩ <;> rw [u1, u2] at h2
      · exact conflict_I hD hB' hQ' hrx hry cx cy (Rp_mono hJH h1) (by omega)
      · obtain ⟨g1, g2⟩ := conflict_I hD hB' hQ' hry hrx cy cx (Rp_mono hJH h1) (by omega)
        exact ⟨by have := g1.neg; rwa [neg_sub] at this, g2.symm⟩
      · exact conflict_II hD hB' hQ' hrx hry cx cy (by omega) (hJH e) (Rs_mono hJH h3) (Rs_mono hJH h4)
      · obtain ⟨g1, g2⟩ := conflict_II hD hB' hQ' hry hrx cy cx (by omega) (hJH e) (Rs_mono hJH h3) (Rs_mono hJH h4)
        exact ⟨by have := g1.neg; rwa [neg_sub] at this, g2.symm⟩
    refine ⟨y, hy, hyx, hdeg y hy hyW, fun w hw => ?_, fun w hw hstdw => ?_⟩
    · have hwT := (mem_inter.1 hw).2
      obtain ⟨g, hg⟩ := hfin.1
      rw [r1, r2 y hyx] at hg
      rcases mem_nb.1 (mem_inter.1 hw).1 with e | e
      · have := hstd y w e hyW (hTW hwT); rw [hsT hwT] at this; exact ⟨-g, by omega⟩
      · have := hstd w y e (hTW hwT) hyW; rw [hsT hwT] at this; exact ⟨-g - 1, by omega⟩
    · exact disjoint_left.1 hfin.2 ((hSx w).2 ⟨(mem_inter.1 hw).2, hstdw⟩) ((hSy w).2 hw)
  · left
    obtain ⟨w, hw⟩ := card_pos.1 (lt_of_lt_of_le (show 0 < 2 * m by omega) hS)
    obtain ⟨hwT, hwS⟩ := mem_filter.1 hw
    have hwi : t w = i + 1 ∨ t w = i - 1 := hwS.imp And.right And.right
    have hWne : W.Nonempty := ⟨w, hTW hwT⟩
    obtain ⟨u, hu, huW, humin⟩ := hlo (exists_min_image W s hWne)
    obtain ⟨u', hu', huW', humax⟩ := hhi (exists_max_image W s hWne)
    obtain ⟨c, hc0⟩ := hc.lev
    have g1 := hc0 u huW; have g2 := hc0 u' huW'
    have g3 := humin w (hTW hwT); have g4 := humax w (hTW hwT)
    rw [hsT hwT] at g3 g4
    have hcase : s u + 4 ≤ i ∨ i + 4 ≤ s u' := by
      by_contra h
      rw [not_or, not_le, not_le] at h
      refine hwin ⟨min (s u) i, fun v hv => ⟨(min_le_left _ _).trans (humin v hv), ?_⟩, min_le_right _ _, ?_⟩
      · have := humax v hv; rcases min_cases (s u) i with h1 | h1 <;> omega
      · rcases min_cases (s u) i with h1 | h1 <;> omega
    rcases hcase with h | h
    · left
      refine (hdeg u hu huW).trans (Nat.add_le_add_right (card_le_card fun a ha => ?_) k)
      obtain ⟨h1, h2⟩ := mem_inter.1 ha
      rw [mem_Lv, ← hsT h2]
      refine ⟨h2, ?_⟩
      have h4 := humin a (hTW h2)
      rcases mem_nb.1 h1 with e | e
      · have := hstd u a e huW (hTW h2); omega
      · have := hstd a u e (hTW h2) huW; omega
    · right
      refine (hdeg u' hu' huW').trans (Nat.add_le_add_right (card_le_card fun a ha => ?_) k)
      obtain ⟨h1, h2⟩ := mem_inter.1 ha
      rw [mem_Lv, ← hsT h2]
      refine ⟨h2, ?_⟩
      have h4 := humax a (hTW h2)
      rcases mem_nb.1 h1 with e | e
      · have := hstd u' a e huW' (hTW h2); omega
      · have := hstd a u' e (hTW h2) huW'; omega

end
end QGCW
#print axioms QGCW.partner
#print axioms QGCW.Yp_card
#print axioms QGCW.reason
