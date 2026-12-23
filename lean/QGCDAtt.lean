import QGCDHole
import QGCWReason

/-! # Range |b| <= 1/100, step 3: attachments (Lemma 4) and conflicts (Lemma 6)

`Sq H s Th a b`: the base is good at the scale `a × b`: an edge between sets of `a` and `b` elements (both roles) in consecutive levels,
no such pair of sets in the levels 0 and 3, both sides `>= 2 (a + b)`. The 28 pairs of the eight neighbour sets of an element are
treated for one scale; `Tight.sq` gives all scales with `a b >= r`. -/

namespace QGCD
open Finset Relation QGCW
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def Jn (H : Finset (V × V)) (s : V → ℤ) (Th : Finset V) (a b : ℕ) : Prop :=
  ∀ l : ℤ, ∀ A ⊆ Lv s Th l, ∀ B ⊆ Lv s Th (l + 1), (a ≤ A.card ∧ b ≤ B.card) ∨ (b ≤ A.card ∧ a ≤ B.card) →
    ∃ x ∈ A, ∃ y ∈ B, (x, y) ∈ H

structure Sq (H : Finset (V × V)) (s : V → ℤ) (Th : Finset V) (a b : ℕ) : Prop where
  pa : 0 < a
  pb : 0 < b
  rng : ∀ v ∈ Th, 0 ≤ s v ∧ s v ≤ 3
  even : 2 * (a + b) ≤ (Lv s Th 0).card + (Lv s Th 2).card
  odd : 2 * (a + b) ≤ (Lv s Th 1).card + (Lv s Th 3).card
  ends : ¬ (a ≤ (Lv s Th 0).card ∧ b ≤ (Lv s Th 3).card)
  ends' : ¬ (b ≤ (Lv s Th 0).card ∧ a ≤ (Lv s Th 3).card)
  jn : Jn H s Th a b

variable {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {a b : ℕ}

theorem Sq.symm (h : Sq H s Th a b) : Sq H s Th b a where
  pa := h.pb
  pb := h.pa
  rng := h.rng
  even := by have := h.even; omega
  odd := by have := h.odd; omega
  ends := h.ends'
  ends' := h.ends
  jn := fun l A hA B hB hc => h.jn l A hA B hB hc.symm

/-- Fewer than `b` elements of a neighbouring level are not joined to a set of `a` elements. -/
theorem miss (h : Sq H s Th a b) {l j : ℤ} {A : Finset V} (hA : A ⊆ Lv s Th l) (h1 : a ≤ A.card) (hl : l = j + 1 ∨ j = l + 1) :
    ((Lv s Th j).filter fun w => ¬ ∃ x ∈ A, (l = j + 1 ∧ (w, x) ∈ H) ∨ (j = l + 1 ∧ (x, w) ∈ H)).card < b := by
  by_contra hc
  rw [not_lt] at hc
  rcases hl with rfl | rfl
  · obtain ⟨w, hw, x, hx, e⟩ := h.jn j _ (filter_subset _ _) A hA (Or.inr ⟨hc, h1⟩)
    exact (mem_filter.1 hw).2 ⟨x, hx, Or.inl ⟨rfl, e⟩⟩
  · obtain ⟨x, hx, w, hw, e⟩ := h.jn l A hA _ (filter_subset _ _) (Or.inl ⟨h1, hc⟩)
    exact (mem_filter.1 hw).2 ⟨x, hx, Or.inr ⟨rfl, e⟩⟩

/-- An element of level `j` joined to both sets. -/
theorem join2 (h : Sq H s Th a b) {l l' j : ℤ} {A B : Finset V} (hA : A ⊆ Lv s Th l) (hB : B ⊆ Lv s Th l') (h1 : a ≤ A.card)
    (h2 : b ≤ B.card) (hl : l = j + 1 ∨ j = l + 1) (hl' : l' = j + 1 ∨ j = l' + 1) (hj : a + b ≤ (Lv s Th j).card) :
    ∃ w, (∃ x ∈ A, (l = j + 1 ∧ (w, x) ∈ H) ∨ (j = l + 1 ∧ (x, w) ∈ H)) ∧
      ∃ x ∈ B, (l' = j + 1 ∧ (w, x) ∈ H) ∨ (j = l' + 1 ∧ (x, w) ∈ H) := by
  have m1 := miss h hA h1 hl
  have m2 := miss h.symm hB h2 hl'
  by_contra hc
  push Not at hc
  have hsub : Lv s Th j ⊆ ((Lv s Th j).filter fun w => ¬ ∃ x ∈ A, (l = j + 1 ∧ (w, x) ∈ H) ∨ (j = l + 1 ∧ (x, w) ∈ H)) ∪
      (Lv s Th j).filter fun w => ¬ ∃ x ∈ B, (l' = j + 1 ∧ (w, x) ∈ H) ∨ (j = l' + 1 ∧ (x, w) ∈ H) := by
    intro w hw
    by_cases k : ∃ x ∈ A, (l = j + 1 ∧ (w, x) ∈ H) ∨ (j = l + 1 ∧ (x, w) ∈ H)
    · refine mem_union_right _ (mem_filter.2 ⟨hw, ?_⟩)
      rintro ⟨x, hx, e⟩
      have := hc w k x hx
      tauto
    · exact mem_union_left _ (mem_filter.2 ⟨hw, k⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

theorem Sq.lev (h : Sq H s Th a b) {l : ℤ} (h1 : a ≤ (Lv s Th l).card) : 0 ≤ l ∧ l ≤ 3 := Lv_big h.rng h.pa subset_rfl h1

theorem mid2 (h : Sq H s Th a b) {l : ℤ} (h1 : a ≤ (Lv s Th l).card) (h2 : b ≤ (Lv s Th (l + 2)).card) :
    a + b ≤ (Lv s Th (l + 1)).card := by
  have r1 := h.lev h1; have r2 := h.symm.lev h2
  have e1 := h.even; have e2 := h.odd; have e3 := h.ends; have e4 := h.ends'
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hl with rfl | rfl
  · norm_num at h2 ⊢; omega
  · norm_num at h2 ⊢; omega

theorem next2 (h : Sq H s Th a b) {l : ℤ} (h1 : a ≤ (Lv s Th l).card) :
    ∃ j, (j = l + 1 ∨ l = j + 1) ∧ a + b ≤ (Lv s Th j).card := by
  have r1 := h.lev h1
  have e1 := h.even; have e2 := h.odd; have e3 := h.ends; have e4 := h.ends'
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, by omega⟩
  · by_cases k : a + b ≤ (Lv s Th 0).card
    · exact ⟨0, Or.inr rfl, k⟩
    · exact ⟨2, Or.inl rfl, by omega⟩
  · by_cases k : a + b ≤ (Lv s Th 1).card
    · exact ⟨1, Or.inr rfl, k⟩
    · exact ⟨3, Or.inl rfl, by omega⟩
  · exact ⟨2, Or.inr rfl, by omega⟩

theorem far2 (h : Sq H s Th a b) {l l' : ℤ} (h1 : a ≤ (Lv s Th l).card) (h2 : b ≤ (Lv s Th l').card)
    (hl : l + 3 ≤ l' ∨ l' + 3 ≤ l) : False := by
  have r1 := h.lev h1; have r2 := h.symm.lev h2
  rcases hl with hl | hl
  · obtain rfl : l = 0 := by omega
    obtain rfl : l' = 3 := by omega
    exact h.ends ⟨h1, h2⟩
  · obtain rfl : l = 3 := by omega
    obtain rfl : l' = 0 := by omega
    exact h.ends' ⟨h2, h1⟩

/-- Two sets of upper neighbours, `l < l'`. -/
theorem uu (hD : IsDiag H) (h : Sq H s Th a b) {v : V} {l l' : ℤ} (hl : l < l') (h1 : a ≤ (Nu H s Th v l).card)
    (h2 : b ≤ (Nu H s Th v l').card) : False := by
  have g1 := h1.trans (card_le_card Nu_sub); have g2 := h2.trans (card_le_card Nu_sub)
  have : l' = l + 1 ∨ l' = l + 2 ∨ l + 3 ≤ l' := by omega
  rcases this with rfl | rfl | k
  · obtain ⟨x, hx, y, hy, e⟩ := h.jn l _ Nu_sub _ Nu_sub (Or.inl ⟨h1, h2⟩)
    exact hD.2 _ _ (mem_Nu.1 hy).2 x (.single (mem_Nu.1 hx).2) (.single e)
  · obtain ⟨w, ⟨x, hx, h3⟩, y, hy, h4⟩ := join2 (j := l + 1) h Nu_sub Nu_sub h1 h2 (by omega) (by omega) (mid2 h g1 g2)
    have e1 : (x, w) ∈ H := h3.elim (fun k => by omega) fun k => k.2
    have e2 : (w, y) ∈ H := h4.elim (fun k => k.2) fun k => by omega
    exact hD.2 _ _ (mem_Nu.1 hy).2 x (.single (mem_Nu.1 hx).2) (.head e1 (.single e2))
  · exact far2 h g1 g2 (Or.inl k)

/-- Two sets of lower neighbours, `l < l'`. -/
theorem dd (hD : IsDiag H) (h : Sq H s Th a b) {v : V} {l l' : ℤ} (hl : l < l') (h1 : a ≤ (Nd H s Th v l).card)
    (h2 : b ≤ (Nd H s Th v l').card) : False := by
  have g1 := h1.trans (card_le_card Nd_sub); have g2 := h2.trans (card_le_card Nd_sub)
  have : l' = l + 1 ∨ l' = l + 2 ∨ l + 3 ≤ l' := by omega
  rcases this with rfl | rfl | k
  · obtain ⟨x, hx, y, hy, e⟩ := h.jn l _ Nd_sub _ Nd_sub (Or.inl ⟨h1, h2⟩)
    exact hD.2 _ _ (mem_Nd.1 hx).2 y (.single e) (.single (mem_Nd.1 hy).2)
  · obtain ⟨w, ⟨x, hx, h3⟩, y, hy, h4⟩ := join2 (j := l + 1) h Nd_sub Nd_sub h1 h2 (by omega) (by omega) (mid2 h g1 g2)
    have e1 : (x, w) ∈ H := h3.elim (fun k => by omega) fun k => k.2
    have e2 : (w, y) ∈ H := h4.elim (fun k => k.2) fun k => by omega
    exact hD.2 _ _ (mem_Nd.1 hx).2 w (.single e1) (.head e2 (.single (mem_Nd.1 hy).2))
  · exact far2 h g1 g2 (Or.inl k)

/-- A set of upper and a set of lower neighbours. -/
theorem ud (hD : IsDiag H) (h : Sq H s Th a b) {v : V} {l l' : ℤ} (hl : l' ≠ l - 2) (h1 : a ≤ (Nu H s Th v l).card)
    (h2 : b ≤ (Nd H s Th v l').card) : False := by
  have g1 := h1.trans (card_le_card Nu_sub); have g2 := h2.trans (card_le_card Nd_sub)
  have : l = l' + 1 ∨ l' = l ∨ l' = l + 1 ∨ l' = l + 2 ∨ l + 3 ≤ l' ∨ l' + 3 ≤ l := by omega
  rcases this with rfl | rfl | rfl | rfl | k | k
  · obtain ⟨y, hy, x, hx, e⟩ := h.jn l' _ Nd_sub _ Nu_sub (Or.inr ⟨h2, h1⟩)
    exact hD.2 _ _ e v (.single (mem_Nd.1 hy).2) (.single (mem_Nu.1 hx).2)
  · obtain ⟨j, hj, hj2⟩ := next2 h g1
    obtain ⟨w, ⟨x, hx, h3⟩, y, hy, h4⟩ := join2 (j := j) h Nu_sub Nd_sub h1 h2 (by omega) (by omega) hj2
    have ea := (mem_Nu.1 hx).2; have eb := (mem_Nd.1 hy).2
    rcases h3 with h3 | h3
    · have e2 : (w, y) ∈ H := h4.elim (fun k => k.2) fun k => by omega
      exact hD.2 _ _ h3.2 y (.single e2) (.head eb (.single ea))
    · have e2 : (y, w) ∈ H := h4.elim (fun k => by omega) fun k => k.2
      exact hD.2 _ _ e2 v (.single eb) (.head ea (.single h3.2))
  · obtain ⟨x, hx, y, hy, e⟩ := h.jn l _ Nu_sub _ Nd_sub (Or.inl ⟨h1, h2⟩)
    exact hD.1 v (.head (mem_Nu.1 hx).2 (.head e (.single (mem_Nd.1 hy).2)))
  · obtain ⟨w, ⟨x, hx, h3⟩, y, hy, h4⟩ := join2 (j := l + 1) h Nu_sub Nd_sub h1 h2 (by omega) (by omega) (mid2 h g1 g2)
    have e1 : (x, w) ∈ H := h3.elim (fun k => by omega) fun k => k.2
    have e2 : (w, y) ∈ H := h4.elim (fun k => k.2) fun k => by omega
    exact hD.1 v (.head (mem_Nu.1 hx).2 (.head e1 (.head e2 (.single (mem_Nd.1 hy).2))))
  · exact far2 h g1 g2 (Or.inl k)
  · exact far2 h g1 g2 (Or.inr k)

/-- **Lemma 4**, one scale: if one of the two sets of the index `i` has `a` elements, all sets of other indices have fewer than `b`. -/
theorem one_index (hD : IsDiag H) (h : Sq H s Th a b) {v : V} {i : ℤ}
    (h1 : a ≤ (Nu H s Th v (i + 1)).card ∨ a ≤ (Nd H s Th v (i - 1)).card) :
    (∀ l, l ≠ i + 1 → (Nu H s Th v l).card < b) ∧ ∀ l, l ≠ i - 1 → (Nd H s Th v l).card < b := by
  constructor <;> intro l hl <;> by_contra hc <;> rw [not_lt] at hc <;> rcases h1 with h1 | h1
  · rcases lt_or_gt_of_ne hl with k | k
    · exact uu hD h.symm k hc h1
    · exact uu hD h k h1 hc
  · exact ud hD h.symm (by omega) hc h1
  · exact ud hD h (by omega) h1 hc
  · rcases lt_or_gt_of_ne hl with k | k
    · exact dd hD h.symm k hc h1
    · exact dd hD h k h1 hc

/-- Neighbours of `v` in `Th` that are not standard for the level `i`. -/
def Ns (H : Finset (V × V)) (s : V → ℤ) (Th : Finset V) (v : V) (i : ℤ) : Finset V :=
  Th.filter fun w => ((v, w) ∈ H ∧ s w ≠ i + 1) ∨ ((w, v) ∈ H ∧ s w ≠ i - 1)

theorem Ns_card (hr : ∀ v ∈ Th, 0 ≤ s v ∧ s v ≤ 3) {v : V} {i : ℤ} (h1 : -1 ≤ i) (h2 : i ≤ 4) {c : ℕ}
    (hU : ∀ l, l ≠ i + 1 → (Nu H s Th v l).card ≤ c) (hL : ∀ l, l ≠ i - 1 → (Nd H s Th v l).card ≤ c) :
    (Ns H s Th v i).card ≤ 7 * c := by
  have hsub : Ns H s Th v i ⊆ (Icc (0 : ℤ) 3).biUnion fun l => (if l = i + 1 then ∅ else Nu H s Th v l) ∪
      (if l = i - 1 then ∅ else Nd H s Th v l) := by
    intro w hw
    obtain ⟨hT, h⟩ := mem_filter.1 hw
    refine mem_biUnion.2 ⟨s w, mem_Icc.2 (hr w hT), mem_union.2 ?_⟩
    rcases h with ⟨e, h⟩ | ⟨e, h⟩
    · left; rw [if_neg h]; exact mem_Nu.2 ⟨⟨hT, rfl⟩, e⟩
    · right; rw [if_neg h]; exact mem_Nd.2 ⟨⟨hT, rfl⟩, e⟩
  have hb : (Ns H s Th v i).card ≤ ∑ l ∈ Icc (0 : ℤ) 3, ((if l = i + 1 then 0 else c) + if l = i - 1 then 0 else c) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun l _ => (card_union_le _ _).trans (add_le_add ?_ ?_)))
    · split_ifs with h
      · simp
      · exact hU l h
    · split_ifs with h
      · simp
      · exact hL l h
  refine hb.trans ?_
  have e : (Icc (0 : ℤ) 3) = {0, 1, 2, 3} := by decide
  rw [e]
  interval_cases i <;> simp <;> omega

/-- The neighbours in `Th` are the standard and the non-standard ones. -/
theorem nb_split (v : V) (i : ℤ) :
    (nb H v ∩ Th).card ≤ (Nu H s Th v (i + 1)).card + (Nd H s Th v (i - 1)).card + (Ns H s Th v i).card := by
  have hsub : nb H v ∩ Th ⊆ (Nu H s Th v (i + 1) ∪ Nd H s Th v (i - 1)) ∪ Ns H s Th v i := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_inter.1 hw
    rw [mem_union, mem_union]
    rcases mem_nb.1 h1 with e | e
    · by_cases k : s w = i + 1
      · exact Or.inl (Or.inl (mem_Nu.2 ⟨⟨h2, k⟩, e⟩))
      · exact Or.inr (mem_filter.2 ⟨h2, Or.inl ⟨e, k⟩⟩)
    · by_cases k : s w = i - 1
      · exact Or.inl (Or.inr (mem_Nd.2 ⟨⟨h2, k⟩, e⟩))
      · exact Or.inr (mem_filter.2 ⟨h2, Or.inr ⟨e, k⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

/-- An element with `>= 8 a` neighbours in the base has a set of `a` neighbours of one kind in one level. -/
theorem big_set (hr : ∀ v ∈ Th, 0 ≤ s v ∧ s v ≤ 3) (ha : 0 < a) {v : V} (hv : 8 * a ≤ (nb H v ∩ Th).card) :
    ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ (a ≤ (Nu H s Th v (i + 1)).card ∨ a ≤ (Nd H s Th v (i - 1)).card) := by
  by_contra hc
  push Not at hc
  have h1 : ∀ l, (Nu H s Th v l).card ≤ a - 1 := fun l => by
    by_contra k
    have r := Lv_big hr ha (Nu_sub (H := H) (x := v)) (show a ≤ (Nu H s Th v l).card by omega)
    have := (hc (l - 1) (by omega) (by omega)).1
    rw [sub_add_cancel] at this; omega
  have h2 : ∀ l, (Nd H s Th v l).card ≤ a - 1 := fun l => by
    by_contra k
    have r := Lv_big hr ha (Nd_sub (H := H) (x := v)) (show a ≤ (Nd H s Th v l).card by omega)
    have := (hc (l + 1) (by omega) (by omega)).2
    rw [add_sub_cancel_right] at this; omega
  have h3 := Ns_card (H := H) (v := v) (i := 4) hr (by norm_num) (by norm_num) (fun l _ => h1 l) fun l _ => h2 l
  have h4 := nb_split (H := H) (s := s) (Th := Th) v 4
  have h5 : (Nu H s Th v (4 + 1)).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    have := (mem_Nu.1 hw).1; have := hr w this.1; omega
  have h6 := h2 (4 - 1)
  omega

/-- **Lemma 4 with two scales.** An element with at least `D` neighbours in the base has an index `i` with at most `7 b'` non-standard
neighbours. First scale `a × b` with `8 a <= D`, second scale `a' × b'` with `2 a' + 7 b <= D`. -/
theorem attach_deg {a' b' D : ℕ} (hD : IsDiag H) (h : Sq H s Th a b) (h' : Sq H s Th a' b') (e1 : 8 * a ≤ D)
    (e2 : 2 * a' + 7 * b ≤ D) {v : V} (hv : D ≤ (nb H v ∩ Th).card) :
    ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ (Ns H s Th v i).card ≤ 7 * b' := by
  obtain ⟨i, i1, i2, hi⟩ := big_set h.rng h.pa (e1.trans hv)
  refine ⟨i, i1, i2, ?_⟩
  obtain ⟨g1, g2⟩ := one_index hD h hi
  have g3 := Ns_card h.rng i1 i2 (fun l hl => (g1 l hl).le) fun l hl => (g2 l hl).le
  have g4 := nb_split (H := H) (s := s) (Th := Th) v i
  obtain ⟨k1, k2⟩ := one_index hD h' (v := v) (i := i) (by omega)
  exact Ns_card h.rng i1 i2 (fun l hl => (k1 l hl).le) fun l hl => (k2 l hl).le

/-- The index is unique if there are more neighbours than twice the bound. -/
theorem index_unique {v : V} {i j : ℤ} (hD : IsDiag H) (h : (Ns H s Th v i).card + (Ns H s Th v j).card < (nb H v ∩ Th).card) :
    i = j := by
  by_contra hij
  have hsub : nb H v ∩ Th ⊆ Ns H s Th v i ∪ Ns H s Th v j := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_inter.1 hw
    rw [mem_union]
    by_contra k
    rw [not_or] at k
    have k1 : ¬ (((v, w) ∈ H ∧ s w ≠ i + 1) ∨ ((w, v) ∈ H ∧ s w ≠ i - 1)) := fun e => k.1 (mem_filter.2 ⟨h2, e⟩)
    have k2 : ¬ (((v, w) ∈ H ∧ s w ≠ j + 1) ∨ ((w, v) ∈ H ∧ s w ≠ j - 1)) := fun e => k.2 (mem_filter.2 ⟨h2, e⟩)
    push Not at k1 k2
    rcases mem_nb.1 h1 with e | e
    · have := k1.1 e; have := k2.1 e; omega
    · have := k1.2 e; have := k2.2 e; omega
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-! ## From areas to scales -/

theorem shrink {X Y : Finset V} {l l' : ℤ} (hX : X ⊆ Lv s Th l) (hY : Y ⊆ Lv s Th l') (h1 : a ≤ X.card) (h2 : b ≤ Y.card) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, X' ⊆ Lv s Th l ∧ Y' ⊆ Lv s Th l' ∧ X'.card = a ∧ Y'.card = b := by
  obtain ⟨X', hX', e1⟩ := exists_subset_card_eq h1
  obtain ⟨Y', hY', e2⟩ := exists_subset_card_eq h2
  exact ⟨X', hX', Y', hY', hX'.trans hX, hY'.trans hY, e1, e2⟩

theorem Tight.sq {r p : ℝ} (h : Tight H s Th r p) (hr : ∀ v ∈ Th, 0 ≤ s v ∧ s v ≤ 3) (pa : 0 < a) (pb : 0 < b) (ha : (a : ℝ) ≤ p)
    (hb : (b : ℝ) ≤ p) (hab : r ≤ (a : ℝ) * b) (ev : 2 * (a + b) ≤ (Lv s Th 0).card + (Lv s Th 2).card)
    (od : 2 * (a + b) ≤ (Lv s Th 1).card + (Lv s Th 3).card) : Sq H s Th a b := by
  have hba : r ≤ (b : ℝ) * a := by rw [mul_comm]; exact hab
  refine ⟨pa, pb, hr, ev, od, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨X, -, Y, -, hX, hY, e1, e2⟩ := shrink subset_rfl subset_rfl h1 h2
    have := h.2 X hX Y hY (by rw [e1]; exact ha) (by rw [e2]; exact hb)
    rw [e1, e2] at this; linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨X, -, Y, -, hX, hY, e1, e2⟩ := shrink subset_rfl subset_rfl h1 h2
    have := h.2 X hX Y hY (by rw [e1]; exact hb) (by rw [e2]; exact ha)
    rw [e1, e2] at this; linarith
  · rintro l A hA B hB (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨X, hX', Y, hY', hX, hY, e1, e2⟩ := shrink hA hB h1 h2
      obtain ⟨x, hx, y, hy, e⟩ := h.1 l X hX Y hY (by rw [e1]; exact ha) (by rw [e2]; exact hb) (by rw [e1, e2]; exact hab)
      exact ⟨x, hX' hx, y, hY' hy, e⟩
    · obtain ⟨X, hX', Y, hY', hX, hY, e1, e2⟩ := shrink hA hB h1 h2
      obtain ⟨x, hx, y, hy, e⟩ := h.1 l X hX Y hY (by rw [e1]; exact hb) (by rw [e2]; exact ha) (by rw [e1, e2]; exact hba)
      exact ⟨x, hX' hx, y, hY' hy, e⟩

/-- At a square scale the base is quasi-random and balanced in the sense of the small-coupling proof, so `conflict_I`, `conflict_II`
of that proof apply unchanged. `q`: the cap rounded down; `K q` bounds the number of elements. -/
theorem Tight.bal {r p : ℝ} {m q K : ℕ} (h : Tight H s Th r p) (hS : Sq H s Th m m) (hq : (q : ℝ) ≤ p) (hmq : m ≤ q)
    (hK : Th.card ≤ K * q) (hKr : (K : ℝ) * r ≤ (m : ℝ) * m) (hK1 : 1 ≤ K) (hr : 0 ≤ r) : QR H s Th m ∧ Bal s Th m := by
  refine ⟨fun l A hA B hB h1 h2 => hS.jn l A hA B hB (Or.inl ⟨h1, h2⟩), hS.rng, by have := hS.even; omega, by have := hS.odd; omega, ?_⟩
  have key : ∀ X Y : ℕ, X ≤ Th.card → Y ≤ q → ((X ≤ q → (X : ℝ) * Y < r) ∧ (q ≤ X → (q : ℝ) * Y < r)) → X * Y < m * m := by
    intro X Y hX hY hc
    have hq0 : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg _
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have : (X : ℝ) * Y < (m : ℝ) * m := by
      rcases le_total X q with k | k
      · have := hc.1 k; nlinarith
      · have g1 := hc.2 k
        have g2 : (X : ℝ) ≤ K * q := by exact_mod_cast hX.trans hK
        have g3 : (X : ℝ) * Y ≤ K * q * Y := mul_le_mul_of_nonneg_right g2 hq0
        have g4 : (K : ℝ) * (q * Y) < K * r := mul_lt_mul_of_pos_left g1 (by linarith)
        nlinarith
    exact_mod_cast this
  have c0 : (Lv s Th 0).card ≤ Th.card := card_le_card (filter_subset _ _)
  have c3 : (Lv s Th 3).card ≤ Th.card := card_le_card (filter_subset _ _)
  have cap : ∀ {x : ℕ}, x ≤ q → (x : ℝ) ≤ p := fun hx => (by exact_mod_cast hx : (_ : ℝ) ≤ (q : ℝ)).trans hq
  rcases lt_or_ge (Lv s Th 3).card m with k | k
  · refine key _ _ c0 (by omega) ⟨fun k1 => h.2 _ subset_rfl _ subset_rfl (cap k1) (cap (by omega)), fun k1 => ?_⟩
    obtain ⟨X, hX, e⟩ := exists_subset_card_eq k1
    have := h.2 X hX _ subset_rfl (by rw [e]; exact hq) (cap (by omega))
    rwa [e] at this
  · have k' : (Lv s Th 0).card < m := by
      by_contra k1; exact hS.ends ⟨not_lt.1 k1, k⟩
    rw [mul_comm]
    refine key _ _ c3 (by omega) ⟨fun k1 => ?_, fun k1 => ?_⟩
    · rw [mul_comm]; exact h.2 _ subset_rfl _ subset_rfl (cap (by omega)) (cap k1)
    · obtain ⟨X, hX, e⟩ := exists_subset_card_eq k1
      have := h.2 _ subset_rfl X hX (cap (by omega)) (by rw [e]; exact hq)
      rw [e] at this; rwa [mul_comm]

/-- **Lemma 6.** `x`, `y` in conflict with respect to `H`, each with `2 m` standard neighbours in a base that is good at the scale `m × m`:
the levels have the same parity and there is no common standard neighbour. -/
theorem conflict6 {m : ℕ} (hD : IsDiag H) (hQ : QR H s Th m) (hB : Bal s Th m) {x y : V} (hx : 0 ≤ s x ∧ s x ≤ 3)
    (hy : 0 ≤ s y ∧ s y ≤ 3) (hNx : 2 * m ≤ (SN H s Th x).card) (hNy : 2 * m ≤ (SN H s Th y).card) (hc : Confl H s x y) :
    Even (s x - s y) ∧ Disjoint (SN H s Th x) (SN H s Th y) := by
  have sw : Even (s y - s x) ∧ Disjoint (SN H s Th y) (SN H s Th x) →
      Even (s x - s y) ∧ Disjoint (SN H s Th x) (SN H s Th y) := fun ⟨h1, h2⟩ => ⟨by
        rw [← neg_sub]; exact h1.neg, h2.symm⟩
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, p, q, h2, h3, h4⟩ | ⟨h1, p, q, h2, h3, h4⟩
  · exact conflict_I hD hB hQ hx hy hNx hNy h1 h2
  · exact sw (conflict_I hD hB hQ hy hx hNy hNx h1 h2)
  · exact conflict_II hD hB hQ hx hy hNx hNy h1 h2 h3 h4
  · exact sw (conflict_II hD hB hQ hy hx hNy hNx h1 h2 h3 h4)

end
end QGCD
#print axioms QGCD.one_index
#print axioms QGCD.attach_deg
#print axioms QGCD.Tight.bal
#print axioms QGCD.conflict6
