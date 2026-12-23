import QGCWCubes

/-! # Lemmas 4 and 5: conflicts are expensive, attachments have one level

`m` is the threshold of quasi-randomness (`ζ n` in the text). Balance is used in the form: both sides have at least
`4 m` elements and `|Th₀| |Th₃| < m²`. -/

namespace QGCW
open Finset Relation
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Level `l` of `Th`. -/
def Lv (s : V → ℤ) (Th : Finset V) (l : ℤ) : Finset V := Th.filter fun v => s v = l

theorem mem_Lv {s : V → ℤ} {Th : Finset V} {l : ℤ} {v : V} : v ∈ Lv s Th l ↔ v ∈ Th ∧ s v = l := by simp [Lv]

/-- Quasi-random: an edge between any two sets of `m` elements in consecutive levels. -/
def QR (H : Finset (V × V)) (s : V → ℤ) (Th : Finset V) (m : ℕ) : Prop :=
  ∀ l : ℤ, ∀ A ⊆ Lv s Th l, ∀ B ⊆ Lv s Th (l + 1), m ≤ A.card → m ≤ B.card → ∃ a ∈ A, ∃ b ∈ B, (a, b) ∈ H

theorem QR.mono {H : Finset (V × V)} {s : V → ℤ} {Th Th' : Finset V} {m : ℕ} (h : QR H s Th m) (hs : Th' ⊆ Th) :
    QR H s Th' m := fun l A hA B hB => h l A (hA.trans (filter_subset_filter _ hs)) B (hB.trans (filter_subset_filter _ hs))

/-- Balance. -/
structure Bal (s : V → ℤ) (Th : Finset V) (m : ℕ) : Prop where
  rng : ∀ v ∈ Th, 0 ≤ s v ∧ s v ≤ 3
  even : 4 * m ≤ (Lv s Th 0).card + (Lv s Th 2).card
  odd : 4 * m ≤ (Lv s Th 1).card + (Lv s Th 3).card
  ends : (Lv s Th 0).card * (Lv s Th 3).card < m * m

/-- Upper and lower standard neighbours in `Th`. -/
def Nu (H : Finset (V × V)) (s : V → ℤ) (Th : Finset V) (x : V) (l : ℤ) : Finset V :=
  (Lv s Th l).filter fun w => (x, w) ∈ H
def Nd (H : Finset (V × V)) (s : V → ℤ) (Th : Finset V) (x : V) (l : ℤ) : Finset V :=
  (Lv s Th l).filter fun w => (w, x) ∈ H

theorem mem_Nu {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {x : V} {l : ℤ} {w : V} :
    w ∈ Nu H s Th x l ↔ (w ∈ Th ∧ s w = l) ∧ (x, w) ∈ H := by simp [Nu, mem_Lv]
theorem mem_Nd {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {x : V} {l : ℤ} {w : V} :
    w ∈ Nd H s Th x l ↔ (w ∈ Th ∧ s w = l) ∧ (w, x) ∈ H := by simp [Nd, mem_Lv]
theorem Nu_sub {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {x : V} {l : ℤ} : Nu H s Th x l ⊆ Lv s Th l :=
  filter_subset _ _
theorem Nd_sub {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {x : V} {l : ℤ} : Nd H s Th x l ⊆ Lv s Th l :=
  filter_subset _ _

/-- Standard neighbours of `x` in `Th`. -/
def SN (H : Finset (V × V)) (s : V → ℤ) (Th : Finset V) (x : V) : Finset V :=
  Nu H s Th x (s x + 1) ∪ Nd H s Th x (s x - 1)

theorem SN_half {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {x : V} {m : ℕ} (h : 2 * m ≤ (SN H s Th x).card) :
    m ≤ (Nu H s Th x (s x + 1)).card ∨ m ≤ (Nd H s Th x (s x - 1)).card := by
  have := card_union_le (Nu H s Th x (s x + 1)) (Nd H s Th x (s x - 1))
  unfold SN at h; omega

theorem Lv_big {s : V → ℤ} {Th : Finset V} (hr : ∀ v ∈ Th, 0 ≤ s v ∧ s v ≤ 3) {m : ℕ} (hm : 0 < m) {l : ℤ}
    {A : Finset V} (hA : A ⊆ Lv s Th l) (h : m ≤ A.card) : 0 ≤ l ∧ l ≤ 3 := by
  obtain ⟨a, ha⟩ := card_pos.1 (lt_of_lt_of_le hm h)
  obtain ⟨h1, h2⟩ := mem_Lv.1 (hA ha)
  exact h2 ▸ hr a h1

theorem Bal.pos {s : V → ℤ} {Th : Finset V} {m : ℕ} (h : Bal s Th m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · have := h.ends; rw [h0] at this; omega
  · exact h0

theorem Bal.h03 {s : V → ℤ} {Th : Finset V} {m : ℕ} (h : Bal s Th m) (h0 : m ≤ (Lv s Th 0).card)
    (h3 : m ≤ (Lv s Th 3).card) : False := absurd (Nat.mul_le_mul h0 h3) (not_le.2 h.ends)

/-- **Lemma 4 (I).** A directed path from `u` to `v` although `v` is not above `u`. -/
theorem conflict_I {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {m : ℕ} (hD : IsDiag H) (hB : Bal s Th m)
    (hQ : QR H s Th m) {u v : V} (hu : 0 ≤ s u ∧ s u ≤ 3) (hv : 0 ≤ s v ∧ s v ≤ 3)
    (hNu : 2 * m ≤ (SN H s Th u).card) (hNv : 2 * m ≤ (SN H s Th v).card) (p : Rp H u v) (hs : s v ≤ s u) :
    Even (s u - s v) ∧ Disjoint (SN H s Th u) (SN H s Th v) := by
  have hm := hB.pos
  have hd : s u = s v ∨ s u = s v + 1 ∨ s u = s v + 2 ∨ s u = s v + 3 := by omega
  rcases hd with hd | hd | hd | hd
  · refine ⟨⟨0, by omega⟩, disjoint_left.2 fun w h1 h2 => ?_⟩
    simp only [SN, mem_union, mem_Nu, mem_Nd] at h1 h2
    rcases h1 with ⟨⟨-, h1⟩, e1⟩ | ⟨⟨-, h1⟩, e1⟩ <;> rcases h2 with ⟨⟨-, h2⟩, e2⟩ | ⟨⟨-, h2⟩, e2⟩
    · exact hD.2 _ _ e1 v p (.single e2)
    · omega
    · omega
    · exact hD.2 _ _ e2 u (.single e1) p
  · exfalso
    rcases SN_half hNu with h1 | h1 <;> rcases SN_half hNv with h2 | h2
    · obtain ⟨a, ha, b, hb, e⟩ := hQ (s v + 1) _ Nu_sub (Nu H s Th u (s v + 1 + 1))
        Nu_sub h2 (by rw [← hd]; exact h1)
      exact hD.2 _ _ (mem_Nu.1 hb).2 v p ((TransGen.single (mem_Nu.1 ha).2).tail e)
    · have h3 := Lv_big hB.rng hm Nu_sub h1
      have h4 := Lv_big hB.rng hm Nd_sub h2
      have e3 : s u + 1 = 3 := by omega
      have e4 : s v - 1 = 0 := by omega
      rw [e3] at h1; rw [e4] at h2
      exact hB.h03 (h2.trans (card_le_card Nd_sub)) (h1.trans (card_le_card Nu_sub))
    · have e3 : s u - 1 = s v := by omega
      rw [e3] at h1
      obtain ⟨a, ha, b, hb, e⟩ := hQ (s v) _ Nd_sub _ Nu_sub h1 h2
      exact hD.2 _ _ e u (.single (mem_Nd.1 ha).2) (p.tail (mem_Nu.1 hb).2)
    · have e3 : s u - 1 = s v - 1 + 1 := by omega
      rw [e3] at h1
      obtain ⟨a, ha, b, hb, e⟩ := hQ (s v - 1) _ Nd_sub _ Nd_sub h2 h1
      exact hD.2 _ _ (mem_Nd.1 ha).2 b (.single e) (TransGen.head (mem_Nd.1 hb).2 p)
  · refine ⟨⟨1, by omega⟩, disjoint_left.2 fun w h1 h2 => ?_⟩
    simp only [SN, mem_union, mem_Nu, mem_Nd] at h1 h2
    rcases h1 with ⟨⟨-, h1⟩, e1⟩ | ⟨⟨-, h1⟩, e1⟩ <;> rcases h2 with ⟨⟨-, h2⟩, e2⟩ | ⟨⟨-, h2⟩, e2⟩
    · omega
    · omega
    · exact hD.1 v (TransGen.head e2 (TransGen.head e1 p))
    · omega
  · exfalso
    have e1 : s v = 0 := by omega
    have e2 : s u = 3 := by omega
    rcases SN_half hNu with h1 | h1
    · have := Lv_big hB.rng hm Nu_sub h1; omega
    rcases SN_half hNv with h2 | h2
    · rw [e2] at h1; rw [e1] at h2
      obtain ⟨a, ha, b, hb, e⟩ := hQ (0 + 1) _ Nu_sub (Nd H s Th u (0 + 1 + 1)) Nd_sub h2 h1
      exact hD.1 v (TransGen.head (mem_Nu.1 ha).2 (TransGen.head e (TransGen.head (mem_Nd.1 hb).2 p)))
    · have := Lv_big hB.rng hm Nd_sub h2; omega

/-- **Lemma 4 (II).** `v` is at least two levels above `u`, both between the ends of an edge. -/
theorem conflict_II {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {m : ℕ} (hD : IsDiag H) (hB : Bal s Th m)
    (hQ : QR H s Th m) {u v : V} (hu : 0 ≤ s u ∧ s u ≤ 3) (hv : 0 ≤ s v ∧ s v ≤ 3)
    (hNu : 2 * m ≤ (SN H s Th u).card) (hNv : 2 * m ≤ (SN H s Th v).card) (hs : s u + 2 ≤ s v)
    {p q : V} (e : (p, q) ∈ H) (hp : Rs H p u) (hq : Rs H v q) :
    Even (s u - s v) ∧ Disjoint (SN H s Th u) (SN H s Th v) := by
  have hm := hB.pos
  have hd : s v = s u + 2 ∨ s v = s u + 3 := by omega
  rcases hd with hd | hd
  · refine ⟨⟨-1, by omega⟩, disjoint_left.2 fun w h1 h2 => ?_⟩
    simp only [SN, mem_union, mem_Nu, mem_Nd] at h1 h2
    rcases h1 with ⟨⟨-, h1⟩, e1⟩ | ⟨⟨-, h1⟩, e1⟩ <;> rcases h2 with ⟨⟨-, h2⟩, e2⟩ | ⟨⟨-, h2⟩, e2⟩
    · omega
    · exact hD.2 p q e w (TransGen.tail' hp e1) (TransGen.head' e2 hq)
    · omega
    · omega
  · exfalso
    have e1 : s u = 0 := by omega
    have e2 : s v = 3 := by omega
    rcases SN_half hNv with h1 | h1
    · have := Lv_big hB.rng hm Nu_sub h1; omega
    rcases SN_half hNu with h2 | h2
    · rw [e2] at h1; rw [e1] at h2
      obtain ⟨a, ha, b, hb, e3⟩ := hQ (0 + 1) _ Nu_sub (Nd H s Th v (0 + 1 + 1)) Nd_sub h2 h1
      exact hD.2 p q e a (TransGen.tail' hp (mem_Nu.1 ha).2) (TransGen.head e3 (TransGen.head' (mem_Nd.1 hb).2 hq))
    · have := Lv_big hB.rng hm Nd_sub h2; omega

/-- Two big sets next to a large level have a common neighbour there. -/
theorem join {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {m : ℕ} (hQ : QR H s Th m) {l l' j : ℤ}
    {A B : Finset V} (hA : A ⊆ Lv s Th l) (hB : B ⊆ Lv s Th l') (h1 : m ≤ A.card) (h2 : m ≤ B.card)
    (hl : l = j + 1 ∨ j = l + 1) (hl' : l' = j + 1 ∨ j = l' + 1) (hj : 2 * m ≤ (Lv s Th j).card) (hm : 0 < m) :
    ∃ w a b, a ∈ A ∧ b ∈ B ∧ (l = j + 1 ∧ (w, a) ∈ H ∨ j = l + 1 ∧ (a, w) ∈ H) ∧
      (l' = j + 1 ∧ (w, b) ∈ H ∨ j = l' + 1 ∧ (b, w) ∈ H) := by
  have few : ∀ (k : ℤ) (C : Finset V), C ⊆ Lv s Th k → m ≤ C.card → (k = j + 1 ∨ j = k + 1) →
      ((Lv s Th j).filter fun w => ∀ a ∈ C, ¬ (k = j + 1 ∧ (w, a) ∈ H ∨ j = k + 1 ∧ (a, w) ∈ H)).card < m := by
    intro k C hC hCm hk
    by_contra hc
    rw [not_lt] at hc
    rcases hk with hk | hk
    · obtain ⟨w, hw, a, ha, e⟩ := hQ j _ (filter_subset _ _) C (hk ▸ hC) hc hCm
      exact (mem_filter.1 hw).2 a ha (Or.inl ⟨hk, e⟩)
    · obtain ⟨a, ha, w, hw, e⟩ := hQ k C hC _ (by rw [← hk]; exact filter_subset _ _) hCm hc
      exact (mem_filter.1 hw).2 a ha (Or.inr ⟨hk, e⟩)
  have f1 := few l A hA h1 hl
  have f2 := few l' B hB h2 hl'
  obtain ⟨w, hw, hn⟩ : ∃ w ∈ Lv s Th j, w ∉
      ((Lv s Th j).filter fun w => ∀ a ∈ A, ¬ (l = j + 1 ∧ (w, a) ∈ H ∨ j = l + 1 ∧ (a, w) ∈ H)) ∪
      ((Lv s Th j).filter fun w => ∀ a ∈ B, ¬ (l' = j + 1 ∧ (w, a) ∈ H ∨ j = l' + 1 ∧ (a, w) ∈ H)) := by
    by_contra hc
    have h3 := card_le_card (show Lv s Th j ⊆ _ from fun w hw => by
      by_contra h; exact hc ⟨w, hw, h⟩)
    have h4 := h3.trans (card_union_le _ _)
    omega
  rw [mem_union, not_or, mem_filter, mem_filter] at hn
  have g1 : ∃ a ∈ A, (l = j + 1 ∧ (w, a) ∈ H ∨ j = l + 1 ∧ (a, w) ∈ H) := by
    by_contra hc; exact hn.1 ⟨hw, fun a ha h => hc ⟨a, ha, h⟩⟩
  have g2 : ∃ a ∈ B, (l' = j + 1 ∧ (w, a) ∈ H ∨ j = l' + 1 ∧ (a, w) ∈ H) := by
    by_contra hc; exact hn.2 ⟨hw, fun a ha h => hc ⟨a, ha, h⟩⟩
  obtain ⟨a, ha, h3⟩ := g1
  obtain ⟨b, hb, h4⟩ := g2
  exact ⟨w, a, b, ha, hb, h3, h4⟩

section attach
variable {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {m : ℕ}

/-- The level between `l` and `l + 2` is large if both of these contain big sets. -/
theorem mid_big (hB : Bal s Th m) {l : ℤ} (h1 : m ≤ (Lv s Th l).card) (h2 : m ≤ (Lv s Th (l + 2)).card) :
    2 * m ≤ (Lv s Th (l + 1)).card := by
  have hm := hB.pos
  have r1 := Lv_big hB.rng hm subset_rfl h1
  have r2 := Lv_big hB.rng hm subset_rfl h2
  have e1 := hB.even; have e2 := hB.odd
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hl with rfl | rfl
  · have h3 : (Lv s Th 3).card < m := by
      by_contra hc; exact hB.h03 h1 (not_lt.1 hc)
    have : (0 : ℤ) + 1 = 1 := rfl
    rw [this]; omega
  · have h3 : (Lv s Th 0).card < m := by
      by_contra hc; exact hB.h03 (not_lt.1 hc) h2
    have : (1 : ℤ) + 1 = 2 := rfl
    rw [this]; omega

/-- A level with a big set has a large neighbouring level. -/
theorem next_big (hB : Bal s Th m) {l : ℤ} (h1 : m ≤ (Lv s Th l).card) :
    ∃ j, (j = l + 1 ∨ l = j + 1) ∧ 2 * m ≤ (Lv s Th j).card := by
  have hm := hB.pos
  have r1 := Lv_big hB.rng hm subset_rfl h1
  have e1 := hB.even; have e2 := hB.odd
  have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl with rfl | rfl | rfl | rfl
  · have h3 : (Lv s Th 3).card < m := by
      by_contra hc; exact hB.h03 h1 (not_lt.1 hc)
    exact ⟨1, Or.inl rfl, by omega⟩
  · by_cases h : 2 * m ≤ (Lv s Th 0).card
    · exact ⟨0, Or.inr rfl, h⟩
    · exact ⟨2, Or.inl rfl, by omega⟩
  · by_cases h : 2 * m ≤ (Lv s Th 1).card
    · exact ⟨1, Or.inr rfl, h⟩
    · exact ⟨3, Or.inl rfl, by omega⟩
  · have h3 : (Lv s Th 0).card < m := by
      by_contra hc; exact hB.h03 (not_lt.1 hc) h1
    exact ⟨2, Or.inr rfl, by omega⟩

theorem not_far (hB : Bal s Th m) {l l' : ℤ} (h1 : m ≤ (Lv s Th l).card) (h2 : m ≤ (Lv s Th l').card)
    (hl : l + 3 ≤ l') : False := by
  have hm := hB.pos
  have r1 := Lv_big hB.rng hm subset_rfl h1
  have r2 := Lv_big hB.rng hm subset_rfl h2
  have e1 : l = 0 := by omega
  have e2 : l' = 3 := by omega
  subst e1; subst e2; exact hB.h03 h1 h2

theorem big_uu (hD : IsDiag H) (hB : Bal s Th m) (hQ : QR H s Th m) {v : V} {l l' : ℤ} (hl : l < l')
    (h1 : m ≤ (Nu H s Th v l).card) (h2 : m ≤ (Nu H s Th v l').card) : False := by
  have hm := hB.pos
  have g1 := h1.trans (card_le_card Nu_sub); have g2 := h2.trans (card_le_card Nu_sub)
  have : l' = l + 1 ∨ l' = l + 2 ∨ l + 3 ≤ l' := by omega
  rcases this with rfl | rfl | h
  · obtain ⟨a, ha, b, hb, e⟩ := hQ l _ Nu_sub _ Nu_sub h1 h2
    exact hD.2 _ _ (mem_Nu.1 hb).2 a (.single (mem_Nu.1 ha).2) (.single e)
  · obtain ⟨w, a, b, ha, hb, h3, h4⟩ := join (j := l + 1) hQ Nu_sub Nu_sub h1 h2 (by omega) (by omega)
      (mid_big hB g1 g2) hm
    have e1 : (a, w) ∈ H := h3.elim (fun h => by omega) fun h => h.2
    have e2 : (w, b) ∈ H := h4.elim (fun h => h.2) fun h => by omega
    exact hD.2 _ _ (mem_Nu.1 hb).2 a (.single (mem_Nu.1 ha).2) (.head e1 (.single e2))
  · exact not_far hB g1 g2 h

theorem big_dd (hD : IsDiag H) (hB : Bal s Th m) (hQ : QR H s Th m) {v : V} {l l' : ℤ} (hl : l < l')
    (h1 : m ≤ (Nd H s Th v l).card) (h2 : m ≤ (Nd H s Th v l').card) : False := by
  have hm := hB.pos
  have g1 := h1.trans (card_le_card Nd_sub); have g2 := h2.trans (card_le_card Nd_sub)
  have : l' = l + 1 ∨ l' = l + 2 ∨ l + 3 ≤ l' := by omega
  rcases this with rfl | rfl | h
  · obtain ⟨a, ha, b, hb, e⟩ := hQ l _ Nd_sub _ Nd_sub h1 h2
    exact hD.2 _ _ (mem_Nd.1 ha).2 b (.single e) (.single (mem_Nd.1 hb).2)
  · obtain ⟨w, a, b, ha, hb, h3, h4⟩ := join (j := l + 1) hQ Nd_sub Nd_sub h1 h2 (by omega) (by omega)
      (mid_big hB g1 g2) hm
    have e1 : (a, w) ∈ H := h3.elim (fun h => by omega) fun h => h.2
    have e2 : (w, b) ∈ H := h4.elim (fun h => h.2) fun h => by omega
    exact hD.2 _ _ (mem_Nd.1 ha).2 w (.single e1) (.head e2 (.single (mem_Nd.1 hb).2))
  · exact not_far hB g1 g2 h

theorem big_ud (hD : IsDiag H) (hB : Bal s Th m) (hQ : QR H s Th m) {v : V} {l l' : ℤ} (hl : l' ≠ l - 2)
    (h1 : m ≤ (Nu H s Th v l).card) (h2 : m ≤ (Nd H s Th v l').card) : False := by
  have hm := hB.pos
  have g1 := h1.trans (card_le_card Nu_sub); have g2 := h2.trans (card_le_card Nd_sub)
  have : l = l' + 1 ∨ l' = l ∨ l' = l + 1 ∨ l' = l + 2 ∨ l + 3 ≤ l' ∨ l' + 3 ≤ l := by omega
  rcases this with rfl | rfl | rfl | rfl | h | h
  · obtain ⟨b, hb, a, ha, e⟩ := hQ l' _ Nd_sub _ Nu_sub h2 h1
    exact hD.2 _ _ e v (.single (mem_Nd.1 hb).2) (.single (mem_Nu.1 ha).2)
  · obtain ⟨j, hj, hj2⟩ := next_big hB g1
    obtain ⟨w, a, b, ha, hb, h3, h4⟩ := join (j := j) hQ Nu_sub Nd_sub h1 h2 (by omega) (by omega) hj2 hm
    have ea := (mem_Nu.1 ha).2; have eb := (mem_Nd.1 hb).2
    rcases h3 with h3 | h3
    · have e2 : (w, b) ∈ H := h4.elim (fun h => h.2) fun h => by omega
      exact hD.2 _ _ h3.2 b (.single e2) (.head eb (.single ea))
    · have e2 : (b, w) ∈ H := h4.elim (fun h => by omega) fun h => h.2
      exact hD.2 _ _ e2 v (.single eb) (.head ea (.single h3.2))
  · obtain ⟨a, ha, b, hb, e⟩ := hQ l _ Nu_sub _ Nd_sub h1 h2
    exact hD.1 v (.head (mem_Nu.1 ha).2 (.head e (.single (mem_Nd.1 hb).2)))
  · obtain ⟨w, a, b, ha, hb, h3, h4⟩ := join (j := l + 1) hQ Nu_sub Nd_sub h1 h2 (by omega) (by omega)
      (mid_big hB g1 g2) hm
    have e1 : (a, w) ∈ H := h3.elim (fun h => by omega) fun h => h.2
    have e2 : (w, b) ∈ H := h4.elim (fun h => h.2) fun h => by omega
    exact hD.1 v (.head (mem_Nu.1 ha).2 (.head e1 (.head e2 (.single (mem_Nd.1 hb).2))))
  · exact not_far hB g1 g2 h
  · exact not_far hB g2 g1 h

/-- **Lemma 5 (attachments).** All but at most `8 m` neighbours of `v` in `Th` are standard for one level `i`. -/
theorem attach (hD : IsDiag H) (hB : Bal s Th m) (hQ : QR H s Th m) (v : V) : ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧
    (Th.filter fun w => ((v, w) ∈ H ∧ s w ≠ i + 1) ∨ ((w, v) ∈ H ∧ s w ≠ i - 1)).card ≤ 8 * m := by
  have hm := hB.pos
  have main : ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ (∀ l, l ≠ i + 1 → (Nu H s Th v l).card ≤ m) ∧
      ∀ l, l ≠ i - 1 → (Nd H s Th v l).card ≤ m := by
    by_cases h1 : ∃ l, m ≤ (Nu H s Th v l).card
    · obtain ⟨l, hl⟩ := h1
      have r := Lv_big hB.rng hm Nu_sub hl
      refine ⟨l - 1, by omega, by omega, fun l' h => ?_, fun l' h => ?_⟩
      · by_contra hc
        rcases lt_or_gt_of_ne (show l' ≠ l by omega) with h2 | h2
        · exact big_uu hD hB hQ h2 (not_le.1 hc).le hl
        · exact big_uu hD hB hQ h2 hl (not_le.1 hc).le
      · by_contra hc; exact big_ud hD hB hQ (by omega) hl (not_le.1 hc).le
    · have h1' : ∀ l, (Nu H s Th v l).card ≤ m := fun l => by
        by_contra hc; exact h1 ⟨l, (not_le.1 hc).le⟩
      by_cases h2 : ∃ l, m ≤ (Nd H s Th v l).card
      · obtain ⟨l, hl⟩ := h2
        have r := Lv_big hB.rng hm Nd_sub hl
        refine ⟨l + 1, by omega, by omega, fun l' _ => h1' l', fun l' h => ?_⟩
        by_contra hc
        rcases lt_or_gt_of_ne (show l' ≠ l by omega) with h2 | h2
        · exact big_dd hD hB hQ h2 (not_le.1 hc).le hl
        · exact big_dd hD hB hQ h2 hl (not_le.1 hc).le
      · exact ⟨0, by omega, by omega, fun l _ => h1' l, fun l _ => by
          by_contra hc; exact h2 ⟨l, (not_le.1 hc).le⟩⟩
  obtain ⟨i, hi1, hi2, hU, hL⟩ := main
  refine ⟨i, hi1, hi2, ?_⟩
  have hsub : (Th.filter fun w => ((v, w) ∈ H ∧ s w ≠ i + 1) ∨ ((w, v) ∈ H ∧ s w ≠ i - 1)) ⊆
      (Icc (0 : ℤ) 3).biUnion fun l => (if l = i + 1 then ∅ else Nu H s Th v l) ∪
        (if l = i - 1 then ∅ else Nd H s Th v l) := by
    intro w hw
    obtain ⟨hT, h⟩ := mem_filter.1 hw
    refine mem_biUnion.2 ⟨s w, mem_Icc.2 (hB.rng w hT), mem_union.2 ?_⟩
    rcases h with ⟨e, h⟩ | ⟨e, h⟩
    · left; rw [if_neg h]; exact mem_Nu.2 ⟨⟨hT, rfl⟩, e⟩
    · right; rw [if_neg h]; exact mem_Nd.2 ⟨⟨hT, rfl⟩, e⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (2 * m) fun l _ => ?_).trans ?_)
  · refine (card_union_le _ _).trans ?_
    have h1 : (if l = i + 1 then ∅ else Nu H s Th v l).card ≤ m := by
      split_ifs with h
      · simp
      · exact hU l h
    have h2 : (if l = i - 1 then ∅ else Nd H s Th v l).card ≤ m := by
      split_ifs with h
      · simp
      · exact hL l h
    omega
  · rw [Int.card_Icc]; norm_num; omega

end attach
end
end QGCW
#print axioms QGCW.conflict_I
#print axioms QGCW.conflict_II
#print axioms QGCW.attach
