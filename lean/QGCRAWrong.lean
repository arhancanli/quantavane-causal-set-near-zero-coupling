import QGCDTight
import QGCWCount

/-! # Wrong neighbours, part 1 (paper, Lemma "W" and Lemma "M" (a))

`St J s Th x i`: neighbours of `x` in `Th` that are standard for the index `i`; `Ns J s Th x i` (QGCDAtt): the others.
`TT H s Th`: property (T) of Lemma "transfer", with `w = 165/10^5`, `σ = 691/10^6`. -/

namespace QGCR
open Finset Relation QGCW QGCD
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def St (J : Finset (V × V)) (s : V → ℤ) (Th : Finset V) (x : V) (i : ℤ) : Finset V := Nu J s Th x (i + 1) ∪ Nd J s Th x (i - 1)

theorem mem_St {J : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {x : V} {i : ℤ} {w : V} :
    w ∈ St J s Th x i ↔ w ∈ Th ∧ (((x, w) ∈ J ∧ s w = i + 1) ∨ ((w, x) ∈ J ∧ s w = i - 1)) := by
  rw [St, mem_union, mem_Nu, mem_Nd]; tauto

theorem mem_Ns {J : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {x : V} {i : ℤ} {w : V} :
    w ∈ Ns J s Th x i ↔ w ∈ Th ∧ (((x, w) ∈ J ∧ s w ≠ i + 1) ∨ ((w, x) ∈ J ∧ s w ≠ i - 1)) := mem_filter

/-- **Lemma "W".** If `x` has a standard neighbour `v` for `i`, every other neighbour `t` has level `i`, or `i + 2` and is above, or `i - 2` and is
below; and no pair of `t` and `v` is free. -/
theorem wrong_side {J : Finset (V × V)} {s : V → ℤ} {W : Finset V} (hC : NoConf J s W) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) {x v t : V} {i : ℤ}
    (hv : v ∈ St J s W x i) (ht : t ∈ Ns J s W x i) :
    (((x, t) ∈ J ∧ (s t = i ∨ s t = i + 2)) ∨ ((t, x) ∈ J ∧ (s t = i ∨ s t = i - 2))) ∧ (t, v) ∉ Fr J s W ∧ (v, t) ∉ Fr J s W := by
  obtain ⟨hvW, hv⟩ := mem_St.1 hv
  obtain ⟨htW, ht⟩ := mem_Ns.1 ht
  have rv := hr v hvW; have rt := hr t htW
  rcases hv with ⟨ev, lv⟩ | ⟨ev, lv⟩ <;> rcases ht with ⟨et, lt⟩ | ⟨et, lt⟩
  · have h1 := hC.2 v hvW t htW x t et (.single ev) .refl
    have h2 := hC.2 t htW v hvW x v ev (.single et) .refl
    exact ⟨Or.inl ⟨et, by omega⟩, fun h => (mem_Fr.1 h).2.2 x v ev ⟨.single et, .refl⟩, fun h => (mem_Fr.1 h).2.2 x t et ⟨.single ev, .refl⟩⟩
  · have rp : Rp J t v := .head et (.single ev)
    have h1 := hC.1 t htW v hvW rp
    exact ⟨Or.inr ⟨et, by omega⟩, fun h => (mem_Fr.1 h).2.1 rp, fun h => by have := (mem_Es.1 (mem_Fr.1 h).1).2; omega⟩
  · have rp : Rp J v t := .head ev (.single et)
    have h1 := hC.1 v hvW t htW rp
    exact ⟨Or.inl ⟨et, by omega⟩, fun h => by have := (mem_Es.1 (mem_Fr.1 h).1).2; omega, fun h => (mem_Fr.1 h).2.1 rp⟩
  · have h1 := hC.2 t htW v hvW t x et .refl (.single ev)
    have h2 := hC.2 v hvW t htW v x ev .refl (.single et)
    exact ⟨Or.inr ⟨et, by omega⟩, fun h => (mem_Fr.1 h).2.2 t x et ⟨.refl, .single ev⟩, fun h => (mem_Fr.1 h).2.2 v x ev ⟨.refl, .single et⟩⟩

theorem touch_inn (H : Finset (V × V)) (W : Finset V) : touch H Wᶜ ∪ inn H W = H := by
  ext ⟨a, b⟩
  rw [mem_union, mem_touch, mem_inn, mem_compl, mem_compl]; tauto

/-- The edges inside the core are free pairs with respect to the other edges. -/
theorem inn_Fr {H : Finset (V × V)} {s : V → ℤ} {W : Finset V} (hD : IsDiag H) (hL : Lay H s W) : inn H W ⊆ Fr (touch H Wᶜ) s W := by
  have hS : inn H W ⊆ Es s W := fun ⟨a, b⟩ h => by
    obtain ⟨h1, h2, h3⟩ := mem_inn.1 h; exact mem_Es.2 ⟨⟨h2, h3⟩, hL.std a b h1 h2 h3⟩
  refine (cube (hD.sub (touch_sub _ _)) (fun u v h hu hv => ?_) hL.conf hS).1 (by rw [touch_inn]; exact hD)
  rcases (mem_touch.1 h).2 with k | k <;> exact mem_compl.1 k (by assumption)

theorem St_touch {H : Finset (V × V)} {s : V → ℤ} {W Th : Finset V} {x : V} (hx : x ∉ W) (i : ℤ) : St (touch H Wᶜ) s Th x i = St H s Th x i := by
  ext w; simp only [mem_St, mem_touch, mem_compl, hx, not_false_eq_true, true_or, or_true, and_true]

theorem Ns_touch {H : Finset (V × V)} {s : V → ℤ} {W Th : Finset V} {x : V} (hx : x ∉ W) (i : ℤ) : Ns (touch H Wᶜ) s Th x i = Ns H s Th x i := by
  ext w; simp only [mem_Ns, mem_touch, mem_compl, hx, not_false_eq_true, true_or, or_true, and_true]

theorem St_sub {J : Finset (V × V)} {s : V → ℤ} {Th W : Finset V} (h : Th ⊆ W) {x : V} {i : ℤ} : St J s Th x i ⊆ St J s W x i :=
  fun _ hw => mem_St.2 ⟨h (mem_St.1 hw).1, (mem_St.1 hw).2⟩

theorem Ns_sub {J : Finset (V × V)} {s : V → ℤ} {Th W : Finset V} (h : Th ⊆ W) {x : V} {i : ℤ} : Ns J s Th x i ⊆ Ns J s W x i :=
  fun _ hw => mem_Ns.2 ⟨h (mem_Ns.1 hw).1, (mem_Ns.1 hw).2⟩

/-- Lemma "W" in a diagram: levels, and no edge between wrong and standard neighbours. -/
theorem wrong_edge {H : Finset (V × V)} {s : V → ℤ} {W : Finset V} (hD : IsDiag H) (hL : Lay H s W) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) {x v t : V}
    (hx : x ∉ W) {i : ℤ} (hv : v ∈ St H s W x i) (ht : t ∈ Ns H s W x i) :
    (((x, t) ∈ H ∧ (s t = i ∨ s t = i + 2)) ∨ ((t, x) ∈ H ∧ (s t = i ∨ s t = i - 2))) ∧ (t, v) ∉ H ∧ (v, t) ∉ H := by
  rw [← St_touch hx] at hv; rw [← Ns_touch hx] at ht
  obtain ⟨h1, h2, h3⟩ := wrong_side hL.conf hr hv ht
  have hvW := (mem_St.1 hv).1; have htW := (mem_Ns.1 ht).1
  exact ⟨h1.imp (fun h => ⟨touch_sub _ _ h.1, h.2⟩) (fun h => ⟨touch_sub _ _ h.1, h.2⟩), fun h => h2 (inn_Fr hD hL (mem_inn.2 ⟨h, htW, hvW⟩)),
    fun h => h3 (inn_Fr hD hL (mem_inn.2 ⟨h, hvW, htW⟩))⟩

variable {n : ℕ}

/-- Property (T) of Lemma "transfer". -/
def TT (H : Finset (Fin n × Fin n)) (s : Fin n → ℤ) (Th : Finset (Fin n)) : Prop := ∀ A' ⊆ Pev s Th, ∀ B' ⊆ Pod s Th,
  165 / 10 ^ 5 * (n : ℝ) < A'.card → 165 / 10 ^ 5 * (n : ℝ) < B'.card →
  691 / 10 ^ 6 * (n : ℝ) ^ 2 ≤ ((A'.card : ℝ) - 165 / 10 ^ 5 * n) * (B'.card - 165 / 10 ^ 5 * n) → ∃ a ∈ A', ∃ b ∈ B', (a, b) ∈ H ∨ (b, a) ∈ H

theorem TT.mono {H : Finset (Fin n × Fin n)} {s : Fin n → ℤ} {Th W : Finset (Fin n)} (h : TT H s W) (hs : Th ⊆ W) : TT H s Th :=
  fun A' hA B' hB => h A' (hA.trans (filter_subset_filter _ hs)) B' (hB.trans (filter_subset_filter _ hs))

/-- The wrong neighbours lie in the side opposite to the standard ones (or there are no standard ones). -/
theorem wrong_even {H : Finset (V × V)} {s : V → ℤ} {W : Finset V} (hD : IsDiag H) (hL : Lay H s W) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) {x : V}
    (hx : x ∉ W) {i : ℤ} (hv : (St H s W x i).Nonempty) {t : V} (ht : t ∈ Ns H s W x i) : Even (s t - i) := by
  obtain ⟨v, hv⟩ := hv
  rw [Int.even_iff]
  rcases (wrong_edge hD hL hr hx hv ht).1 with ⟨-, h | h⟩ | ⟨-, h | h⟩ <;> omega

/-- **Lemma "M", the area.** -/
theorem wrong_area {H : Finset (Fin n × Fin n)} {s : Fin n → ℤ} {W Th : Finset (Fin n)} (hD : IsDiag H) (hL : Lay H s W)
    (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) (hs : Th ⊆ W) (hT : TT H s Th) {x : Fin n} (hx : x ∉ W) {i : ℤ}
    (h1 : 165 / 10 ^ 5 * (n : ℝ) < (St H s Th x i).card) (h2 : 165 / 10 ^ 5 * (n : ℝ) < (Ns H s Th x i).card) :
    (((St H s Th x i).card : ℝ) - 165 / 10 ^ 5 * n) * ((Ns H s Th x i).card - 165 / 10 ^ 5 * n) < 691 / 10 ^ 6 * (n : ℝ) ^ 2 := by
  by_contra hc
  rw [not_lt] at hc
  have h0 : (0 : ℝ) ≤ 165 / 10 ^ 5 * (n : ℝ) := by positivity
  have hne : (St H s W x i).Nonempty := by
    have : 0 < (St H s Th x i).card := by exact_mod_cast h0.trans_lt h1
    exact (card_pos.1 this).mono (St_sub hs)
  have e1 : ∀ v ∈ St H s Th x i, v ∈ Th ∧ (s v - i) % 2 = 1 := fun v hv => by
    obtain ⟨a, b⟩ := mem_St.1 hv; exact ⟨a, by omega⟩
  have e2 : ∀ v ∈ Ns H s Th x i, v ∈ Th ∧ (s v - i) % 2 = 0 := fun v hv =>
    ⟨(mem_Ns.1 hv).1, Int.even_iff.1 (wrong_even hD hL hr hx hne (Ns_sub hs hv))⟩
  have key : ∀ v ∈ St H s Th x i, ∀ t ∈ Ns H s Th x i, (t, v) ∉ H ∧ (v, t) ∉ H := fun v hv t ht =>
    (wrong_edge hD hL hr hx (St_sub hs hv) (Ns_sub hs ht)).2
  rcases Int.even_or_odd i with hi | hi
  · rw [Int.even_iff] at hi
    obtain ⟨a, ha, b, hb, e⟩ := hT (Ns H s Th x i) (fun v hv => mem_filter.2 ⟨(e2 v hv).1, by have := (e2 v hv).2; rw [Int.even_iff]; omega⟩)
      (St H s Th x i) (fun v hv => mem_filter.2 ⟨(e1 v hv).1, by have := (e1 v hv).2; rw [Int.even_iff]; omega⟩) h2 h1 (hc.trans (le_of_eq (mul_comm _ _)))
    exact e.elim (key b hb a ha).1 (key b hb a ha).2
  · rw [Int.odd_iff] at hi
    obtain ⟨a, ha, b, hb, e⟩ := hT (St H s Th x i) (fun v hv => mem_filter.2 ⟨(e1 v hv).1, by have := (e1 v hv).2; rw [Int.even_iff]; omega⟩)
      (Ns H s Th x i) (fun v hv => mem_filter.2 ⟨(e2 v hv).1, by have := (e2 v hv).2; rw [Int.even_iff]; omega⟩) h1 h2 hc
    exact e.elim (key a ha b hb).2 (key a ha b hb).1

/-- The area in the form that is used: `p n <= |St|` gives `|Ns| <= r n`. -/
theorem wrong_le {H : Finset (Fin n × Fin n)} {s : Fin n → ℤ} {W Th : Finset (Fin n)} (hD : IsDiag H) (hL : Lay H s W)
    (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) (hs : Th ⊆ W) (hT : TT H s Th) {x : Fin n} (hx : x ∉ W) {i : ℤ} {p r : ℝ} (hp : 165 / 10 ^ 5 < p)
    (hq : 165 / 10 ^ 5 < r) (hpr : 691 / 10 ^ 6 ≤ (p - 165 / 10 ^ 5) * (r - 165 / 10 ^ 5)) (h1 : p * (n : ℝ) ≤ (St H s Th x i).card) :
    ((Ns H s Th x i).card : ℝ) ≤ r * n := by
  by_contra hc
  rw [not_le] at hc
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; rw [eq_empty_of_isEmpty (Ns H s Th x i)] at hc; simp at hc
  have n0 : (0 : ℝ) < n := by exact_mod_cast h0
  have g1 := mul_lt_mul_of_pos_right hp n0
  have g2 := mul_lt_mul_of_pos_right hq n0
  have h := wrong_area hD hL hr hs hT hx (g1.trans_le h1) (g2.trans hc)
  have h3 : (p * (n : ℝ) - 165 / 10 ^ 5 * n) * (r * n - 165 / 10 ^ 5 * n) ≤
      ((St H s Th x i).card - 165 / 10 ^ 5 * n) * ((Ns H s Th x i).card - 165 / 10 ^ 5 * n) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_right hpr (sq_nonneg (n : ℝ))
  nlinarith

/-- **Lemma "M" (a)**: `p₀ = 0.095`, `r̄ = 0.0091` (paper `0.0097`). -/
theorem wrong_few {H : Finset (Fin n × Fin n)} {s : Fin n → ℤ} {W Th : Finset (Fin n)} (hD : IsDiag H) (hL : Lay H s W)
    (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) (hs : Th ⊆ W) (hT : TT H s Th) {x : Fin n} (hx : x ∉ W) {i : ℤ}
    (h1 : 95 / 1000 * (n : ℝ) ≤ (St H s Th x i).card) : ((Ns H s Th x i).card : ℝ) ≤ 91 / 10 ^ 4 * n :=
  wrong_le hD hL hr hs hT hx (by norm_num) (by norm_num) (by norm_num) h1

/-- **Lemma "M" (b), first part.** An index with the largest number of standard neighbours; there are at most twice as many wrong ones. -/
theorem wrong_low {H : Finset (V × V)} {s : V → ℤ} {W Th : Finset V} (hD : IsDiag H) (hL : Lay H s W) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) (hs : Th ⊆ W)
    {x : V} (hx : x ∉ W) : ∃ i ∈ Icc (-1 : ℤ) 4, (∀ j, (St H s Th x j).card ≤ (St H s Th x i).card) ∧
      (Ns H s Th x i).card ≤ 2 * (St H s Th x i).card ∧ ∀ t ∈ Ns H s Th x i, Even (s t - i) := by
  obtain ⟨i, hi, hm⟩ := exists_max_image (Icc (-1 : ℤ) 4) (fun j => (St H s Th x j).card) ⟨0, by simp⟩
  have hm' : ∀ j, (St H s Th x j).card ≤ (St H s Th x i).card := fun j => by
    by_cases hj : j ∈ Icc (-1 : ℤ) 4
    · exact hm j hj
    · have : St H s Th x j = ∅ := eq_empty_iff_forall_notMem.2 fun w hw => by
        obtain ⟨a, b⟩ := mem_St.1 hw
        have := hr w (hs a)
        exact hj (mem_Icc.2 (by omega))
      rw [this, card_empty]; exact Nat.zero_le _
  rcases (St H s Th x i).eq_empty_or_nonempty with h0 | h0
  · have hN : Ns H s Th x i = ∅ := eq_empty_iff_forall_notMem.2 fun w hw => by
      obtain ⟨a, b⟩ := mem_Ns.1 hw
      have h2 : ∀ j, w ∉ St H s Th x j := fun j hj => by
        have := hm' j; rw [h0, card_empty] at this; exact absurd (card_pos.2 ⟨w, hj⟩) (by omega)
      rcases b with ⟨e, -⟩ | ⟨e, -⟩
      · exact h2 (s w - 1) (mem_St.2 ⟨a, Or.inl ⟨e, by ring⟩⟩)
      · exact h2 (s w + 1) (mem_St.2 ⟨a, Or.inr ⟨e, by ring⟩⟩)
    refine ⟨i, hi, hm', ?_, ?_⟩ <;> rw [hN]
    · simp
    · simp
  · have hne := h0.mono (St_sub hs)
    refine ⟨i, hi, hm', ?_, fun t ht => wrong_even hD hL hr hx hne (Ns_sub hs ht)⟩
    have hsub : Ns H s Th x i ⊆ St H s Th x (i - 1) ∪ St H s Th x (i + 1) := fun t ht => by
      obtain ⟨v, hv⟩ := hne
      have a := (mem_Ns.1 ht).1
      rw [mem_union, mem_St, mem_St]
      rcases (wrong_edge hD hL hr hx hv (Ns_sub hs ht)).1 with ⟨e, h | h⟩ | ⟨e, h | h⟩
      · exact Or.inl ⟨a, Or.inl ⟨e, by omega⟩⟩
      · exact Or.inr ⟨a, Or.inl ⟨e, by omega⟩⟩
      · exact Or.inr ⟨a, Or.inr ⟨e, by omega⟩⟩
      · exact Or.inl ⟨a, Or.inr ⟨e, by omega⟩⟩
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := hm' (i - 1); have := hm' (i + 1)
    omega

end
end QGCR
#print axioms QGCR.wrong_side
#print axioms QGCR.wrong_few
#print axioms QGCR.wrong_low
