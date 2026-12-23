import QGCWCount

/-! # Lemma 9: bases that are not quasi-random, and the total count -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Few subsets of the standard pairs are not quasi-random. -/
theorem not_QR_count {t : V → ℤ} {Th : Finset V} {m : ℕ} (hm : 0 < m) (hr : ∀ v ∈ Th, 0 ≤ t v ∧ t v ≤ 3) :
    (((Es t Th).powerset.filter fun S => ¬ QR S t Th m).card : ℝ) ≤
      4 * ((2 : ℝ) ^ Th.card) ^ 2 * (2 ^ (Es t Th).card * (1 / 2) ^ (m * m)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Icc (0 : ℤ) 3 ×ˢ (Th.powerset ×ˢ Th.powerset) := ⟨_, rfl⟩
  have hsub : ((Es t Th).powerset.filter fun S => ¬ QR S t Th m) ⊆
      (Q.filter fun q => q.2.1 ⊆ Lv t Th q.1 ∧ q.2.2 ⊆ Lv t Th (q.1 + 1) ∧ m ≤ q.2.1.card ∧ m ≤ q.2.2.card).biUnion
        fun q => (Es t Th \ (q.2.1 ×ˢ q.2.2)).powerset := by
    intro S hS
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    unfold QR at h2
    push Not at h2
    obtain ⟨l, A, hA, B, hB, hAm, hBm, hno⟩ := h2
    refine mem_biUnion.2 ⟨(l, (A, B)), mem_filter.2 ⟨?_, hA, hB, hAm, hBm⟩, mem_powerset.2 fun ⟨a, b⟩ e =>
      mem_sdiff.2 ⟨mem_powerset.1 h1 e, fun h => hno a (mem_product.1 h).1 b (mem_product.1 h).2 e⟩⟩
    rw [hQ]
    exact mem_product.2 ⟨mem_Icc.2 (Lv_big hr hm hA hAm), mem_product.2 ⟨mem_powerset.2 (hA.trans (filter_subset _ _)),
      mem_powerset.2 (hB.trans (filter_subset _ _))⟩⟩
  have hone : ∀ q ∈ Q.filter (fun q => q.2.1 ⊆ Lv t Th q.1 ∧ q.2.2 ⊆ Lv t Th (q.1 + 1) ∧ m ≤ q.2.1.card ∧ m ≤ q.2.2.card),
      ((Es t Th \ (q.2.1 ×ˢ q.2.2)).powerset.card : ℝ) ≤ 2 ^ (Es t Th).card * (1 / 2) ^ (m * m) := by
    intro q hq
    obtain ⟨-, hA, hB, hAm, hBm⟩ := mem_filter.1 hq
    have h1 : q.2.1 ×ˢ q.2.2 ⊆ Es t Th := fun ⟨a, b⟩ h => by
      obtain ⟨h2, h3⟩ := mem_product.1 h
      obtain ⟨a1, a2⟩ := mem_Lv.1 (hA h2); obtain ⟨b1, b2⟩ := mem_Lv.1 (hB h3)
      exact mem_Es.2 ⟨⟨a1, b1⟩, by rw [a2, b2]⟩
    have h2 := card_sdiff_add_card_eq_card h1
    rw [card_product] at h2
    have h3 := Nat.mul_le_mul hAm hBm
    rw [card_powerset]; push_cast
    exact two_gain (by omega)
  have h1 : (((Es t Th).powerset.filter fun S => ¬ QR S t Th m).card : ℝ) ≤ ∑ q ∈ Q.filter (fun q => q.2.1 ⊆ Lv t Th q.1 ∧
      q.2.2 ⊆ Lv t Th (q.1 + 1) ∧ m ≤ q.2.1.card ∧ m ≤ q.2.2.card), (2 : ℝ) ^ (Es t Th).card * (1 / 2) ^ (m * m) := by
    refine le_trans ?_ (sum_le_sum hone)
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine h1.trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : Q.card = 4 * (2 ^ Th.card) ^ 2 := by
    rw [hQ, card_product, card_product, card_powerset, Int.card_Icc, sq]; rfl
  have h3 := card_filter_le Q fun q => q.2.1 ⊆ Lv t Th q.1 ∧ q.2.2 ⊆ Lv t Th (q.1 + 1) ∧ m ≤ q.2.1.card ∧ m ≤ q.2.2.card
  rw [h2] at h3; exact_mod_cast h3

/-- All pairs touching `W`. -/
theorem card_touch_le (H : Finset (V × V)) (W : Finset V) : (touch H W).card ≤ 2 * W.card * Fintype.card V := by
  have h : touch H W ⊆ (W ×ˢ univ) ∪ (univ ×ˢ W) := fun ⟨a, b⟩ e => by
    rw [mem_union, mem_product, mem_product]
    exact (mem_touch.1 e).2.imp (fun h => ⟨h, mem_univ _⟩) fun h => ⟨mem_univ _, h⟩
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_product, card_univ]; nlinarith

theorem trivial_count (Th : Finset V) (S : Finset (V × V)) :
    (univ.filter fun H : Finset (V × V) => inn H Th = S).card ≤ 2 ^ (2 * Thᶜ.card * Fintype.card V) := by
  have h1 : (univ.filter fun H : Finset (V × V) => inn H Th = S).card ≤ (touch univ Thᶜ).powerset.card := by
    refine card_le_card_of_injOn (fun H => touch H Thᶜ) (fun H _ => ?_) (fun H hH H' hH' e => ?_)
    · refine mem_coe.2 (mem_powerset.2 fun ⟨a, b⟩ h => ?_)
      exact mem_touch.2 ⟨mem_univ _, (mem_touch.1 h).2⟩
    · have g : inn H Th = inn H' Th := (mem_filter.1 (mem_coe.1 hH)).2.trans (mem_filter.1 (mem_coe.1 hH')).2.symm
      ext ⟨a, b⟩
      have e1 := Finset.ext_iff.1 g (a, b)
      have e2 := Finset.ext_iff.1 (show touch H Thᶜ = touch H' Thᶜ from e) (a, b)
      rw [mem_inn, mem_inn] at e1; rw [mem_touch, mem_touch, mem_compl, mem_compl] at e2; tauto
  refine h1.trans ?_
  rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) (card_touch_le _ _)

/-- **Lemma 9, count.** All admissible diagrams for given `X, D, Y, t`. -/
theorem nine {d k0 m μ : ℕ} {X D Y Th : Finset V} {t : V → ℤ} (hTh : Thᶜ = X ∪ (Y ∪ D)) (hB : Bal t Th m)
    (hd : Thᶜ.card + 10 * m ≤ d) (hμ : ∀ i, (side t Th i).card ≤ μ) {σ x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1)
    (hσ : (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2 ≤ σ)
    (hlow : ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) ^ 2 ≤ 2 ^ μ * σ * (1 / 2) ^ (d - Thᶜ.card)) :
    ((univ.filter fun H => Adm d k0 X D Y t H).card : ℝ) ≤ 2 ^ (Es t Th).card *
      (2 ^ (Thᶜ.card * Thᶜ.card) * (12 * (Fintype.card V : ℝ)) ^ Thᶜ.card *
        ((2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - Thᶜ.card)) ^ (((X ∪ D).card + 2) / 3)) +
      4 * ((2 : ℝ) ^ Th.card) ^ 2 * (1 / 2) ^ (m * m) * 2 ^ (2 * Thᶜ.card * Fintype.card V)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 ^ (Thᶜ.card * Thᶜ.card) * (12 * (Fintype.card V : ℝ)) ^ Thᶜ.card *
        ((2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - Thᶜ.card)) ^ (((X ∪ D).card + 2) / 3)) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2).trans hσ
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  rw [← hR]
  have hThX : ∀ {v}, v ∈ Th → v ∉ X := fun {v} hv hx => by
    have : v ∈ Thᶜ := by rw [hTh]; exact mem_union_left _ hx
    exact mem_compl.1 this hv
  have hmap : ∀ H ∈ univ.filter (fun H => Adm d k0 X D Y t H), inn H Th ∈ (Es t Th).powerset := fun H hH =>
    mem_powerset.2 fun ⟨a, b⟩ e => by
      obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
      exact mem_Es.2 ⟨⟨e2, e3⟩, (mem_filter.1 hH).2.std a b e1 (hThX e2) (hThX e3)⟩
  obtain ⟨Tr, hTr⟩ : ∃ Tr : ℝ, Tr = 2 ^ (2 * Thᶜ.card * Fintype.card V) := ⟨_, rfl⟩
  have hTr0 : 0 ≤ Tr := by rw [hTr]; positivity
  have hfib : ∀ S ∈ (Es t Th).powerset, (((univ.filter fun H => Adm d k0 X D Y t H).filter fun H => inn H Th = S).card : ℝ) ≤
      R + if ¬ QR S t Th m then Tr else 0 := by
    intro S _
    rw [filter_filter]
    by_cases hQ : QR S t Th m
    · rw [if_neg (not_not.2 hQ), add_zero, hR]
      exact nine_QR hTh hB hQ hd hμ h0 h1 hσ hlow
    · rw [if_pos hQ]
      have h2 : ((univ.filter fun H => Adm d k0 X D Y t H ∧ inn H Th = S).card : ℝ) ≤ Tr := by
        have h3 := (card_le_card (show (univ.filter fun H => Adm d k0 X D Y t H ∧ inn H Th = S) ⊆
          univ.filter fun H => inn H Th = S from fun H hH => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hH).2.2⟩)).trans
          (trivial_count Th S)
        rw [hTr]; exact_mod_cast h3
      linarith
  have h2 : ((univ.filter fun H => Adm d k0 X D Y t H).card : ℝ) =
      ∑ S ∈ (Es t Th).powerset, (((univ.filter fun H => Adm d k0 X D Y t H).filter fun H => inn H Th = S).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hmap
  rw [h2]
  refine (sum_le_sum hfib).trans ?_
  rw [sum_add_distrib, sum_const, card_powerset, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_right (not_QR_count (t := t) (Th := Th) hB.pos hB.rng) hTr0
  rw [hTr] at h3 ⊢
  push_cast
  calc _ ≤ 2 ^ (Es t Th).card * R + 4 * ((2 : ℝ) ^ Th.card) ^ 2 * (2 ^ (Es t Th).card * (1 / 2) ^ (m * m)) *
        2 ^ (2 * Thᶜ.card * Fintype.card V) := by linarith
    _ = _ := by ring

end
end QGCW
#print axioms QGCW.not_QR_count
#print axioms QGCW.nine
