import QGCRAReason
import QGCDAdm

/-! # Stage 2, the reason: for cores of the edges at `X` only (paper, Lemmas "Jcore" and "stage2") -/

namespace QGCR
open Finset Relation QGCW QGCD
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `ψ̃(J) ≠ 0` gives a `J`-core with the complement in `X` that agrees with `t` off `X`; for the whole diagram it has (K1), (K2), (K4). -/
theorem jcore_ex {d k0 : ℕ} {X : Finset V} {t : V → ℤ} {H : Finset (V × V)} (hO : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1)
    (h0 : psiJ d k0 X t (touch H X) ≠ 0) : ∃ s W, JCore d k0 X (touch H X) s W ∧ Wᶜ ⊆ X ∧ (∀ v, v ∉ X → s v = t v) ∧ Lay H s W := by
  have h1 : ∃ U ∈ X.powerset, ∃ s W, JCore d k0 X (touch H X) s W ∧ Wᶜ ⊆ U ∧ Eqv Xᶜ s t := by
    by_contra hc
    push Not at hc
    refine h0 ?_
    unfold psiJ alt
    refine sum_eq_zero fun U hU => ?_
    rw [if_neg, mul_zero]
    rintro ⟨s, W, a, b, c⟩; exact hc U hU s W a b c
  obtain ⟨U, hU, s, W, h2, h3, c, h4⟩ := h1
  have hWX := h3.trans (mem_powerset.1 hU)
  obtain ⟨s', hs'⟩ : ∃ s' : V → ℤ, s' = fun v => s v + -c := ⟨_, rfl⟩
  have h5 := h2.shift (-c) (s' := s') (fun v _ => by rw [hs'])
  have h6 : ∀ v, v ∉ X → s' v = t v := fun v hv => by rw [hs']; dsimp only; rw [h4 v (mem_compl.2 hv)]; ring
  refine ⟨s', W, h5, hWX, h6, fun u v e hu hv => ?_, ?_⟩
  · by_cases k : u ∈ X ∨ v ∈ X
    · exact h5.lay.std u v (mem_touch.2 ⟨e, k⟩) hu hv
    · rw [not_or] at k; rw [h6 u k.1, h6 v k.2]; exact hO u v e k.1 k.2
  · have h7 := h5.lay.conf
    have h8 : touch (touch H X) Wᶜ = touch H Wᶜ := by
      ext ⟨a, b⟩
      simp only [mem_touch]
      constructor
      · tauto
      · rintro ⟨q1, q2⟩; exact ⟨⟨q1, q2.imp (fun k => hWX k) fun k => hWX k⟩, q2⟩
    rwa [h8] at h7

set_option maxHeartbeats 1000000 in
/-- An element `x` of `X` in the core has a partner `y ∈ X` outside the core; off `X` there is no common neighbour. -/
theorem reason2 {d k0 m : ℕ} {X W : Finset V} {t s : V → ℤ} {H : Finset (V × V)} (hD : IsDiag H)
    (h0 : psiJ d k0 X t (touch H X) ≠ 0) (hWX : Wᶜ ⊆ X) (hL : Lay H s W) (hst : ∀ v, v ∉ X → s v = t v)
    (hlev : ∃ c, ∀ v ∈ W, c ≤ s v ∧ s v ≤ c + 3) (hB : Bal t Xᶜ m) (hQ : QR H t Xᶜ m) (hdX : X.card + 2 * m ≤ d)
    {x : V} (hx : x ∈ X) (hxW : x ∈ W) (hdeg : d ≤ (nb H x).card) :
    ∃ y ∈ X, y ∉ W ∧ d ≤ (nb H y).card ∧ ∀ w ∈ nb H y, w ∉ X → Odd (t w - s x) ∧ w ∉ nb H x := by
  obtain ⟨⟨s', W'⟩, hw⟩ := exists_wit h0 hx
  obtain ⟨hc', hxW', hWX', hst', -⟩ := id hw
  simp only at hc' hxW' hWX' hst'
  have hm := hB.pos
  have inW : ∀ w, w ∉ X → w ∈ W := fun w hw => by by_contra k; exact hw (hWX (mem_compl.2 k))
  have inW' : ∀ w, w ∉ X → w ∈ W' := fun w hw => by by_contra k; exact hw (hWX' (mem_compl.2 k))
  have hstd := hL.std
  have hstd' : ∀ u v, (u, v) ∈ H → u ∈ W' → v ∈ W' → u ∈ X ∨ v ∈ X → s' v = s' u + 1 := fun u v e hu hv k => hc'.lay.std u v (mem_touch.2 ⟨e, k⟩) hu hv
  have hdeg' : ∀ y ∈ W', y ∈ X → d ≤ (nb H y).card := fun y hy hyX => by have := hc'.deg y hy hyX; rwa [nb_touch hyX] at this
  have hoff : ∀ y, d ≤ (nb H y).card → d ≤ (nb H y ∩ Xᶜ).card + X.card := fun y h1 => by
    have h2 := card_sdiff_add_card_inter (nb H y) Xᶜ
    have h3 : (nb H y \ Xᶜ).card ≤ X.card := card_le_card fun a ha => by
      have := (Finset.mem_sdiff.1 ha).2; rw [mem_compl, not_not] at this; exact this
    omega
  have same : ∀ y ∈ W', y ∈ W → s y = s' y := fun y hy hyW => by
    by_cases hyX : y ∈ X
    · obtain ⟨w, hw⟩ : (nb H y ∩ Xᶜ).Nonempty := card_pos.1 (by have := hoff y (hdeg' y hy hyX); omega)
      obtain ⟨w1, w2⟩ := mem_inter.1 hw
      have w2 := mem_compl.1 w2
      have e := (hst w w2).trans (hst' w w2).symm
      rcases mem_nb.1 w1 with k | k
      · have := hstd y w k hyW (inW w w2); have := hstd' y w k hy (inW' w w2) (Or.inl hyX); omega
      · have := hstd w y k (inW w w2) hyW; have := hstd' w y k (inW' w w2) hy (Or.inr hyX); omega
    · rw [hst y hyX, hst' y hyX]
  obtain ⟨c1, hc1⟩ := hlev
  by_cases hwin : ∃ c, (∀ v ∈ W', c ≤ s' v ∧ s' v ≤ c + 3) ∧ c ≤ s x ∧ s x ≤ c + 3
  · obtain ⟨c, hwc, hc2, hc3⟩ := hwin
    obtain ⟨y, hyW', hcJ⟩ := partner (hD.sub (touch_sub H X)) hw (by rw [nb_touch hx]; exact hdeg) hwc ⟨hc2, hc3⟩
    simp only at hyW' hcJ
    have yx : y ≠ x := fun h => hxW' (h ▸ hyW')
    have mR : ∀ {a b}, Rp (touch H X) a b → Rp H a b := fun h => Rp_mono (touch_sub _ _) h
    have mS : ∀ {a b}, Rs (touch H X) a b → Rs H a b := fun h => Rs_mono (touch_sub _ _) h
    have mv : ∀ r : V → ℤ, ∀ e : ℤ, r x = s x + e → r y = s' y + e → Confl H r x y := fun r e e1 e2 => by
      have u1 : Function.update s' x (s x) x = s x := Function.update_self ..
      have u2 : Function.update s' x (s x) y = s' y := Function.update_of_ne yx ..
      rcases hcJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, p, q, e, h3, h4⟩ | ⟨h2, p, q, e, h3, h4⟩ <;> rw [u1, u2] at h2
      · exact Or.inl ⟨mR h1, by omega⟩
      · exact Or.inr (Or.inl ⟨mR h1, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, p, q, touch_sub _ _ e, mS h3, mS h4⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, p, q, touch_sub _ _ e, mS h3, mS h4⟩))
    have hyW : y ∉ W := fun k => no_confl hL hxW k (mv s 0 (by ring) (by rw [same y hyW' k]; ring))
    have hyX : y ∈ X := hWX (mem_compl.2 hyW)
    have hdy := hdeg' y hyW' hyX
    obtain ⟨r, hrd⟩ : ∃ r : V → ℤ, r = fun v => if v = x then s x - c else s' v - c := ⟨_, rfl⟩
    have r1 : r x = s x - c := by rw [hrd]; simp
    have r2 : ∀ v, v ≠ x → r v = s' v - c := fun v hv => by rw [hrd]; simp [hv]
    have r3 : ∀ v ∈ Xᶜ, r v = t v + -c := fun v hv => by
      have hv := mem_compl.1 hv
      rw [r2 v (fun h => hv (h ▸ hx)), hst' v hv]; ring
    have r4 : ∀ v ∈ Xᶜ, 0 ≤ r v ∧ r v ≤ 3 := fun v hv => by
      have := hwc v (inW' v (mem_compl.1 hv)); rw [r3 v hv, ← hst' v (mem_compl.1 hv)]; omega
    have hSx : ∀ w, w ∈ SN H r Xᶜ x ↔ w ∈ nb H x ∩ Xᶜ := fun w => by
      simp only [SN, mem_union, mem_Nu, mem_Nd, mem_inter, mem_nb]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        exacts [⟨Or.inl h3, h1⟩, ⟨Or.inr h3, h1⟩]
      · rintro ⟨h3 | h3, h1⟩
        · refine Or.inl ⟨⟨h1, ?_⟩, h3⟩
          have := hstd x w h3 hxW (inW w (mem_compl.1 h1)); rw [hst w (mem_compl.1 h1)] at this; rw [r3 w h1, r1]; omega
        · refine Or.inr ⟨⟨h1, ?_⟩, h3⟩
          have := hstd w x h3 (inW w (mem_compl.1 h1)) hxW; rw [hst w (mem_compl.1 h1)] at this; rw [r3 w h1, r1]; omega
    have hSy : ∀ w, w ∈ SN H r Xᶜ y ↔ w ∈ nb H y ∩ Xᶜ := fun w => by
      simp only [SN, mem_union, mem_Nu, mem_Nd, mem_inter, mem_nb]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        exacts [⟨Or.inl h3, h1⟩, ⟨Or.inr h3, h1⟩]
      · rintro ⟨h3 | h3, h1⟩
        · refine Or.inl ⟨⟨h1, ?_⟩, h3⟩
          have := hstd' y w h3 hyW' (inW' w (mem_compl.1 h1)) (Or.inl hyX); rw [hst' w (mem_compl.1 h1)] at this; rw [r3 w h1, r2 y yx]; omega
        · refine Or.inr ⟨⟨h1, ?_⟩, h3⟩
          have := hstd' w y h3 (inW' w (mem_compl.1 h1)) hyW' (Or.inr hyX); rw [hst' w (mem_compl.1 h1)] at this; rw [r3 w h1, r2 y yx]; omega
    have cx : 2 * m ≤ (SN H r Xᶜ x).card := by rw [ext hSx]; have := hoff x hdeg; omega
    have cy : 2 * m ≤ (SN H r Xᶜ y).card := by rw [ext hSy]; have := hoff y hdy; omega
    obtain ⟨f1, f2⟩ := conflict6 hD (hQ.shift r3) (hB.shift r3 r4) (x := x) (y := y) (by omega) (by have := hwc y hyW'; rw [r2 y yx]; omega) cx cy
      (mv r (-c) (by rw [r1]; ring) (by rw [r2 y yx]; ring))
    refine ⟨y, hyX, hyW, hdy, fun w hw hwX => ⟨?_, fun h => ?_⟩⟩
    · obtain ⟨g, hg⟩ := f1
      rw [r1, r2 y yx] at hg
      rcases mem_nb.1 hw with e | e
      · have := hstd' y w e hyW' (inW' w hwX) (Or.inl hyX); rw [hst' w hwX] at this; exact ⟨-g, by omega⟩
      · have := hstd' w y e (inW' w hwX) hyW' (Or.inr hyX); rw [hst' w hwX] at this; exact ⟨-g - 1, by omega⟩
    · exact disjoint_left.1 f2 ((hSx w).2 (mem_inter.2 ⟨h, mem_compl.2 hwX⟩)) ((hSy w).2 (mem_inter.2 ⟨hw, mem_compl.2 hwX⟩))
  · have hWne : W'.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      exact hwin ⟨s x, by rw [h]; simp, le_rfl, by omega⟩
    obtain ⟨u, hu, humin⟩ := exists_min_image W' s' hWne
    obtain ⟨u', hu', humax⟩ := exists_max_image W' s' hWne
    obtain ⟨c, hc0⟩ := hc'.lev
    have hcase : s' u + 4 ≤ s x ∨ s x + 4 ≤ s' u' := by
      by_contra h
      rw [not_or, not_le, not_le] at h
      refine hwin ⟨min (s' u) (s x), fun v hv => ⟨(min_le_left _ _).trans (humin v hv), ?_⟩, min_le_right _ _, ?_⟩
      · have := humax v hv; have := hc0 v hv; have := hc0 u hu; rcases min_cases (s' u) (s x) with h1 | h1 <;> omega
      · have := hc0 u' hu'; have := hc0 u hu; rcases min_cases (s' u) (s x) with h1 | h1 <;> omega
    have a2 := hc1 x hxW
    rcases hcase with h | h
    · have hyW : u ∉ W := fun k => by have := same u hu k; have := hc1 u k; omega
      have hyX := hWX (mem_compl.2 hyW)
      refine ⟨u, hyX, hyW, hdeg' u hu hyX, fun w hw hwX => ?_⟩
      have a1 := hc1 w (inW w hwX); have a3 := humin w (inW' w hwX)
      have a5 := (hst w hwX).trans (hst' w hwX).symm
      have a4 : t w = s x - 3 := by
        rw [← hst w hwX]
        rcases mem_nb.1 hw with e | e
        · have := hstd' u w e hu (inW' w hwX) (Or.inl hyX); omega
        · have := hstd' w u e (inW' w hwX) hu (Or.inr hyX); omega
      refine ⟨⟨-2, by omega⟩, fun k => ?_⟩
      rw [← hst w hwX] at a4
      rcases mem_nb.1 k with e | e
      · have := hstd x w e hxW (inW w hwX); omega
      · have := hstd w x e (inW w hwX) hxW; omega
    · have hyW : u' ∉ W := fun k => by have := same u' hu' k; have := hc1 u' k; omega
      have hyX := hWX (mem_compl.2 hyW)
      refine ⟨u', hyX, hyW, hdeg' u' hu' hyX, fun w hw hwX => ?_⟩
      have a1 := hc1 w (inW w hwX); have a3 := humax w (inW' w hwX)
      have a5 := (hst w hwX).trans (hst' w hwX).symm
      have a4 : t w = s x + 3 := by
        rw [← hst w hwX]
        rcases mem_nb.1 hw with e | e
        · have := hstd' u' w e hu' (inW' w hwX) (Or.inl hyX); omega
        · have := hstd' w u' e (inW' w hwX) hu' (Or.inr hyX); omega
      refine ⟨⟨1, by omega⟩, fun k => ?_⟩
      rw [← hst w hwX] at a4
      rcases mem_nb.1 k with e | e
      · have := hstd x w e hxW (inW w hwX); omega
      · have := hstd w x e (inW w hwX) hxW; omega

end
end QGCR
#print axioms QGCR.jcore_ex
#print axioms QGCR.reason2
