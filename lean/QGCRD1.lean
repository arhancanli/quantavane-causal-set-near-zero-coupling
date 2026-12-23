import QGCRAWrong
import QGCRB6
import QGCDPart

/-! # Range |b| <= 3/25: one partner for each exceptional element, with property (T) in place of the square scale

`reason13`: `QGCD.reasonD` for one element `x` with a known index `i`. The conflict lemmas are `cf_common`, `cf_edge`, so only the two sizes
`|St(x)|` and `d - k` have to satisfy (T). -/

namespace QGCR
open Finset Relation QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem Std_St {H : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {Th : Finset (Fin n)} {x w : Fin n} {i : ℤ} :
    w ∈ St H t Th x i ↔ w ∈ Th ∧ Std H t x i w := mem_St

theorem nb_split {H : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {Th : Finset (Fin n)} {x : Fin n} (i : ℤ) :
    (nb H x ∩ Th).card ≤ (St H t Th x i).card + (Ns H t Th x i).card := by
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
  obtain ⟨h5, h6⟩ := mem_inter.1 ha
  rw [mem_nb] at h5
  rw [mem_union, mem_St, mem_Ns]
  by_cases h7 : t a = i + 1 <;> by_cases h8 : t a = i - 1 <;> tauto

set_option maxHeartbeats 2000000 in
/-- **Partners at 3/25.** `x` in `X` with at least `d` neighbours and index `i`: one outer level contains `d - k` elements, or there is a partner `y`
whose `>= d - k` neighbours in the base are on the side of `x` and are not standard neighbours of `x`. -/
theorem reason13 (n0 : (0 : ℝ) < n) {d k0 k M : ℕ} {X Th : Finset (Fin n)} {t : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (hD : IsDiag H)
    (hO : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) (h0 : psiJ d k0 X t (touch H X) ≠ 0) (hTh : Th ⊆ Xᶜ) (hT : TT H t Th)
    (hY : ∀ y ∈ Yq d k0 X t (touch H X), d ≤ (nb H y).card) (hk : Thᶜ.card ≤ k) {x : Fin n} (hx : x ∈ X) (hlow : d ≤ (nb H x).card)
    {i : ℤ} (hi1 : -1 ≤ i) (hi2 : i ≤ 4) (hNS : (Ns H t Th x i).card ≤ M) (h2M : 2 * M + k < (nb H x ∩ Th).card)
    (hS : 165 / 10 ^ 5 * (n : ℝ) < (St H t Th x i).card) (hd : 165 / 10 ^ 5 * (n : ℝ) + k < d)
    (hpr : 691 / 10 ^ 6 * (n : ℝ) ^ 2 ≤ ((St H t Th x i).card - 165 / 10 ^ 5 * n) * (d - k - 165 / 10 ^ 5 * n)) :
    (d ≤ (Lv t Th (i - 3)).card + k ∨ d ≤ (Lv t Th (i + 3)).card + k) ∨
      ∃ y ∈ X ∪ Yq d k0 X t (touch H X), y ≠ x ∧ d ≤ (nb H y ∩ Th).card + k ∧
        (∀ w ∈ nb H y ∩ Th, Odd (t w - i)) ∧ ∀ w ∈ nb H y ∩ Th, ¬ Std H t x i w := by
  have hin : ∀ v, d ≤ (nb H v).card → d ≤ (nb H v ∩ Th).card + k := fun v h1 => by
    have h2 := card_sdiff_add_card_inter (nb H v) Th
    have h3 : (nb H v \ Th).card ≤ Thᶜ.card := card_le_card fun a ha => mem_compl.2 (Finset.mem_sdiff.1 ha).2
    omega
  have hix := ix_eq hD hTh hx hi1 hi2 hNS hk h2M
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
  have hTW : Th ⊆ W := hTh.trans (sub_of_compl hWX)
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
  obtain ⟨m0, hm0⟩ := hc.lev
  by_cases hfar : ∃ v ∈ W, Far s i v
  · left
    obtain ⟨v, hv, hvf⟩ := hfar
    obtain ⟨y, hy, hyW, hyf⟩ := hpick ⟨v, by rw [← hWd]; exact hv, Or.inl (by rw [hix, ← hs]; exact hvf)⟩
    have hyf := hyf.resolve_right fun h => h.1 v hv hvf
    obtain ⟨w0, hw0⟩ := card_pos.1 (show 0 < (St H t Th x i).card by
      have : (0 : ℝ) < (St H t Th x i).card := lt_of_le_of_lt (by positivity) hS
      exact_mod_cast this)
    obtain ⟨w1, w2⟩ := mem_St.1 hw0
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
    have hdy := hdeg y hy hyW
    -- the conflict in the form of `cf_edge`
    have hC : Cf1 H x y i (s y) ∨ Cf1 H y x (s y) i := by
      have u1 : Function.update s x i x = i := Function.update_self ..
      have u2 : Function.update s x i y = s y := Function.update_of_ne hyx ..
      rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, p, q, e, h3, h4⟩ | ⟨h2, p, q, e, h3, h4⟩ <;> rw [u1, u2] at h2
      · exact Or.inl (Or.inl ⟨Rp_mono hJH h1, h2⟩)
      · exact Or.inr (Or.inl ⟨Rp_mono hJH h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h2, p, q, hJH e, Rs_mono hJH h3, Rs_mono hJH h4⟩)
      · exact Or.inr (Or.inr ⟨h2, p, q, hJH e, Rs_mono hJH h3, Rs_mono hJH h4⟩)
    have hSy : ∀ w ∈ nb H y ∩ Th, Sd H t (s y) y w := fun w hw => by
      obtain ⟨g1, g2⟩ := mem_inter.1 hw
      rcases mem_nb.1 g1 with e | e
      · have := hstd y w e hyW (hTW g2); rw [hsT g2] at this; exact Or.inl ⟨e, this⟩
      · have := hstd w y e (hTW g2) hyW; rw [hsT g2] at this; exact Or.inr ⟨e, by omega⟩
    have hSx : ∀ w ∈ St H t Th x i, Sd H t i x w := fun w hw => (mem_St.1 hw).2
    have hedge : ∀ a ∈ St H t Th x i, ∀ b ∈ nb H y ∩ Th, ¬ Aj H a b := fun a ha b hb e => by
      have a1 := hTX (mem_St.1 ha).1
      have b1 := hTX (mem_inter.1 hb).2
      rcases hC with hC | hC
      · exact cf_edge hD hC (hSx a ha) (hSy b hb) (fun e => hO a b e a1 b1) (fun e => hO b a e b1 a1) e
      · exact cf_edge hD hC (hSy b hb) (hSx a ha) (fun e => hO b a e b1 a1) (fun e => hO a b e a1 b1) e.symm
    have hlev : ∀ w ∈ nb H y ∩ Th, t w = s y + 1 ∨ t w = s y - 1 := fun w hw => (hSy w hw).imp And.right And.right
    have hlevx : ∀ w ∈ St H t Th x i, t w = i + 1 ∨ t w = i - 1 := fun w hw => (hSx w hw).imp And.right And.right
    have hpar : Even (s y - i) := by
      by_contra hodd
      rw [Int.not_even_iff_odd, Int.odd_iff] at hodd
      have hdy' : (d : ℝ) - k ≤ (nb H y ∩ Th).card := by
        have : (d : ℝ) ≤ (nb H y ∩ Th).card + k := by exact_mod_cast hdy
        linarith
      have b1 : 165 / 10 ^ 5 * (n : ℝ) < (nb H y ∩ Th).card := by linarith
      have g3 : 691 / 10 ^ 6 * (n : ℝ) ^ 2 ≤ ((St H t Th x i).card - 165 / 10 ^ 5 * n) * ((nb H y ∩ Th).card - 165 / 10 ^ 5 * n) :=
        hpr.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      rcases Int.even_or_odd i with hi | hi
      · rw [Int.even_iff] at hi
        obtain ⟨a, ha, b, hb, e⟩ := hT (nb H y ∩ Th) (fun w hw => mem_filter.2 ⟨(mem_inter.1 hw).2, by
            have := hlev w hw; rw [Int.even_iff]; omega⟩)
          (St H t Th x i) (fun w hw => mem_filter.2 ⟨(mem_St.1 hw).1, by have := hlevx w hw; rw [Int.even_iff]; omega⟩) b1 hS
          (g3.trans (le_of_eq (mul_comm _ _)))
        exact hedge b hb a ha e.symm
      · rw [Int.odd_iff] at hi
        obtain ⟨a, ha, b, hb, e⟩ := hT (St H t Th x i) (fun w hw => mem_filter.2 ⟨(mem_St.1 hw).1, by
            have := hlevx w hw; rw [Int.even_iff]; omega⟩)
          (nb H y ∩ Th) (fun w hw => mem_filter.2 ⟨(mem_inter.1 hw).2, by have := hlev w hw; rw [Int.even_iff]; omega⟩) hS b1 g3
        exact hedge a ha b hb e
    refine ⟨y, hy, hyx, hdy, fun w hw => ?_, fun w hw hstdw => ?_⟩
    · have := hlev w hw; rw [Int.even_iff] at hpar; rw [Int.odd_iff]; omega
    · rcases hC with hC | hC
      · exact cf_common hD hC hstdw (hSy w hw)
      · exact cf_common hD hC (hSy w hw) hstdw

end
end QGCR
#print axioms QGCR.reason13
