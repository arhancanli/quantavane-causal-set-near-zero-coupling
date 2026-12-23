import QGCWNineAll
import QGCKBlk

/-! # The count of admissible diagrams with poor pairs (`K ≥ 2`)

`rows_familyC`, `nine_QRK`, `nineK` are `rows_family`, `nine_QR`, `nine` with one change: the row of an element avoids the row of its
partner up to a fixed set `C x` with at most `K` elements. -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def GamC (t : V → ℤ) (Th : Finset V) (d k : ℕ) (i : ℤ) (C : Finset V) (ρ ρ' : Finset V × Finset V) : Prop :=
  d ≤ ((ρ.1 ∪ ρ.2) \ C).card + k ∧ (∀ w ∈ (ρ.1 ∪ ρ.2) \ C, w ∈ Th ∧ Odd (t w - i)) ∧ ∀ w ∈ (ρ.1 ∪ ρ.2) \ C, ¬ StdR t i ρ' w

def FamC (t : V → ℤ) (Th : Finset V) (m d k : ℕ) (A : Finset V) (i : V → ℤ) (L : Finset V) (y : V → V) (C : V → Finset V)
    (r : V → Finset V × Finset V) : Prop :=
  (∀ v ∈ Th, r v = (∅, ∅)) ∧ (∀ v, v ∉ Th → r v ∈ rows t Th (i v) (8 * m) ∅) ∧
  (∀ x ∈ L, (r x).1.card ≤ d ∧ (r x).2.card ≤ d) ∧
  ∀ x ∈ A, x ∉ L → ¬ Big t Th d k (i x) → y x ≠ x ∧ GamC t Th d k (i x) (C x) (r (y x)) (r x)

theorem rows_familyC {t : V → ℤ} {Th : Finset V} {m d k μ : ℕ} {A L : Finset V} {i : V → ℤ} {y : V → V} {C : V → Finset V}
    (hA : A ⊆ Thᶜ) (hL : L ⊆ A) (hμ : ∀ i, (side t Th i).card ≤ μ) {σ : ℝ}
    {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (hσ : (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2 ≤ σ)
    (hlow : ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) ^ 2 ≤ 2 ^ μ * σ * (1 / 2) ^ (d - k)) :
    ((univ.filter (FamC t Th m d k A i L y C)).card : ℝ) ≤
      (2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - k)) ^ ((A.card + 2) / 3) := by
  have hσ0 : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2).trans hσ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 / 2) ^ (d - k) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℝ, b0 = 2 ^ μ * σ := ⟨_, rfl⟩
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  rw [← hθ, ← hb0] at hlow ⊢
  rcases (univ.filter (FamC t Th m d k A i L y C)).eq_empty_or_nonempty with he | ⟨r1, hr1⟩
  · rw [he]; simp only [card_empty, Nat.cast_zero]; positivity
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = A.filter fun x => Big t Th d k (i x) := ⟨_, rfl⟩
  obtain ⟨Gs, hGs⟩ : ∃ Gs, Gs = A.filter fun x => x ∉ L ∧ ¬ Big t Th d k (i x) := ⟨_, rfl⟩
  have hGm : ∀ x ∈ Gs, x ∈ A ∧ x ∉ L ∧ ¬ Big t Th d k (i x) := fun x hx => by rw [hGs] at hx; exact mem_filter.1 hx
  have hBm : ∀ x ∈ Bs, x ∈ A ∧ Big t Th d k (i x) := fun x hx => by rw [hBs] at hx; exact mem_filter.1 hx
  obtain ⟨I, hI, hI3, hIy⟩ := indep y _ Gs le_rfl fun x hx => by
    obtain ⟨g1, g2, g3⟩ := hGm x hx
    exact ((mem_filter.1 hr1).2.2.2.2 x g1 g2 g3).1
  obtain ⟨G, hG⟩ : ∃ G, G = I ∪ (L ∪ Bs) := ⟨_, rfl⟩
  have hGA : G ⊆ A := by
    rw [hG]; exact union_subset (hI.trans (hGs ▸ filter_subset _ _)) (union_subset hL (hBs ▸ filter_subset _ _))
  have hGc : (A.card + 2) / 3 ≤ G.card := by
    have e1 : A ⊆ Gs ∪ (L ∪ Bs) := fun x hx => by
      by_cases a : x ∈ L
      · exact mem_union_right _ (mem_union_left _ a)
      by_cases b : Big t Th d k (i x)
      · exact mem_union_right _ (mem_union_right _ (by rw [hBs]; exact mem_filter.2 ⟨hx, b⟩))
      · exact mem_union_left _ (by rw [hGs]; exact mem_filter.2 ⟨hx, a, b⟩)
    have e2 := (card_le_card e1).trans (card_union_le _ _)
    have e3 : Disjoint I (L ∪ Bs) := disjoint_left.2 fun x hx h => by
      obtain ⟨g1, g2, g3⟩ := hGm x (hI hx)
      rcases mem_union.1 h with h | h
      · exact g2 h
      · exact g3 (hBm x h).2
    rw [hG, card_union_of_disjoint e3]; omega
  obtain ⟨val, hval⟩ : ∃ val : V → ℝ, val = fun j => (if j ∈ Thᶜ then b0 else 1) * (if j ∈ G then θ else 1) := ⟨_, rfl⟩
  have val0 : ∀ j, 0 ≤ val j := fun j => by
    rw [hval]; exact mul_nonneg (by split_ifs <;> first | exact hb00 | norm_num) (by split_ifs <;> first | exact hθ0.le | norm_num)
  have valG : ∀ j ∈ G, val j = 2 ^ μ * θ * σ := fun j hj => by
    rw [hval]; simp only [hj, hA (hGA hj), if_true]; rw [hb0]; ring
  -- rows with a gain
  have gain : ∀ (j : ℤ) (B : Finset V), B ⊆ side t Th j → d ≤ B.card + k →
      ((rows t Th j (8 * m) B).card : ℝ) ≤ 2 ^ μ * θ * σ := fun j B hB hd => by
    refine (row_count t Th j (8 * m) B h0 h1).trans ?_
    have e1 := side_gain hB (hμ j)
    refine mul_le_mul ?_ hσ (by positivity) (by positivity)
    rw [hθ]; exact two_gain (by omega)
  have hcard := seq_count (univ.filter (FamC t Th m d k A i L y C)) I
    (fun j => if j ∈ Th then {(∅, ∅)} else if j ∈ L then
      (Th.powerset.filter fun B => B.card ≤ d) ×ˢ (Th.powerset.filter fun B => B.card ≤ d) else rows t Th (i j) (8 * m) ∅)
    (fun r j => if True then
      (if d ≤ (((r (y j)).1 ∪ (r (y j)).2) \ C j).card + k ∧ ((r (y j)).1 ∪ (r (y j)).2) \ C j ⊆ side t Th (i j) ∧ j ∈ I
        then rows t Th (i j) (8 * m) (((r (y j)).1 ∪ (r (y j)).2) \ C j) else ∅) else ∅)
    (fun r r' h => by
      funext j
      by_cases hj : j ∈ I
      · rw [h (y j) (hIy j hj)]
      · simp [hj])
    (fun r hr j hj => ?_) (fun r hr j hj => ?_) val val (fun j _ => val0 j) (fun j hj => ?_) (fun r j hj => ?_)
  · refine hcard.trans ?_
    have e1 : ∏ j, (if j ∈ I then val j else val j) = b0 ^ Thᶜ.card * θ ^ G.card := by
      simp only [ite_self]
      rw [hval, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const, prod_const]
    rw [e1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0.le hθ1 hGc) (by positivity)
  · obtain ⟨f1, f2, f3, -⟩ := (mem_filter.1 hr).2
    by_cases hT : j ∈ Th
    · simp only [hT, if_true]; exact mem_singleton.2 (f1 j hT)
    · simp only [hT, if_false]
      by_cases hjL : j ∈ L
      · simp only [hjL, if_true]
        have := mem_product.1 (mem_filter.1 (f2 j hT)).1
        exact mem_product.2 ⟨mem_filter.2 ⟨this.1, (f3 j hjL).1⟩, mem_filter.2 ⟨this.2, (f3 j hjL).2⟩⟩
      · simp only [hjL, if_false]; exact f2 j hT
  · obtain ⟨-, f2, -, f4⟩ := (mem_filter.1 hr).2
    obtain ⟨g1, g2, g3⟩ := hGm j (hI hj)
    obtain ⟨-, k1, k2, k3⟩ := f4 j g1 g2 g3
    have hjT : j ∉ Th := mem_compl.1 (hA g1)
    simp only [if_true]
    rw [if_pos ⟨k1, fun w hw => mem_filter.2 (k2 w hw), hj⟩]
    have := mem_filter.1 (f2 j hjT)
    exact mem_filter.2 ⟨this.1, this.2.1, k3⟩
  · by_cases hT : j ∈ Th
    · have hjG : j ∉ G := fun h => mem_compl.1 (hA (hGA h)) hT
      simp only [hT, if_true, hval, mem_compl, not_true_eq_false, if_false, hjG]; simp
    · simp only [hT, if_false]
      by_cases hjL : j ∈ L
      · simp only [hjL, if_true]
        rw [valG j (by rw [hG]; exact mem_union_right _ (mem_union_left _ hjL)), card_product]
        have e1 := small_sets Th d (show (0 : ℝ) < 1 / 16 by norm_num) (by norm_num)
        have e2 : ((1 / 16 : ℝ)⁻¹) = 16 := by norm_num
        have e3 : (1 + 1 / 16 : ℝ) = 17 / 16 := by norm_num
        rw [e2, e3] at e1
        push_cast
        calc _ ≤ ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) * ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) :=
              mul_le_mul e1 e1 (by positivity) (by positivity)
          _ = ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) ^ 2 := by ring
          _ ≤ _ := hlow
          _ = _ := by rw [hb0]; ring
      · simp only [hjL, if_false]
        by_cases hjB : j ∈ Bs
        · rw [valG j (by rw [hG]; exact mem_union_right _ (mem_union_right _ hjB))]
          have hBig := (hBm j hjB).2
          -- the row avoids the large level for trivial reasons
          have aux : ∀ l : ℤ, (l = i j - 3 ∨ l = i j + 3) → d ≤ (Lv t Th l).card + k →
              ((rows t Th (i j) (8 * m) ∅).card : ℝ) ≤ 2 ^ μ * θ * σ := by
            intro l hl hd
            have e1 : rows t Th (i j) (8 * m) ∅ ⊆ rows t Th (i j) (8 * m) (Lv t Th l) := fun r hr => by
              obtain ⟨g1, g2, -⟩ := mem_filter.1 hr
              refine mem_filter.2 ⟨g1, g2, fun w hw hs => ?_⟩
              have e2 := (mem_Lv.1 hw).2
              rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
            refine le_trans (by exact_mod_cast card_le_card e1) (gain (i j) _ (fun w hw => ?_) hd)
            obtain ⟨g1, g2⟩ := mem_Lv.1 hw
            refine mem_filter.2 ⟨g1, ?_⟩
            rcases hl with hl | hl
            · exact ⟨-2, by omega⟩
            · exact ⟨1, by omega⟩
          rcases hBig with h | h
          · exact aux _ (Or.inl rfl) h
          · exact aux _ (Or.inr rfl) h
        · have hjG : j ∉ G := by rw [hG, mem_union, mem_union]; tauto
          have e1 : val j = 2 ^ μ * σ := by rw [hval]; simp only [hjG, mem_compl, hT, not_false_eq_true, if_true, if_false]; rw [hb0]; ring
          rw [e1]
          refine (row_count t Th (i j) (8 * m) ∅ h0 h1).trans (mul_le_mul ?_ hσ (by positivity) (by positivity))
          refine pow_le_pow_right₀ (by norm_num) ?_
          have := side_gain (B := ∅) (empty_subset _) (hμ (i j)); omega
  · simp only [if_true]
    rw [valG j (by rw [hG]; exact mem_union_left _ hj)]
    split_ifs with h
    · exact gain (i j) _ h.2.1 h.1
    · simp only [card_empty, Nat.cast_zero]; positivity


/-- The diagrams that occur in the terms `(X, t, D, Δ)` with partner set `Y0`; `Y` is the kept set `Y0 ∪ Δ`. -/
structure AdmK (d k0 K : ℕ) (X D Y0 Y Δ : Finset V) (t : V → ℤ) (H : Finset (V × V)) : Prop where
  diag : IsDiag H
  std : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1
  coef : psiJ d k0 X t (touch H X) ≠ 0
  par : Yp d k0 X t (touch H X) = Y0
  low : ∀ u ∈ D, (nb H u).card < d
  kept : ∀ u ∈ Y, d ≤ (nb H u).card
  poor : Poor K (inn H Xᶜ) t Δ

theorem adm_dataK {d k0 m K : ℕ} {X D Y0 Y Δ Th : Finset V} {t : V → ℤ} {H : Finset (V × V)} (h : AdmK d k0 K X D Y0 Y Δ t H)
    (hY0 : Y0 ⊆ Y) (hΔ : Δ ⊆ Y) (hΔX : Δ ⊆ Xᶜ) (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3)
    (hTh : Thᶜ = X ∪ (Y ∪ D)) (hB : Bal t Th m) (hQ : QR (inn H Th) t Th m) (hd : Thᶜ.card + 10 * m ≤ d) :
    ∃ (i : V → ℤ) (L : Finset V) (y : V → V) (C : V → Finset V), (∀ v, v ∉ Th → i v ∈ Icc (-1 : ℤ) 4) ∧ (∀ v ∈ Th, i v = 0) ∧
      L ⊆ X ∪ D ∪ Δ ∧ (∀ v ∈ Th, y v = v) ∧ (∀ v ∈ Th, C v = ∅) ∧ (∀ v, C v ⊆ Th ∧ (C v).card ≤ K) ∧
      FamC t Th m d (Thᶜ.card + K) (X ∪ D ∪ Δ) i L y C (rowf H Th) := by
  have hQ' : QR H t Th m := fun l A hA B hB' h1 h2 => by
    obtain ⟨a, ha, b, hb, e⟩ := hQ l A hA B hB' h1 h2
    exact ⟨a, ha, b, hb, (mem_inn.1 e).1⟩
  have hin : ∀ {v}, v ∈ X ∪ (Y ∪ D) → v ∉ Th := fun {v} hv => mem_compl.1 (hTh ▸ hv)
  have hThX : Th ⊆ Xᶜ := fun v hv => mem_compl.2 fun hx => hin (mem_union_left _ hx) hv
  have hnb : ∀ v, v ∉ Th → (rowf H Th v).1 ∪ (rowf H Th v).2 = nb H v ∩ Th := fun v hv => by
    rw [rowf_out hv]; ext w; simp only [mem_union, mem_filter, mem_inter, mem_nb]; tauto
  have hA : ∀ {v}, v ∈ X ∪ D ∪ Δ → v ∉ Th := fun {v} hv => hin (by
    have k := @hΔ v
    simp only [mem_union] at hv ⊢; tauto)
  have point : ∀ v, ∃ p : ℤ × (V × Finset V), (v ∉ Th → p.1 ∈ Icc (-1 : ℤ) 4) ∧ (v ∈ Th → p.1 = 0 ∧ p.2.1 = v ∧ p.2.2 = ∅) ∧
      (p.2.2 ⊆ Th ∧ p.2.2.card ≤ K) ∧
      (v ∉ Th → (Th.filter fun w => ((v, w) ∈ H ∧ t w ≠ p.1 + 1) ∨ ((w, v) ∈ H ∧ t w ≠ p.1 - 1)).card ≤ 8 * m) ∧
      (v ∈ X ∪ D ∪ Δ → d ≤ (nb H v).card → ¬ Big t Th d (Thᶜ.card + K) p.1 →
        p.2.1 ≠ v ∧ GamC t Th d (Thᶜ.card + K) p.1 p.2.2 (rowf H Th p.2.1) (rowf H Th v)) := by
    intro v
    by_cases hv : v ∈ Th
    · exact ⟨(0, (v, ∅)), fun h => absurd hv h, fun _ => ⟨rfl, rfl, rfl⟩, ⟨empty_subset _, by simp⟩, fun h => absurd hv h,
        fun h => absurd hv (hA h)⟩
    by_cases hx : v ∈ X ∧ d ≤ (nb H v).card
    · rcases reason h.diag h.std h.coef hThX hB hQ' (fun y hy => h.kept y (hY0 (h.par ▸ hy))) le_rfl hd hx.1 with g | ⟨i, g1, g2, g3, g4⟩
      · exact absurd hx.2 (not_le.2 g)
      rcases g4 with g4 | ⟨y, hy, hyv, e1, e2, e3⟩
      · refine ⟨(i, (v, ∅)), fun _ => mem_Icc.2 ⟨g1, g2⟩, fun h => absurd h hv, ⟨empty_subset _, by simp⟩, fun _ => g3, fun _ _ hn => absurd ?_ hn⟩
        show Big t Th d (Thᶜ.card + K) i
        unfold Big
        rcases g4 with k | k
        · left; omega
        · right; omega
      · refine ⟨(i, (y, ∅)), fun _ => mem_Icc.2 ⟨g1, g2⟩, fun h => absurd h hv, ⟨empty_subset _, by simp⟩, fun _ => g3, fun _ _ _ => ⟨hyv, ?_⟩⟩
        have hyT : y ∉ Th := hin (by
          rw [h.par] at hy
          rcases mem_union.1 hy with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_union_left _ (hY0 h)))
        unfold GamC
        simp only [hnb y hyT, sdiff_empty]
        refine ⟨by omega, fun w hw => ⟨(mem_inter.1 hw).2, e2 w hw⟩, fun w hw hs => e3 w hw ?_⟩
        rw [rowf_out hv] at hs
        exact hs.imp (fun g => ⟨(mem_filter.1 (show w ∈ Th.filter (fun w => (v, w) ∈ H) from g.1)).2, g.2⟩)
          fun g => ⟨(mem_filter.1 (show w ∈ Th.filter (fun w => (w, v) ∈ H) from g.1)).2, g.2⟩
    by_cases hvΔ : v ∈ Δ
    · obtain ⟨y, hy, hyv, ⟨c, hc⟩, hcard⟩ := h.poor v hvΔ
      have hvX := mem_compl.1 (hΔX hvΔ)
      have hyX := mem_compl.1 (hΔX hy)
      have hyT : y ∉ Th := hin (mem_union_right _ (mem_union_left _ (hΔ hy)))
      have hTX : ∀ {w}, w ∈ Th → w ∉ X := fun {w} hw => mem_compl.1 (hThX hw)
      have hCsub : (nb H v ∩ nb H y) ∩ Th ⊆ nb (inn H Xᶜ) v ∩ nb (inn H Xᶜ) y := fun w hw => by
        have k := hTX (mem_inter.1 hw).2
        simp only [mem_inter, mem_nb, mem_inn, mem_compl] at hw ⊢
        tauto
      have hCc := (card_le_card hCsub).trans_lt hcard
      have hrv := hr v
      refine ⟨(t v, (y, (nb H v ∩ nb H y) ∩ Th)), fun _ => mem_Icc.2 ⟨by omega, by omega⟩, fun h => absurd h hv,
        ⟨inter_subset_right, hCc.le⟩, fun _ => ?_, fun _ _ _ => ⟨hyv, ?_⟩⟩
      · have he : (Th.filter fun w => ((v, w) ∈ H ∧ t w ≠ t v + 1) ∨ ((w, v) ∈ H ∧ t w ≠ t v - 1)) = ∅ := by
          refine filter_eq_empty_iff.2 fun w hw hs => ?_
          rcases hs with ⟨e, k⟩ | ⟨e, k⟩
          · exact k (h.std v w e hvX (hTX hw))
          · have := h.std w v e (hTX hw) hvX; omega
        simp only [he, card_empty]; omega
      · unfold GamC
        simp only [hnb y hyT]
        have hdy := h.kept y (hΔ hy)
        have c1 : (nb H y).card ≤ (nb H y ∩ Th).card + Thᶜ.card := by
          refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
          rw [mem_union, mem_inter, mem_compl]; tauto
        have c2 := card_le_card_sdiff_add_card (s := nb H y ∩ Th) (t := (nb H v ∩ nb H y) ∩ Th)
        refine ⟨by omega, fun w hw => ?_, fun w hw hs => ?_⟩
        · obtain ⟨w1, w2⟩ := mem_inter.1 (mem_sdiff.1 hw).1
          refine ⟨w2, ?_⟩
          rcases mem_nb.1 w1 with e | e
          · have := h.std y w e hyX (hTX w2); exact ⟨c, by omega⟩
          · have := h.std w y e (hTX w2) hyX; exact ⟨c - 1, by omega⟩
        · obtain ⟨w0, w3⟩ := mem_sdiff.1 hw
          obtain ⟨w1, w2⟩ := mem_inter.1 w0
          refine w3 (mem_inter.2 ⟨mem_inter.2 ⟨mem_nb.2 ?_, w1⟩, w2⟩)
          rw [rowf_out hv] at hs
          exact hs.imp (fun g => (mem_filter.1 (show w ∈ Th.filter (fun w => (v, w) ∈ H) from g.1)).2)
            fun g => (mem_filter.1 (show w ∈ Th.filter (fun w => (w, v) ∈ H) from g.1)).2
    · obtain ⟨i, g1, g2, g3⟩ := attach h.diag hB hQ' v
      refine ⟨(i, (v, ∅)), fun _ => mem_Icc.2 ⟨g1, g2⟩, fun h => absurd h hv, ⟨empty_subset _, by simp⟩, fun _ => g3, fun h1 h2 => ?_⟩
      rcases mem_union.1 h1 with h1 | h1
      · rcases mem_union.1 h1 with h1 | h1
        · exact absurd ⟨h1, h2⟩ hx
        · exact absurd h2 (not_le.2 (h.low v h1))
      · exact absurd h1 hvΔ
  choose p p1 p2 p5 p3 p4 using point
  refine ⟨fun v => (p v).1, (X ∪ D ∪ Δ).filter fun v => (nb H v).card < d, fun v => (p v).2.1, fun v => (p v).2.2, p1, fun v hv => (p2 v hv).1,
    filter_subset _ _, fun v hv => (p2 v hv).2.1, fun v hv => (p2 v hv).2.2, p5, fun v hv => if_pos hv, fun v hv => ?_, fun x hx => ?_,
    fun x hx hxL hnB => p4 x hx (not_lt.1 fun g => hxL (mem_filter.2 ⟨hx, g⟩)) hnB⟩
  · rw [rowf_out hv]
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 (filter_subset _ _), mem_powerset.2 (filter_subset _ _)⟩,
      (card_le_card fun w hw => ?_).trans (p3 v hv), fun w hw => absurd hw (notMem_empty _)⟩
    obtain ⟨g1, g2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨g1, g2.imp (fun g => ⟨(mem_filter.1 (show w ∈ Th.filter (fun w => (v, w) ∈ H) from g.1)).2, g.2⟩)
          fun g => ⟨(mem_filter.1 (show w ∈ Th.filter (fun w => (w, v) ∈ H) from g.1)).2, g.2⟩⟩
  · obtain ⟨g1, g2⟩ := mem_filter.1 hx
    rw [rowf_out (hA g1)]
    exact ⟨(card_le_card fun w hw => mem_nb.2 (Or.inl (mem_filter.1 hw).2)).trans g2.le,
      (card_le_card fun w hw => mem_nb.2 (Or.inr (mem_filter.1 hw).2)).trans g2.le⟩

theorem nine_QRK {d k0 m μ K : ℕ} {X D Y0 Y Δ Th : Finset V} {t : V → ℤ} {S : Finset (V × V)} (hY0 : Y0 ⊆ Y) (hΔ : Δ ⊆ Y) (hΔX : Δ ⊆ Xᶜ)
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) {ν : ℝ} (hν : ((Th.powerset.filter fun A => A.card ≤ K).card : ℝ) ≤ ν)
    (hTh : Thᶜ = X ∪ (Y ∪ D)) (hB : Bal t Th m) (hQ : QR S t Th m) (hd : Thᶜ.card + 10 * m ≤ d)
    (hμ : ∀ i, (side t Th i).card ≤ μ) {σ x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1)
    (hσ : (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2 ≤ σ)
    (hlow : ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) ^ 2 ≤ 2 ^ μ * σ * (1 / 2) ^ (d - (Thᶜ.card + K))) :
    ((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H ∧ inn H Th = S).card : ℝ) ≤
      2 ^ (Thᶜ.card * Thᶜ.card) * (12 * (Fintype.card V : ℝ) * ν) ^ Thᶜ.card *
        ((2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - (Thᶜ.card + K))) ^ (((X ∪ D ∪ Δ).card + 2) / 3)) := by
  have hA : X ∪ D ∪ Δ ⊆ Thᶜ := fun v hv => by
    rw [hTh]; have k := @hΔ v; simp only [mem_union] at hv ⊢; tauto
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - (Thᶜ.card + K))) ^ (((X ∪ D ∪ Δ).card + 2) / 3) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2).trans hσ
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  rw [← hR]
  obtain ⟨SK, hSK⟩ : ∃ SK, SK = Th.powerset.filter fun A => A.card ≤ K := ⟨_, rfl⟩
  rw [← hSK] at hν
  obtain ⟨Is, hIs⟩ : ∃ Is : Finset (V → ℤ), Is = Fintype.piFinset fun v => if v ∈ Thᶜ then Icc (-1 : ℤ) 4 else {0} := ⟨_, rfl⟩
  obtain ⟨Ys, hYs⟩ : ∃ Ys : Finset (V → V), Ys = Fintype.piFinset fun v => if v ∈ Thᶜ then univ else {v} := ⟨_, rfl⟩
  obtain ⟨Cs, hCs⟩ : ∃ Cs : Finset (V → Finset V), Cs = Fintype.piFinset fun v => if v ∈ Thᶜ then SK else {∅} := ⟨_, rfl⟩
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
  have cC : Cs.card = SK.card ^ Thᶜ.card := by
    rw [hCs, Fintype.card_piFinset]
    have : ∀ v, (if v ∈ Thᶜ then SK else {∅}).card = if v ∈ Thᶜ then SK.card else 1 := fun v => by
      split_ifs <;> simp
    simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = (Thᶜ ×ˢ Thᶜ).powerset ×ˢ (Is ×ˢ ((X ∪ D ∪ Δ).powerset ×ˢ (Ys ×ˢ Cs))) := ⟨_, rfl⟩
  have hsub : (univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H ∧ inn H Th = S) ⊆ Q.biUnion fun q =>
      univ.filter fun H => inn H Th = S ∧ inn H Thᶜ = q.1 ∧
        FamC t Th m d (Thᶜ.card + K) (X ∪ D ∪ Δ) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (rowf H Th) := by
    intro H hH
    obtain ⟨g1, g2⟩ := (mem_filter.1 hH).2
    obtain ⟨i, L, y, C, i1, i2, l1, y1, c1, c2, hF⟩ := adm_dataK g1 hY0 hΔ hΔX hr hTh hB (by rw [g2]; exact hQ) hd
    refine mem_biUnion.2 ⟨(inn H Thᶜ, (i, (L, (y, C)))), ?_, mem_filter.2 ⟨mem_univ _, g2, rfl, hF⟩⟩
    rw [hQd]
    refine mem_product.2 ⟨mem_powerset.2 fun ⟨a, b⟩ e => mem_product.2 (mem_inn.1 e).2, mem_product.2 ⟨?_,
      mem_product.2 ⟨mem_powerset.2 l1, mem_product.2 ⟨?_, ?_⟩⟩⟩⟩
    · rw [hIs]; refine Fintype.mem_piFinset.2 fun v => ?_
      by_cases hv : v ∈ Th
      · simp [hv, i2 v hv]
      · simp only [mem_compl, hv, not_false_eq_true, if_true]; exact i1 v hv
    · rw [hYs]; refine Fintype.mem_piFinset.2 fun v => ?_
      by_cases hv : v ∈ Th
      · simp [hv, y1 v hv]
      · simp [hv]
    · rw [hCs]; refine Fintype.mem_piFinset.2 fun v => ?_
      by_cases hv : v ∈ Th
      · simp [hv, c1 v hv]
      · simp only [mem_compl, hv, not_false_eq_true, if_true]
        rw [hSK]; exact mem_filter.2 ⟨mem_powerset.2 (c2 v).1, (c2 v).2⟩
  have hone : ∀ q ∈ Q, ((univ.filter fun H => inn H Th = S ∧ inn H Thᶜ = q.1 ∧
      FamC t Th m d (Thᶜ.card + K) (X ∪ D ∪ Δ) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (rowf H Th)).card : ℝ) ≤ R := by
    intro q hq
    rw [hQd] at hq
    have hL := mem_powerset.1 (mem_product.1 (mem_product.1 (mem_product.1 hq).2).2).1
    rw [hR]
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (t := univ.filter (FamC t Th m d (Thᶜ.card + K) (X ∪ D ∪ Δ) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2))
      (fun H => rowf H Th) (fun H hH => ?_) (fun H hH H' hH' e => ?_)))
      (rows_familyC (i := q.2.1) (y := q.2.2.2.1) (C := q.2.2.2.2) hA hL hμ h0 h1 hσ hlow)
    · obtain ⟨-, -, -, g⟩ := mem_filter.1 (mem_coe.1 hH)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, g⟩)
    · obtain ⟨-, g1, g2, -⟩ := mem_filter.1 (mem_coe.1 hH)
      obtain ⟨-, g1', g2', -⟩ := mem_filter.1 (mem_coe.1 hH')
      exact rowf_inj (g1.trans g1'.symm) (g2.trans g2'.symm) e
  have hsum : ((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H ∧ inn H Th = S).card : ℝ) ≤ ∑ _q ∈ Q, R := by
    refine le_trans ?_ (sum_le_sum hone)
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hsum.trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hR0
  have e1 : (2 : ℝ) ^ (X ∪ D ∪ Δ).card ≤ 2 ^ Thᶜ.card := pow_le_pow_right₀ (by norm_num) (card_le_card hA)
  rw [hQd, card_product, card_product, card_product, card_product, card_powerset, card_product, card_powerset, cI, cY, cC]
  push_cast
  have e2 : (SK.card : ℝ) ^ Thᶜ.card ≤ ν ^ Thᶜ.card := pow_le_pow_left₀ (by positivity) hν _
  calc _ ≤ (2 : ℝ) ^ (Thᶜ.card * Thᶜ.card) * (6 ^ Thᶜ.card * (2 ^ Thᶜ.card * ((Fintype.card V : ℝ) ^ Thᶜ.card * ν ^ Thᶜ.card))) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, show (12 : ℝ) = 6 * 2 by norm_num, mul_pow]; ring

theorem nineK {d k0 m μ K : ℕ} {X D Y0 Y Δ Th : Finset V} {t : V → ℤ} (hY0 : Y0 ⊆ Y) (hΔ : Δ ⊆ Y) (hΔX : Δ ⊆ Xᶜ)
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) {ν : ℝ} (hν : ((Th.powerset.filter fun A => A.card ≤ K).card : ℝ) ≤ ν) (hTh : Thᶜ = X ∪ (Y ∪ D)) (hB : Bal t Th m)
    (hd : Thᶜ.card + 10 * m ≤ d) (hμ : ∀ i, (side t Th i).card ≤ μ) {σ x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1)
    (hσ : (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2 ≤ σ)
    (hlow : ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) ^ 2 ≤ 2 ^ μ * σ * (1 / 2) ^ (d - (Thᶜ.card + K))) :
    ((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).card : ℝ) ≤ 2 ^ (Es t Th).card *
      (2 ^ (Thᶜ.card * Thᶜ.card) * (12 * (Fintype.card V : ℝ) * ν) ^ Thᶜ.card *
        ((2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - (Thᶜ.card + K))) ^ (((X ∪ D ∪ Δ).card + 2) / 3)) +
      4 * ((2 : ℝ) ^ Th.card) ^ 2 * (1 / 2) ^ (m * m) * 2 ^ (2 * Thᶜ.card * Fintype.card V)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 ^ (Thᶜ.card * Thᶜ.card) * (12 * (Fintype.card V : ℝ) * ν) ^ Thᶜ.card *
        ((2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - (Thᶜ.card + K))) ^ (((X ∪ D ∪ Δ).card + 2) / 3)) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2).trans hσ
  have hν0 : 0 ≤ ν := (Nat.cast_nonneg _).trans hν
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  rw [← hR]
  have hThX : ∀ {v}, v ∈ Th → v ∉ X := fun {v} hv hx => by
    have : v ∈ Thᶜ := by rw [hTh]; exact mem_union_left _ hx
    exact mem_compl.1 this hv
  have hmap : ∀ H ∈ univ.filter (fun H => AdmK d k0 K X D Y0 Y Δ t H), inn H Th ∈ (Es t Th).powerset := fun H hH =>
    mem_powerset.2 fun ⟨a, b⟩ e => by
      obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
      exact mem_Es.2 ⟨⟨e2, e3⟩, (mem_filter.1 hH).2.std a b e1 (hThX e2) (hThX e3)⟩
  obtain ⟨Tr, hTr⟩ : ∃ Tr : ℝ, Tr = 2 ^ (2 * Thᶜ.card * Fintype.card V) := ⟨_, rfl⟩
  have hTr0 : 0 ≤ Tr := by rw [hTr]; positivity
  have hfib : ∀ S ∈ (Es t Th).powerset, (((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).filter fun H => inn H Th = S).card : ℝ) ≤
      R + if ¬ QR S t Th m then Tr else 0 := by
    intro S _
    rw [filter_filter]
    by_cases hQ : QR S t Th m
    · rw [if_neg (not_not.2 hQ), add_zero, hR]
      exact nine_QRK hY0 hΔ hΔX hr hν hTh hB hQ hd hμ h0 h1 hσ hlow
    · rw [if_pos hQ]
      have h2 : ((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H ∧ inn H Th = S).card : ℝ) ≤ Tr := by
        have h3 := (card_le_card (show (univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H ∧ inn H Th = S) ⊆
          univ.filter fun H => inn H Th = S from fun H hH => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hH).2.2⟩)).trans
          (trivial_count Th S)
        rw [hTr]; exact_mod_cast h3
      linarith
  have h2 : ((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).card : ℝ) =
      ∑ S ∈ (Es t Th).powerset, (((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).filter fun H => inn H Th = S).card : ℝ) := by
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
#print axioms QGCW.rows_familyC
#print axioms QGCW.nine_QRK
#print axioms QGCW.nineK
