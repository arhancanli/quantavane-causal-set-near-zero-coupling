import QGCWxCore
import QGCWxTwo
import QGCFStructU

/-! # Lemma 3: few diagrams are exceptional

`exc_few`: the diagrams without a core, or with two cores that do not agree, number at most `2 ^ ((1/4 - c) n²)`. -/

namespace QGCW
open Finset Relation Filter QGCF
open scoped Classical
noncomputable section

/-- For a linear extension `σ` and a side `A`: few sets of edges between the sides belong to an order without a core. -/
theorem bad_set {K : ℕ} (hK : 1 ≤ K) {η0 : ℝ} (h0 : 0 < η0) (hb : 46 * be K ≤ η0) : ∀ᶠ n : ℕ in atTop,
    ∀ (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)), (1 / 2 - be K) * n ≤ A.card → (1 / 2 - be K) * n ≤ (Aᶜ).card →
    ∃ B : Finset (Rel n), (B.card : ℝ) ≤ 2 ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2) ∧
      ∀ r ∈ orders n, LinExt σ r → Rout A r ∉ B → ∃ s W, Core (n / 100) ⌊η0 * n⌋₊ (links r) s W := by
  have hbe := be_pos hK
  have hbl := be_le hK
  filter_upwards [bad1_count hK, badP_count hK, badL_count hK, layers_of_no_four hK, ev_ge (14 / η0), ev_ge 1000]
    with n e1 e2 e3 e4 hn hn1 σ A hA hA'
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hη : 14 ≤ η0 * n := by rw [div_le_iff₀ h0] at hn; linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = be K * n := ⟨_, rfl⟩
  have b0 : 0 < β := by rw [hβ]; positivity
  have b1 : 46 * β ≤ η0 * n := by
    have := mul_le_mul_of_nonneg_right hb hn0.le
    rw [hβ]; linarith
  have b2 : β ≤ n / 1000000 := by
    have h1 : be K ≤ 1 / 1000000 := hbl.trans (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 hn0.le
    rw [hβ]; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈be K * n⌉₊ := ⟨_, rfl⟩
  have l1 : be K * n ≤ L := by rw [hL]; exact Nat.le_ceil _
  have l2 : (L : ℝ) < β + 1 := by rw [hL, ← hβ]; exact Nat.ceil_lt_add_one b0.le
  have five : 5 * evB K (cross σ A) ≤ 2 ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2) := by
    have h1 := card_cross σ A
    have h2 : (2 : ℝ) ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2) =
        8 * 2 ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2 - 3) := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_add two_pos]; congr 1; ring
    have h3 : evB K (cross σ A) ≤ 2 ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2 - 3) := by
      unfold evB
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h4 : (0 : ℝ) < 2 ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2 - 3) := by positivity
    rw [h2]; linarith
  have hev : 0 ≤ evB K (cross σ A) := by unfold evB; positivity
  have reg : ∀ r, LinExt σ r →
      Rout A r ∉ (cross σ A).powerset.filter (fun R => ¬ Regular (be K * n) (cross σ A) R) →
      Regular (be K * n) (cross σ A) (Rout A r) := by
    intro r hσ h
    by_contra hc
    exact h (mem_filter.2 ⟨mem_powerset.2 (Rout_sub hσ), hc⟩)
  by_cases hLay : ∃ L1 M L3, Layers K σ A L1 M L3
  · obtain ⟨L1, M, L3, hl⟩ := hLay
    have o1 : Opp A M (L1 ∪ L3) := by
      intro u hu w hw
      rcases mem_union.1 hw with h | h
      · exact fun k => (mem_cross.1 (hl.h1M (mem_product.2 ⟨h, hu⟩))).2 k.symm
      · exact (mem_cross.1 (hl.hM3 (mem_product.2 ⟨hu, h⟩))).2
    have o2 : Opp A (L1 ∪ L3) M := fun u hu w hw k => o1 w hw u hu k.symm
    have c13 : (((L1 ∪ L3).card : ℕ) : ℝ) = L1.card + L3.card := by
      have : Disjoint L1 L3 := disjoint_left.2 fun v h1 h3 => lt_irrefl _ (hl.h13 v h1 v h3)
      rw [card_union_of_disjoint this]; push_cast; rfl
    have d1 := hl.c13
    have d2 := hl.cM
    have d3 := hl.rest
    rw [← c13] at d1
    have d1' : (n : ℝ) / 2 - 6 * β ≤ (L1 ∪ L3).card := by rw [hβ]; linarith
    have d2' : (n : ℝ) / 2 - 14 * β ≤ M.card := by rw [hβ]; linarith
    have d3' : (((L1 ∪ M ∪ L3)ᶜ.card : ℕ) : ℝ) ≤ 17 * β := by rw [hβ]; linarith
    have s1 : (n : ℝ) ≤ 3 * (L1 ∪ L3).card := by linarith
    have s2 : (n : ℝ) ≤ 3 * M.card := by linarith
    have hdn : ((n / 100 : ℕ) : ℝ) ≤ n / 100 := by
      have : 100 * (n / 100) ≤ n := by omega
      have : (100 : ℝ) * ((n / 100 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have t1 : 4 * (n / 100) ≤ (L1 ∪ L3).card := by
      have : (4 : ℝ) * ((n / 100 : ℕ) : ℝ) ≤ (L1 ∪ L3).card := by linarith
      exact_mod_cast this
    have t2 : 4 * (n / 100) ≤ M.card := by
      have : (4 : ℝ) * ((n / 100 : ℕ) : ℝ) ≤ M.card := by linarith
      exact_mod_cast this
    have hk : (L1 ∪ M ∪ L3)ᶜ.card + 6 * L ≤ ⌊η0 * n⌋₊ := by
      refine Nat.le_floor ?_
      push_cast; linarith
    refine ⟨_, (card_le_five Subset.rfl (e1 (cross σ A)) (e2 σ A M (L1 ∪ L3) L o1 s1 l1) (e2 σ A (L1 ∪ L3) M L o2 s2 l1)
      (e3 σ A M (L1 ∪ L3) L o1 s1 l1) (e3 σ A (L1 ∪ L3) M L o2 s2 l1)).trans five, fun r hr hσ hB => ?_⟩
    have hp : Rout A r ∈ (cross σ A).powerset := mem_powerset.2 (Rout_sub hσ)
    rw [mem_union, mem_union, mem_union, mem_union, not_or, not_or, not_or, not_or] at hB
    obtain ⟨-, h1, h2, h3, h4⟩ := hB
    exact core_of_layers hl (mem_orders.1 hr) hσ (fun k => h1 (mem_filter.2 ⟨hp, k⟩)) (fun k => h2 (mem_filter.2 ⟨hp, k⟩))
      (fun k => h3 (mem_filter.2 ⟨hp, k⟩)) (fun k => h4 (mem_filter.2 ⟨hp, k⟩)) t1 t2 hk
  · refine ⟨_, (e1 (cross σ A)).trans (le_trans (by linarith) five), fun r hr hσ hB => absurd ?_ hLay⟩
    exact e4 σ A hA hA' fun X1 Y1 X2 Y2 a b c d a' b' c' d' =>
      no_four hK hn2 (mem_orders.1 hr) (reg r hσ hB) a b c d a' b' c' d'

/-- **Lemma 3, no core.** -/
theorem no_core_few {K : ℕ} (hK : 1 ≤ K) {η0 : ℝ} (h0 : 0 < η0) (hb : 46 * be K ≤ η0) : ∀ᶠ n : ℕ in atTop,
    (((diags n).filter fun H => ¬ ∃ s W, Core (n / 100) ⌊η0 * n⌋₊ H s W).card : ℝ) ≤
      2 * 2 ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) := by
  have hde : 0 < de K := by have := be_pos hK; unfold de; positivity
  filter_upwards [struct' hK, bad_set hK h0 hb] with n hs h5
  obtain ⟨𝒮, 𝒳, h1, h2, h3, h4⟩ := hs
  have hch : ∀ q : Equiv.Perm (Fin n) × Finset (Fin n) × Rel n, ∃ B : Finset (Rel n), q ∈ 𝒮 →
      (B.card : ℝ) ≤ 2 ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2) ∧ ∀ r ∈ orders n, LinExt q.1 r →
        Rout q.2.1 r ∉ B → ∃ s W, Core (n / 100) ⌊η0 * n⌋₊ (links r) s W := by
    intro q
    by_cases hq : q ∈ 𝒮
    · obtain ⟨B, hB⟩ := h5 q.1 q.2.1 (h3 q hq).1 (h3 q hq).2
      exact ⟨B, fun _ => hB⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose B hB using hch
  have hsub : ((diags n).filter fun H => ¬ ∃ s W, Core (n / 100) ⌊η0 * n⌋₊ H s W).card ≤
      (𝒳 ∪ 𝒮.biUnion fun q => (Cls q.1 q.2.1 q.2.2).filter fun r => Rout q.2.1 r ∈ B q).card := by
    refine card_le_card_of_injOn cl (fun H hH => ?_) (fun H hH H' hH' e => ?_)
    · obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 hH)
      have a3 := mem_diags.1 a1
      have a4 := isOrd_cl a3
      by_contra hc
      rw [mem_coe, mem_union, not_or] at hc
      obtain ⟨σ, hσ⟩ := exists_linExt a4
      obtain ⟨A, hA⟩ := h4 _ (mem_orders.2 a4) hc.1 σ hσ
      have a5 := (hB _ hA).2 (cl H) (mem_orders.2 a4) hσ fun k =>
        hc.2 (mem_biUnion.2 ⟨_, hA, mem_filter.2 ⟨mem_Cls.2 ⟨a4, hσ, rfl⟩, k⟩⟩)
      rw [links_cl a3] at a5
      exact a2 a5
    · have k1 := links_cl (mem_diags.1 (mem_filter.1 (mem_coe.1 hH)).1)
      have k2 := links_cl (mem_diags.1 (mem_filter.1 (mem_coe.1 hH')).1)
      rw [← k1, ← k2, e]
  have hone : ∀ q ∈ 𝒮, ((((Cls q.1 q.2.1 q.2.2).filter fun r => Rout q.2.1 r ∈ B q).card : ℕ) : ℝ) ≤
      2 ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2) := by
    intro q hq
    refine le_trans ?_ (hB q hq).1
    have : ((Cls q.1 q.2.1 q.2.2).filter fun r => Rout q.2.1 r ∈ B q).card ≤ (B q).card := by
      refine card_le_card_of_injOn (Rout q.2.1) (fun r hr => mem_coe.2 (mem_filter.1 (mem_coe.1 hr)).2)
        fun r hr r' hr' e => ?_
      exact cls_inj q.1 q.2.1 q.2.2 (mem_coe.2 (mem_filter.1 (mem_coe.1 hr)).1)
        (mem_coe.2 (mem_filter.1 (mem_coe.1 hr')).1) e
    exact_mod_cast this
  have hbi : (((𝒮.biUnion fun q => (Cls q.1 q.2.1 q.2.2).filter fun r => Rout q.2.1 r ∈ B q).card : ℕ) : ℝ) ≤
      2 ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) := by
    calc _ ≤ ∑ q ∈ 𝒮, ((((Cls q.1 q.2.1 q.2.2).filter fun r => Rout q.2.1 r ∈ B q).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ 𝒮.card * 2 ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2) := by
          rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hone
      _ ≤ 2 ^ (de K * (n : ℝ) ^ 2) * 2 ^ (1 / 4 * (n : ℝ) ^ 2 - 2 * de K * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by
          rw [← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have : 0 ≤ de K * (n : ℝ) ^ 2 := by positivity
          linarith
  have hu : (((𝒳 ∪ 𝒮.biUnion fun q => (Cls q.1 q.2.1 q.2.2).filter fun r => Rout q.2.1 r ∈ B q).card : ℕ) : ℝ) ≤
      𝒳.card + (𝒮.biUnion fun q => (Cls q.1 q.2.1 q.2.2).filter fun r => Rout q.2.1 r ∈ B q).card := by
    exact_mod_cast card_union_le _ _
  have hsub' : (((diags n).filter fun H => ¬ ∃ s W, Core (n / 100) ⌊η0 * n⌋₊ H s W).card : ℝ) ≤
      ((𝒳 ∪ 𝒮.biUnion fun q => (Cls q.1 q.2.1 q.2.2).filter fun r => Rout q.2.1 r ∈ B q).card : ℕ) := by
    exact_mod_cast hsub
  linarith

/-- **Lemma 3 of `part3/CLAIM.md`** (S5 of PLAN.md): the exceptional diagrams are few. -/
theorem exc_few {η0 : ℝ} (h0 : 0 < η0) (h1 : η0 ≤ 1 / 100000) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (((diags n).filter fun H => ¬ Good (n / 100) ⌊η0 * n⌋₊ H).card : ℝ) ≤ 2 ^ ((1 / 4 - c) * (n : ℝ) ^ 2) := by
  obtain ⟨K, hKK⟩ := exists_nat_ge (1 + 46 / η0)
  have hq : 0 < 46 / η0 := by positivity
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK : 1 ≤ K := by exact_mod_cast hK1
  have hb : 46 * be K ≤ η0 := by
    have h2 : 46 ≤ η0 * K := by
      have : 46 / η0 ≤ K := by linarith
      rw [div_le_iff₀ h0] at this; linarith
    unfold be
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hde : 0 < de K := by have := be_pos hK; unfold de; positivity
  have hde1 : de K / 5 ≤ 1 / 20000 := by
    have h2 := be_le hK
    have h3 := be_pos hK
    have h4 : be K ≤ 1 / 1000 := h2.trans (by norm_num)
    unfold de; nlinarith
  refine ⟨de K / 10, by positivity, ?_⟩
  filter_upwards [no_core_few hK h0 hb, two_cores_few h0 h1, ev_quad (de K / 10) 2 (by positivity)] with n e1 e2 e3
  have hsub : ((diags n).filter fun H => ¬ Good (n / 100) ⌊η0 * n⌋₊ H) ⊆
      ((diags n).filter fun H => ¬ ∃ s W, Core (n / 100) ⌊η0 * n⌋₊ H s W) ∪
      ((diags n).filter fun H => ∃ s W s' W', Core (n / 100) ⌊η0 * n⌋₊ H s W ∧ Core (n / 100) ⌊η0 * n⌋₊ H s' W' ∧
        ¬ Eqv (W ∩ W') s s') := by
    intro H hH
    obtain ⟨a1, a2⟩ := mem_filter.1 hH
    by_cases hc : ∃ s W, Core (n / 100) ⌊η0 * n⌋₊ H s W
    · refine mem_union_right _ (mem_filter.2 ⟨a1, ?_⟩)
      by_contra hno
      refine a2 ⟨hc, fun s W s' W' k1 k2 => ?_⟩
      by_contra k3
      exact hno ⟨s, W, s', W', k1, k2, k3⟩
    · exact mem_union_left _ (mem_filter.2 ⟨a1, hc⟩)
  have hc := card_le_add hsub
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e4 : (2 : ℝ) ^ ((1 / 4 - 1 / 20000 : ℝ) * (n : ℝ) ^ 2) ≤ 2 ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have e5 : 4 * (2 : ℝ) ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) ≤ 2 ^ ((1 / 4 - de K / 10) * (n : ℝ) ^ 2) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    norm_num at e3 ⊢
    linarith
  have e6 : (0 : ℝ) < 2 ^ ((1 / 4 - de K / 5) * (n : ℝ) ^ 2) := by positivity
  linarith

end
end QGCW
#print axioms QGCW.bad_set
#print axioms QGCW.no_core_few
#print axioms QGCW.exc_few
