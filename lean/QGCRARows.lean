import QGCRARow
import QGCRALost
import QGCDSmall

/-! # Lemma "R" of the paper: a mean gain at the rows of a set `R` inside the core makes the diagrams few

The gain enters as one hypothesis: for given edges `J` at the complement of the core there are at most `2^(|P| |Q| - g)` diagrams. -/

namespace QGCR
open Finset Filter QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem prod_le {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : ∏ i, f i ≤ ∏ i, g i := by
  have key : ∀ S : Finset ι, 0 ≤ ∏ i ∈ S, f i ∧ ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [prod_insert ha, prod_insert ha]
      exact ⟨mul_nonneg (h0 a) ih.1, mul_le_mul (h a) ih.2 ih.1 ((h0 a).trans (h a))⟩
  exact (key univ).2

/-- Number of the possible edge sets at `Wᶜ`. -/
theorem touch_count {C : ℝ} (C0 : 0 < C) (hsm : ∀ V : Finset (Fin n),
    ((univ.filter fun J : Finset (Fin n × Fin n) => IsDiag J ∧ ∀ e ∈ J, e.1 ∈ V ∧ e.2 ∈ V).card : ℝ) ≤ C * (2 : ℝ) ^ ((V.card : ℝ) ^ 2 / 4 + 2 * V.card))
    (W : Finset (Fin n)) (R : Fin n → Finset (Finset (Fin n) × Finset (Fin n))) {q : ℝ} (hq : ∀ v, v ∉ W → ((R v).card : ℝ) ≤ q)
    (F : Finset (Finset (Fin n × Fin n))) (h : ∀ H ∈ F, IsDiag H ∧ ∀ v, v ∉ W → rowf H W v ∈ R v) :
    ((F.image fun H => touch H Wᶜ).card : ℝ) ≤ C * (2 : ℝ) ^ ((Wᶜ.card : ℝ) ^ 2 / 4 + 2 * Wᶜ.card) * q ^ Wᶜ.card := by
  have e1 : ∀ H : Finset (Fin n × Fin n), ∀ v, v ∉ W → rowf (touch H Wᶜ) W v = rowf H W v := fun H v hv => by
    rw [rowf_out hv, rowf_out hv]
    refine Prod.ext (filter_congr fun w _ => ?_) (filter_congr fun w _ => ?_) <;> rw [mem_touch, mem_compl, mem_compl] <;> tauto
  have h1 : (F.image fun H => touch H Wᶜ).card ≤ ((univ.filter fun J : Finset (Fin n × Fin n) => IsDiag J ∧ ∀ e ∈ J, e.1 ∈ Wᶜ ∧ e.2 ∈ Wᶜ) ×ˢ
      Fintype.piFinset fun v => if v ∈ W then {(∅, ∅)} else R v).card := by
    refine card_le_card_of_injOn (fun J => (inn J Wᶜ, rowf J W)) (fun J hJ => ?_) fun J hJ J' hJ' e => ?_
    · obtain ⟨H, hH, rfl⟩ := mem_image.1 (mem_coe.1 hJ)
      refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ((h H hH).1.sub (touch_sub _ _)).sub (filter_subset _ _), fun e he => (mem_filter.1 he).2⟩,
        Fintype.mem_piFinset.2 fun v => ?_⟩)
      by_cases hv : v ∈ W
      · rw [if_pos hv, mem_singleton]; exact if_pos hv
      · rw [if_neg hv]; dsimp only; rw [e1 H v hv]; exact (h H hH).2 v hv
    · obtain ⟨H, -, rfl⟩ := mem_image.1 (mem_coe.1 hJ)
      obtain ⟨H', -, rfl⟩ := mem_image.1 (mem_coe.1 hJ')
      have e0 : ∀ H : Finset (Fin n × Fin n), inn (touch H Wᶜ) W = ∅ := fun H => eq_empty_iff_forall_notMem.2 fun ⟨a, b⟩ k => by
        rw [mem_inn, mem_touch, mem_compl, mem_compl] at k; tauto
      obtain ⟨a, b⟩ := Prod.mk.inj e
      exact rowf_inj ((e0 H).trans (e0 H').symm) a b
  have h2 : (((Fintype.piFinset fun v => if v ∈ W then {(∅, ∅)} else R v).card : ℕ) : ℝ) ≤ q ^ Wᶜ.card := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc _ ≤ ∏ v : Fin n, (if v ∈ Wᶜ then q else 1) := prod_le (fun _ => Nat.cast_nonneg _) fun v => by
          by_cases hv : v ∈ W
          · rw [if_pos hv, if_neg (by rw [mem_compl]; exact fun k => k hv), card_singleton]; norm_num
          · rw [if_neg hv, if_pos (mem_compl.2 hv)]; exact hq v hv
      _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]
  refine (Nat.cast_le.2 h1).trans ?_
  rw [card_product, Nat.cast_mul]
  exact mul_le_mul (hsm Wᶜ) h2 (Nat.cast_nonneg _) (by positivity)

/-- For given edges at `Wᶜ` the other edges are free pairs. -/
theorem fiber_Fr (t : Fin n → ℤ) (W : Finset (Fin n)) (F : Finset (Finset (Fin n × Fin n))) (h : ∀ H ∈ F, IsDiag H ∧ Lay H t W) (J : Finset (Fin n × Fin n)) :
    (F.filter fun H => touch H Wᶜ = J).card ≤ 2 ^ (Fr J t W).card := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun H => inn H W) (fun H hH => ?_) fun H hH H' hH' e => ?_
  · obtain ⟨a, b⟩ := mem_filter.1 (mem_coe.1 hH)
    exact mem_coe.2 (mem_powerset.2 (by rw [← b]; exact inn_Fr (h H a).1 (h H a).2))
  · obtain ⟨-, b⟩ := mem_filter.1 (mem_coe.1 hH)
    obtain ⟨-, b'⟩ := mem_filter.1 (mem_coe.1 hH')
    rw [← touch_inn H W, ← touch_inn H' W, b, b']; exact congrArg _ e

/-- The conditions for one choice of the set `W'` of wrong neighbours and of the indices. -/
def Cs (t : Fin n → ℤ) (W W' : Finset (Fin n)) (i : Fin n → ℤ) (H : Finset (Fin n × Fin n)) : Prop :=
  (∀ v, v ∉ W → rowf H W v ∈ RW t W n ∪ rowT t W (i v) W') ∧
    ∀ w ∈ W', ∃ x, x ∉ W ∧ ∃ j, w ∈ Ns H t W x j ∧ 95 / 1000 * (n : ℝ) ≤ (St H t W x j).card

theorem Cs_ex {H : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {W : Finset (Fin n)} (hD : IsDiag H) (hL : Lay H t W) (hr : ∀ v ∈ W, 0 ≤ t v ∧ t v ≤ 3)
    (hT : TT H t W) : ∃ W' : Finset (Fin n), ∃ i : Fin n → ℤ, (∀ v, i v ∈ Icc (-1 : ℤ) 4) ∧ Cs t W W' i H := by
  have h1 : ∀ v, ∃ i ∈ Icc (-1 : ℤ) 4, v ∉ W → (((St H t W v i).card : ℝ) < 95 / 1000 * n ∧ rowf H W v ∈ RW t W n) ∨
      (95 / 1000 * (n : ℝ) ≤ (St H t W v i).card ∧ ((Ns H t W v i).card : ℝ) ≤ 91 / 10 ^ 4 * n) := fun v => by
    by_cases hv : v ∈ W
    · exact ⟨0, by simp, fun k => absurd hv k⟩
    · obtain ⟨i, a, b⟩ := row_dich hD hL hr subset_rfl hT hv; exact ⟨i, a, fun _ => b⟩
  choose i i1 i2 using h1
  refine ⟨(Wᶜ.filter fun v => 95 / 1000 * (n : ℝ) ≤ (St H t W v (i v)).card).biUnion fun v => Ns H t W v (i v), i, i1, fun v hv => ?_, fun w hw => ?_⟩
  · rcases i2 v hv with h | h
    · exact mem_union_left _ h.2
    · exact mem_union_right _ (rowf_T hD hv (subset_biUnion_of_mem (fun v => Ns H t W v (i v)) (mem_filter.2 ⟨mem_compl.2 hv, h.1⟩)))
  · obtain ⟨v, hv, h⟩ := mem_biUnion.1 hw
    obtain ⟨a, b⟩ := mem_filter.1 hv
    exact ⟨v, mem_compl.1 a, i v, h, b⟩

/-- The exponent. `m` = the larger one of the gain and the lost pairs. -/
theorem num_R {n v t m g S c : ℝ} (n0 : 0 < n) (hv0 : 0 ≤ v) (ht0 : 0 ≤ t) (hv : v ≤ 77 / 10 ^ 4 * n) (hS : S ≤ n ^ 2 / 4) (hg : 805 / 10 ^ 6 * n ^ 2 ≤ g)
    (m1 : g ≤ m) (m2 : 95 / 1000 * n * t / 2 ≤ m) (m3 : 95 / 1000 * n * t - t ^ 2 / 4 ≤ m) (hc : c + 3 * n ≤ 4 / 10 ^ 7 * n ^ 2) :
    c + (v ^ 2 / 4 + 2 * v) + (1 + 27 / 17 * t) * v + S - m ≤ (1 / 4 - 6515 / 10 ^ 7) * n ^ 2 := by
  have a1 : v ^ 2 ≤ (77 / 10 ^ 4 * n) ^ 2 := pow_le_pow_left₀ hv0 hv 2
  have a2 : v * t ≤ 77 / 10 ^ 4 * n * t := mul_le_mul_of_nonneg_right hv ht0
  have a3 : 0 ≤ n * t := by positivity
  have a4 : v ≤ n := by linarith
  have key : 27 / 17 * (77 / 10 ^ 4) * (n * t) + 6667 / 10 ^ 7 * n ^ 2 ≤ m := by
    rcases le_total t (95 / 1000 * n) with h | h
    · have b1 : t ^ 2 ≤ 95 / 1000 * (n * t) := by rw [sq]; have := mul_le_mul_of_nonneg_right h ht0; linarith
      have b2 : 7125 / 10 ^ 5 * (n * t) ≤ m := by linarith
      have b3 : 805 / 10 ^ 6 * n ^ 2 ≤ m := hg.trans m1
      linarith
    · have b1 : 95 / 1000 * n ^ 2 ≤ n * t := by have := mul_le_mul_of_nonneg_left h n0.le; rw [sq]; linarith
      linarith
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Lemma "R".** -/
theorem rowsR : ∀ᶠ n : ℕ in atTop, ∀ (t : Fin n → ℤ) (W : Finset (Fin n)) (F : Finset (Finset (Fin n × Fin n))) (g : ℝ),
    (∀ v ∈ W, 0 ≤ t v ∧ t v ≤ 3) → (Wᶜ.card : ℝ) ≤ 77 / 10 ^ 4 * n → (∀ H ∈ F, IsDiag H ∧ Lay H t W ∧ TT H t W) →
    (∀ J, ((F.filter fun H => touch H Wᶜ = J).card : ℝ) ≤ (2 : ℝ) ^ (((Pev t W).card : ℝ) * (Pod t W).card - g)) → 805 / 10 ^ 6 * (n : ℝ) ^ 2 ≤ g →
    (F.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 651 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  obtain ⟨C, C0, hsm⟩ := small_diag
  obtain ⟨c, hc⟩ : ∃ c : ℝ, C ≤ (2 : ℝ) ^ c := ⟨Real.logb 2 C, by rw [Real.rpow_logb two_pos (by norm_num) C0]⟩
  filter_upwards [eventually_ge_atTop (10 ^ 8), tendsto_natCast_atTop_atTop.eventually_ge_atTop c] with n hn hcn t W F g hr hW hF hg1 hg2
  have hnR : (10 ^ 8 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = (Pev t W).card := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = (Pod t W).card := ⟨_, rfl⟩
  have hab : a + b + Wᶜ.card = n := by
    have h1 : a + b = W.card := by rw [ha, hb]; exact card_filter_add_card_filter_not _
    have h2 := card_compl W; have h3 := card_le_univ W
    rw [Fintype.card_fin] at h2 h3; omega
  have s0 : (side t W 0).card = b := by
    rw [hb]; exact congrArg _ (filter_congr fun v _ => by rw [sub_zero, Int.not_even_iff_odd])
  have s1 : (side t W 1).card = a := by
    rw [ha]; exact congrArg _ (filter_congr fun v _ => by rw [Int.odd_iff, Int.even_iff]; omega)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = max (b : ℝ) a := ⟨_, rfl⟩
  have hi : ∀ j, ((side t W j).card : ℝ) ≤ μ := fun j => by
    have := side_max t W j; rw [s0, s1] at this; rw [hμ]; exact_mod_cast this
  have habR : (a : ℝ) + b + Wᶜ.card = n := by exact_mod_cast hab
  have m1 : (b : ℝ) ≤ μ := by rw [hμ]; exact le_max_left _ _
  have m2 : (a : ℝ) ≤ μ := by rw [hμ]; exact le_max_right _ _
  have hS : (a : ℝ) * b + μ * Wᶜ.card ≤ (n : ℝ) ^ 2 / 4 := by
    have : (a : ℝ) * b + μ * Wᶜ.card = μ * (n - μ) := by
      rcases max_choice (b : ℝ) a with k | k <;> rw [← hμ] at k <;> rw [k, ← habR] <;> ring
    rw [this]; nlinarith [sq_nonneg (n - 2 * μ)]
  have hμ' : 478 / 1000 * (n : ℝ) ≤ μ := by linarith
  have R12 := row12 (t := t) (Th := W) (N := n) n0.le hi hμ'
  obtain ⟨Is, hIs⟩ : ∃ Is : Finset (Fin n → ℤ), Is = Fintype.piFinset fun _ => Icc (-1 : ℤ) 4 := ⟨_, rfl⟩
  have cI : Is.card = 6 ^ n := by rw [hIs, Fintype.card_piFinset]; simp
  -- one choice of `W'` and of the indices
  have hone : ∀ p ∈ (univ : Finset (Finset (Fin n))) ×ˢ Is, ((F.filter fun H => Cs t W p.1 p.2 H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 6515 / 10 ^ 7) * (n : ℝ) ^ 2) := by
    rintro ⟨W', i⟩ -
    obtain ⟨F', hF'⟩ : ∃ F', F' = F.filter fun H => Cs t W W' i H := ⟨_, rfl⟩
    have f1 : ∀ H ∈ F', H ∈ F ∧ Cs t W W' i H := fun H hH => mem_filter.1 (hF' ▸ hH)
    dsimp only; rw [← hF']
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max g (max (95 / 1000 * n * W'.card / 2) (95 / 1000 * n * W'.card - (W'.card : ℝ) ^ 2 / 4)) := ⟨_, rfl⟩
    have hq : ∀ v, v ∉ W → (((RW t W n ∪ rowT t W (i v) W' : Finset _)).card : ℝ) ≤ (2 : ℝ) ^ (μ + 1 + 27 / 17 * W'.card) := fun v _ => by
      have k1 : ((rowT t W (i v) W').card : ℝ) ≤ (2 : ℝ) ^ (μ + 27 / 17 * W'.card) := by
        refine le_trans (by exact_mod_cast rowT_card t W (i v) W' : _ ≤ (2 : ℝ) ^ (side t W (i v)).card * 3 ^ W'.card) (mm ?_ (pw (by norm_num) ?_ le_rfl) (by positivity))
        · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (hi _)
        · exact_mod_cast two_rpow_ge (x := 3) (by norm_num) (p := 27) (q := 17) (by norm_num) (by norm_num)
      have k2 : ((RW t W n).card : ℝ) ≤ (2 : ℝ) ^ (μ + 27 / 17 * W'.card) := R12.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by
        have : (0 : ℝ) ≤ W'.card := Nat.cast_nonneg _
        linarith))
      have k3 : (((RW t W n ∪ rowT t W (i v) W' : Finset _)).card : ℝ) ≤ (RW t W n).card + (rowT t W (i v) W').card := by exact_mod_cast card_union_le _ _
      rw [show μ + 1 + 27 / 17 * (W'.card : ℝ) = (μ + 27 / 17 * W'.card) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
      linarith
    have c1 := touch_count C0 (hsm n) W (fun v => RW t W n ∪ rowT t W (i v) W') hq F' fun H hH => ⟨(hF H (f1 H hH).1).1, (f1 H hH).2.1⟩
    have c2 : ∀ J ∈ F'.image (fun H => touch H Wᶜ), ((F'.filter fun H => touch H Wᶜ = J).card : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) * b - m) := fun J hJ => by
      obtain ⟨H, hH, rfl⟩ := mem_image.1 hJ
      obtain ⟨g1, g2, g3⟩ := hF H (f1 H hH).1
      obtain ⟨Λ, l1, l2, l3⟩ := lost_wrong g2 hr (show 0 < 95 / 1000 * (n : ℝ) by positivity) (f1 H hH).2.2
      rw [← ha, ← hb] at l1
      have d1 : ((F'.filter fun K => touch K Wᶜ = touch H Wᶜ).card : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) * b - Λ) := by
        refine le_trans (by exact_mod_cast fiber_Fr t W F' (fun K hK => ⟨(hF K (f1 K hK).1).1, (hF K (f1 K hK).1).2.1⟩) (touch H Wᶜ) :
          _ ≤ (2 : ℝ) ^ (Fr (touch H Wᶜ) t W).card) ?_
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have d2 : ((F'.filter fun K => touch K Wᶜ = touch H Wᶜ).card : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) * b - g) := by
        have := hg1 (touch H Wᶜ); rw [← ha, ← hb] at this
        exact le_trans (Nat.cast_le.2 (card_le_card (filter_subset_filter _ (hF' ▸ filter_subset _ _)))) this
      rcases le_total g (max (95 / 1000 * n * W'.card / 2) (95 / 1000 * n * W'.card - (W'.card : ℝ) ^ 2 / 4)) with k | k
      · refine d1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        rw [hm, max_eq_right k]; linarith [max_le l2 l3]
      · rw [hm, max_eq_left k]; exact d2
    have c3 : (F'.card : ℝ) ≤ ((F'.image fun H => touch H Wᶜ).card : ℝ) * (2 : ℝ) ^ ((a : ℝ) * b - m) := by
      rw [card_eq_sum_card_image (fun H => touch H Wᶜ) F', Nat.cast_sum]
      exact (sum_le_card_nsmul _ _ _ c2).trans (le_of_eq (nsmul_eq_mul _ _))
    have c4 : ((F'.image fun H => touch H Wᶜ).card : ℝ) ≤ (2 : ℝ) ^ (c + ((Wᶜ.card : ℝ) ^ 2 / 4 + 2 * Wᶜ.card) + (μ + 1 + 27 / 17 * W'.card) * Wᶜ.card) :=
      c1.trans (mm (mm hc le_rfl (by positivity)) (pw (by positivity) le_rfl le_rfl) (by positivity))
    refine (c3.trans (mm c4 le_rfl (by positivity))).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    have e1 := num_R (n := n) (v := Wᶜ.card) (t := W'.card) (m := m) (g := g) (S := a * b + μ * Wᶜ.card) (c := c) n0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hW hS hg2
      (by rw [hm]; exact le_max_left _ _) (by rw [hm]; exact (le_max_left _ _).trans (le_max_right _ _)) (by rw [hm]; exact (le_max_right _ _).trans (le_max_right _ _))
      (by nlinarith)
    refine le_trans (le_of_eq ?_) e1
    ring
  -- all choices
  have hsub : F ⊆ ((univ : Finset (Finset (Fin n))) ×ˢ Is).biUnion fun p => F.filter fun H => Cs t W p.1 p.2 H := fun H hH => by
    obtain ⟨g1, g2, g3⟩ := hF H hH
    obtain ⟨W', i, h1, h2⟩ := Cs_ex g1 g2 hr g3
    exact mem_biUnion.2 ⟨(W', i), mem_product.2 ⟨mem_univ _, by rw [hIs]; exact Fintype.mem_piFinset.2 h1⟩, mem_filter.2 ⟨hH, h2⟩⟩
  have h2 : (F.card : ℝ) ≤ ∑ p ∈ (univ : Finset (Finset (Fin n))) ×ˢ Is, ((F.filter fun H => Cs t W p.1 p.2 H).card : ℝ) := by
    rw [← Nat.cast_sum]; exact Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)
  refine h2.trans ((sum_le_card_nsmul _ _ _ hone).trans ?_)
  rw [nsmul_eq_mul, card_product, cI, card_univ, Fintype.card_finset, Fintype.card_fin]
  push_cast
  have e8 : (6 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * (n : ℝ)) := pw (by norm_num) (e := 3)
    (le_trans (by norm_num) (le_of_eq (show (2 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (3 : ℝ) by exact_mod_cast (Real.rpow_natCast 2 3).symm))) le_rfl
  have e2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (1 * (n : ℝ)) := by rw [one_mul, Real.rpow_natCast]
  refine (mm (mm e2 e8 (by positivity)) le_rfl (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  nlinarith

end
end QGCR
#print axioms QGCR.rowsR
