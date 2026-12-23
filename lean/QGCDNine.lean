import QGCDAdm
import QGCDSmall

/-! # Range |b| <= 1/100, step 7g: the number of admissible diagrams over one base (Lemma 8 without weights) -/

namespace QGCD
open Finset QGCW
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem side_split (t : Fin n → ℤ) (Th : Finset (Fin n)) : (side t Th 0).card + (side t Th 1).card = Th.card := by
  have h : side t Th 1 = Th \ side t Th 0 := by
    ext v
    simp only [side, mem_filter, mem_sdiff, Int.odd_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => by omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h3
      exact h2 ⟨h1, by omega⟩
  have h2 := card_sdiff_add_card_eq_card (show side t Th 0 ⊆ Th from filter_subset _ _)
  rw [h]; omega

/-- Standard pairs and rows together: at most `n² / 4`. -/
theorem Es_side {t : Fin n → ℤ} {Th : Finset (Fin n)} (hr : ∀ v ∈ Th, 0 ≤ t v ∧ t v ≤ 3) :
    (Es t Th).card + max (side t Th 0).card (side t Th 1).card * Thᶜ.card ≤ n ^ 2 / 4 := by
  have h1 := card_Es_levels hr
  have lv : ∀ (a b i : ℤ), a ≠ b → (a - i) % 2 = 1 → (b - i) % 2 = 1 → (Lv t Th a).card + (Lv t Th b).card ≤ (side t Th i).card := by
    intro a b i hab ha hb
    rw [← card_union_of_disjoint (disjoint_left.2 fun v g1 g2 => hab ((mem_Lv.1 g1).2.symm.trans (mem_Lv.1 g2).2))]
    refine card_le_card fun v hv => ?_
    rcases mem_union.1 hv with h | h <;> obtain ⟨h2, h3⟩ := mem_Lv.1 h <;>
      exact mem_filter.2 ⟨h2, by rw [h3, Int.odd_iff]; assumption⟩
  have h2 := lv 0 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h3 := lv 1 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h4 := Nat.mul_le_mul h2 h3
  have h5 := side_split t Th
  have h6 : Th.card + Thᶜ.card = n := by rw [card_add_card_compl, Fintype.card_fin]
  generalize (side t Th 0).card = a at *
  generalize (side t Th 1).card = b at *
  have h7 : (Es t Th).card ≤ b * a := by omega
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    have := mul_le_N (show b + (a + Thᶜ.card) = n by omega)
    rw [Nat.mul_add] at this; omega
  · rw [max_eq_left h]
    have := mul_le_N (show a + (b + Thᶜ.card) = n by omega)
    rw [Nat.mul_add, Nat.mul_comm a b] at this; omega

theorem d_low (n : ℕ) : 3 / 25 * (n : ℝ) - 1 ≤ ((3 * n / 25 : ℕ) : ℝ) ∧ ((3 * n / 25 : ℕ) : ℝ) ≤ 3 / 25 * n := by
  have h1 : 3 * n ≤ 25 * (3 * n / 25) + 25 := by omega
  have h2 : 25 * (3 * n / 25) ≤ 3 * n := Nat.mul_div_le _ _
  have h1' : 3 * (n : ℝ) ≤ 25 * ((3 * n / 25 : ℕ) : ℝ) + 25 := by exact_mod_cast h1
  have h2' : 25 * ((3 * n / 25 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast h2
  constructor <;> linarith

theorem Pod_side (t : Fin n → ℤ) (Th : Finset (Fin n)) : (Pod t Th).card ≤ (side t Th 0).card := card_le_card fun v hv => by
  obtain ⟨a, b⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨a, by rwa [sub_zero, ← Int.not_even_iff_odd]⟩

set_option maxHeartbeats 1000000 in
/-- **Count over one base.** -/
theorem nineD : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ^ 7 ≤ n → ∀ (k0 : ℕ) (X D Y Th : Finset (Fin n)) (t : Fin n → ℤ)
    (S : Finset (Fin n × Fin n)) (μ : ℝ), Thᶜ = X ∪ (Y ∪ D) → Disjoint D X → Disjoint D Y → (∀ v, 0 ≤ t v ∧ t v ≤ 3) →
    (Thᶜ.card : ℝ) ≤ 68 / 10000 * n → (∀ i, ((side t Th i).card : ℝ) ≤ μ) →
    ((univ.filter fun H => (AdmD (3 * n / 25) k0 X D Y t H ∧ NF H) ∧ inn H Th = S).card : ℝ) ≤
      C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) * (36 * (n : ℝ)) ^ Thᶜ.card *
        (2 : ℝ) ^ (μ * Thᶜ.card - 147 / 10000 * n * (X ∪ D).card) := by
  obtain ⟨C, hC, hsm⟩ := small_diag
  refine ⟨C, hC, fun n hn k0 X D Y Th t S μ hTh hDX hDY hr hk hμ => bd _ (by positivity) fun ⟨H0, h0⟩ => ?_⟩
  obtain ⟨⟨g1, g2⟩, -⟩ := (mem_filter.1 h0).2
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  have hThX : ∀ {v}, v ∈ Th → v ∉ X := fun {v} hv hx => by
    have : v ∈ Thᶜ := by rw [hTh]; exact mem_union_left _ hx
    exact mem_compl.1 this hv
  have hμ1 : 48 / 100 * (n : ℝ) ≤ μ := by
    obtain ⟨-, -, -, b2, -⟩ := base_tight hn g1.diag g2 (fun v _ => hr v) (fun u v e hu hv => g1.std u v e (hThX hu) (hThX hv))
      (hk.trans (by linarith))
    have b3 : ((Pod t Th).card : ℝ) ≤ (side t Th 0).card := by exact_mod_cast Pod_side t Th
    linarith [hμ 0]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ (μ * Thᶜ.card - 147 / 10000 * n * (X ∪ D).card) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  rw [← hR]
  obtain ⟨Js, hJs⟩ : ∃ Js : Finset (Finset (Fin n × Fin n)), Js = univ.filter fun J => IsDiag J ∧ ∀ e ∈ J, e.1 ∈ Thᶜ ∧ e.2 ∈ Thᶜ := ⟨_, rfl⟩
  have cJ : (Js.card : ℝ) ≤ C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) := by rw [hJs]; exact hsm n Thᶜ
  obtain ⟨Ts, hTs⟩ : ∃ Ts : Finset (Fin n → Fin 6), Ts = Fintype.piFinset fun v => if v ∈ Thᶜ then univ else {0} := ⟨_, rfl⟩
  obtain ⟨Is, hIs⟩ : ∃ Is : Finset (Fin n → ℤ), Is = Fintype.piFinset fun v => if v ∈ Thᶜ then Icc (-1 : ℤ) 4 else {0} := ⟨_, rfl⟩
  obtain ⟨Ys, hYs⟩ : ∃ Ys : Finset (Fin n → Fin n), Ys = Fintype.piFinset fun v => if v ∈ Thᶜ then univ else {v} := ⟨_, rfl⟩
  have cT : Ts.card = 6 ^ Thᶜ.card := by
    rw [hTs, Fintype.card_piFinset]
    have : ∀ v, (if v ∈ Thᶜ then (univ : Finset (Fin 6)) else {0}).card = if v ∈ Thᶜ then 6 else 1 := fun v => by
      split_ifs <;> simp
    simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]
  have cI : Is.card = 6 ^ Thᶜ.card := by
    rw [hIs, Fintype.card_piFinset]
    have : ∀ v, (if v ∈ Thᶜ then Icc (-1 : ℤ) 4 else {0}).card = if v ∈ Thᶜ then 6 else 1 := fun v => by
      split_ifs <;> simp
    simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]
  have cY : Ys.card = n ^ Thᶜ.card := by
    rw [hYs, Fintype.card_piFinset]
    have : ∀ v, (if v ∈ Thᶜ then (univ : Finset (Fin n)) else {v}).card = if v ∈ Thᶜ then n else 1 := fun v => by
      split_ifs <;> simp
    simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]
  obtain ⟨f, hf⟩ : ∃ f : Finset (Fin n × Fin n) × ((Fin n → Fin 6) × ((Fin n → ℤ) × (Fin n → Fin n))) → Finset (Finset (Fin n × Fin n)),
    f = fun q => univ.filter fun H => (inn H Th = S ∧ inn H Thᶜ = q.1) ∧ ((∀ v, q.2.1 v = 0 ↔ v ∈ Th) ∧
      ∀ v, (q.2.1 v ≠ 0 ∧ q.2.1 v ≠ 1) ↔ v ∈ X ∪ D) ∧
      Fam t Th (3 * n / 25) ⌊6 / 100 * (n : ℝ)⌋₊ ⌊47 / 10000 * (n : ℝ)⌋₊ ⌊2 / 1000 * (n : ℝ)⌋₊ (3 * n / 25 - Thᶜ.card)
        q.2.1 q.2.2.1 q.2.2.2 (rowf H Th) := ⟨_, rfl⟩
  have hsub : (univ.filter fun H => (AdmD (3 * n / 25) k0 X D Y t H ∧ NF H) ∧ inn H Th = S) ⊆ (Js ×ˢ (Ts ×ˢ (Is ×ˢ Ys))).biUnion f := by
    intro H hH
    obtain ⟨⟨a1, a2⟩, a3⟩ := (mem_filter.1 hH).2
    obtain ⟨τ, i, y, q1, q2, q3, q4, hF⟩ := adm_dataD hn a1 a2 hTh hDX hDY hr hk
    refine mem_biUnion.2 ⟨(inn H Thᶜ, (τ, (i, y))), ?_, by rw [hf]; exact mem_filter.2 ⟨mem_univ _, ⟨a3, rfl⟩, ⟨q1, q2⟩, hF⟩⟩
    refine mem_product.2 ⟨?_, mem_product.2 ⟨?_, mem_product.2 ⟨?_, ?_⟩⟩⟩
    · rw [hJs]
      exact mem_filter.2 ⟨mem_univ _, a1.diag.sub (filter_subset _ _), fun e he => (mem_filter.1 he).2⟩
    · rw [hTs]; refine Fintype.mem_piFinset.2 fun v => ?_
      by_cases hv : v ∈ Th
      · simp [hv, (q1 v).2 hv]
      · simp [hv]
    · rw [hIs]; refine Fintype.mem_piFinset.2 fun v => ?_
      by_cases hv : v ∈ Th
      · simp [hv, (q4 v hv).1]
      · simp only [mem_compl, hv, not_false_eq_true, if_true]; exact q3 v
    · rw [hYs]; refine Fintype.mem_piFinset.2 fun v => ?_
      by_cases hv : v ∈ Th
      · simp [hv, (q4 v hv).2]
      · simp [hv]
  obtain ⟨d1, d2⟩ := d_low n
  have hT : (Th.card : ℝ) ≤ n := by
    have := card_le_univ Th; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hβ : 113 / 1000 * (n : ℝ) ≤ ((3 * n / 25 - Thᶜ.card : ℕ) : ℝ) := by
    have h1 : Thᶜ.card ≤ 3 * n / 25 := by
      have : (Thᶜ.card : ℝ) ≤ ((3 * n / 25 : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub h1]; linarith
  have hone : ∀ q ∈ Js ×ˢ (Ts ×ˢ (Is ×ˢ Ys)), ((f q).card : ℝ) ≤ R := by
    intro q _
    refine bd _ hR0 fun ⟨H1, h1⟩ => ?_
    rw [hf] at h1
    obtain ⟨-, ⟨p1, p2⟩, -⟩ := (mem_filter.1 h1).2
    have key := fam_count (t := t) (Th := Th) (i := q.2.2.1) (y := q.2.2.2) (τ := q.2.1) (N := (n : ℝ)) (μ := μ) (by positivity) hT hμ hμ1 d2
      (Nat.floor_le (show 0 ≤ 6 / 100 * (n : ℝ) by positivity)) (Nat.floor_le (show 0 ≤ 47 / 10000 * (n : ℝ) by positivity))
      (Nat.floor_le (show 0 ≤ 2 / 1000 * (n : ℝ) by positivity)) hβ
    have e1 : (univ.filter fun v => q.2.1 v ≠ 0).card = Thᶜ.card := congrArg card (by ext v; simp [p1 v])
    have e2 : (univ.filter fun v => q.2.1 v ≠ 0 ∧ q.2.1 v ≠ 1).card = (X ∪ D).card := congrArg card (by
      ext v; rw [mem_filter, p2 v]; simp only [mem_univ, true_and])
    rw [e1, e2, ← hR] at key
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun H => rowf H Th) (fun H hH => ?_) (fun H hH H' hH' e => ?_))) key
    · rw [hf] at hH
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hH)).2.2.2⟩)
    · rw [hf] at hH hH'
      obtain ⟨-, ⟨a1, a2⟩, -⟩ := mem_filter.1 (mem_coe.1 hH)
      obtain ⟨-, ⟨b1, b2⟩, -⟩ := mem_filter.1 (mem_coe.1 hH')
      exact rowf_inj (a1.trans b1.symm) (a2.trans b2.symm) e
  have hsum : ((univ.filter fun H => (AdmD (3 * n / 25) k0 X D Y t H ∧ NF H) ∧ inn H Th = S).card : ℝ) ≤
      ∑ _q ∈ Js ×ˢ (Ts ×ˢ (Is ×ˢ Ys)), R := by
    refine le_trans ?_ (sum_le_sum hone)
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hsum.trans ?_
  rw [sum_const, nsmul_eq_mul, card_product, card_product, card_product, cT, cI, cY]
  refine mul_le_mul_of_nonneg_right ?_ hR0
  push_cast
  rw [show (36 * (n : ℝ)) = 6 * (6 * n) by ring, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right cJ (by positivity)

/-- The count over all bases. -/
theorem nineD_total : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ^ 7 ≤ n → ∀ (k0 : ℕ) (X D Y Th : Finset (Fin n)) (t : Fin n → ℤ) (μ : ℝ),
    Thᶜ = X ∪ (Y ∪ D) → Disjoint D X → Disjoint D Y → (∀ v, 0 ≤ t v ∧ t v ≤ 3) →
    (Thᶜ.card : ℝ) ≤ 68 / 10000 * n → (∀ i, ((side t Th i).card : ℝ) ≤ μ) →
    ((univ.filter fun H => AdmD (3 * n / 25) k0 X D Y t H ∧ NF H).card : ℝ) ≤
      2 ^ (Es t Th).card * (C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) * (36 * (n : ℝ)) ^ Thᶜ.card *
        (2 : ℝ) ^ (μ * Thᶜ.card - 147 / 10000 * n * (X ∪ D).card)) := by
  obtain ⟨C, hC, h9⟩ := nineD
  refine ⟨C, hC, fun n hn k0 X D Y Th t μ hTh hDX hDY hr hk hμ => ?_⟩
  have hThX : ∀ {v}, v ∈ Th → v ∉ X := fun {v} hv hx => by
    have : v ∈ Thᶜ := by rw [hTh]; exact mem_union_left _ hx
    exact mem_compl.1 this hv
  have hmap : ∀ H ∈ univ.filter (fun H => AdmD (3 * n / 25) k0 X D Y t H ∧ NF H), inn H Th ∈ (Es t Th).powerset := fun H hH =>
    mem_powerset.2 fun ⟨a, b⟩ e => by
      obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
      exact mem_Es.2 ⟨⟨e2, e3⟩, (mem_filter.1 hH).2.1.std a b e1 (hThX e2) (hThX e3)⟩
  have h2 : ((univ.filter fun H => AdmD (3 * n / 25) k0 X D Y t H ∧ NF H).card : ℝ) =
      ∑ S ∈ (Es t Th).powerset, (((univ.filter fun H => AdmD (3 * n / 25) k0 X D Y t H ∧ NF H).filter fun H => inn H Th = S).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hmap
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) * (36 * (n : ℝ)) ^ Thᶜ.card *
        (2 : ℝ) ^ (μ * Thᶜ.card - 147 / 10000 * n * (X ∪ D).card) := ⟨_, rfl⟩
  rw [h2, ← hR]
  refine (sum_le_card_nsmul _ _ R fun S _ => ?_).trans (le_of_eq ?_)
  · rw [filter_filter, hR]; exact h9 n hn k0 X D Y Th t S μ hTh hDX hDY hr hk hμ
  · rw [card_powerset, nsmul_eq_mul]; push_cast; rfl

end
end QGCD
#print axioms QGCD.nineD
#print axioms QGCD.nineD_total
