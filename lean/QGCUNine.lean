import QGCURow
import QGCENine

/-! # Isomorphism classes, step 4: number of the admissible diagrams fixed by `α` (`nineW` with the rows of `I` deleted) -/

namespace QGCU
open Finset QGCW QGCD QGCE
open scoped Classical
noncomputable section
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- **Count over one base.** -/
theorem nineU : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ^ 7 ≤ n → ∀ (α : Equiv.Perm (Fin n)) (k0 : ℕ) (X D Y Δ Th I : Finset (Fin n)) (t : Fin n → ℤ)
    (S : Finset (Fin n × Fin n)) (μ : ℝ), X ∪ ((Y ∪ Δ) ∪ D) ⊆ Thᶜ → α.support ⊆ Thᶜ → I ⊆ Thᶜ → Disjoint I (X ∪ ((Y ∪ Δ) ∪ D)) → (∀ v ∈ I, α v ∉ I) → Disjoint D X → Disjoint D (Y ∪ Δ) → Δ ⊆ Xᶜ → (∀ v, 0 ≤ t v ∧ t v ≤ 3) →
    (Thᶜ.card : ℝ) ≤ 69 / 10000 * n → (∀ i, ((side t Th i).card : ℝ) ≤ μ) →
    ((univ.filter fun H => ((AdmW (3 * n / 25) k0 X D Y Δ t H ∧ Inv α H) ∧ NF H) ∧ inn H Th = S).card : ℝ) ≤
      C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) * (36 * (n : ℝ)) ^ Thᶜ.card *
        (2 : ℝ) ^ (μ * Thᶜ.card - 147 / 10000 * n * (X ∪ D ∪ Δ ∪ I).card) := by
  obtain ⟨C, hC, hsm⟩ := small_diag
  refine ⟨C, hC, fun n hn α k0 X D Y Δ Th I t S μ hTh hM hIT hIU hIα hDX hDY hΔX hr hk hμ => bd _ (by positivity) fun ⟨H0, h0⟩ => ?_⟩
  obtain ⟨⟨⟨g1, -⟩, g2⟩, -⟩ := (mem_filter.1 h0).2
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  have hThX : ∀ {v}, v ∈ Th → v ∉ X := fun {v} hv hx => by
    have : v ∈ Thᶜ := hTh (mem_union_left _ hx)
    exact mem_compl.1 this hv
  have hμ1 : 48 / 100 * (n : ℝ) ≤ μ := by
    obtain ⟨-, -, -, b2, -⟩ := base_tight hn g1.diag g2 (fun v _ => hr v) (fun u v e hu hv => g1.std u v e (hThX hu) (hThX hv))
      (hk.trans (by linarith))
    have b3 : ((Pod t Th).card : ℝ) ≤ (side t Th 0).card := by exact_mod_cast Pod_side t Th
    linarith [hμ 0]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ (μ * Thᶜ.card - 147 / 10000 * n * (X ∪ D ∪ Δ ∪ I).card) := ⟨_, rfl⟩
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
      ∀ v, (q.2.1 v ≠ 0 ∧ q.2.1 v ≠ 1) ↔ v ∈ X ∪ D ∪ Δ) ∧ (∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) ∧
      Inv α H ∧ (∀ v, q.2.1 v = 5 → ¬ BigL t Th (3 * n / 25 - Thᶜ.card) (q.2.2.1 v) → q.2.2.2 v ∈ X ∪ (Y ∪ Δ)) ∧
      Fam t Th (3 * n / 25) ⌊6 / 100 * (n : ℝ)⌋₊ ⌊47 / 10000 * (n : ℝ)⌋₊ ⌊2 / 1000 * (n : ℝ)⌋₊ (3 * n / 25 - Thᶜ.card)
        q.2.1 q.2.2.1 q.2.2.2 (flR Δ q.2.2.2 (rowf H Th)) := ⟨_, rfl⟩
  have hsub : (univ.filter fun H => ((AdmW (3 * n / 25) k0 X D Y Δ t H ∧ Inv α H) ∧ NF H) ∧ inn H Th = S) ⊆ (Js ×ˢ (Ts ×ˢ (Is ×ˢ Ys))).biUnion f := by
    intro H hH
    obtain ⟨⟨⟨a1, a0⟩, a2⟩, a3⟩ := (mem_filter.1 hH).2
    obtain ⟨τ, i, y, q1, q2, q3, q4, q5, hF⟩ := adm_dataU hn a1 a2 hTh hDX hDY hΔX hr hk
    refine mem_biUnion.2 ⟨(inn H Thᶜ, (τ, (i, y))), ?_, by rw [hf]; exact mem_filter.2 ⟨mem_univ _, ⟨a3, rfl⟩, ⟨q1, q2⟩, a1.std, a0, q5, hF⟩⟩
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
    have key := fam_count (t := t) (Th := Th) (i := q.2.2.1) (y := q.2.2.2) (τ := fun v => if v ∈ I then 2 else q.2.1 v) (N := (n : ℝ)) (μ := μ) (by positivity) hT hμ hμ1 d2
      (Nat.floor_le (show 0 ≤ 6 / 100 * (n : ℝ) by positivity)) (Nat.floor_le (show 0 ≤ 47 / 10000 * (n : ℝ) by positivity))
      (Nat.floor_le (show 0 ≤ 2 / 1000 * (n : ℝ) by positivity)) hβ
    have e1 : (univ.filter fun v => (if v ∈ I then (2 : Fin 6) else q.2.1 v) ≠ 0).card = Thᶜ.card := congrArg card (by
      ext v; rw [mem_filter, mem_compl]
      by_cases hv : v ∈ I
      · rw [if_pos hv]; exact ⟨fun _ => mem_compl.1 (hIT hv), fun _ => ⟨mem_univ _, by decide⟩⟩
      · rw [if_neg hv, ← p1 v]; simp)
    have e2 : (univ.filter fun v => (if v ∈ I then (2 : Fin 6) else q.2.1 v) ≠ 0 ∧ (if v ∈ I then (2 : Fin 6) else q.2.1 v) ≠ 1).card =
        (X ∪ D ∪ Δ ∪ I).card := congrArg card (by
      ext v; rw [mem_filter, mem_union]
      by_cases hv : v ∈ I
      · rw [if_pos hv]; exact ⟨fun _ => Or.inr hv, fun _ => ⟨mem_univ _, by decide, by decide⟩⟩
      · rw [if_neg hv, p2 v]; simp [hv])
    rw [e1, e2, ← hR] at key
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun H => cutI I (flR Δ q.2.2.2 (rowf H Th))) (fun H hH => ?_) (fun H hH H' hH' e => ?_))) key
    · rw [hf] at hH
      obtain ⟨-, -, -, -, -, a5, a6⟩ := mem_filter.1 (mem_coe.1 hH)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, Fam_cut a6 a5 (hIU.mono_right ?_)⟩)
      exact union_subset_union_right subset_union_left
    · rw [hf] at hH hH'
      obtain ⟨-, ⟨a1, a2⟩, -, a3, a4, -⟩ := mem_filter.1 (mem_coe.1 hH)
      obtain ⟨-, ⟨b1, b2⟩, -, b3, b4, -⟩ := mem_filter.1 (mem_coe.1 hH')
      have at1 : ∀ v, v ∉ I → rowf H Th v = rowf H' Th v := fun v hv => by
        refine flR_at a3 b3 hThX (fun {w} hw => ⟨mem_compl.1 (hΔX hw), mem_compl.1 (hTh ?_)⟩) (y := q.2.2.2) (Δ := Δ) ?_
        · exact mem_union_right _ (mem_union_left _ (mem_union_right _ hw))
        · have := congrFun e v
          dsimp only [cutI] at this
          rwa [if_neg hv, if_neg hv] at this
      refine rowf_inj (a1.trans b1.symm) (a2.trans b2.symm) (funext fun v => ?_)
      by_cases hv : v ∈ I
      · have hvT := mem_compl.1 (hIT hv)
        rw [row_inv a4 hM hvT, row_inv b4 hM hvT]; exact at1 _ (hIα v hv)
      · exact at1 v hv
  have hsum : ((univ.filter fun H => ((AdmW (3 * n / 25) k0 X D Y Δ t H ∧ Inv α H) ∧ NF H) ∧ inn H Th = S).card : ℝ) ≤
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
theorem nineU_total : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ^ 7 ≤ n → ∀ (α : Equiv.Perm (Fin n)) (k0 : ℕ) (X D Y Δ Th I : Finset (Fin n)) (t : Fin n → ℤ) (μ : ℝ),
    X ∪ ((Y ∪ Δ) ∪ D) ⊆ Thᶜ → α.support ⊆ Thᶜ → I ⊆ Thᶜ → Disjoint I (X ∪ ((Y ∪ Δ) ∪ D)) → (∀ v ∈ I, α v ∉ I) → Disjoint D X → Disjoint D (Y ∪ Δ) → Δ ⊆ Xᶜ → (∀ v, 0 ≤ t v ∧ t v ≤ 3) →
    (Thᶜ.card : ℝ) ≤ 69 / 10000 * n → (∀ i, ((side t Th i).card : ℝ) ≤ μ) →
    ((univ.filter fun H => (AdmW (3 * n / 25) k0 X D Y Δ t H ∧ Inv α H) ∧ NF H).card : ℝ) ≤
      2 ^ (Es t Th).card * (C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) * (36 * (n : ℝ)) ^ Thᶜ.card *
        (2 : ℝ) ^ (μ * Thᶜ.card - 147 / 10000 * n * (X ∪ D ∪ Δ ∪ I).card)) := by
  obtain ⟨C, hC, h9⟩ := nineU
  refine ⟨C, hC, fun n hn α k0 X D Y Δ Th I t μ hTh hM hIT hIU hIα hDX hDY hΔX hr hk hμ => ?_⟩
  have hThX : ∀ {v}, v ∈ Th → v ∉ X := fun {v} hv hx => by
    have : v ∈ Thᶜ := hTh (mem_union_left _ hx)
    exact mem_compl.1 this hv
  have hmap : ∀ H ∈ univ.filter (fun H => (AdmW (3 * n / 25) k0 X D Y Δ t H ∧ Inv α H) ∧ NF H), inn H Th ∈ (Es t Th).powerset := fun H hH =>
    mem_powerset.2 fun ⟨a, b⟩ e => by
      obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
      exact mem_Es.2 ⟨⟨e2, e3⟩, (mem_filter.1 hH).2.1.1.std a b e1 (hThX e2) (hThX e3)⟩
  have h2 : ((univ.filter fun H => (AdmW (3 * n / 25) k0 X D Y Δ t H ∧ Inv α H) ∧ NF H).card : ℝ) =
      ∑ S ∈ (Es t Th).powerset, (((univ.filter fun H => (AdmW (3 * n / 25) k0 X D Y Δ t H ∧ Inv α H) ∧ NF H).filter fun H => inn H Th = S).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hmap
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) * (36 * (n : ℝ)) ^ Thᶜ.card *
        (2 : ℝ) ^ (μ * Thᶜ.card - 147 / 10000 * n * (X ∪ D ∪ Δ ∪ I).card) := ⟨_, rfl⟩
  rw [h2, ← hR]
  refine (sum_le_card_nsmul _ _ R fun S _ => ?_).trans (le_of_eq ?_)
  · rw [filter_filter, hR]; exact h9 n hn α k0 X D Y Δ Th I t S μ hTh hM hIT hIU hIα hDX hDY hΔX hr hk hμ
  · rw [card_powerset, nsmul_eq_mul]; push_cast; rfl

end
end QGCU
#print axioms QGCU.nineU_total
