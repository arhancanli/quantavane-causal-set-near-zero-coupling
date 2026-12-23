import QGCFEv1
import QGCFEv2

/-! # Counting for Lemma 3 (exceptional diagrams), parts (iii), (iv)

`R` runs over the subsets of `cross σ A` (all pairs between the two sides, directed upwards).
`BadP`: many disjoint pairs in `S` without a common neighbour in `O`; `BadL`: many elements of `S` with at most
`|O| / 4` neighbours in `O`. Both events have at most `evB K` members. -/

namespace QGCW
open Finset Filter QGCF
open scoped Classical
noncomputable section

/-- `R` contains none of the pairs `{a j, b j}`. -/
def NoPair {ι α : Type*} (a b : ι → α) (J : Finset ι) (R : Finset α) : Prop := ∀ j ∈ J, ¬ (a j ∈ R ∧ b j ∈ R)

/-- Subsets that contain none of `|J|` disjoint pairs: at most `2 ^ |C| (3/4) ^ |J|`. -/
theorem pair_count {ι α : Type*} [DecidableEq ι] [DecidableEq α] (a b : ι → α) (J : Finset ι) :
    ∀ C : Finset α, (∀ j ∈ J, a j ∈ C ∧ b j ∈ C ∧ a j ≠ b j) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ b j) →
    (C.powerset.filter (NoPair a b J)).card * 4 ^ J.card ≤ 2 ^ C.card * 3 ^ J.card := by
  induction J using Finset.induction_on with
  | empty =>
    intro C _ _
    rw [card_empty, pow_zero, pow_zero, mul_one, mul_one, ← card_powerset]
    exact card_le_card (filter_subset _ _)
  | insert j J hj ih =>
    intro C h1 h2
    obtain ⟨ha, hb, hab⟩ := h1 j (mem_insert_self _ _)
    obtain ⟨P, hP⟩ : ∃ P : Finset α, P = {a j, b j} := ⟨_, rfl⟩
    have hPC : P ⊆ C := by
      rw [hP]; exact insert_subset ha (singleton_subset_iff.2 hb)
    have hPc : P.card = 2 := by rw [hP]; exact card_pair hab
    have hC : (C \ P).card + 2 = C.card := by
      have := card_sdiff_add_card_eq_card hPC; omega
    have key := ih (C \ P) (fun i hi => by
        obtain ⟨k1, k2, k3⟩ := h1 i (mem_insert_of_mem hi)
        have hij : j ≠ i := fun e => hj (e ▸ hi)
        obtain ⟨m1, m2, m3⟩ := h2 j (mem_insert_self _ _) i (mem_insert_of_mem hi) hij
        obtain ⟨l1, l2, l3⟩ := h2 i (mem_insert_of_mem hi) j (mem_insert_self _ _) hij.symm
        refine ⟨mem_sdiff.2 ⟨k1, ?_⟩, mem_sdiff.2 ⟨k2, ?_⟩, k3⟩
        · rw [hP, mem_insert, mem_singleton, not_or]; exact ⟨l1, l2⟩
        · rw [hP, mem_insert, mem_singleton, not_or]; exact ⟨fun e => m2 e.symm, l3⟩)
      (fun i hi k hk => h2 i (mem_insert_of_mem hi) k (mem_insert_of_mem hk))
    have hinj : (C.powerset.filter (NoPair a b (insert j J))).card ≤
        (((C \ P).powerset.filter (NoPair a b J)) ×ˢ (P.powerset.erase P)).card := by
      refine card_le_card_of_injOn (fun R => (R \ P, R ∩ P)) (fun R hR => ?_) (fun R _ R' _ e => ?_)
      · obtain ⟨r1, r2⟩ := mem_filter.1 (mem_coe.1 hR)
        refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 r1) le_rfl),
          fun i hi hc => r2 i (mem_insert_of_mem hi) ⟨(mem_sdiff.1 hc.1).1, (mem_sdiff.1 hc.2).1⟩⟩,
          mem_erase.2 ⟨fun e => ?_, mem_powerset.2 inter_subset_right⟩⟩)
        have e' : P ⊆ R := inter_eq_right.1 e
        exact r2 j (mem_insert_self _ _) ⟨e' (by rw [hP]; simp), e' (by rw [hP]; simp)⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [← sdiff_union_inter R P, ← sdiff_union_inter R' P, e1, e2]
    rw [card_product, card_erase_of_mem (mem_powerset_self P), card_powerset, hPc] at hinj
    rw [card_insert_of_notMem hj, pow_succ, pow_succ, ← hC, pow_add]
    calc _ ≤ _ := Nat.mul_le_mul_right _ hinj
      _ = (((C \ P).powerset.filter (NoPair a b J)).card * 4 ^ J.card) * 12 := by
        norm_num; ring
      _ ≤ (2 ^ (C \ P).card * 3 ^ J.card) * 12 := Nat.mul_le_mul_right _ key
      _ = _ := by ring

theorem three_four (N : ℕ) : (3 / 4 : ℝ) ^ N ≤ 2 ^ (-((N : ℝ) / 4)) := by
  have h : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h1 : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    by_contra hc
    have h2 := pow_lt_pow_left₀ (not_le.1 hc) (by positivity) (n := 4) (by norm_num)
    rw [h1] at h2; norm_num at h2
  calc (3 / 4 : ℝ) ^ N ≤ ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ N := pow_le_pow_left₀ (by norm_num) h N
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring

variable {n : ℕ}

/-- The pair `{u, w}`, directed upwards. -/
def ed (σ : Equiv.Perm (Fin n)) (u w : Fin n) : Fin n × Fin n := if σ u < σ w then (u, w) else (w, u)

/-- `S` and `O` lie on different sides. -/
def Opp (A S O : Finset (Fin n)) : Prop := ∀ u ∈ S, ∀ w ∈ O, ¬ (u ∈ A ↔ w ∈ A)

theorem ed_mem {σ : Equiv.Perm (Fin n)} {A S O : Finset (Fin n)} (h : Opp A S O) {u w : Fin n} (hu : u ∈ S)
    (hw : w ∈ O) : ed σ u w ∈ cross σ A := by
  have h1 := h u hu w hw
  have h2 : u ≠ w := fun e => h1 (by rw [e])
  unfold ed
  split_ifs with h3
  · exact mem_cross.2 ⟨h3, h1⟩
  · exact mem_cross.2 ⟨lt_of_le_of_ne (not_lt.1 h3) (fun e => h2 (σ.injective e).symm), fun k => h1 k.symm⟩

theorem ed_inj {σ : Equiv.Perm (Fin n)} {A S O : Finset (Fin n)} (h : Opp A S O) {u w u' w' : Fin n} (hu : u ∈ S)
    (hw : w ∈ O) (hu' : u' ∈ S) (hw' : w' ∈ O) (e : ed σ u w = ed σ u' w') : u = u' ∧ w = w' := by
  unfold ed at e
  split_ifs at e with h1 h2 h2 <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e
  · exact ⟨e1, e2⟩
  · exact absurd Iff.rfl (h u hu u (by rw [e1]; exact hw'))
  · exact absurd Iff.rfl (h w (by rw [e1]; exact hu') w hw)
  · exact ⟨e2, e1⟩

/-- At least `L` disjoint pairs `{u, g u}` in `S` without a common neighbour in `O`. -/
def BadP (σ : Equiv.Perm (Fin n)) (S O : Finset (Fin n)) (L : ℕ) (R : Rel n) : Prop :=
  ∃ (Ys : Finset (Fin n)) (g : Fin n → Fin n), L ≤ Ys.card ∧ (Ys ⊆ S ∧ (∀ u ∈ Ys, g u ∈ S ∧ g u ∉ Ys) ∧
    Set.InjOn g (Ys : Set (Fin n))) ∧ ∀ u ∈ Ys, ∀ w ∈ O, ¬ (ed σ u w ∈ R ∧ ed σ (g u) w ∈ R)

/-- At least `L` elements of `S` with at most `|O| / 4` neighbours in `O`. -/
def BadL (σ : Equiv.Perm (Fin n)) (S O : Finset (Fin n)) (L : ℕ) (R : Rel n) : Prop :=
  ∃ Ys : Finset (Fin n), L ≤ Ys.card ∧ Ys ⊆ S ∧ ∀ u ∈ Ys, 4 * (O.filter fun w => ed σ u w ∈ R).card ≤ O.card

theorem badP_fixed {σ : Equiv.Perm (Fin n)} {A S O : Finset (Fin n)} (h : Opp A S O) {Ys : Finset (Fin n)}
    {g : Fin n → Fin n} (h1 : Ys ⊆ S) (h2 : ∀ u ∈ Ys, g u ∈ S ∧ g u ∉ Ys) (h3 : Set.InjOn g (Ys : Set (Fin n))) :
    (((cross σ A).powerset.filter (NoPair (fun e : Fin n × Fin n => ed σ e.1 e.2) (fun e => ed σ (g e.1) e.2)
      (Ys ×ˢ O))).card : ℝ) ≤ 2 ^ (((cross σ A).card : ℝ) - Ys.card * O.card / 4) := by
  have k := pair_count (fun e : Fin n × Fin n => ed σ e.1 e.2) (fun e => ed σ (g e.1) e.2) (Ys ×ˢ O) (cross σ A)
    (by
      rintro ⟨u, w⟩ hj
      obtain ⟨hu, hw⟩ := mem_product.1 hj
      refine ⟨ed_mem h (h1 hu) hw, ed_mem h (h2 u hu).1 hw, fun e => (h2 u hu).2 ?_⟩
      have := (ed_inj h (h1 hu) hw (h2 u hu).1 hw e).1
      rw [← this]; exact hu)
    (by
      rintro ⟨u, w⟩ hi ⟨u', w'⟩ hj hne
      obtain ⟨hu, hw⟩ := mem_product.1 hi
      obtain ⟨hu', hw'⟩ := mem_product.1 hj
      refine ⟨fun e => hne ?_, fun e => (h2 u' hu').2 ?_, fun e => hne ?_⟩
      · obtain ⟨e1, e2⟩ := ed_inj h (h1 hu) hw (h1 hu') hw' e
        exact Prod.ext e1 e2
      · have := (ed_inj h (h1 hu) hw (h2 u' hu').1 hw' e).1
        rw [← this]; exact hu
      · obtain ⟨e1, e2⟩ := ed_inj h (h2 u hu).1 hw (h2 u' hu').1 hw' e
        exact Prod.ext (h3 (mem_coe.2 hu) (mem_coe.2 hu') e1) e2)
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = ((cross σ A).powerset.filter (NoPair (fun e : Fin n × Fin n => ed σ e.1 e.2)
    (fun e => ed σ (g e.1) e.2) (Ys ×ˢ O))).card := ⟨_, rfl⟩
  rw [← hF] at k ⊢
  have k4 : (F : ℝ) * 4 ^ (Ys ×ˢ O).card ≤ 2 ^ (cross σ A).card * 3 ^ (Ys ×ˢ O).card := by exact_mod_cast k
  have k5 : (F : ℝ) ≤ 2 ^ (cross σ A).card * (3 / 4) ^ (Ys ×ˢ O).card := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]; exact k4
  refine k5.trans ((mul_le_mul_of_nonneg_left (three_four _) (by positivity)).trans (le_of_eq ?_))
  rw [← Real.rpow_natCast 2 (cross σ A).card, ← Real.rpow_add two_pos, card_product]
  congr 1; push_cast; ring

/-- All elements of `Ys` have at most `|O| / 4` neighbours in `O`. -/
def FewN (σ : Equiv.Perm (Fin n)) (Ys O : Finset (Fin n)) (R : Rel n) : Prop :=
  ∀ u ∈ Ys, 4 * (O.filter fun w => ed σ u w ∈ R).card ≤ O.card

theorem badL_fixed {σ : Equiv.Perm (Fin n)} {A S O : Finset (Fin n)} (h : Opp A S O) {Ys : Finset (Fin n)}
    (h1 : Ys ⊆ S) :
    (((cross σ A).powerset.filter (FewN σ Ys O)).card : ℝ) ≤
      2 ^ (((cross σ A).card : ℝ) - 3 / 16 * (Ys.card * O.card)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Rel n, Q = (Ys ×ˢ O).image fun e => ed σ e.1 e.2 := ⟨_, rfl⟩
  have q1 : Q ⊆ cross σ A := by
    rw [hQ]; intro e he
    obtain ⟨⟨u, w⟩, hj, rfl⟩ := mem_image.1 he
    exact ed_mem h (h1 (mem_product.1 hj).1) (mem_product.1 hj).2
  have q2 : Q.card = Ys.card * O.card := by
    rw [hQ, card_image_of_injOn, card_product]
    rintro ⟨u, w⟩ hi ⟨u', w'⟩ hj e
    obtain ⟨hu, hw⟩ := mem_product.1 (mem_coe.1 hi)
    obtain ⟨hu', hw'⟩ := mem_product.1 (mem_coe.1 hj)
    obtain ⟨e1, e2⟩ := ed_inj h (h1 hu) hw (h1 hu') hw' e
    exact Prod.ext e1 e2
  have q3 := tail_count (cross σ A) Q q1
  rw [q2] at q3; push_cast at q3
  refine (card_mono_real fun R hR => ?_).trans q3
  obtain ⟨r1, r2⟩ := mem_filter.1 hR
  refine mem_filter.2 ⟨r1, ?_⟩
  have s1 : R ∩ Q ⊆ Ys.biUnion fun u => (O.filter fun w => ed σ u w ∈ R).image (ed σ u) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_inter.1 he
    rw [hQ] at he2
    obtain ⟨⟨u, w⟩, hj, rfl⟩ := mem_image.1 he2
    obtain ⟨hu, hw⟩ := mem_product.1 hj
    exact mem_biUnion.2 ⟨u, hu, mem_image.2 ⟨w, mem_filter.2 ⟨hw, he1⟩, rfl⟩⟩
  have s2 : (R ∩ Q).card ≤ ∑ u ∈ Ys, (O.filter fun w => ed σ u w ∈ R).card :=
    (card_le_card s1).trans (card_biUnion_le.trans (sum_le_sum fun u _ => card_image_le))
  have s3 : ∑ u ∈ Ys, 4 * (O.filter fun w => ed σ u w ∈ R).card ≤ ∑ _u ∈ Ys, O.card := sum_le_sum fun u hu => r2 u hu
  rw [← mul_sum, sum_const, smul_eq_mul] at s3
  omega

theorem index_card (n : ℕ) : ((univ : Finset (Finset (Fin n) × (Fin n → Fin n))).card : ℝ) ≤ 2 ^ n * ((n : ℝ) ^ n * 2) := by
  rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have : (0 : ℝ) ≤ 2 ^ n * (n : ℝ) ^ n := by positivity
  linarith

theorem gain3 {K : ℕ} (hK : 1 ≤ K) {L y o : ℕ} (hO : (n : ℝ) ≤ 3 * o) (hL : be K * n ≤ L) (hy : L ≤ y) :
    be K / 3 * (n : ℝ) ^ 2 ≤ y * o := by
  have h1 : be K * n ≤ (y : ℝ) := hL.trans (by exact_mod_cast hy)
  have h2 : (n : ℝ) / 3 ≤ o := by linarith
  have h3 := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
  linarith

/-- The event for one choice of the pairs. -/
def EvP (σ : Equiv.Perm (Fin n)) (S O : Finset (Fin n)) (L : ℕ) (q : Finset (Fin n) × (Fin n → Fin n)) (R : Rel n) :
    Prop := (L ≤ q.1.card ∧ q.1 ⊆ S ∧ (∀ u ∈ q.1, q.2 u ∈ S ∧ q.2 u ∉ q.1) ∧ Set.InjOn q.2 (q.1 : Set (Fin n))) ∧
  NoPair (fun e : Fin n × Fin n => ed σ e.1 e.2) (fun e => ed σ (q.2 e.1) e.2) (q.1 ×ˢ O) R

/-- The event for one choice of the elements. -/
def EvL (σ : Equiv.Perm (Fin n)) (S O : Finset (Fin n)) (L : ℕ) (q : Finset (Fin n) × (Fin n → Fin n)) (R : Rel n) :
    Prop := (L ≤ q.1.card ∧ q.1 ⊆ S) ∧ FewN σ q.1 O R

theorem badP_count {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop, ∀ (σ : Equiv.Perm (Fin n)) (A S O : Finset (Fin n))
    (L : ℕ), Opp A S O → (n : ℝ) ≤ 3 * O.card → be K * n ≤ L →
    (((cross σ A).powerset.filter (BadP σ S O L)).card : ℝ) ≤ evB K (cross σ A) := by
  filter_upwards [ev2_arith hK] with n hn σ A S O L hO hO5 hL
  have hM : (0 : ℝ) ≤ (2 : ℝ) ^ (((cross σ A).card : ℝ) - be K / 20 * (n : ℝ) ^ 2) := by positivity
  have h1 := union_bound (univ : Finset (Finset (Fin n) × (Fin n → Fin n))) (cross σ A).powerset (EvP σ S O L)
    ((2 : ℝ) ^ (((cross σ A).card : ℝ) - be K / 20 * (n : ℝ) ^ 2)) (fun q _ => by
    by_cases hq : L ≤ q.1.card ∧ q.1 ⊆ S ∧ (∀ u ∈ q.1, q.2 u ∈ S ∧ q.2 u ∉ q.1) ∧ Set.InjOn q.2 (q.1 : Set (Fin n))
    · refine (card_mono_real fun R hR => ?_).trans ((badP_fixed (σ := σ) hO hq.2.1 hq.2.2.1 hq.2.2.2).trans ?_)
      · obtain ⟨r1, r2⟩ := mem_filter.1 hR
        exact mem_filter.2 ⟨r1, r2.2⟩
      · refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have := gain3 hK hO5 hL hq.1
        have h0 : 0 ≤ be K * (n : ℝ) ^ 2 := mul_nonneg (be_pos hK).le (sq_nonneg _)
        linarith
    · rw [filter_eq_empty_iff.2 fun E _ h => hq h.1, card_empty, Nat.cast_zero]
      exact hM)
  refine le_trans (card_mono_real fun R hR => ?_) (h1.trans ((mul_le_mul_of_nonneg_right (index_card n) hM).trans (hn _)))
  obtain ⟨r1, Ys, g, r2, r3, r4⟩ := mem_filter.1 hR
  exact mem_filter.2 ⟨r1, (Ys, g), mem_univ _, ⟨r2, r3⟩, fun j hj =>
    r4 j.1 (mem_product.1 hj).1 j.2 (mem_product.1 hj).2⟩

theorem badL_count {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n : ℕ in atTop, ∀ (σ : Equiv.Perm (Fin n)) (A S O : Finset (Fin n))
    (L : ℕ), Opp A S O → (n : ℝ) ≤ 3 * O.card → be K * n ≤ L →
    (((cross σ A).powerset.filter (BadL σ S O L)).card : ℝ) ≤ evB K (cross σ A) := by
  filter_upwards [ev2_arith hK] with n hn σ A S O L hO hO5 hL
  have hM : (0 : ℝ) ≤ (2 : ℝ) ^ (((cross σ A).card : ℝ) - be K / 20 * (n : ℝ) ^ 2) := by positivity
  have h1 := union_bound (univ : Finset (Finset (Fin n) × (Fin n → Fin n))) (cross σ A).powerset (EvL σ S O L)
    ((2 : ℝ) ^ (((cross σ A).card : ℝ) - be K / 20 * (n : ℝ) ^ 2)) (fun q _ => by
    by_cases hq : L ≤ q.1.card ∧ q.1 ⊆ S
    · refine (card_mono_real fun R hR => ?_).trans ((badL_fixed (σ := σ) hO hq.2).trans ?_)
      · obtain ⟨r1, r2⟩ := mem_filter.1 hR
        exact mem_filter.2 ⟨r1, r2.2⟩
      · refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have := gain3 hK hO5 hL hq.1
        have h0 : 0 ≤ be K * (n : ℝ) ^ 2 := mul_nonneg (be_pos hK).le (sq_nonneg _)
        linarith
    · rw [filter_eq_empty_iff.2 fun E _ h => hq h.1, card_empty, Nat.cast_zero]
      exact hM)
  refine le_trans (card_mono_real fun R hR => ?_) (h1.trans ((mul_le_mul_of_nonneg_right (index_card n) hM).trans (hn _)))
  obtain ⟨r1, Ys, r2, r3, r4⟩ := mem_filter.1 hR
  exact mem_filter.2 ⟨r1, (Ys, id), mem_univ _, ⟨r2, r3⟩, r4⟩

end
end QGCW
#print axioms QGCW.badP_count
#print axioms QGCW.badL_count
