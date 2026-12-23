import QGCKBlk

/-! # Lemma G of the paper: blocks with arbitrary phases

Every block function has modulus at most 1 and is 1 unless at most 16 free pairs of the block are present. No smallness of `f - 1`.
A block with at most 64 free pairs is estimated by absolute values, in a larger block sparse sets are rare. Factor `gG = 1.0009` per block. -/

namespace QGCE
open Finset QGCW
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

def BlkU (F : Finset α) (f : Finset α → ℂ) : Prop := Blk F 16 2 f ∧ ∀ S ⊆ F, ‖f S‖ ≤ 1

theorem BlkU.shift {F F2 C : Finset α} {f : Finset α → ℂ} (hC : C ⊆ F) (h2 : F2 ⊆ F) (h : BlkU F f) : BlkU F2 (fun S => f (C ∪ S)) :=
  ⟨h.1.shift hC h2, fun S hS => h.2 _ (union_subset hC (hS.trans h2))⟩

def gG : ℝ := 1 + 9 / 10 ^ 4
theorem gG_pos : 0 < gG := by unfold gG; norm_num
theorem gG_one : 1 ≤ gG := by unfold gG; norm_num

theorem few_free {q : ℝ} (h : 2 * (1 - 12501 / 10 ^ 9) ≤ q) (h2 : q ≤ 2) {t : ℕ} (ht : t ≤ 64) : (2 : ℝ) ^ t ≤ gG * q ^ t := by
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) h
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht
  have h1 : (2 : ℝ) ^ 64 ≤ gG * q ^ 64 := by
    have a1 : (2 * (1 - 12501 / 10 ^ 9) : ℝ) ^ 64 ≤ q ^ 64 := pow_le_pow_left₀ (by norm_num) h 64
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a1 gG_pos.le)
    unfold gG; norm_num
  rw [hs, pow_add, pow_add] at h1
  have h3 : q ^ s ≤ 2 ^ s := pow_le_pow_left₀ hq.le h2 s
  have h4 : (0 : ℝ) < 2 ^ s := by positivity
  refine le_of_mul_le_mul_right (h1.trans ?_) h4
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) gG_pos.le

theorem many_free {q : ℝ} (h : 2 * (1 - 12501 / 10 ^ 9) ≤ q) {t : ℕ} (ht : 64 ≤ t) : 3 ^ 16 * (4 / 3 : ℝ) ^ t * 2 ≤ 9 / 10 ^ 4 * q ^ t := by
  have hq : (199 / 100 : ℝ) ≤ q := le_trans (by norm_num) h
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h1 : (4 / 3 : ℝ) ^ s ≤ q ^ s := pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) hq) s
  have h2 : (199 / 100 : ℝ) ^ 64 ≤ q ^ 64 := pow_le_pow_left₀ (by norm_num) hq 64
  have h3 : 3 ^ 16 * (4 / 3 : ℝ) ^ 64 * 2 ≤ 9 / 10 ^ 4 * (199 / 100 : ℝ) ^ 64 := by norm_num
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [pow_add, pow_add]
  calc _ = (3 ^ 16 * (4 / 3 : ℝ) ^ 64 * 2) * (4 / 3 : ℝ) ^ s := by ring
    _ ≤ (9 / 10 ^ 4 * q ^ 64) * q ^ s := mul_le_mul h4 h1 (by positivity) (by positivity)
    _ = _ := by ring

/-- The sum over `S` split at `B`, for a factor `g` that depends on `S ∩ B` only. -/
theorem split_at {z : ℂ} {F B : Finset α} {g : Finset α → ℂ} (hg : ∀ S ⊆ F, g S = g (S ∩ B)) (P : Finset α → ℂ) :
    ∑ S ∈ F.powerset, z ^ S.card * (g S * P S) =
      ∑ C ∈ (F ∩ B).powerset, z ^ C.card * g C * ∑ S ∈ (F \ B).powerset, z ^ S.card * P (C ∪ S) := by
  have hd : Disjoint (F ∩ B) (F \ B) := disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
  have hu : (F ∩ B) ∪ (F \ B) = F := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have := pow_split (F ∩ B) (F \ B) (fun S => z ^ S.card * (g S * P S)) hd
  rw [hu] at this
  rw [this]
  refine sum_congr rfl fun C hC => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hC' := mem_powerset.1 hC
  have hS' := mem_powerset.1 hS
  have c1 : (C ∪ S) ∩ B = C := by
    ext x; rw [mem_inter, mem_union]
    have k1 := @hC' x; have k2 := @hS' x
    rw [mem_inter] at k1; rw [mem_sdiff] at k2; tauto
  have c2 : C ∪ S ⊆ F := union_subset (hC'.trans inter_subset_left) (hS'.trans sdiff_subset)
  have c3 : g (C ∪ S) = g C := by rw [hg _ c2, c1]
  rw [card_union_of_disjoint (disjoint_of_subset_left hC' (disjoint_of_subset_right hS' hd)), pow_add, c3]; ring

/-- **Lemma G.** -/
theorem lemmaG {ι : Type*} {z : ℂ} (hz : ‖z‖ = 1) (hq : 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖) (I : Finset ι) :
    ∀ (F : Finset α) (f : ι → Finset α → ℂ), (∀ i ∈ I, BlkU F (f i)) →
      ‖∑ S ∈ F.powerset, z ^ S.card * ∏ i ∈ I, f i S‖ ≤ ‖1 + z‖ ^ F.card * gG ^ I.card := by
  have hq2 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hz]; norm_num)
  have hq0 : 0 < ‖1 + z‖ := lt_of_lt_of_le (by norm_num) hq
  induction I using Finset.induction_on with
  | empty =>
    intro F f _
    simp only [prod_empty, mul_one, card_empty, pow_zero]
    have : ∑ S ∈ F.powerset, z ^ S.card = (1 + z) ^ F.card := by rw [add_comm, ← Finset.sum_pow_mul_eq_add_pow]; simp
    rw [this, norm_pow]
  | insert i I hi ih =>
    intro F f hf
    obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
    rw [← hqd] at hq hq2 hq0 ⊢
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = gG ^ I.card := ⟨_, rfl⟩
    have hQ0 : 0 < Q := by rw [hQ]; exact pow_pos gG_pos _
    obtain ⟨⟨B, b1, b2⟩, b3⟩ := hf i (mem_insert_self _ _)
    have hI : ∀ j ∈ I, BlkU F (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    have hd : Disjoint (F ∩ B) (F \ B) := disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
    have hu : (F ∩ B) ∪ (F \ B) = F := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hc : F.card = (F ∩ B).card + (F \ B).card := by rw [← card_union_of_disjoint hd, hu]
    obtain ⟨X, hX⟩ : ∃ X, X = q ^ (F \ B).card * Q := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have inner : ∀ C ∈ (F ∩ B).powerset, ‖∑ S ∈ (F \ B).powerset, z ^ S.card * ∏ j ∈ I, f j (C ∪ S)‖ ≤ X := by
      intro C hC
      have hCF := (mem_powerset.1 hC).trans (inter_subset_left : F ∩ B ⊆ F)
      have k1 := ih (F \ B) (fun j S => f j (C ∪ S)) fun j hj => (hI j hj).shift hCF sdiff_subset
      rwa [← hqd, ← hQ, ← hX] at k1
    have hzn : ∀ m : ℕ, ‖z ^ m‖ = 1 := fun m => by rw [norm_pow, hz, one_pow]
    simp only [prod_insert hi]
    rw [card_insert_of_notMem hi, pow_succ, ← hQ]
    by_cases ht : (F ∩ B).card ≤ 64
    · rw [split_at (z := z) (g := f i) b1 fun S => ∏ j ∈ I, f j S]
      have k1 : ‖∑ C ∈ (F ∩ B).powerset, z ^ C.card * f i C * ∑ S ∈ (F \ B).powerset, z ^ S.card * ∏ j ∈ I, f j (C ∪ S)‖ ≤
          2 ^ (F ∩ B).card * X := by
        refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ X fun C hC => ?_).trans (le_of_eq ?_))
        · rw [norm_mul, norm_mul, hzn, one_mul]
          have k2 := b3 C ((mem_powerset.1 hC).trans inter_subset_left)
          exact (mul_le_mul k2 (inner C hC) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
        · rw [card_powerset, nsmul_eq_mul]; push_cast; rfl
      refine k1.trans ((mul_le_mul_of_nonneg_right (few_free hq hq2 ht) hX0).trans (le_of_eq ?_))
      rw [hX, hc, pow_add]; ring
    · have e1 : ∑ S ∈ F.powerset, z ^ S.card * (f i S * ∏ j ∈ I, f j S) = ∑ S ∈ F.powerset, z ^ S.card * ∏ j ∈ I, f j S +
          ∑ S ∈ F.powerset, z ^ S.card * ((f i S - 1) * ∏ j ∈ I, f j S) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun S _ => by ring
      have e5 := ih F f hI
      rw [← hqd, ← hQ] at e5
      have e4 : ‖∑ S ∈ F.powerset, z ^ S.card * ((f i S - 1) * ∏ j ∈ I, f j S)‖ ≤ 9 / 10 ^ 4 * (q ^ F.card * Q) := by
        rw [split_at (z := z) (g := fun S => f i S - 1) (fun S hS => by show f i S - 1 = f i (S ∩ B) - 1; rw [← b1 S hS]) fun S => ∏ j ∈ I, f j S]
        have e3 : ∀ C ∈ (F ∩ B).powerset, ‖z ^ C.card * (f i C - 1) * ∑ S ∈ (F \ B).powerset, z ^ S.card * ∏ j ∈ I, f j (C ∪ S)‖ ≤
            if C.card ≤ 16 then 2 * X else 0 := by
          intro C hC
          have hC' := mem_powerset.1 hC
          rw [norm_mul, norm_mul, hzn, one_mul]
          by_cases h1 : f i C = 1
          · rw [h1, sub_self, norm_zero, zero_mul]; split_ifs <;> positivity
          · obtain ⟨g1, g2⟩ := b2 C (hC'.trans inter_subset_left) h1
            rw [inter_eq_left.2 (hC'.trans inter_subset_right)] at g1
            rw [if_pos g1]
            exact mul_le_mul g2 (inner C hC) (norm_nonneg _) two_pos.le
        refine (norm_sum_le _ _).trans ((sum_le_sum e3).trans ?_)
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have k1 := small_sets (F ∩ B) 16 (show (0 : ℝ) < 1 / 3 by norm_num) (by norm_num)
        rw [show ((1 / 3 : ℝ)⁻¹) = 3 by norm_num, show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num] at k1
        have k2 := many_free hq (t := (F ∩ B).card) (by omega)
        calc _ ≤ (3 ^ 16 * (4 / 3 : ℝ) ^ (F ∩ B).card) * (2 * X) := mul_le_mul_of_nonneg_right k1 (by positivity)
          _ = (3 ^ 16 * (4 / 3 : ℝ) ^ (F ∩ B).card * 2) * X := by ring
          _ ≤ (9 / 10 ^ 4 * q ^ (F ∩ B).card) * X := mul_le_mul_of_nonneg_right k2 hX0
          _ = _ := by rw [hX, hc, pow_add]; ring
      rw [e1]
      refine (norm_add_le _ _).trans ((add_le_add e5 e4).trans (le_of_eq ?_))
      unfold gG; ring

end
end QGCE
#print axioms QGCE.lemmaG
