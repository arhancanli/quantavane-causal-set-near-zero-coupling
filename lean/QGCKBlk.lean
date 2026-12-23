import QGCWComb

/-! # The block lemma (Lemma 8 of the paper) by induction on the blocks -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α]

theorem pow_split {M : Type*} [AddCommMonoid M] (F1 F2 : Finset α) : ∀ (G : Finset α → M), Disjoint F1 F2 →
    ∑ S ∈ (F1 ∪ F2).powerset, G S = ∑ C ∈ F1.powerset, ∑ S ∈ F2.powerset, G (C ∪ S) := by
  induction F2 using Finset.induction_on with
  | empty => intro G _; simp
  | insert a F2 ha ih =>
    intro G hd
    have h1 : a ∉ F1 := fun h => disjoint_left.1 hd h (mem_insert_self _ _)
    have h2 : Disjoint F1 F2 := disjoint_of_subset_right (subset_insert _ _) hd
    have h3 : a ∉ F1 ∪ F2 := by rw [mem_union]; tauto
    rw [union_insert, sum_powerset_insert h3, ih _ h2, ih _ h2, ← sum_add_distrib]
    refine sum_congr rfl fun C _ => ?_
    rw [sum_powerset_insert ha]
    simp only [union_insert]

/-- `f` depends on `S ∩ B` only, is near `1`, and is `1` unless `S ∩ B` has at most `R` elements. -/
def Blk (F : Finset α) (R : ℕ) (δ : ℝ) (f : Finset α → ℂ) : Prop :=
  ∃ B : Finset α, (∀ S ⊆ F, f S = f (S ∩ B)) ∧ ∀ S ⊆ F, f S ≠ 1 → (S ∩ B).card ≤ R ∧ ‖f S - 1‖ ≤ δ

theorem Blk.shift {F F2 C : Finset α} {R : ℕ} {δ : ℝ} {f : Finset α → ℂ} (hC : C ⊆ F) (h2 : F2 ⊆ F) (h : Blk F R δ f) :
    Blk F2 R δ (fun S => f (C ∪ S)) := by
  obtain ⟨B, h1, h3⟩ := h
  refine ⟨B, fun S hS => ?_, fun S hS hn => ?_⟩
  · show f (C ∪ S) = f (C ∪ (S ∩ B))
    rw [h1 _ (union_subset hC (hS.trans h2)), h1 (C ∪ (S ∩ B)) (union_subset hC (inter_subset_left.trans (hS.trans h2)))]
    congr 1; ext x; simp only [mem_inter, mem_union]; tauto
  · obtain ⟨a, b⟩ := h3 _ (union_subset hC (hS.trans h2)) hn
    exact ⟨(card_le_card (inter_subset_inter subset_union_right subset_rfl)).trans a, b⟩

theorem abs_blk {ι : Type*} {z : ℂ} {R : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (hz : ‖z‖ ≤ 2) (hq : 3 / 2 ≤ ‖1 + z‖) (I : Finset ι) :
    ∀ (F : Finset α) (f : ι → Finset α → ℂ), (∀ i ∈ I, Blk F R δ (f i)) →
      ‖∑ S ∈ F.powerset, z ^ S.card * ∏ i ∈ I, f i S‖ ≤ ‖1 + z‖ ^ F.card * (1 + 4 ^ R * δ) ^ I.card := by
  induction I using Finset.induction_on with
  | empty =>
    intro F f _
    simp only [prod_empty, mul_one, card_empty, pow_zero]
    have : ∑ S ∈ F.powerset, z ^ S.card = (1 + z) ^ F.card := by rw [add_comm, ← Finset.sum_pow_mul_eq_add_pow]; simp
    rw [this, norm_pow]
  | insert i I hi ih =>
    intro F f hf
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 + 4 ^ R * δ) ^ I.card := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    obtain ⟨B, b1, b2⟩ := hf i (mem_insert_self _ _)
    have hI : ∀ j ∈ I, Blk F R δ (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    have hd : Disjoint (F ∩ B) (F \ B) := disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
    have hu : (F ∩ B) ∪ (F \ B) = F := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hc : F.card = (F ∩ B).card + (F \ B).card := by rw [← card_union_of_disjoint hd, hu]
    have e1 : ∑ S ∈ F.powerset, z ^ S.card * ∏ j ∈ insert i I, f j S = ∑ S ∈ F.powerset, z ^ S.card * ∏ j ∈ I, f j S +
        ∑ S ∈ F.powerset, z ^ S.card * ((f i S - 1) * ∏ j ∈ I, f j S) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun S _ => ?_
      rw [prod_insert hi]; ring
    have e2 : ∑ S ∈ F.powerset, z ^ S.card * ((f i S - 1) * ∏ j ∈ I, f j S) =
        ∑ C ∈ (F ∩ B).powerset, z ^ C.card * (f i C - 1) * ∑ S ∈ (F \ B).powerset, z ^ S.card * ∏ j ∈ I, f j (C ∪ S) := by
      have := pow_split (F ∩ B) (F \ B) (fun S => z ^ S.card * ((f i S - 1) * ∏ j ∈ I, f j S)) hd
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
      have c3 : f i (C ∪ S) = f i C := by rw [b1 _ c2, c1]
      rw [card_union_of_disjoint (disjoint_of_subset_left hC' (disjoint_of_subset_right hS' hd)), pow_add, c3]; ring
    obtain ⟨X, hX⟩ : ∃ X, X = ‖1 + z‖ ^ (F \ B).card * Q := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have e3 : ∀ C ∈ (F ∩ B).powerset, ‖z ^ C.card * (f i C - 1) * ∑ S ∈ (F \ B).powerset, z ^ S.card * ∏ j ∈ I, f j (C ∪ S)‖ ≤
        if C.card ≤ R then 2 ^ R * δ * X else 0 := by
      intro C hC
      have hC' := mem_powerset.1 hC
      have hCF := hC'.trans (inter_subset_left : F ∩ B ⊆ F)
      have k1 := ih (F \ B) (fun j S => f j (C ∪ S)) fun j hj => (hI j hj).shift hCF sdiff_subset
      rw [← hQ, ← hX] at k1
      rw [norm_mul, norm_mul, norm_pow]
      by_cases h1 : f i C = 1
      · rw [h1, sub_self, norm_zero, mul_zero, zero_mul]; split_ifs <;> positivity
      · obtain ⟨g1, g2⟩ := b2 C hCF h1
        rw [inter_eq_left.2 (hC'.trans inter_subset_right)] at g1
        rw [if_pos g1]
        have g3 : ‖z‖ ^ C.card ≤ 2 ^ R := (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ (by norm_num) g1)
        exact mul_le_mul (mul_le_mul g3 g2 (norm_nonneg _) (by positivity)) k1 (norm_nonneg _) (by positivity)
    have e4 : ‖∑ S ∈ F.powerset, z ^ S.card * ((f i S - 1) * ∏ j ∈ I, f j S)‖ ≤ 4 ^ R * δ * (‖1 + z‖ ^ F.card * Q) := by
      rw [e2]
      refine (norm_sum_le _ _).trans ((sum_le_sum e3).trans ?_)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have k1 := small_sets (F ∩ B) R (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      have k2 : ((1 / 2 : ℝ)⁻¹) = 2 := by norm_num
      have k3 : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
      rw [k2, k3] at k1
      have k4 : (3 / 2 : ℝ) ^ (F ∩ B).card ≤ ‖1 + z‖ ^ (F ∩ B).card := pow_le_pow_left₀ (by norm_num) hq _
      have k5 := k1.trans (mul_le_mul_of_nonneg_left k4 (by positivity : (0 : ℝ) ≤ 2 ^ R))
      refine (mul_le_mul_of_nonneg_right k5 (by positivity)).trans (le_of_eq ?_)
      rw [hX, hc, pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    have e5 := ih F f hI
    rw [← hQ] at e5
    rw [e1, card_insert_of_notMem hi, pow_succ, ← hQ]
    refine (norm_add_le _ _).trans ((add_le_add e5 e4).trans (le_of_eq ?_))
    ring

/-- Every element of `Δ` has a partner in `Δ` on its side with fewer than `K` common neighbours. -/
def Poor {V : Type*} [Fintype V] [DecidableEq V] (K : ℕ) (S : Finset (V × V)) (t : V → ℤ) (Δ : Finset V) : Prop :=
  ∀ x ∈ Δ, ∃ y ∈ Δ, y ≠ x ∧ Even (t y - t x) ∧ (nb S x ∩ nb S y).card < K

end
end QGCW
#print axioms QGCW.pow_split
#print axioms QGCW.abs_blk
