import QGCWComb

/-! # Lemma 9, quasi-random case: the number of diagrams over a fixed quasi-random base

`Th`: the typical elements, `Thᶜ`: the `k` exposed ones, `A` (`X ∪ D`): those with a reason. Every element of `Thᶜ` has at
most `2^μ σ` rows; at least a third of `A` has fewer by the factor `2^{-(d-k)}`. -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def Big (t : V → ℤ) (Th : Finset V) (d k : ℕ) (i : ℤ) : Prop :=
  d ≤ (Lv t Th (i - 3)).card + k ∨ d ≤ (Lv t Th (i + 3)).card + k

def Gam (t : V → ℤ) (Th : Finset V) (d k : ℕ) (i : ℤ) (ρ ρ' : Finset V × Finset V) : Prop :=
  d ≤ (ρ.1 ∪ ρ.2).card + k ∧ (∀ w ∈ ρ.1 ∪ ρ.2, w ∈ Th ∧ Odd (t w - i)) ∧ ∀ w ∈ ρ.1 ∪ ρ.2, ¬ StdR t i ρ' w

/-- Families of rows with given levels `i`, low set `L`, partners `y`. -/
def FamP (t : V → ℤ) (Th : Finset V) (m d k : ℕ) (A : Finset V) (i : V → ℤ) (L : Finset V) (y : V → V)
    (r : V → Finset V × Finset V) : Prop :=
  (∀ v ∈ Th, r v = (∅, ∅)) ∧ (∀ v, v ∉ Th → r v ∈ rows t Th (i v) (8 * m) ∅) ∧
  (∀ x ∈ L, (r x).1.card ≤ d ∧ (r x).2.card ≤ d) ∧
  ∀ x ∈ A, x ∉ L → ¬ Big t Th d k (i x) → y x ≠ x ∧ Gam t Th d k (i x) (r (y x)) (r x)

/-- The side of `Th` opposite to level `i`. -/
def side (t : V → ℤ) (Th : Finset V) (i : ℤ) : Finset V := Th.filter fun w => Odd (t w - i)

theorem side_gain {t : V → ℤ} {Th : Finset V} {i : ℤ} {B : Finset V} (hB : B ⊆ side t Th i) {μ : ℕ}
    (hμ : (side t Th i).card ≤ μ) : ((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B).card + B.card ≤ μ := by
  have h1 : (Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B ⊆ side t Th i \ B := by
    refine sdiff_subset_sdiff (fun w hw => ?_) subset_rfl
    rw [mem_union, mem_Lv, mem_Lv] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_filter.2 ⟨h1, ⟨0, by omega⟩⟩
    · exact mem_filter.2 ⟨h1, ⟨-1, by omega⟩⟩
  have h2 := card_le_card h1
  have h3 := card_sdiff_add_card_eq_card hB
  omega

theorem two_gain {a e μ : ℕ} (h : a + e ≤ μ) : (2 : ℝ) ^ a ≤ 2 ^ μ * (1 / 2) ^ e := by
  have h1 : (2 : ℝ) ^ (a + e) ≤ 2 ^ μ := pow_le_pow_right₀ (by norm_num) h
  have h2 : (2 : ℝ) ^ a = 2 ^ (a + e) * (1 / 2) ^ e := by
    rw [pow_add, mul_assoc, ← mul_pow]; norm_num
  rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem rows_family {t : V → ℤ} {Th : Finset V} {m d k μ : ℕ} {A L : Finset V} {i : V → ℤ} {y : V → V}
    (hA : A ⊆ Thᶜ) (hL : L ⊆ A) (hμ : ∀ i, (side t Th i).card ≤ μ) {σ : ℝ}
    {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (hσ : (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2 ≤ σ)
    (hlow : ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) ^ 2 ≤ 2 ^ μ * σ * (1 / 2) ^ (d - k)) :
    ((univ.filter (FamP t Th m d k A i L y)).card : ℝ) ≤
      (2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - k)) ^ ((A.card + 2) / 3) := by
  have hσ0 : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2).trans hσ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 / 2) ^ (d - k) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨b0, hb0⟩ : ∃ b0 : ℝ, b0 = 2 ^ μ * σ := ⟨_, rfl⟩
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  rw [← hθ, ← hb0] at hlow ⊢
  rcases (univ.filter (FamP t Th m d k A i L y)).eq_empty_or_nonempty with he | ⟨r1, hr1⟩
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
  have hcard := seq_count (univ.filter (FamP t Th m d k A i L y)) I
    (fun j => if j ∈ Th then {(∅, ∅)} else if j ∈ L then
      (Th.powerset.filter fun B => B.card ≤ d) ×ˢ (Th.powerset.filter fun B => B.card ≤ d) else rows t Th (i j) (8 * m) ∅)
    (fun r j => if True then
      (if d ≤ ((r (y j)).1 ∪ (r (y j)).2).card + k ∧ (r (y j)).1 ∪ (r (y j)).2 ⊆ side t Th (i j) ∧ j ∈ I
        then rows t Th (i j) (8 * m) ((r (y j)).1 ∪ (r (y j)).2) else ∅) else ∅)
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

end
end QGCW
#print axioms QGCW.rows_family
