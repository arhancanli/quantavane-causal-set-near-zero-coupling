import QGCKFac

/-! # Lemma S for all unit weights: the coefficients `hD` are bounded by `2^|Δ|`

`Wt K 2 w` holds for every family of unit weights, so `QGCKFac` applies word for word. Only `hD_norm` has to be replaced:
`hD Δ` is a Moebius inversion over the subsets of `Δ` of products of phases. -/

namespace QGCE
open Finset QGCW
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem alt_ind (U Δ : Finset V) : ∑ A ∈ Δ.powerset, (if U ⊆ A then (-1 : ℂ) ^ (Δ \ A).card else 0) = if U = Δ then 1 else 0 := by
  by_cases h : U ⊆ Δ
  · rw [← sum_filter]
    have e : ∑ A ∈ Δ.powerset.filter (fun A => U ⊆ A), (-1 : ℂ) ^ (Δ \ A).card = ∑ E ∈ (Δ \ U).powerset, (-1 : ℂ) ^ E.card := by
      refine sum_nbij' (fun A => Δ \ A) (fun E => Δ \ E) ?_ ?_ ?_ ?_ ?_
      · intro A hA; exact mem_powerset.2 (sdiff_subset_sdiff subset_rfl (mem_filter.1 hA).2)
      · intro E hE
        have h1 := mem_powerset.1 hE
        exact mem_filter.2 ⟨mem_powerset.2 sdiff_subset, fun v hv => mem_sdiff.2 ⟨h hv, fun k => (mem_sdiff.1 (h1 k)).2 hv⟩⟩
      · intro A hA; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hA).1)
      · intro E hE; exact Finset.sdiff_sdiff_eq_self ((mem_powerset.1 hE).trans sdiff_subset)
      · intro A _; rfl
    have h3 : ∑ E ∈ (Δ \ U).powerset, (-1 : ℂ) ^ E.card = if Δ \ U = ∅ then 1 else 0 := by
      have := Finset.sum_powerset_neg_one_pow_card (x := Δ \ U)
      have h4 : ((∑ m ∈ (Δ \ U).powerset, (-1 : ℤ) ^ m.card : ℤ) : ℂ) = ((if Δ \ U = ∅ then 1 else 0 : ℤ) : ℂ) := by rw [this]
      push_cast at h4; exact h4
    rw [e, h3]
    by_cases k : U = Δ
    · rw [if_pos k, if_pos (sdiff_eq_empty_iff_subset.2 (by rw [k]))]
    · rw [if_neg k, if_neg fun g => k (subset_antisymm h (sdiff_eq_empty_iff_subset.1 g))]
  · rw [sum_eq_zero fun A hA => if_neg fun k => h (k.trans (mem_powerset.1 hA)), if_neg (show ¬ U = Δ from fun k => h (by rw [k]))]

theorem hD_mob (w : ℕ → ℂ) (J : Finset (V × V)) (t : V → ℤ) (W Δ : Finset V) (S : Finset (V × V)) : hD w J t W Δ S =
    ∑ A ∈ Δ.powerset, (-1 : ℂ) ^ (Δ \ A).card * ∏ p ∈ (P2 J t W).filter (fun p => Dp J t W p ⊆ A), Fac w (J ∪ S) p := by
  have h1 : ∀ A : Finset V, ∏ p ∈ (P2 J t W).filter (fun p => Dp J t W p ⊆ A), Fac w (J ∪ S) p =
      ∑ R ∈ (P2 J t W).powerset, if R.biUnion (Dp J t W) ⊆ A then ∏ p ∈ R, (Fac w (J ∪ S) p - 1) else 0 := by
    intro A
    have h := prod_add (fun p => Fac w (J ∪ S) p - 1) (fun _ => (1 : ℂ)) ((P2 J t W).filter (fun p => Dp J t W p ⊆ A))
    simp only [sub_add_cancel, prod_const_one, mul_one] at h
    rw [h, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext R
    rw [mem_powerset, mem_filter, mem_powerset, biUnion_subset]
    exact ⟨fun k => ⟨fun p hp => (mem_filter.1 (k hp)).1, fun p hp => (mem_filter.1 (k hp)).2⟩,
      fun k p hp => mem_filter.2 ⟨k.1 hp, k.2 p hp⟩⟩
  unfold hD
  rw [sum_filter]
  simp only [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  calc _ = (if R.biUnion (Dp J t W) = Δ then (1 : ℂ) else 0) * ∏ p ∈ R, (Fac w (J ∪ S) p - 1) := by split_ifs <;> simp
    _ = _ := by rw [← alt_ind (R.biUnion (Dp J t W)) Δ, sum_mul]; exact sum_congr rfl fun A _ => by split_ifs <;> simp

theorem hD_normU {K : ℕ} {δ : ℝ} {w : ℕ → ℂ} (hw : Wt K δ w) (J : Finset (V × V)) (t : V → ℤ) (W Δ : Finset V) (S : Finset (V × V)) :
    ‖hD w J t W Δ S‖ ≤ 2 ^ Δ.card := by
  rw [hD_mob]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun A _ => ?_).trans (le_of_eq ?_))
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod, prod_eq_one fun p _ => Fac_norm hw _ p]
  · rw [card_powerset, nsmul_eq_mul, mul_one]; push_cast; rfl

end
end QGCE
#print axioms QGCE.hD_normU
