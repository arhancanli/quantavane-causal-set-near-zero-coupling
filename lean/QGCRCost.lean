import QGCWComb

/-! # Costs add (paper, Lemma "costs add"), without missing pairs

`add_cost`: restrictions on disjoint blocks of pairs multiply. Rows with few edges: `small_lin` (file QGCREnt) gives the block bound; pairs without a
common neighbour: `pair_cost`, blocks of two pairs, 3 of 4 choices, `3 <= 2^(2 - 83/200)`. -/

namespace QGCR
open Finset
noncomputable section
variable {α ι τ : Type*} [DecidableEq α] [DecidableEq ι] [DecidableEq τ]

theorem add_cost (B : ι → Finset α) (Q : ι → Finset (Finset α)) (c : ι → ℝ) (I : Finset ι) : ∀ C : Finset α, (∀ i ∈ I, B i ⊆ C) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) → (∀ i ∈ I, ((Q i).card : ℝ) ≤ (2 : ℝ) ^ (((B i).card : ℝ) - c i)) →
    ((C.powerset.filter fun R => ∀ i ∈ I, R ∩ B i ∈ Q i).card : ℝ) ≤ (2 : ℝ) ^ ((C.card : ℝ) - ∑ i ∈ I, c i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro C _ _ _
    simp only [notMem_empty, false_imp_iff, implies_true, filter_true, sum_empty, sub_zero, card_powerset, Real.rpow_natCast]
    push_cast; exact le_rfl
  | insert i I hi ih =>
    intro C h1 h2 h3
    have hiC := h1 i (mem_insert_self i I)
    have g := ih (C \ B i) (fun j hj => fun p hp => Finset.mem_sdiff.2 ⟨h1 j (mem_insert_of_mem hj) hp, fun hq =>
        disjoint_left.1 (h2 j (mem_insert_of_mem hj) i (mem_insert_self i I) (fun e => hi (e ▸ hj))) hp hq⟩)
      (fun j hj k hk => h2 j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)) (fun j hj => h3 j (mem_insert_of_mem hj))
    have h4 : (C.powerset.filter fun R => ∀ j ∈ insert i I, R ∩ B j ∈ Q j).card ≤
        (Q i ×ˢ ((C \ B i).powerset.filter fun R => ∀ j ∈ I, R ∩ B j ∈ Q j)).card := by
      refine card_le_card_of_injOn (fun R => (R ∩ B i, R \ B i)) ?_ ?_
      · intro R hR
        obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 hR)
        refine mem_coe.2 (mem_product.2 ⟨a2 i (mem_insert_self i I), mem_filter.2 ⟨mem_powerset.2
          (sdiff_subset_sdiff (mem_powerset.1 a1) le_rfl), fun j hj => ?_⟩⟩)
        have hd := h2 j (mem_insert_of_mem hj) i (mem_insert_self i I) (fun e => hi (e ▸ hj))
        have e1 : R \ B i ∩ B j = R ∩ B j := by
          ext p; simp only [mem_inter, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun k => disjoint_left.1 hd h.2 k⟩, h.2⟩⟩
        dsimp only; rw [e1]; exact a2 j (mem_insert_of_mem hj)
      · intro R _ R' _ e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [← sdiff_union_inter R (B i), ← sdiff_union_inter R' (B i), e1, e2]
    rw [card_product] at h4
    have h5 : ((C \ B i).card : ℝ) = C.card - (B i).card := by
      have := card_sdiff_add_card_eq_card hiC
      rw [← this]; push_cast; ring
    calc _ ≤ ((Q i).card : ℝ) * ((C \ B i).powerset.filter fun R => ∀ j ∈ I, R ∩ B j ∈ Q j).card := by exact_mod_cast h4
      _ ≤ (2 : ℝ) ^ (((B i).card : ℝ) - c i) * (2 : ℝ) ^ (((C \ B i).card : ℝ) - ∑ j ∈ I, c j) :=
          mul_le_mul (h3 i (mem_insert_self i I)) g (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add two_pos, h5, sum_insert hi]; congr 1; ring

theorem three_le : (3 : ℝ) ≤ (2 : ℝ) ^ (2 - 83 / 200 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (show (200 : ℕ) ≠ 0 by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 - 83 / 200 : ℝ)) 200, ← Real.rpow_mul two_pos.le,
    show ((2 - 83 / 200 : ℝ) * ((200 : ℕ) : ℝ)) = ((317 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast (Nat.le_of_ble_eq_true rfl : 3 ^ 200 ≤ 2 ^ 317)

/-- No `t ∈ T` with both `f t` and `g t` in `R`: cost `0.415 |T|`. -/
theorem pair_cost {C : Finset α} {T : Finset τ} {f g : τ → α} (hf : ∀ t ∈ T, f t ∈ C) (hg : ∀ t ∈ T, g t ∈ C)
    (h1 : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → f s ≠ f t ∧ g s ≠ g t) (h2 : ∀ s ∈ T, ∀ t ∈ T, f s ≠ g t) :
    ((C.powerset.filter fun R => ∀ t ∈ T, ¬ (f t ∈ R ∧ g t ∈ R)).card : ℝ) ≤ (2 : ℝ) ^ ((C.card : ℝ) - 83 / 200 * T.card) := by
  have h := add_cost (fun t => ({f t, g t} : Finset α)) (fun t => (({f t, g t} : Finset α).powerset).erase {f t, g t}) (fun _ => 83 / 200) T C
    (fun t ht p hp => by
      rcases mem_insert.1 hp with rfl | hp
      · exact hf t ht
      · rw [mem_singleton.1 hp]; exact hg t ht)
    (fun s hs t ht hst => by
      have a1 := h1 s hs t ht hst; have a2 := h2 s hs t ht; have a3 := h2 t ht s hs
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
      exact ⟨⟨a1.1, a2⟩, a3.symm, a1.2⟩)
    (fun t ht => by
      rw [card_erase_of_mem (mem_powerset_self _), card_powerset, card_pair (h2 t ht t ht)]
      norm_num
      exact three_le.trans (le_of_eq (by norm_num)))
  rw [sum_const, nsmul_eq_mul, mul_comm] at h
  refine le_trans (Nat.cast_le.2 (card_le_card fun R hR => ?_)) h
  obtain ⟨a1, a2⟩ := mem_filter.1 hR
  refine mem_filter.2 ⟨a1, fun t ht => mem_erase.2 ⟨fun e => a2 t ht ?_, mem_powerset.2 inter_subset_right⟩⟩
  have b1 : f t ∈ R ∩ {f t, g t} := by rw [e]; simp
  have b2 : g t ∈ R ∩ {f t, g t} := by rw [e]; simp
  exact ⟨(mem_inter.1 b1).1, (mem_inter.1 b2).1⟩

end
end QGCR
#print axioms QGCR.add_cost
#print axioms QGCR.pair_cost
