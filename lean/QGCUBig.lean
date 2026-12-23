import QGCUInv
import QGCDMain

/-! # Isomorphism classes, step 2: permutations that move more than `n/10^4` points fix few diagrams

`I`: moved points with `α I ∩ I = ∅`. An invariant diagram is known if its edges between `I` and the complement of `I ∪ α⁻¹ I` are left out. -/

namespace QGCU
open Finset QGCW QGCF QGCD Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Pairs with one end in `I` and the other end outside `I ∪ α⁻¹ I`. -/
def out (α : Equiv.Perm (Fin n)) (I : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun p => (p.1 ∈ I ∧ p.2 ∉ I ∧ α p.2 ∉ I) ∨ (p.2 ∈ I ∧ p.1 ∉ I ∧ α p.1 ∉ I)

theorem out_inj {α : Equiv.Perm (Fin n)} {I : Finset (Fin n)} (hI : ∀ v ∈ I, α v ∉ I) {H H' : Finset (Fin n × Fin n)} (h : Inv α H) (h' : Inv α H')
    (e : H \ out α I = H' \ out α I) : H = H' := by
  have key : ∀ {H H' : Finset (Fin n × Fin n)}, Inv α H → Inv α H' → H \ out α I = H' \ out α I → H ⊆ H' := by
    intro H H' h h' e ⟨a, b⟩ hab
    by_cases ho : (a, b) ∈ out α I
    · have h1 : (α a, α b) ∉ out α I := fun k => by
        have k1 := (mem_filter.1 ho).2; have k2 := (mem_filter.1 k).2
        have i1 := hI a; have i2 := hI b
        dsimp only at k1 k2; tauto
      have h2 : (α a, α b) ∈ H' \ out α I := e ▸ mem_sdiff.2 ⟨(h a b).1 hab, h1⟩
      exact (h' a b).2 (mem_sdiff.1 h2).1
    · exact (mem_sdiff.1 (e ▸ mem_sdiff.2 ⟨hab, ho⟩ : (a, b) ∈ H' \ out α I)).1
  exact Subset.antisymm (key h h' e) (key h' h e.symm)

/-- Many pairs of `cross σ A` have to be left out. -/
theorem out_cross (α : Equiv.Perm (Fin n)) (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) {s : ℕ} (h1 : s ≤ A.card)
    (h2 : s ≤ Aᶜ.card) : I.card * (s - 2 * I.card) ≤ (cross σ A ∩ out α I).card := by
  obtain ⟨I', hI'⟩ : ∃ I' : Finset (Fin n), I' = univ.filter fun w => α w ∈ I := ⟨_, rfl⟩
  have cI : I'.card ≤ I.card := by
    rw [hI']; exact card_le_card_of_injOn α (fun w hw => (mem_filter.1 (mem_coe.1 hw)).2) α.injective.injOn
  obtain ⟨op, hop⟩ : ∃ op : Fin n → Finset (Fin n), op = fun v => (if v ∈ A then Aᶜ else A) \ (I ∪ I') := ⟨_, rfl⟩
  have mop : ∀ {v w}, w ∈ op v → (¬ (v ∈ A ↔ w ∈ A)) ∧ w ∉ I ∧ α w ∉ I := by
    intro v w hw
    rw [hop] at hw
    obtain ⟨g1, g2⟩ := mem_sdiff.1 hw
    rw [mem_union, not_or, hI', mem_filter] at g2
    refine ⟨?_, g2.1, fun k => g2.2 ⟨mem_univ _, k⟩⟩
    by_cases hv : v ∈ A
    · rw [if_pos hv, mem_compl] at g1; tauto
    · rw [if_neg hv] at g1; tauto
  have h3 : I.card * (s - 2 * I.card) ≤ (I.sigma op).card := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    rw [hop]
    have a1 := le_card_sdiff (I ∪ I') (if v ∈ A then Aᶜ else A)
    have a2 := card_union_le I I'
    have a3 : s ≤ (if v ∈ A then Aᶜ else A).card := by split_ifs <;> assumption
    dsimp only; omega
  refine h3.trans (card_le_card_of_injOn (fun p => if σ p.1 < σ p.2 then (p.1, p.2) else (p.2, p.1)) (fun p hp => ?_) fun p hp q hq e => ?_)
  · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
    obtain ⟨g3, g4, g5⟩ := mop g2
    have hne : σ p.1 ≠ σ p.2 := fun k => g3 (by rw [σ.injective k])
    dsimp only
    split_ifs with hs
    · exact mem_coe.2 (mem_inter.2 ⟨mem_cross.2 ⟨hs, g3⟩, mem_filter.2 ⟨mem_univ _, Or.inl ⟨g1, g4, g5⟩⟩⟩)
    · exact mem_coe.2 (mem_inter.2 ⟨mem_cross.2 ⟨lt_of_le_of_ne (not_lt.1 hs) hne.symm, fun k => g3 k.symm⟩, mem_filter.2 ⟨mem_univ _, Or.inr ⟨g1, g4, g5⟩⟩⟩)
  · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
    obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hq)
    have g4 := (mop g2).2.1
    have g4' := (mop g2').2.1
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    dsimp only at *
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨e1, e2⟩ := e
    · subst e1 e2; rfl
    · subst e1; exact absurd g1 g4'
    · subst e1; exact absurd g1' g4
    · subst e1 e2; rfl

set_option maxHeartbeats 1000000 in
/-- **A permutation that moves more than `n/10^4` points fixes few diagrams.** -/
theorem inv_few : ∀ᶠ n : ℕ in atTop, ∀ α : Equiv.Perm (Fin n), (n : ℝ) / 10 ^ 4 < α.support.card →
    (((diags n).filter (Inv α)).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  filter_upwards [frames (x := 47 / 10 ^ 7) (e := 1 / 10 ^ 8) (by norm_num) (by norm_num), eventually_ge_atTop (10 ^ 10)] with n ⟨𝒮, 𝒳, h1, h2, h3, h4⟩ hn α hα
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have f1 : (10 : ℝ) ^ 10 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' hn0
  -- the set `I`
  obtain ⟨g, hg⟩ : ∃ g, g = n / 30000 := ⟨_, rfl⟩
  obtain ⟨I0, -, b2, b3⟩ := indep (fun v => α v) α.support.card α.support le_rfl fun v hv => Equiv.Perm.mem_support.1 hv
  have b4 : g ≤ I0.card := by
    have : n < 10 ^ 4 * α.support.card := by
      have : (n : ℝ) < 10 ^ 4 * α.support.card := by rw [div_lt_iff₀ (by norm_num)] at hα; linarith
      exact_mod_cast this
    omega
  obtain ⟨I, b5, b6⟩ := exists_subset_card_eq b4
  have hI : ∀ v ∈ I, α v ∉ I := fun v hv k => b3 v (b5 hv) (b5 k)
  have g1 : (n : ℝ) / 30000 - 1 ≤ g := by
    have : n < 30000 * (g + 1) := by omega
    have : (n : ℝ) < 30000 * (g + 1) := by exact_mod_cast this
    linarith
  -- one frame
  have hq : ∀ q ∈ 𝒮, ((((cross q.1 q.2.1 ∪ q.2.2) \ out α I).powerset).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 5) * (n : ℝ) ^ 2) := by
    intro q hqS
    obtain ⟨c1, c2⟩ := h3 q hqS
    have c3 := card_side q.2.1
    have c4 : |((q.2.1ᶜ).card : ℝ) - q.2.1.card| ≤ 8 / 1000 * n := by
      refine abs_le_of_sq_le_sq (c2.trans ?_) (by positivity)
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    obtain ⟨c5, c6⟩ := abs_le.1 c4
    obtain ⟨s, hs⟩ : ∃ s, s = 495 * n / 1000 := ⟨_, rfl⟩
    have s0 : (s : ℝ) ≤ 495 / 1000 * n := by
      have : s * 1000 ≤ 495 * n := by omega
      have : ((s : ℝ)) * 1000 ≤ 495 * n := by exact_mod_cast this
      linarith
    have s1 : s ≤ q.2.1.card := by
      have : (s : ℝ) ≤ q.2.1.card := by linarith
      exact_mod_cast this
    have s2 : s ≤ (q.2.1ᶜ).card := by
      have : (s : ℝ) ≤ (q.2.1ᶜ).card := by linarith
      exact_mod_cast this
    have k1 := out_cross α I q.1 q.2.1 s1 s2
    rw [b6] at k1
    have k2 : 494 * n / 1000 ≤ s - 2 * g := by omega
    have k3 : 494 / 1000 * (n : ℝ) - 1 ≤ ((494 * n / 1000 : ℕ) : ℝ) := by
      have : 494 * n < 1000 * (494 * n / 1000 + 1) := by omega
      have : 494 * (n : ℝ) < 1000 * (((494 * n / 1000 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have k4 : ((g * (494 * n / 1000) : ℕ) : ℝ) ≤ (cross q.1 q.2.1 ∩ out α I).card := by
      exact_mod_cast (Nat.mul_le_mul_left g k2).trans k1
    have k5 : ((n : ℝ) / 30000 - 1) * (494 / 1000 * (n : ℝ) - 1) ≤ (cross q.1 q.2.1 ∩ out α I).card := by
      refine le_trans ?_ k4
      push_cast [Nat.cast_mul]
      exact mul_le_mul g1 k3 (by linarith) (Nat.cast_nonneg _)
    have k6 : (((cross q.1 q.2.1 ∪ q.2.2) \ out α I).card : ℝ) + (cross q.1 q.2.1 ∩ out α I).card ≤ (cross q.1 q.2.1).card + q.2.2.card := by
      have a1 : ((cross q.1 q.2.1 ∪ q.2.2) \ out α I).card ≤ (cross q.1 q.2.1 \ out α I).card + q.2.2.card :=
        (card_le_card fun e he => by
          obtain ⟨u1, u2⟩ := mem_sdiff.1 he
          exact (mem_union.1 u1).elim (fun u => mem_union_left _ (mem_sdiff.2 ⟨u, u2⟩)) (mem_union_right _)).trans (card_union_le _ _)
      have a2 := card_sdiff_add_card_inter (cross q.1 q.2.1) (out α I)
      exact_mod_cast (show _ ≤ (cross q.1 q.2.1).card + q.2.2.card by omega)
    have k7 := card_cross_le q.1 q.2.1
    have k8 : (q.2.1.card : ℝ) * (q.2.1ᶜ).card ≤ (n : ℝ) ^ 2 / 4 := by
      rw [← c3]; nlinarith [sq_nonneg ((q.2.1.card : ℝ) - (q.2.1ᶜ).card)]
    rw [card_powerset]; push_cast
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [sq] at c1 k8 ⊢
    nlinarith
  have hsub : (diags n).filter (Inv α) ⊆ 𝒳 ∪ 𝒮.biUnion fun q => (diags n).filter fun H => Inv α H ∧ H ⊆ cross q.1 q.2.1 ∪ q.2.2 := fun H hH => by
    obtain ⟨a1, a2⟩ := mem_filter.1 hH
    by_cases hX : H ∈ 𝒳
    · exact mem_union_left _ hX
    · obtain ⟨q, q1, -, q2⟩ := h4 H a1 hX
      exact mem_union_right _ (mem_biUnion.2 ⟨q, q1, mem_filter.2 ⟨a1, a2, q2⟩⟩)
  have h5 : ((𝒮.biUnion fun q => (diags n).filter fun H => Inv α H ∧ H ⊆ cross q.1 q.2.1 ∪ q.2.2).card : ℝ) ≤
      (2 : ℝ) ^ (1 / 10 ^ 8 * (n : ℝ) ^ 2) * (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 5) * (n : ℝ) ^ 2) := by
    refine union_card _ _ h1 (by positivity) fun q hqS => le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun H => H \ out α I) (fun H hH => ?_)
      fun H hH H' hH' e => ?_)) (hq q hqS)
    · exact mem_coe.2 (mem_powerset.2 (sdiff_subset_sdiff (mem_filter.1 (mem_coe.1 hH)).2.2 subset_rfl))
    · exact out_inj hI (mem_filter.1 (mem_coe.1 hH)).2.1 (mem_filter.1 (mem_coe.1 hH')).2.1 e
  have h6 : (((diags n).filter (Inv α)).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 47 / 10 ^ 7 + 1 / 10 ^ 8) * (n : ℝ) ^ 2) +
      (2 : ℝ) ^ (1 / 10 ^ 8 * (n : ℝ) ^ 2) * (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 5) * (n : ℝ) ^ 2) := by
    have : (((diags n).filter (Inv α)).card : ℝ) ≤ 𝒳.card + ((𝒮.biUnion fun q => (diags n).filter fun H => Inv α H ∧ H ⊆ cross q.1 q.2.1 ∪ q.2.2).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    exact this.trans (add_le_add h2 h5)
  refine h6.trans ?_
  rw [← Real.rpow_add two_pos]
  have e1 : (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) = 2 * (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2 - 1) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
  have e2 : (2 : ℝ) ^ ((1 / 4 - 47 / 10 ^ 7 + 1 / 10 ^ 8) * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [sq]; linarith)
  have e3 : (2 : ℝ) ^ (1 / 10 ^ 8 * (n : ℝ) ^ 2 + (1 / 4 - 1 / 10 ^ 5) * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [sq]; linarith)
  rw [e1]; linarith

end
end QGCU
#print axioms QGCU.inv_few
