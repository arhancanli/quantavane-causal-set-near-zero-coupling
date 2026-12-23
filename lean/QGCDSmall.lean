import QGCWsMain
import QGCK1

/-! # Range |b| <= 1/100, step 7e: the number of diagrams on a small set (Kleitman-Rothschild count)

`|D_k| <= C 2^(k²/4 + 2k)` for all `k`: the finished small-coupling theorem at `z = 1`. -/

namespace QGCD
open Finset Filter QGCF QGCW Relation
open scoped Classical
noncomputable section

theorem diags_count : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ((diags k).card : ℝ) ≤ C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) := by
  obtain ⟨δ, hδ, c, hc, h⟩ := QGCW.main
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 h
  refine ⟨112 + 2 ^ (n0 * n0), by positivity, fun k => ?_⟩
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) := Real.one_le_rpow one_le_two (by positivity)
  rcases le_total n0 k with hk | hk
  · have h1 := hn0 k hk 1 (by simpa using hδ.le)
    have h2 : Z k 1 = ((diags k).card : ℂ) := by rw [Z_eq]; simp
    have h3 := T_upper (n := k) (z := 1) (by simp)
    have h4 : (2 : ℝ) ^ (-(c * (k : ℝ))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by
      have : 0 ≤ c * (k : ℝ) := by positivity
      linarith)
    have h5 : ((diags k).card : ℝ) ≤ 2 * ‖T k 1‖ := by
      have e : ((diags k).card : ℝ) = ‖Z k 1‖ := by rw [h2, Complex.norm_natCast]
      have h6 : ‖Z k 1‖ ≤ ‖Z k 1 - T k 1‖ + ‖T k 1‖ := by simpa using norm_add_le (Z k 1 - T k 1) (T k 1)
      have h7 := h1.trans (mul_le_of_le_one_left (norm_nonneg _) h4)
      rw [e]; linarith
    have h8 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    rw [h8] at h3
    have h9 : (k.choose (k / 2) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k (k / 2)
    have h10 : (2 : ℝ) ^ (k - k / 2) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
    have h11 : (2 : ℝ) ^ (k ^ 2 / 4) * ((k.choose (k / 2) : ℝ) * 2 ^ (k - k / 2)) ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) := by
      have g1 : (2 : ℝ) ^ (k ^ 2 / 4) ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        exact_mod_cast (Nat.cast_div_le : ((k ^ 2 / 4 : ℕ) : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) / (4 : ℕ))
      have g2 : (k.choose (k / 2) : ℝ) * 2 ^ (k - k / 2) ≤ (2 : ℝ) ^ (2 * (k : ℝ)) := by
        refine (mul_le_mul h9 h10 (by positivity) (by positivity)).trans (le_of_eq ?_)
        rw [← pow_add, ← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [Real.rpow_add two_pos]
      exact mul_le_mul g1 g2 (by positivity) (by positivity)
    have h12 : (0 : ℝ) ≤ 2 ^ (n0 * n0) * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) := by positivity
    linarith
  · have h1 : (diags k).card ≤ 2 ^ (n0 * n0) := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hk hk)
    have h2 : ((diags k).card : ℝ) ≤ 2 ^ (n0 * n0) := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ 2 ^ (n0 * n0) := by positivity
    nlinarith

/-- Diagrams with all edges inside a set `V`. -/
theorem small_diag : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (V : Finset (Fin n)),
    ((univ.filter fun J : Finset (Fin n × Fin n) => IsDiag J ∧ ∀ e ∈ J, e.1 ∈ V ∧ e.2 ∈ V).card : ℝ) ≤
      C * (2 : ℝ) ^ ((V.card : ℝ) ^ 2 / 4 + 2 * V.card) := by
  obtain ⟨C, hC, h⟩ := diags_count
  refine ⟨C, hC, fun n V => le_trans (Nat.cast_le.2 ?_) (h V.card)⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin V.card → Fin n, f = fun a => (V.equivFin.symm a : Fin n) := ⟨_, rfl⟩
  have hsurj : ∀ v ∈ V, ∃ a, f a = v := fun v hv => ⟨V.equivFin ⟨v, hv⟩, by rw [hf]; simp⟩
  refine card_le_card_of_injOn (fun J => univ.filter fun e : Fin V.card × Fin V.card => (f e.1, f e.2) ∈ J) (fun J hJ => ?_)
    fun J hJ J' hJ' e => ?_
  · obtain ⟨-, hD, -⟩ := mem_filter.1 (mem_coe.1 hJ)
    have lift : ∀ {a b}, Rp (univ.filter fun e : Fin V.card × Fin V.card => (f e.1, f e.2) ∈ J) a b → Rp J (f a) (f b) := fun p => by
      induction p with
      | single e => exact .single (mem_filter.1 e).2
      | tail _ e ih => exact ih.tail (mem_filter.1 e).2
    exact mem_coe.2 (mem_diags.2 ⟨fun a p => hD.1 _ (lift p), fun p q e m r1 r2 => hD.2 _ _ (mem_filter.1 e).2 _ (lift r1) (lift r2)⟩)
  · obtain ⟨-, -, h1⟩ := mem_filter.1 (mem_coe.1 hJ)
    obtain ⟨-, -, h2⟩ := mem_filter.1 (mem_coe.1 hJ')
    have key : ∀ a b, (f a, f b) ∈ J ↔ (f a, f b) ∈ J' := fun a b => by
      have := congrArg (fun S => (a, b) ∈ S) e
      simpa using this
    ext ⟨u, v⟩
    constructor
    · intro k
      obtain ⟨a, rfl⟩ := hsurj u (h1 _ k).1
      obtain ⟨b, rfl⟩ := hsurj v (h1 _ k).2
      exact (key a b).1 k
    · intro k
      obtain ⟨a, rfl⟩ := hsurj u (h2 _ k).1
      obtain ⟨b, rfl⟩ := hsurj v (h2 _ k).2
      exact (key a b).2 k

end
end QGCD
#print axioms QGCD.small_diag
