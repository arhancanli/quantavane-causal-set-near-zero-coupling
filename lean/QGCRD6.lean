import QGCRD5
import QGCRTn
import QGCRMT
import QGCRB9
import QGCRAStage2
import QGCDTerms

/-! # Range |b| <= 3/25: all terms of the expansion (K = 1): few exceptional elements, stage 2, stage 1, no unique core -/

namespace QGCR
open Finset Filter QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem mid_choose (n : ℕ) : (2 : ℝ) ^ n ≤ (n + 1) * (n.choose (n / 2) : ℝ) := by
  have h1 : ∑ m ∈ range (n + 1), n.choose m ≤ (n + 1) * n.choose (n / 2) := by
    refine (sum_le_card_nsmul _ _ _ fun m _ => Nat.choose_le_middle m n).trans (le_of_eq ?_)
    rw [card_range, smul_eq_mul]
  rw [Nat.sum_range_choose] at h1
  exact_mod_cast h1

theorem num_end12 : ∀ᶠ n : ℕ in atTop, ∀ (q : ℝ), 0 ≤ q →
    (((1 + 4 * (2 : ℝ) ^ (-(14 / 10 ^ 4 * (n : ℝ)))) ^ n) ^ 3 - 1) * (6 * (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) ≤
      (2 : ℝ) ^ (-((n : ℝ) / 900)) * (99 / 100 * Wm n q) := by
  filter_upwards [lin_exp 24 (ε := 14 / 10 ^ 4) (by norm_num), lin_exp 20 (ε := 9 / 10 ^ 5) (by norm_num), eventually_ge_atTop 1] with n h1 h2 hn q hq
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (2 : ℝ) ^ (-(14 / 10 ^ 4 * (n : ℝ))) := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : 24 * (n : ℝ) * e ≤ 1 := by
    have : (2 : ℝ) ^ (14 / 10 ^ 4 * (n : ℝ)) * e = 1 := by rw [he, ← Real.rpow_add two_pos]; simp
    rw [← this]; exact mul_le_mul_of_nonneg_right h1 e0.le
  rw [← he]
  have a1 : ((1 + 4 * e) ^ n) ^ 3 - 1 ≤ 24 * n * e := by
    rw [← pow_mul]
    have c1 : (1 + 4 * e) ^ (n * 3) ≤ Real.exp (12 * n * e) := by
      have : (1 + 4 * e) ^ (n * 3) ≤ Real.exp (4 * e) ^ (n * 3) := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * e)]) _
      rw [← Real.exp_nat_mul] at this
      refine this.trans (le_of_eq ?_); congr 1; push_cast; ring
    have c2 := Real.add_one_le_exp (-(12 * n * e))
    have c3 : Real.exp (12 * n * e) * Real.exp (-(12 * n * e)) = 1 := by rw [← Real.exp_add]; simp
    have c4 := Real.exp_pos (12 * n * e)
    have c5 : 0 ≤ 12 * n * e := by positivity
    have c6 : Real.exp (12 * n * e) * (1 - 12 * n * e) ≤ 1 := by rw [← c3]; exact mul_le_mul_of_nonneg_left (by linarith) c4.le
    have c8 : 0 ≤ Real.exp (12 * n * e) * (1 / 2 - 12 * n * e) := mul_nonneg c4.le (by linarith)
    have c7 : Real.exp (12 * n * e) ≤ 2 := by linarith
    have c9 := mul_le_mul_of_nonneg_right c7 c5
    linarith
  have a2 := mid_choose n
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have hW : Wm n q = (n.choose (n / 2) : ℝ) * B := by unfold Wm; rw [hB]; ring
  rw [← hB, ← hS, hW]
  have ch0 : (0 : ℝ) ≤ n.choose (n / 2) := Nat.cast_nonneg _
  have a3 : 144 * (n : ℝ) * (n + 1) * (e * S) ≤ (2 : ℝ) ^ (-((n : ℝ) / 900)) * (99 / 100) := by
    have c1 := mul_le_mul h2 h2 (by positivity) (by positivity)
    rw [← Real.rpow_add two_pos] at c1
    have c2 : 144 * (n : ℝ) * (n + 1) ≤ 99 / 100 * (20 * n * (20 * n)) := by nlinarith [mul_le_mul_of_nonneg_right hnR n0]
    have c3 : (2 : ℝ) ^ (9 / 10 ^ 5 * (n : ℝ) + 9 / 10 ^ 5 * n) * (e * S) ≤ (2 : ℝ) ^ (-((n : ℝ) / 900)) := by
      rw [he, hS, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have c4 : 0 ≤ e * S := by positivity
    calc _ ≤ 99 / 100 * (20 * n * (20 * n)) * (e * S) := mul_le_mul_of_nonneg_right c2 c4
      _ ≤ 99 / 100 * (2 : ℝ) ^ (9 / 10 ^ 5 * (n : ℝ) + 9 / 10 ^ 5 * n) * (e * S) := by gcongr
      _ = 99 / 100 * ((2 : ℝ) ^ (9 / 10 ^ 5 * (n : ℝ) + 9 / 10 ^ 5 * n) * (e * S)) := by ring
      _ ≤ _ := by linarith
  calc _ ≤ (24 * n * e) * (6 * S * ((n + 1) * (n.choose (n / 2) : ℝ)) * B) := by
        refine mul_le_mul a1 ?_ (by positivity) (by positivity)
        gcongr
    _ = 144 * (n : ℝ) * (n + 1) * (e * S) * ((n.choose (n / 2) : ℝ) * B) := by ring
    _ ≤ (2 : ℝ) ^ (-((n : ℝ) / 900)) * (99 / 100) * ((n.choose (n / 2) : ℝ) * B) := mul_le_mul_of_nonneg_right a3 (mul_nonneg ch0 B0)
    _ = _ := by ring

/-- The parameters: `d` between `0.114 n` and `0.115 n`. -/
def Dn (n d : ℕ) : Prop := 114 / 1000 * (n : ℝ) ≤ d ∧ (d : ℝ) ≤ 115 / 1000 * n

/-- **All terms with few exceptional elements.** -/
theorem small_terms12 : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 3 / 25 → ∀ z : ℂ, z = Complex.exp (b * Complex.I) → ∀ d k0 : ℕ, Dn n d →
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 278 / 10 ^ 4 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq d k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ (X.card : ℝ) + D.card ≤ 188 / 10 ^ 4 * n),
          ‖term d k0 (Yq d k0) z X t J D‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 900)) * ‖T n z‖ + 2 ^ (6 * n) * hol12 n := by
  filter_upwards [block_num12, num_end12] with n h1 h2 b hb z hzb d k0 hd
  have hT := T_lower12 (n := n) hb
  have hz1 : ‖z‖ = 1 := by rw [hzb]; exact Complex.norm_exp_ofReal_mul_I b
  have hz2 : 2 * (9982 / 10000) ≤ ‖1 + z‖ := by rw [hzb, (q_facts hb).1]; exact (q_facts hb).2.1
  rw [← hzb] at hT
  have h1 := h1 z hz1 hz2 d k0
  have h2 := h2 ‖1 + z‖ (norm_nonneg _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 4 * (2 : ℝ) ^ (-(14 / 10 ^ 4 * (n : ℝ))) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 6 * (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 4 ^ n * (2 ^ n * hol12 n) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hF0 : 0 ≤ F := by rw [hF]; have := hol12_nonneg n; positivity
  simp only [← hρ, ← hB, ← hF] at h1 h2
  obtain ⟨e, he⟩ : ∃ e : Finset (Fin n) → ℝ, e = fun X => if X = ∅ then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ, g = fun X Y D =>
    ρ ^ X.card * ρ ^ Y.card * ρ ^ D.card - e X * e Y * e D := ⟨_, rfl⟩
  have hg0 : ∀ X Y D, 0 ≤ g X Y D := by
    intro X Y D
    have p : 0 ≤ ρ ^ X.card * ρ ^ Y.card * ρ ^ D.card := by positivity
    rw [hg, he]
    by_cases a1 : X = ∅ <;> by_cases a2 : Y = ∅ <;> by_cases a3 : D = ∅ <;>
      simp only [a1, a2, a3, if_true, if_false, mul_one, mul_zero, zero_mul, sub_zero, card_empty, pow_zero, sub_self, le_refl] <;>
      positivity
  have hgs : ∑ X, ∑ Y, ∑ D, g X Y D = ((1 + ρ) ^ n) ^ 3 - 1 := by
    have a1 : ∑ X : Finset (Fin n), ρ ^ X.card = (1 + ρ) ^ n := by
      have := sum_pow_card (univ : Finset (Fin n)) ρ
      rwa [powerset_univ, card_univ, Fintype.card_fin] at this
    have a2 : ∑ X : Finset (Fin n), e X = 1 := by rw [he]; simp
    rw [hg]
    simp only [sum_sub_distrib]
    rw [triple_sum, triple_sum, a1, a2]; ring
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ, G = fun X Y D => g X Y D * B + F := ⟨_, rfl⟩
  have hG0 : ∀ X Y D, 0 ≤ G X Y D := fun X Y D => by rw [hG]; exact add_nonneg (mul_nonneg (hg0 X Y D) hB0) hF0
  have hGs : ∑ X, ∑ Y, ∑ D, G X Y D = (((1 + ρ) ^ n) ^ 3 - 1) * B + 2 ^ (6 * n) * hol12 n := by
    rw [hG, ← hgs]
    simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    rw [hF, pow6]; push_cast; ring
  refine le_trans ?_ (add_le_add (h2.trans (mul_le_mul_of_nonneg_left hT (by positivity))) le_rfl)
  rw [← hGs]
  refine (sum_le_sum (g := fun X => ∑ Y, ∑ D, G X Y D) fun X hX => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun X _ _ => sum_nonneg fun Y _ => sum_nonneg fun D _ => hG0 X Y D)
  rw [sum_congr rfl fun t _ => regroupD d k0 z X t _, sum_comm]
  refine (sum_le_sum (g := fun Y => ∑ D, G X Y D) fun Y hY => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Y _ _ => sum_nonneg fun D _ => hG0 X Y D)
  rw [sum_comm]
  refine (sum_le_sum (g := fun D => G X Y D) fun D hD => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun D _ _ => hG0 X Y D)
  obtain ⟨b1, b2⟩ := (mem_filter.1 hY).2
  obtain ⟨c1, c2, c3⟩ := mem_filter.1 hD
  have c1 := mem_powerset.1 c1
  have d1 : Disjoint Y D := disjoint_left.2 fun v v1 v2 => (mem_sdiff.1 (c1 v2)).2 v1
  have d3 : Disjoint X D := disjoint_left.2 fun v v1 v2 => mem_compl.1 (mem_sdiff.1 (c1 v2)).1 v1
  have d2 : Disjoint X (Y ∪ D) := disjoint_left.2 fun v v1 v2 => by
    rcases mem_union.1 v2 with v2 | v2
    · exact mem_compl.1 (b1 v2) v1
    · exact mem_compl.1 (mem_sdiff.1 (c1 v2)).1 v1
  have hU : (X ∪ (Y ∪ D)).card = X.card + (Y.card + D.card) := by
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1]
  have hU1 : 1 ≤ (X ∪ (Y ∪ D)).card := by
    rw [hU]; by_contra hc
    exact c2 ⟨card_eq_zero.1 (by omega), card_eq_zero.1 (by omega)⟩
  refine (h1 X D Y hd.1 hd.2 d3.symm d1.symm hU1 c3 b2).trans (le_of_eq ?_)
  have h0 : e X * e Y * e D = 0 := by
    rw [he]
    by_cases a1 : X = ∅
    · have a3 : D ≠ ∅ := fun h => c2 ⟨a1, h⟩
      simp [a3]
    · simp [a1]
  rw [hG, hg]
  simp only [h0, sub_zero]
  rw [hU, pow_add, pow_add]; ring

/-! ## Many exceptional elements -/

theorem low_block12 {d k0 : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (X D Y : Finset (Fin n)) (t : Fin n → ℤ) :
    ∑ J ∈ JsD d k0 X Y t, ‖term d k0 (Yq d k0) z X t J D‖ ≤
      2 ^ n * (((univ.filter fun H => AdmD d k0 X D Y t H ∧ NoH12 H).card : ℝ) + hol12 n) := by
  have hq2 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hz]; norm_num)
  have hXn : (2 : ℝ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by simpa using card_le_univ X)
  refine (sum_le_sum fun J hJ => term_normD (D := D) hJ hz).trans ?_
  rw [← mul_sum]
  refine mul_le_mul hXn ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)
  refine (sum_le_sum fun J _ => sum_le_sum fun S1 _ => ?_).trans ((cubes_sub d k0 X D Y t fun _ => True).trans ?_)
  · refine (pow_le_pow_left₀ (norm_nonneg _) hq2 _).trans (le_of_eq ?_)
    rw [filter_true_of_mem fun _ _ => trivial, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  · unfold hol12
    have : (univ.filter fun H => AdmD d k0 X D Y t H ∧ True) ⊆ (univ.filter fun H => AdmD d k0 X D Y t H ∧ NoH12 H) ∪
        (diags n).filter fun H => ¬ NoH12 H := fun H hH => by
      have h1 := (mem_filter.1 hH).2.1
      by_cases h2 : NoH12 H
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_diags.2 h1.diag, h2⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)

/-- **All terms with small `X` and more than `0.0188 n` exceptional elements** (stage 2). -/
theorem low_terms12 : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ∀ d k0 : ℕ, Dn n d → (k0 : ℝ) ≤ 77 / 10 ^ 4 * n →
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 278 / 10 ^ 4 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq d k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ ¬ (X.card : ℝ) + D.card ≤ 188 / 10 ^ 4 * n),
          ‖term d k0 (Yq d k0) z X t J D‖ ≤
      2 ^ (6 * n) * ((2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) + hol12 n) := by
  filter_upwards [stage2] with n h1 z hz d k0 hd hk
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) + hol12 n := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; have := hol12_nonneg n; positivity
  rw [← hr]
  have tot := sc (univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 278 / 10 ^ 4 * n)) (fun X => ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq d k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ ¬ (X.card : ℝ) + D.card ≤ 188 / 10 ^ 4 * n),
          ‖term d k0 (Yq d k0) z X t J D‖) (r := 4 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * r)))) (by positivity) (cs _)
    fun X hX => sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t ht => by
      rw [regroupD]
      refine sc _ _ (by positivity) (cs _) fun Y hY => sc _ _ (by positivity) (cs _) fun D hD => ?_
      obtain ⟨g1, g2⟩ := mem_filter.1 hD
      have c1 := mem_powerset.1 g1
      refine (low_block12 hz X D Y t).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hr]
      exact add_le_add (h1 d k0 X D Y t hd.1 hd.2 hk (mem_Lev.1 ht).1 (disjoint_left.2 fun v v1 v2 => mem_compl.1 (mem_sdiff.1 (c1 v1)).1 v2)
        (mem_filter.1 hX).2 (not_le.1 g2.2).le) le_rfl
  refine tot.trans (le_of_eq ?_)
  rw [pow6]; ring

theorem hol12_few : ∀ᶠ n : ℕ in atTop, hol12 n ≤ (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [hole_few12] with n h
  refine le_trans (Nat.cast_le.2 (card_le_card fun H hH => ?_)) h
  exact mem_filter.2 (mem_filter.1 hH)

end
end QGCR
#print axioms QGCR.num_end12
#print axioms QGCR.small_terms12
#print axioms QGCR.low_terms12
