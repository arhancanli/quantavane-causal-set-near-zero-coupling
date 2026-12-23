import QGCWM

/-! # The sum over all level maps with a linear term (Lemma 10)

No balance and no bound on `k` is needed: the sum over the end levels is at most `28 · 2 ^ max`. -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section

theorem lin_bound (M : ℕ) : 2 * (M : ℝ) * (1503 / 1000) ^ M ≤ 7 * 2 ^ M := by
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 33 / 100 by norm_num) M
  have h2 : (1503 / 1000 : ℝ) ^ M * (1 + 33 / 100) ^ M ≤ 2 ^ M := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) M
  have h3 : (0 : ℝ) < (1503 / 1000) ^ M := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 h3.le
  nlinarith [mul_nonneg h3.le (Nat.cast_nonneg (α := ℝ) M)]

/-- Sum over the end levels, empty ones included. -/
theorem all_ends {α : Type*} [DecidableEq α] (P Q : Finset α) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 503 / 1000)
    (h2 : x⁻¹ ≤ 201 / 100) : ∑ L ∈ P.powerset, ∑ K ∈ Q.powerset, x ^ (L.card * K.card) ≤ 28 * 2 ^ max P.card Q.card := by
  obtain ⟨M, hM⟩ : ∃ M, M = max P.card Q.card := ⟨_, rfl⟩
  have ha : P.card ≤ M := hM ▸ le_max_left _ _
  have hb : Q.card ≤ M := hM ▸ le_max_right _ _
  have haR : (P.card : ℝ) ≤ M := by exact_mod_cast ha
  have hbR : (Q.card : ℝ) ≤ M := by exact_mod_cast hb
  rw [← hM]
  have e0 : ∀ L ∈ P.powerset, ∀ K ∈ Q.powerset, x ^ (L.card * K.card) ≤ (if L = ∅ then 1 else 0) + (if K = ∅ then 1 else 0) +
      (if L.Nonempty ∧ K.Nonempty then x ^ (L.card * K.card) else 0) := by
    intro L _ K _
    rcases L.eq_empty_or_nonempty with rfl | hL
    · simp; split_ifs <;> norm_num
    · rcases K.eq_empty_or_nonempty with rfl | hK
      · simp [hL.ne_empty]
      · simp [hL, hK, hL.ne_empty, hK.ne_empty]
  refine (sum_le_sum fun L hL => sum_le_sum fun K hK => e0 L hL K hK).trans ?_
  simp only [sum_add_distrib]
  have e1 : ∑ L ∈ P.powerset, ∑ _K ∈ Q.powerset, (if L = ∅ then (1 : ℝ) else 0) = 2 ^ Q.card := by
    simp only [sum_const, card_powerset, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (empty_mem_powerset _)]; push_cast; rfl
  have e2 : ∑ _L ∈ P.powerset, ∑ K ∈ Q.powerset, (if K = ∅ then (1 : ℝ) else 0) = 2 ^ P.card := by
    rw [sum_ite_eq', if_pos (empty_mem_powerset _), sum_const, card_powerset, nsmul_eq_mul, mul_one]; push_cast; rfl
  have e3 := ends_sum P Q h0 (by linarith)
  have p1 : (2 : ℝ) ^ Q.card ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hb
  have p2 : (2 : ℝ) ^ P.card ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) ha
  have g : ∀ c, c ≤ M → (1 + x) ^ c ≤ (1503 / 1000) ^ M := fun c hc =>
    (pow_le_pow_left₀ (by positivity) (by linarith) c).trans (pow_le_pow_right₀ (by norm_num) hc)
  have g' : ∀ c, c ≤ M → (1 + x ^ 2) ^ c ≤ (126 / 100) ^ M := fun c hc =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans (pow_le_pow_right₀ (by norm_num) hc)
  have t1 : (P.card : ℝ) * (1 + x) ^ Q.card ≤ M * (1503 / 1000) ^ M := mul_le_mul haR (g _ hb) (by positivity) (by positivity)
  have t2 : (Q.card : ℝ) * (1 + x) ^ P.card ≤ M * (1503 / 1000) ^ M := mul_le_mul hbR (g _ ha) (by positivity) (by positivity)
  have t3 : (1 + x ^ 2) ^ P.card * (1 + x ^ 2) ^ Q.card ≤ 2 ^ M := by
    refine (mul_le_mul (g' _ ha) (g' _ hb) (by positivity) (by positivity)).trans ?_
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) M
  have t4 : x⁻¹ ^ 4 ≤ 17 := (pow_le_pow_left₀ (by positivity) h2 4).trans (by norm_num)
  have t5 : x⁻¹ ^ 4 * ((1 + x ^ 2) ^ P.card * (1 + x ^ 2) ^ Q.card) ≤ 17 * 2 ^ M :=
    mul_le_mul t4 t3 (by positivity) (by norm_num)
  have t6 := lin_bound M
  have t7 : (0 : ℝ) < 2 ^ M := by positivity
  rw [e1, e2]
  linarith

theorem top_bound {q : ℝ} (h1 : 199 / 100 ≤ q) {M r n : ℕ} (h : M + r = n) :
    2 ^ M * q ^ (r * M) ≤ 2 * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)) := by
  have hq : 0 < q := by linarith
  rcases le_total r (n / 2) with hr | hr
  · obtain ⟨e, he, hd⟩ := gap_lo hr
    have hM : n - r = M := by omega
    have hM2 : M = (n - n / 2) + (n / 2 - r) := by omega
    rw [hM] at he
    have h3 : (2 : ℝ) ^ (n / 2 - r) ≤ 2 * q ^ e := by
      have h4 : q ^ ((n / 2 - r) ^ 2) ≤ q ^ e := pow_le_pow_right₀ (by linarith) hd
      have h5 : ∀ d : ℕ, (2 : ℝ) ^ d ≤ 2 * q ^ (d ^ 2) := by
        intro d
        rcases Nat.lt_or_ge d 2 with h6 | h6
        · interval_cases d <;> norm_num; linarith
        · have h7 : q ^ (2 * d) ≤ q ^ (d ^ 2) := pow_le_pow_right₀ (by linarith) (by nlinarith)
          have h8 : (2 : ℝ) ^ d ≤ q ^ (2 * d) := by
            rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) d
          have h9 : 0 < q ^ (d ^ 2) := by positivity
          linarith
      linarith [h5 (n / 2 - r)]
    have h10 : (0 : ℝ) < 2 ^ (n - n / 2) * q ^ (r * M) := by positivity
    calc (2 : ℝ) ^ M * q ^ (r * M) = 2 ^ (n / 2 - r) * (2 ^ (n - n / 2) * q ^ (r * M)) := by
          conv_lhs => rw [show (2 : ℝ) ^ M = 2 ^ ((n - n / 2) + (n / 2 - r)) by rw [← hM2]]
          rw [pow_add]; ring
      _ ≤ 2 * q ^ e * (2 ^ (n - n / 2) * q ^ (r * M)) := mul_le_mul_of_nonneg_right h3 h10.le
      _ = _ := by rw [he, pow_add]; ring
  · have h3 : (2 : ℝ) ^ M ≤ 2 ^ (n - n / 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : q ^ (r * M) ≤ q ^ (n ^ 2 / 4) := pow_le_pow_right₀ (by linarith) (mul_le_N (by omega))
    have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
    have h6 : (0 : ℝ) < 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4) := by positivity
    linarith

/-- **Lemma 10.** `|Th| = n - k`; the triple `(P, L, K)` is a level map on `Th`, `|E_t| = |P||Q| - |L||K|`. -/
theorem level_sum {α : Type*} [DecidableEq α] (Th : Finset α) {n k : ℕ} (hk : Th.card + k = n) {q : ℝ}
    (h1 : 199 / 100 ≤ q) (h2 : q ≤ 201 / 100) :
    ∑ P ∈ Th.powerset, ∑ L ∈ P.powerset, ∑ K ∈ (Th \ P).powerset,
      q ^ (P.card * (Th \ P).card + max P.card (Th \ P).card * k) * q⁻¹ ^ (L.card * K.card) ≤
      56 * 2 ^ (n - k) * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)) := by
  have hq : 0 < q := by linarith
  have hx1 : q⁻¹ ≤ 503 / 1000 := by
    rw [inv_le_comm₀ hq (by norm_num)]; norm_num; linarith
  have key : ∀ P ∈ Th.powerset, ∑ L ∈ P.powerset, ∑ K ∈ (Th \ P).powerset,
      q ^ (P.card * (Th \ P).card + max P.card (Th \ P).card * k) * q⁻¹ ^ (L.card * K.card) ≤
      56 * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)) := by
    intro P hP
    have hab : (Th \ P).card + P.card = Th.card := card_sdiff_add_card_eq_card (mem_powerset.1 hP)
    simp only [← mul_sum]
    have e1 := all_ends P (Th \ P) (show 0 < q⁻¹ by positivity) hx1 (by rw [inv_inv]; exact h2)
    obtain ⟨M, hM⟩ : ∃ M, M = max P.card (Th \ P).card := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = min P.card (Th \ P).card + k := ⟨_, rfl⟩
    have e2 : P.card * (Th \ P).card + max P.card (Th \ P).card * k = r * M := by
      rw [hr, add_mul, hM, mul_comm (min _ _), max_mul_min]; ring
    have e3 : M + r = n := by rw [hM, hr, ← add_assoc, max_add_min]; omega
    have e4 := top_bound h1 e3
    rw [e2]; rw [← hM] at e1
    have e5 : (0 : ℝ) < q ^ (r * M) := by positivity
    calc _ ≤ q ^ (r * M) * (28 * 2 ^ M) := mul_le_mul_of_nonneg_left e1 e5.le
      _ = 28 * (2 ^ M * q ^ (r * M)) := by ring
      _ ≤ _ := by linarith
  refine (sum_le_sum key).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, show Th.card = n - k by omega]; push_cast; ring

end
end QGCW
#print axioms QGCW.all_ends
#print axioms QGCW.level_sum
