import QGCRLev
import QGCWLevSum

/-! # Lemma "levsum" with `τ = 1/50` for all large `n` -/

namespace QGCR
open Finset Filter QGCW
open scoped Classical Topology
noncomputable section

/-- `ends_split` with a variable exponent `d` (no numeral power is ever evaluated). -/
theorem ends_split_gen (d : ℕ) {n : ℕ} (P Q : Finset (Fin n)) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 987 / 1000) (h2 : x ^ d ≤ 1 / 10 ^ 5) :
    ∑ L ∈ P.powerset, ∑ K ∈ Q.powerset, x ^ (L.card * K.card) ≤
      2 ^ Q.card + 3 * ((n : ℝ) + 1) ^ d * (1987 / 1000) ^ Q.card + 2 ^ P.card * (1 + 1 / 10 ^ 5) ^ Q.card := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1987 / 1000) ^ Q.card := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + 1 / 10 ^ 5) ^ Q.card := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have a0 : (0 : ℝ) ≤ 2 ^ Q.card := by positivity
  have h3 : ∀ L ∈ P.powerset, ∑ K ∈ Q.powerset, x ^ (L.card * K.card) ≤
      (if L = ∅ then (2 : ℝ) ^ Q.card else 0) + (if L.card ≤ d then b else 0) + c := by
    intro L _
    have e1 : ∑ K ∈ Q.powerset, x ^ (L.card * K.card) = (1 + x ^ L.card) ^ Q.card := by
      rw [← sum_pow_card]; exact sum_congr rfl fun K _ => pow_mul _ _ _
    have x1 : x ≤ 1 := h1.trans (by norm_num)
    rw [e1]
    by_cases k1 : L = ∅
    · have t1 : (if L.card ≤ d then b else 0) = b := if_pos (by rw [k1, card_empty]; exact Nat.zero_le _)
      have t2 : (1 + x ^ L.card) ^ Q.card = 2 ^ Q.card := by rw [k1, card_empty, pow_zero]; norm_num
      rw [if_pos k1, t1, t2]; linarith
    · have k2 : 1 ≤ L.card := card_pos.2 (nonempty_iff_ne_empty.2 k1)
      rw [if_neg k1]
      by_cases k3 : L.card ≤ d
      · have k4 : x ^ L.card ≤ 987 / 1000 := (pow_le_of_le_one h0.le x1 (by omega)).trans h1
        have k5 : (1 + x ^ L.card) ^ Q.card ≤ b := by rw [hb]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [if_pos k3]; linarith
      · have k4 : x ^ L.card ≤ 1 / 10 ^ 5 := (pow_le_pow_of_le_one h0.le x1 (by omega)).trans h2
        have k5 : (1 + x ^ L.card) ^ Q.card ≤ c := by rw [hc]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [if_neg k3]; linarith
  refine (sum_le_sum h3).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (empty_mem_powerset _), ← sum_filter, sum_const, sum_const, card_powerset,
    nsmul_eq_mul, nsmul_eq_mul]
  have h4 := mul_le_mul_of_nonneg_right (few_sub P d) b0
  rw [← hb, ← hc]
  push_cast
  linarith

theorem ends_tau_gen (d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (P Q : Finset (Fin n)) (x : ℝ), 0 < x → x ≤ 987 / 1000 → x ^ d ≤ 1 / 10 ^ 5 → 2 * n ≤ 5 * Q.card →
    ∑ L ∈ P.powerset, ∑ K ∈ Q.powerset, x ^ (L.card * K.card) ≤ 3 * (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) * 2 ^ max P.card Q.card := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 3 * 2 ^ d := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1987 / 2000 : ℝ) ^ (2 / 5 : ℝ) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s1 : s < 1 := by rw [hs]; exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one d (show |s| < 1 by rw [abs_of_pos s0]; exact s1)).const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), eventually_ge_atTop 1] with n hl hn P Q x h0 h1 h2 hQ
  refine (ends_split_gen d P Q h0 h1 h2).trans ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have qn : (Q.card : ℝ) ≤ n := by have := card_le_univ Q; rw [Fintype.card_fin] at this; exact_mod_cast this
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ((n : ℝ) + 1) ^ d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (1987 / 2000 : ℝ) ^ Q.card := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 ^ Q.card := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have u0 : 0 < u := by rw [hu]; positivity
  have a1 : (1987 / 1000 : ℝ) ^ Q.card = u * y := by rw [hu, hy, ← mul_pow]; norm_num
  have a4 : 3 * p * y ≤ 1 := by
    have a2 : y ≤ s ^ n := by
      rw [hy, hs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
      have : (2 : ℝ) * n ≤ 5 * Q.card := by exact_mod_cast hQ
      linarith
    have a3 : p ≤ 2 ^ d * (n : ℝ) ^ d := by rw [hp, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    refine le_trans ?_ hl.le
    calc 3 * p * y ≤ 3 * (2 ^ d * (n : ℝ) ^ d) * s ^ n := mul_le_mul (mul_le_mul_of_nonneg_left a3 (by norm_num)) a2 y0 (by positivity)
      _ = _ := by rw [hC]; ring
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) := ⟨_, rfl⟩
  have E1 : 1 ≤ E := by rw [hE]; exact Real.one_le_rpow one_le_two (by positivity)
  have g2 : (1 + 1 / 10 ^ 5 : ℝ) ^ Q.card ≤ E := by
    have a1 : (1 + 1 / 10 ^ 5 : ℝ) ≤ (2 : ℝ) ^ (1 / 10 ^ 4 : ℝ) := by
      rw [Real.rpow_def_of_pos two_pos]
      have b1 := Real.add_one_le_exp (Real.log 2 * (1 / 10 ^ 4)); have b2 := Real.log_two_gt_d9
      norm_num at b1 b2 ⊢; linarith
    refine (pow_le_pow_left₀ (by positivity) a1 _).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, hE]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 ^ max P.card Q.card := ⟨_, rfl⟩
  have m1 : u ≤ m := by rw [hu, hm]; exact pow_le_pow_right₀ one_le_two (le_max_right _ _)
  have m2 : (2 : ℝ) ^ P.card ≤ m := by rw [hm]; exact pow_le_pow_right₀ one_le_two (le_max_left _ _)
  have m0 : 0 < m := u0.trans_le m1
  have g3 : (2 : ℝ) ^ P.card * (1 + 1 / 10 ^ 5) ^ Q.card ≤ m * E := mul_le_mul m2 g2 (by positivity) m0.le
  have g4 : m ≤ m * E := le_mul_of_one_le_right m0.le E1
  have g1 : 3 * p * (u * y) ≤ u := by
    have := mul_le_mul_of_nonneg_left a4 u0.le
    linarith
  rw [← hp, ← hu, ← hE, ← hm, a1]
  linarith

/-- **Lemma "levsum", the end levels.** Uniform in the two sides and in `x = q^(-1/50)`. -/
theorem ends_tau : ∀ᶠ n : ℕ in atTop, ∀ (P Q : Finset (Fin n)) (x : ℝ), 0 < x → x ≤ 987 / 1000 → x ^ 1000 ≤ 1 / 10 ^ 5 → 2 * n ≤ 5 * Q.card →
    ∑ L ∈ P.powerset, ∑ K ∈ Q.powerset, x ^ (L.card * K.card) ≤ 3 * (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) * 2 ^ max P.card Q.card := ends_tau_gen 1000

/-- The factor `2^M q^(M (n-M))` is largest in the middle (up to a factor 2). -/
theorem top_term {n M : ℕ} (hM : M ≤ n) {q : ℝ} (h1 : 199 / 100 ≤ q) : (2 : ℝ) ^ M * q ^ (M * (n - M)) ≤ 2 * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)) := by
  have q1 : 1 ≤ q := by linarith
  have q0 : 0 < q := by linarith
  by_cases h : M ≤ n - n / 2
  · have a1 : M * (n - M) ≤ n ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
      rw [Nat.add_sub_cancel_left]; nlinarith [two_mul_le_add_sq M m]
    have a2 : (2 : ℝ) ^ M ≤ 2 ^ (n - n / 2) := pow_le_pow_right₀ one_le_two h
    have a3 : q ^ (M * (n - M)) ≤ q ^ (n ^ 2 / 4) := pow_le_pow_right₀ q1 a1
    have a4 := mul_le_mul a2 a3 (by positivity) (by positivity)
    have a5 : (0 : ℝ) < 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4) := by positivity
    linarith
  · obtain ⟨i, hi⟩ : ∃ i, M = n - n / 2 + (i + 1) := ⟨M - (n - n / 2) - 1, by omega⟩
    have a1 : M * (n - M) + (i + 1) ^ 2 ≤ n ^ 2 / 4 := by
      obtain ⟨p, k, hk, hn⟩ : ∃ p k, k ≤ 1 ∧ n = 2 * p + k := ⟨n / 2, n % 2, by omega, by omega⟩
      have hp : n / 2 = p := by omega
      obtain ⟨j, hj⟩ : ∃ j, p = j + (i + 1) := ⟨p - (i + 1), by omega⟩
      have e1 : M = p + k + (i + 1) := by omega
      have e2 : n - M = j := by omega
      rw [Nat.le_div_iff_mul_le (by norm_num), e2, e1, hn, hj]
      nlinarith [Nat.zero_le (k * (i + 1)), Nat.zero_le (k ^ 2)]
    have a2 : (2 : ℝ) ^ i ≤ q ^ ((i + 1) ^ 2) := by
      calc (2 : ℝ) ^ i ≤ (q ^ 2) ^ i := pow_le_pow_left₀ (by norm_num) (by nlinarith) _
        _ = q ^ (2 * i) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ q1 (by nlinarith)
    have a3 : q ^ (M * (n - M) + (i + 1) ^ 2) ≤ q ^ (n ^ 2 / 4) := pow_le_pow_right₀ q1 a1
    calc (2 : ℝ) ^ M * q ^ (M * (n - M)) = 2 * 2 ^ (n - n / 2) * q ^ (M * (n - M)) * 2 ^ i := by
          have : (2 : ℝ) ^ M = 2 ^ (n - n / 2) * (2 ^ i * 2) := by rw [← pow_succ, ← pow_add, ← hi]
          rw [this]; ring
      _ ≤ 2 * 2 ^ (n - n / 2) * q ^ (M * (n - M)) * q ^ ((i + 1) ^ 2) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = 2 * 2 ^ (n - n / 2) * q ^ (M * (n - M) + (i + 1) ^ 2) := by rw [pow_add]; ring
      _ ≤ 2 * 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4) := mul_le_mul_of_nonneg_left a3 (by positivity)
      _ = _ := by ring

theorem side_one {n : ℕ} {t : Fin n → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (Th : Finset (Fin n)) : side t Th 1 = Th.filter fun v => t v = 0 ∨ t v = 2 :=
  filter_congr fun v _ => by
    have := hr v
    constructor
    · rintro ⟨r, h⟩; omega
    · rintro (h | h)
      exacts [⟨-1, by omega⟩, ⟨0, by omega⟩]

theorem side_zero {n : ℕ} {t : Fin n → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (Th : Finset (Fin n)) :
    side t Th 0 = Th \ Th.filter fun v => t v = 0 ∨ t v = 2 := by
  ext v
  have := hr v
  rw [side, mem_filter, Finset.mem_sdiff, mem_filter]
  constructor
  · rintro ⟨h, r, h'⟩; exact ⟨h, fun h3 => by omega⟩
  · rintro ⟨h, h'⟩
    have h3 : ¬ (t v = 0 ∨ t v = 2) := fun h3 => h' ⟨h, h3⟩
    rcases (show t v = 1 ∨ t v = 3 by omega) with h4 | h4
    exacts [⟨h, 0, by omega⟩, ⟨h, 1, by omega⟩]

/-- **Lemma "levsum" with `τ = 1/50`**, over the level maps with both sides at least `0.4 n`. -/
theorem lev_tau : ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (X Th : Finset (Fin n)), Th.card + k = n → ∀ q : ℝ, 199 / 100 ≤ q →
    ∑ t ∈ (Lev Xᶜ).filter (fun t => 2 * n ≤ 5 * (side t Th 0).card ∧ 2 * n ≤ 5 * (side t Th 1).card),
      q ^ ((side t Th 0).card * (side t Th 1).card + max (side t Th 0).card (side t Th 1).card * k) *
        (q ^ (-(1 / 50) : ℝ)) ^ ((Lv t Th 0).card * (Lv t Th 3).card) ≤
      4 ^ k * (6 * (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) * 2 ^ (n - k) * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) := by
  filter_upwards [ends_tau] with n hn k X Th hk q h1
  obtain ⟨x0, x1, x2⟩ := tau_x h1
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = q ^ (-(1 / 50) : ℝ) := ⟨_, rfl⟩
  rw [← hx] at x0 x1 x2 ⊢
  have hq : 0 < q := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ((_ : Finset (Fin n)) × (_ : Finset (Fin n)) × Finset (Fin n)) → ℝ, g = fun p =>
    if 2 * n ≤ 5 * (Th \ p.1).card ∧ 2 * n ≤ 5 * p.1.card then
      q ^ ((Th \ p.1).card * p.1.card + max (Th \ p.1).card p.1.card * k) * x ^ (p.2.1.card * p.2.2.card) else 0 := ⟨_, rfl⟩
  have hg0 : ∀ p, 0 ≤ g p := fun p => by rw [hg]; dsimp only; split_ifs <;> positivity
  rw [sum_filter]
  have e1 : ∀ t ∈ Lev Xᶜ, (if 2 * n ≤ 5 * (side t Th 0).card ∧ 2 * n ≤ 5 * (side t Th 1).card then
      q ^ ((side t Th 0).card * (side t Th 1).card + max (side t Th 0).card (side t Th 1).card * k) *
        x ^ ((Lv t Th 0).card * (Lv t Th 3).card) else 0) = g (tri Th t) := by
    intro t ht
    have hr := (mem_Lev.1 ht).1
    simp only [hg, tri, side_one hr, side_zero hr]
  have e2 : ∑ t ∈ Lev Xᶜ, g (tri Th t) ≤ ∑ p ∈ triples Th, 4 ^ k * g p := by
    rw [← sum_fiberwise_of_maps_to (t := triples Th) (g := tri Th) (fun t _ => tri_mem)]
    refine sum_le_sum fun p _ => ?_
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
    have hc : Thᶜ.card = k := by rw [card_compl, Fintype.card_fin]; omega
    have := tri_fiber (X := X) (Th := Th) p
    rw [hc] at this; exact_mod_cast this
  rw [sum_congr rfl e1]
  refine e2.trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have e3 : ∀ P ∈ Th.powerset, ∑ L ∈ P.powerset, ∑ K ∈ (Th \ P).powerset, g ⟨P, L, K⟩ ≤ 6 * E * B := by
    intro P hP
    have hc := card_sdiff_add_card_eq_card (mem_powerset.1 hP)
    simp only [hg]
    by_cases h : 2 * n ≤ 5 * (Th \ P).card ∧ 2 * n ≤ 5 * P.card
    · simp only [if_pos h]
      simp only [← mul_sum]
      obtain ⟨M, hM⟩ : ∃ M, M = max P.card (Th \ P).card := ⟨_, rfl⟩
      have h3 := hn P (Th \ P) x x0 x1 x2 h.1
      rw [← hE, ← hM] at h3
      have h4 : (Th \ P).card * P.card + max (Th \ P).card P.card * k = M * (n - M) := by
        rw [max_comm, ← hM]
        rcases le_total P.card (Th \ P).card with c | c
        · rw [max_eq_right c] at hM
          rw [← hM] at hc ⊢; rw [show n - M = P.card + k by omega]; ring
        · rw [max_eq_left c] at hM
          rw [← hM] at hc ⊢; rw [show n - M = (Th \ P).card + k by omega]; ring
      have h5 := top_term (n := n) (M := M) (by omega) h1
      rw [← hB] at h5
      rw [h4]
      calc _ ≤ q ^ (M * (n - M)) * (3 * E * 2 ^ M) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 3 * E * (2 ^ M * q ^ (M * (n - M))) := by ring
        _ ≤ 3 * E * (2 * B) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    · simp only [if_neg h, sum_const_zero]; positivity
  have e4 : ∑ p ∈ triples Th, g p = ∑ P ∈ Th.powerset, ∑ L ∈ P.powerset, ∑ K ∈ (Th \ P).powerset, g ⟨P, L, K⟩ := by
    unfold triples
    rw [sum_sigma]
    exact sum_congr rfl fun P _ => by rw [sum_sigma]
  rw [e4, ← hE, ← hB]
  refine (sum_le_card_nsmul _ _ _ e3).trans (le_of_eq ?_)
  rw [card_powerset, nsmul_eq_mul, show Th.card = n - k by omega]
  push_cast; ring

end
end QGCR
#print axioms QGCR.ends_tau
#print axioms QGCR.lev_tau
