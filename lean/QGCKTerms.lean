import QGCKWeight
import QGCWsMain

/-! # All terms with small exposed sets (`K ≥ 2`) -/

namespace QGCW
open Finset Filter
open scoped Classical
noncomputable section

/-- Bound for the number of sets with at most `K` elements. -/
def nuS (n K : ℕ) : ℝ := 3 * (n : ℝ) ^ K

theorem nuS_one {n : ℕ} (hn : 1 ≤ n) (K : ℕ) : 1 ≤ nuS n K := by
  have : (1 : ℝ) ≤ (n : ℝ) ^ K := one_le_pow₀ (by exact_mod_cast hn)
  unfold nuS; linarith

theorem nu_bound {n : ℕ} (hn : 1 ≤ n) (K : ℕ) (Th : Finset (Fin n)) :
    ((Th.powerset.filter fun A => A.card ≤ K).card : ℝ) ≤ nuS n K := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < 1 / n := by positivity
  have h1 := small_sets Th K hp (by rw [div_le_one hn']; exact_mod_cast hn)
  have h2 : (1 + 1 / (n : ℝ)) ^ Th.card ≤ 3 := by
    have a1 : (1 + 1 / (n : ℝ)) ^ Th.card ≤ (1 + 1 / (n : ℝ)) ^ n := pow_le_pow_right₀ (by linarith) (by simpa using card_le_univ Th)
    have a2 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
      have a3 := Real.add_one_le_exp (1 / (n : ℝ))
      calc _ ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    linarith [Real.exp_one_lt_d9]
  have h3 : (1 / (n : ℝ))⁻¹ = n := by rw [one_div, inv_inv]
  rw [h3] at h1
  unfold nuS
  refine h1.trans ?_
  rw [mul_comm 3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem half_loss (d k K e : ℕ) (he : e ≤ k) : ((1 / 2 : ℝ) ^ (d - (k + K))) ^ e ≤ (2 ^ K) ^ k * ((1 / 2 : ℝ) ^ (d - k)) ^ e := by
  have h1 : (1 / 2 : ℝ) ^ (d - (k + K)) ≤ 2 ^ K * (1 / 2) ^ (d - k) := by
    have a1 : (1 / 2 : ℝ) ^ (d - (k + K)) = 2 ^ K * (1 / 2) ^ ((d - (k + K)) + K) := by
      rw [pow_add, mul_left_comm, ← mul_pow]; norm_num
    rw [a1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) h1 e).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) he) (by positivity)

theorem loss_all {M Q O P G ν U g g' B C T : ℝ} {k : ℕ} (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hO : 0 ≤ O) (hP : 0 ≤ P) (hG : 0 ≤ G) (hν : 1 ≤ ν)
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT : 1 ≤ T) (h : g' ≤ T ^ k * g) :
    M * (Q * (O * (P * (G * ν) ^ k * (U * g') + B) + C)) ≤ (ν * T) ^ k * (M * (Q * (O * (P * G ^ k * (U * g) + B) + C))) := by
  have hν0 : 0 ≤ ν := by linarith
  have hW : 1 ≤ (ν * T) ^ k := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hν hT)
  have a1 : P * (G * ν) ^ k * (U * g') ≤ (ν * T) ^ k * (P * G ^ k * (U * g)) := by
    calc _ ≤ P * (G * ν) ^ k * (U * (T ^ k * g)) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have a2 := le_mul_of_one_le_left hB hW
  have a3 := le_mul_of_one_le_left hC hW
  calc _ ≤ M * (Q * (O * ((ν * T) ^ k * (P * G ^ k * (U * g)) + (ν * T) ^ k * B) + (ν * T) ^ k * C)) := by gcongr
    _ = _ := by ring

section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 9 for `K ≥ 2`** (balanced level map): the bound of `block_nine` times `(ν 2^K)^k`. -/
theorem block_nineK {d k0 m μ K : ℕ} {X D Y0 Y Δ Th : Finset V} {t : V → ℤ} (hY0 : Y0 ⊆ Y) (hΔ : Δ ⊆ Y) (hΔX : Δ ⊆ Xᶜ)
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) {ν : ℝ} (hν : ((Th.powerset.filter fun A => A.card ≤ K).card : ℝ) ≤ ν) (hν1 : 1 ≤ ν)
    (hTh : Thᶜ = X ∪ (Y ∪ D)) (hB : Bal t Th m) (hd : Thᶜ.card + 10 * m ≤ d) (hμ : ∀ i, (side t Th i).card ≤ μ)
    {σ x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (hσ : (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2 ≤ σ)
    (hlow : ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) ^ 2 ≤ 2 ^ μ * σ * (1 / 2) ^ (d - Thᶜ.card))
    (hcard : ((X ∪ D ∪ Δ).card + 2) / 3 ≤ Thᶜ.card) {a : Finset (V × V) → ℝ}
    {z : ℂ} {Λ ω : ℝ} (hΛ : 1 ≤ Λ) (ha : ∀ J ∈ Js d k0 X Y0 t, a J ≤ 2 ^ X.card * Λ ^ (2 * Thᶜ.card * Fintype.card V) *
      ∑ _S ∈ SsK K d X D Y Δ t J, ‖1 + z‖ ^ (Fm X D Y t J).card)
    (hq : 1 ≤ ‖1 + z‖) (hω : 1 ≤ ω) (hωq : 2 ≤ ω * ‖1 + z‖) (N : ℕ) :
    ∑ J ∈ Js d k0 X Y0 t, a J ≤ (ν * 2 ^ K) ^ Thᶜ.card * (2 ^ X.card * Λ ^ (2 * Thᶜ.card * Fintype.card V) *
      (‖1 + z‖ ^ (Es t Th).card * (ω ^ N *
        (2 ^ (Thᶜ.card * Thᶜ.card) * (12 * (Fintype.card V : ℝ)) ^ Thᶜ.card *
          ((2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - Thᶜ.card)) ^ (((X ∪ D ∪ Δ).card + 2) / 3)) +
        4 * ((2 : ℝ) ^ Th.card) ^ 2 * (1 / 2) ^ (m * m) * 2 ^ (2 * Thᶜ.card * Fintype.card V)) +
        (1 / ‖1 + z‖) ^ N * 2 ^ (2 * Thᶜ.card * Fintype.card V)))) := by
  have hσ0 : 0 ≤ σ := (by positivity : (0 : ℝ) ≤ (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2).trans hσ
  have hΛ0 : 0 < Λ := by linarith
  have hω0 : 0 < ω := by linarith
  refine (blockK hΔ hTh hΛ ha hq hω hωq N).trans ?_
  have h2 := nineK (d := d) (k0 := k0) hY0 hΔ hΔX hr hν hTh hB hd hμ h0 h1 hσ (hlow.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)))
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  have hq0 : 0 < q := by linarith
  have h3 : (q / 2) ^ (Es t Th).card * 2 ^ (Es t Th).card = q ^ (Es t Th).card := by rw [← mul_pow]; congr 1; ring
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) le_rfl) (by positivity)) ?_
  refine le_trans (le_of_eq ?_) (loss_all (M := 2 ^ X.card * Λ ^ (2 * Thᶜ.card * Fintype.card V)) (Q := q ^ (Es t Th).card) (O := ω ^ N)
    (P := 2 ^ (Thᶜ.card * Thᶜ.card)) (G := 12 * (Fintype.card V : ℝ)) (ν := ν) (U := (2 ^ μ * σ) ^ Thᶜ.card)
    (B := 4 * ((2 : ℝ) ^ Th.card) ^ 2 * (1 / 2) ^ (m * m) * 2 ^ (2 * Thᶜ.card * Fintype.card V))
    (C := (1 / q) ^ N * 2 ^ (2 * Thᶜ.card * Fintype.card V)) (T := 2 ^ K) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hν1 (by positivity) (by positivity) (by positivity) (one_le_pow₀ (by norm_num)) (half_loss d Thᶜ.card K _ hcard))
  rw [← h3]; ring

end gen

variable {n : ℕ}

theorem block_numK (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (δ : ℝ) (w : ℕ → ℂ), 0 ≤ δ → δ ≤ 1 / 10 ^ 6 →
    (1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ) ≤ 1 + 1 / 10 ^ 6 → Wt K δ w → ∀ z : ℂ, ‖z - 1‖ ≤ δ →
    ∀ (k0 : ℕ) (X D Y0 Δ : Finset (Fin n)), Δ ⊆ Xᶜ →
    1 ≤ (X ∪ ((Y0 ∪ Δ) ∪ D)).card → ((X ∪ ((Y0 ∪ Δ) ∪ D)).card : ℝ) ≤ 1 / 10 ^ 15 * n → Y0.card ≤ 8 * X.card →
    ∑ t ∈ Lev Xᶜ, ∑ J ∈ Js (n / 100) k0 X Y0 t, ‖termK w (n / 100) k0 z X t J Δ D‖ ≤
      (4 * (nuS n K * 2 ^ K * btS ^ n)) ^ (X ∪ ((Y0 ∪ Δ) ∪ D)).card * (57 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4))) := by
  filter_upwards [num_bal, num_unbal, num_sig, eventually_ge_atTop (10 ^ 10)] with n h1 h2 h3 hn δ w hδ0 hδ1 hΛ hw z hz k0 X D Y0 Δ hΔX hk1 hk hY
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Y0 ∪ Δ := ⟨_, rfl⟩
  rw [← hYd] at hk1 hk ⊢
  have hY0 : Y0 ⊆ Y := hYd ▸ subset_union_left
  have hΔ : Δ ⊆ Y := hYd ▸ subset_union_right
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ (Y ∪ D))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ (Y ∪ D) := by rw [hTh, compl_compl]
  obtain ⟨k, hkd⟩ : ∃ k, k = Thᶜ.card := ⟨_, rfl⟩
  rw [← hThc, ← hkd] at hk1 hk ⊢
  have hcard : Th.card + k = n := by
    have h := card_le_univ Th
    rw [hkd, card_compl]; rw [Fintype.card_fin] at h ⊢; omega
  have hXk : X.card ≤ k := by rw [hkd, hThc]; exact card_le_card subset_union_left
  have ha : k ≤ 9 * (X ∪ D ∪ Δ).card := by
    have e1 : k ≤ (X ∪ D ∪ Δ).card + Y0.card := by
      rw [hkd, hThc, hYd]
      refine (card_le_card fun v => ?_).trans (card_union_le _ _)
      simp only [mem_union]; tauto
    have e2 : X.card ≤ (X ∪ D ∪ Δ).card := card_le_card (subset_union_left.trans subset_union_left)
    omega
  have ha2 : (X ∪ D ∪ Δ).card ≤ k := by
    rw [hkd, hThc, hYd]
    refine card_le_card fun v => ?_
    simp only [mem_union]; tauto
  have hqr := q_range (z := z) (hz.trans (hδ1.trans (by norm_num)))
  obtain ⟨hzn, hq2, -⟩ := norm_facts (hz.trans hδ1)
  have hzn' := (norm_facts hz).1
  have hA : ∀ t ∈ Lev Xᶜ, ∀ J ∈ Js (n / 100) k0 X Y0 t, ‖termK w (n / 100) k0 z X t J Δ D‖ ≤
      2 ^ X.card * (1 + 1 / 10 ^ 6) ^ (2 * Thᶜ.card * Fintype.card (Fin n)) *
        ∑ _S ∈ SsK K (n / 100) X D Y Δ t J, ‖1 + z‖ ^ (Fm X D Y t J).card := fun t ht J hJ =>
    termK_norm hδ0 (hδ1.trans (by norm_num)) hw (mem_Lev.1 ht).1 hYd hThc hzn' (by linarith [hqr.1]) hΛ hJ
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hqd] at hqr hq2 ⊢
  have hq1 : 1 ≤ q := by linarith [hqr.1]
  have hq0 : 0 < q := by linarith
  have hωq : 2 ≤ (1 + 1 / 10 ^ 6) * q := by linarith [hqr.1]
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈(1 / 10 ^ 7 : ℝ) * n⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 / 10 ^ 7 * (n : ℝ) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 1 / 10 ^ 7 * n + 1 := by rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hb : 0 < btS ^ (n * k) := pow_pos btS_pos _
  obtain ⟨W, hW⟩ : ∃ W, W = (nuS n K * 2 ^ K) ^ k := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by rw [hW]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (nuS_one hn1 K) (one_le_pow₀ (by norm_num)))
  have hW0 : 0 ≤ W := by linarith
  have key : ∀ t ∈ Lev Xᶜ, ∑ J ∈ Js (n / 100) k0 X Y0 t, ‖termK w (n / 100) k0 z X t J Δ D‖ ≤
      W * (btS ^ (n * k) * q ^ ((Es t Th).card + max (side t Th 0).card (side t Th 1).card * k) +
        q ^ (n ^ 2 / 4) * btS ^ (n * k) * (1 / 4) ^ n) := by
    intro t ht
    have hr := (mem_Lev.1 ht).1
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
    rw [← hμ]
    have p1 : 0 ≤ btS ^ (n * k) * q ^ ((Es t Th).card + μ * k) := by positivity
    have p2 : 0 ≤ q ^ (n ^ 2 / 4) * btS ^ (n * k) * (1 / 4) ^ n := by positivity
    by_cases hB : Bal t Th m
    · have hd : Thᶜ.card + 10 * m ≤ n / 100 := by
        have : ((k + 10 * m : ℕ) : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by push_cast; linarith [(d_real n).1]
        rw [← hkd]; exact_mod_cast this
      have hμ2 : Th.card ≤ 2 * μ := by rw [hμ]; exact side_two t Th
      have hμn : μ ≤ n := by
        have e : ∀ i, (side t Th i).card ≤ n := fun i => (card_le_univ _).trans (by rw [Fintype.card_fin])
        rw [hμ]; exact max_le (e 0) (e 1)
      obtain ⟨s1, s2⟩ := h3 k Th.card μ m hcard hk hμ2 hm2
      have g := block_nineK (d := n / 100) (k0 := k0) (m := m) (μ := μ) (K := K) hY0 hΔ hΔX hr (nu_bound hn1 K Th) (nuS_one hn1 K) hThc hB hd
        (fun i => by rw [hμ]; exact side_max t Th i) (x := 1 / 10 ^ 7) (by norm_num) (by norm_num) s1
        (by rw [← hkd]; exact s2) (by rw [← hkd]; omega) (z := z) (Λ := 1 + 1 / 10 ^ 6) (ω := 1 + 1 / 10 ^ 6) (by norm_num) (hA t ht)
        (by rw [← hqd]; exact hq1) (by norm_num) (by rw [← hqd]; exact hωq) (4 * k * n)
      have e1 : Th.card = n - k := by omega
      rw [← hkd, ← hqd, Fintype.card_fin, e1, ← hW] at g
      have g2 := h1 k X.card (X ∪ D ∪ Δ).card μ m q hk1 hk hXk ha hμn hm1 hq1 hωq
      have g3 := mul_le_mul_of_nonneg_left g2 (pow_nonneg hq0.le (Es t Th).card)
      have g4 : q ^ (Es t Th).card * (q ^ (μ * k) * btS ^ (n * k)) = btS ^ (n * k) * q ^ ((Es t Th).card + μ * k) := by
        rw [pow_add]; ring
      rw [g4] at g3
      refine g.trans (mul_le_mul_of_nonneg_left ?_ hW0)
      rw [mul_left_comm]
      linarith [g3]
    · have hE : (Es t Th).card + m * m ≤ n ^ 2 / 4 := by
        have hT : Th.card ≤ n := by omega
        rcases unbal (fun v _ => hr v) hB with h | h
        · exact h.trans (Nat.div_le_div_right (Nat.pow_le_pow_left hT 2))
        · have hm3 : m * 10 ^ 6 ≤ n := by
            have : ((m * 10 ^ 6 : ℕ) : ℝ) ≤ n := by push_cast; linarith
            exact_mod_cast this
          have a1 := Nat.mul_le_mul_right n hm3
          have a2 : m * m ≤ m * n := Nat.mul_le_mul_left m (by omega)
          have a3 : m * Th.card ≤ m * n := Nat.mul_le_mul_left m hT
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          nlinarith
      have g := blockK (d := n / 100) (k0 := k0) (K := K) (t := t) hΔ hThc (z := z) (Λ := 1 + 1 / 10 ^ 6) (ω := 1 + 1 / 10 ^ 6) (by norm_num) (hA t ht)
        (by rw [← hqd]; exact hq1) (by norm_num) (by rw [← hqd]; exact hωq) (4 * k * n)
      have hAc := adm_countK (d := n / 100) (k0 := k0) (K := K) (Y0 := Y0) (Δ := Δ) (t := t) hThc
      have g2 := h2 k X.card m (Es t Th).card q hk1 hk hXk hm1 hE hq1 hωq
      rw [← hkd, ← hqd, Fintype.card_fin] at g
      rw [← hkd, Fintype.card_fin] at hAc
      refine (g.trans (le_trans ?_ g2)).trans ((by linarith : q ^ (n ^ 2 / 4) * btS ^ (n * k) * (1 / 4) ^ n ≤
        btS ^ (n * k) * q ^ ((Es t Th).card + μ * k) + q ^ (n ^ 2 / 4) * btS ^ (n * k) * (1 / 4) ^ n).trans
          (le_mul_of_one_le_left (add_nonneg p1 p2) hW1))
      refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hAc ?_) le_rfl) ?_ <;> positivity
  refine (sum_le_sum key).trans ?_
  have hfin : ∑ t ∈ Lev Xᶜ, (btS ^ (n * k) * q ^ ((Es t Th).card + max (side t Th 0).card (side t Th 1).card * k) +
        q ^ (n ^ 2 / 4) * btS ^ (n * k) * (1 / 4) ^ n) ≤ (4 * btS ^ n) ^ k * (57 * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have s1 := lev_sum X Th hcard hqr.1 hqr.2
    have s2 := Lev_cardR (n := n) Xᶜ
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = q ^ (n ^ 2 / 4) := ⟨_, rfl⟩
    have hQ0 : 0 < Q := by rw [hQ]; positivity
    rw [← hQ] at s1 ⊢
    have c1 : (2 : ℝ) ^ (n - k) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have c2 : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
    have c3 : (1 : ℝ) ≤ 4 ^ k * (2 ^ n * 2 ^ (n - n / 2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
    calc _ ≤ btS ^ (n * k) * (4 ^ k * (56 * 2 ^ (n - k) * (2 ^ (n - n / 2) * Q))) +
          4 ^ n * (Q * btS ^ (n * k) * (1 / 4) ^ n) :=
          add_le_add (mul_le_mul_of_nonneg_left s1 hb.le) (mul_le_mul_of_nonneg_right s2 (by positivity))
      _ ≤ btS ^ (n * k) * (4 ^ k * (56 * 2 ^ n * (2 ^ (n - n / 2) * Q))) +
          (btS ^ (n * k) * Q) * (4 ^ k * (2 ^ n * 2 ^ (n - n / 2))) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) hb.le
            linarith
          · calc _ = (btS ^ (n * k) * Q) * (4 ^ n * (1 / 4) ^ n) := by ring
              _ = (btS ^ (n * k) * Q) * 1 := by rw [c2]
              _ ≤ _ := mul_le_mul_of_nonneg_left c3 (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hfin hW0).trans (le_of_eq ?_)
  rw [hW, ← mul_assoc, ← mul_pow]; congr 2; ring

/-! ## The sum over the exposed sets -/

theorem regroupK (d k0 : ℕ) (X : Finset (Fin n)) (t : Fin n → ℤ) (F : Finset (Fin n × Fin n) → ℝ) (h0 : ∀ J, psiJ d k0 X t J = 0 → F J = 0) :
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J), F J =
    ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ 8 * X.card), ∑ J ∈ Js d k0 X Y t, F J := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ 8 * X.card)
    (g := fun J => Yp d k0 X t J) (fun J _ => mem_filter.2 ⟨mem_univ _, Yp_sub _ _ _ _ _, Yp_card _ _ _ _ _⟩)]
  refine sum_congr rfl fun Y _ => (sum_subset (fun J hJ => ?_) fun J hJ hn => ?_).symm
  · obtain ⟨b1, -, b2⟩ := (mem_filter.1 hJ).2
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, b1⟩, b2⟩
  · obtain ⟨b1, b2⟩ := mem_filter.1 hJ
    exact h0 J (by_contra fun hc => hn (mem_filter.2 ⟨mem_univ _, (mem_filter.1 b1).2, hc, b2⟩))

theorem regroup2 (w : ℕ → ℂ) (d k0 : ℕ) (z : ℂ) (X : Finset (Fin n)) (t : Fin n → ℤ) (c1 : Finset (Fin n) → Prop)
    (c2 : Finset (Fin n) → Finset (Fin n) → Prop) [DecidablePred c1] [∀ Δ, DecidablePred (c2 Δ)] :
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset.filter c1,
      ∑ D ∈ (Xᶜ \ (Yp d k0 X t J ∪ Δ)).powerset.filter (c2 Δ), ‖termK w d k0 z X t J Δ D‖ =
    ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ 8 * X.card), ∑ Δ ∈ Xᶜ.powerset.filter c1,
      ∑ D ∈ (Xᶜ \ (Y ∪ Δ)).powerset.filter (c2 Δ), ∑ J ∈ Js d k0 X Y t, ‖termK w d k0 z X t J Δ D‖ := by
  rw [regroupK d k0 X t _ fun J h => sum_eq_zero fun Δ _ => sum_eq_zero fun D _ => by unfold termK; rw [h]; simp]
  refine sum_congr rfl fun Y _ => ?_
  have h1 : ∑ J ∈ Js d k0 X Y t, ∑ Δ ∈ Xᶜ.powerset.filter c1, ∑ D ∈ (Xᶜ \ (Yp d k0 X t J ∪ Δ)).powerset.filter (c2 Δ),
      ‖termK w d k0 z X t J Δ D‖ = ∑ J ∈ Js d k0 X Y t, ∑ Δ ∈ Xᶜ.powerset.filter c1, ∑ D ∈ (Xᶜ \ (Y ∪ Δ)).powerset.filter (c2 Δ),
      ‖termK w d k0 z X t J Δ D‖ := sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2.2.2]
  rw [h1, sum_comm]
  exact sum_congr rfl fun Δ _ => sum_comm

/-- `κ = 2^(-n/8500)`: weight per exposed element in the last sum. -/
def kS (n : ℕ) : ℝ := (2 : ℝ) ^ (-((n : ℝ) / 8500))
theorem kS_pos (n : ℕ) : 0 < kS n := Real.rpow_pos_of_pos (by norm_num) _
theorem kS_le (n : ℕ) : kS n ≤ 1 := by
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

theorem rho_le (K : ℕ) : ∀ᶠ n : ℕ in atTop, 4 * (nuS n K * 2 ^ K * btS ^ n) ≤ kS n ^ 2 := by
  have hε : (0 : ℝ) < 1 / (10 ^ 6 * (K + 1)) := by positivity
  filter_upwards [lin_exp 1 hε, lin_exp (12 * 2 ^ K) (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num), eventually_ge_atTop 1] with n h1 h2 hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [one_mul] at h1
  have g1 : (n : ℝ) ^ K ≤ (2 : ℝ) ^ (1 / 10 ^ 6 * (n : ℝ)) := by
    refine pw (by positivity) h1 ?_
    have : 1 / (10 ^ 6 * ((K : ℝ) + 1)) * n * K = 1 / 10 ^ 6 * n * (K / (K + 1)) := by field_simp
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith
  have g2 : (12 * 2 ^ K : ℝ) ≤ (2 : ℝ) ^ (1 / 10 ^ 6 * (n : ℝ)) := (le_mul_of_one_le_right (by positivity) hn').trans h2
  have g3 : btS ^ n ≤ (2 : ℝ) ^ (-(1 / 4000) * (n : ℝ)) := pw btS_pos.le (le_of_eq rfl) le_rfl
  have g4 : kS n ^ 2 = (2 : ℝ) ^ (-((n : ℝ) / 8500) * 2) := by
    unfold kS; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have g5 : 4 * (nuS n K * 2 ^ K * btS ^ n) = (12 * 2 ^ K) * ((n : ℝ) ^ K * btS ^ n) := by unfold nuS; ring
  rw [g5, g4]
  have hb := pow_pos btS_pos n
  exact (mm g2 (mm g1 g3 hb.le) (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

theorem pow_small {x : ℝ} {M : ℕ} (h0 : 0 ≤ x) (h : (M : ℝ) * x ≤ 1 / 2) (h1 : x ≤ 1) : (1 + x) ^ M ≤ 1 + 2 * (M * x) := by
  have a1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) M
  have a2 : (1 + x) ^ M * (1 + -x) ^ M ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have a3 : 0 ≤ (1 + x) ^ M := by positivity
  have a4 : 0 ≤ (M : ℝ) * x := by positivity
  have a5 := mul_le_mul_of_nonneg_left a1 a3
  nlinarith

theorem kS_end : ∀ᶠ n : ℕ in atTop, ∀ (q : ℝ), 0 ≤ q →
    (((1 + kS n) ^ n) ^ 4 - 1) * (57 * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) ≤
      (2 : ℝ) ^ (-((n : ℝ) / 9000)) * (3 / 4 * (q ^ (n ^ 2 / 4) * ((n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2)))) := by
  filter_upwards [lin_exp 40 (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num), eventually_ge_atTop 1] with n h1 hn q hq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have k0 := kS_pos n
  have c1 : 40 * (n : ℝ) * kS n ≤ 1 := by
    refine (mm h1 (le_of_eq rfl) k0.le).trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have c2 : (40 * (n : ℝ)) * ((40 * (n : ℝ)) * kS n) ≤ (2 : ℝ) ^ (-((n : ℝ) / 9000)) := by
    refine (mm h1 (mm h1 (le_of_eq rfl) k0.le) (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have c3 : ((1 + kS n) ^ n) ^ 4 ≤ 1 + 8 * (n * kS n) := by
    rw [← pow_mul]
    have := pow_small (x := kS n) (M := n * 4) k0.le (by push_cast; nlinarith) (kS_le n)
    push_cast at this; linarith
  have c4 := choose_mid n
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (n.choose (n / 2) : ℝ) := ⟨_, rfl⟩
  rw [← hc] at c4 ⊢
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (2 : ℝ) ^ (-((n : ℝ) / 9000)) := ⟨_, rfl⟩
  rw [← hg] at c2 ⊢
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (n - n / 2) * q ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have c5 : 8 * (n * kS n) * (57 * 2 ^ n) ≤ g * (3 / 4 * c) := by
    calc _ ≤ 8 * (n * kS n) * (57 * ((n + 1) * c)) := by gcongr
      _ ≤ 8 * (n * kS n) * (57 * ((2 * n) * c)) := by gcongr; linarith
      _ = 912 / 1600 * ((40 * (n : ℝ)) * ((40 * (n : ℝ)) * kS n)) * c := by ring
      _ ≤ 912 / 1600 * g * c := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (by rw [hg]; exact Real.rpow_nonneg (by norm_num) _ : (0 : ℝ) ≤ g) hc0]
  calc _ = (((1 + kS n) ^ n) ^ 4 - 1) * (57 * 2 ^ n) * P := by rw [hP]; ring
    _ ≤ 8 * (n * kS n) * (57 * 2 ^ n) * P := by gcongr; linarith
    _ ≤ g * (3 / 4 * c) * P := by gcongr
    _ = _ := by rw [hP]; ring

theorem quad_sum {α : Type*} (s : Finset α) (a b c d : α → ℝ) :
    ∑ X ∈ s, ∑ Y ∈ s, ∑ Δ ∈ s, ∑ D ∈ s, a X * b Y * c Δ * d D = (∑ X ∈ s, a X) * (∑ Y ∈ s, b Y) * (∑ Δ ∈ s, c Δ) * (∑ D ∈ s, d D) := by
  simp only [← mul_sum, ← sum_mul]

/-- **All terms with small exposed sets**, `K ≥ 2`. -/
theorem small_termsK (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (δ : ℝ) (w : ℕ → ℂ), 0 ≤ δ → δ ≤ 1 / 10 ^ 6 →
    (1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ) ≤ 1 + 1 / 10 ^ 6 → Wt K δ w → ∀ z : ℂ, ‖z - 1‖ ≤ δ → ∀ k0 : ℕ,
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun Δ => (Δ.card : ℝ) ≤ 1 / (4 * 10 ^ 15) * n),
          ∑ D ∈ (Xᶜ \ (Yp (n / 100) k0 X t J ∪ Δ)).powerset.filter
            (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n),
            ‖termK w (n / 100) k0 z X t J Δ D‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 9000)) * ‖T n z‖ := by
  filter_upwards [block_numK K, kS_end, rho_le K, eventually_ge_atTop 1] with n h1 h2 hρ hn δ w hδ0 hδ1 hΛ hw z hz k0
  have h1 := h1 δ w hδ0 hδ1 hΛ hw z hz k0
  have h2 := h2 ‖1 + z‖ (norm_nonneg _)
  have hT := T_lower (n := n) (hz.trans (hδ1.trans (by norm_num : (1 / 10 ^ 6 : ℝ) ≤ 1 / 100)))
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 57 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = kS n := ⟨_, rfl⟩
  have κ0 : 0 < κ := hκ ▸ kS_pos n
  have κ1 : κ ≤ 1 := hκ ▸ kS_le n
  have ρ0 : 0 ≤ 4 * (nuS n K * 2 ^ K * btS ^ n) := by
    have := btS_pos; have := nuS_one hn K; positivity
  simp only [← hB] at h1 h2
  rw [← hκ] at h2 hρ
  refine le_trans ?_ (h2.trans (mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg (by norm_num) _)))
  obtain ⟨e, he⟩ : ∃ e : Finset (Fin n) → ℝ, e = fun X => if X = ∅ then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ, g = fun X Y Δ D =>
    κ ^ X.card * κ ^ Y.card * κ ^ Δ.card * κ ^ D.card - e X * e Y * e Δ * e D := ⟨_, rfl⟩
  have hg0 : ∀ X Y Δ D, 0 ≤ g X Y Δ D := by
    intro X Y Δ D
    have k : ∀ S : Finset (Fin n), 0 ≤ e S ∧ e S ≤ κ ^ S.card := fun S => by
      rw [he]
      by_cases a : S = ∅
      · simp [a]
      · simp only [a, if_false]; exact ⟨le_rfl, by positivity⟩
    rw [hg]
    refine sub_nonneg.2 ?_
    have := (k X).1; have := (k Y).1; have := (k Δ).1; have := (k D).1
    exact mul_le_mul (mul_le_mul (mul_le_mul (k X).2 (k Y).2 (k Y).1 (by positivity)) (k Δ).2 (k Δ).1 (by positivity)) (k D).2 (k D).1 (by positivity)
  have hgs : ∑ X, ∑ Y, ∑ Δ, ∑ D, g X Y Δ D = ((1 + κ) ^ n) ^ 4 - 1 := by
    have a1 : ∑ X : Finset (Fin n), κ ^ X.card = (1 + κ) ^ n := by
      have := sum_pow_card (univ : Finset (Fin n)) κ
      rwa [powerset_univ, card_univ, Fintype.card_fin] at this
    have a2 : ∑ X : Finset (Fin n), e X = 1 := by rw [he]; simp
    rw [hg]
    simp only [sum_sub_distrib]
    rw [quad_sum, quad_sum, a1, a2]; ring
  rw [← hgs, sum_mul]
  refine (sum_le_sum (g := fun X => (∑ Y, ∑ Δ, ∑ D, g X Y Δ D) * B) fun X hX => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun X _ _ =>
      mul_nonneg (sum_nonneg fun Y _ => sum_nonneg fun Δ _ => sum_nonneg fun D _ => hg0 X Y Δ D) hB0)
  have hXc := (mem_filter.1 hX).2
  rw [sum_congr rfl fun t _ => regroup2 w (n / 100) k0 z X t (fun Δ => (Δ.card : ℝ) ≤ 1 / (4 * 10 ^ 15) * n)
    (fun Δ D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n), sum_comm, sum_mul]
  refine (sum_le_sum (g := fun Y => (∑ Δ, ∑ D, g X Y Δ D) * B) fun Y hY => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Y _ _ => mul_nonneg (sum_nonneg fun Δ _ => sum_nonneg fun D _ => hg0 X Y Δ D) hB0)
  rw [sum_comm, sum_mul]
  refine (sum_le_sum (g := fun Δ => (∑ D, g X Y Δ D) * B) fun Δ hΔ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Δ _ _ => mul_nonneg (sum_nonneg fun D _ => hg0 X Y Δ D) hB0)
  rw [sum_comm, sum_mul]
  refine (sum_le_sum (g := fun D => g X Y Δ D * B) fun D hD => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun D _ _ => mul_nonneg (hg0 X Y Δ D) hB0)
  obtain ⟨b1, b2⟩ := (mem_filter.1 hY).2
  obtain ⟨d1, d2⟩ := mem_filter.1 hΔ
  have d1 := mem_powerset.1 d1
  obtain ⟨c1, c2, c3⟩ := mem_filter.1 hD
  have c1 := mem_powerset.1 c1
  obtain ⟨U, hU⟩ : ∃ U, U = X ∪ ((Y ∪ Δ) ∪ D) := ⟨_, rfl⟩
  have s1 : X ⊆ U := hU ▸ subset_union_left
  have s2 : Y ⊆ U := hU ▸ (subset_union_left.trans subset_union_left).trans subset_union_right
  have s3 : Δ ⊆ U := hU ▸ (subset_union_right.trans subset_union_left).trans subset_union_right
  have s4 : D ⊆ U := hU ▸ subset_union_right.trans subset_union_right
  have dj1 : Disjoint (Y ∪ Δ) D := disjoint_left.2 fun v v1 v2 => (mem_sdiff.1 (c1 v2)).2 v1
  have dj2 : Disjoint X ((Y ∪ Δ) ∪ D) := disjoint_left.2 fun v v1 v2 => by
    rcases mem_union.1 v2 with v2 | v2
    · rcases mem_union.1 v2 with v2 | v2
      · exact mem_compl.1 (b1 v2) v1
      · exact mem_compl.1 (d1 v2) v1
    · exact mem_compl.1 (mem_sdiff.1 (c1 v2)).1 v1
  have hUc : U.card = X.card + ((Y ∪ Δ).card + D.card) := by
    rw [hU, card_union_of_disjoint dj2, card_union_of_disjoint dj1]
  have hU1 : 1 ≤ U.card := by
    by_contra hc
    have h0 : U = ∅ := card_eq_zero.1 (by omega)
    rw [h0] at s1 s3 s4
    exact c2 ⟨subset_empty.1 s1, subset_empty.1 s3, subset_empty.1 s4⟩
  have u1 : Y.card ≤ (Y ∪ Δ).card := card_le_card subset_union_left
  have u2 : Δ.card ≤ (Y ∪ Δ).card := card_le_card subset_union_right
  have u3 : (Y ∪ Δ).card ≤ Y.card + Δ.card := card_union_le _ _
  have hU2 : (U.card : ℝ) ≤ 1 / 10 ^ 15 * n := by
    have b2' : (Y.card : ℝ) ≤ 8 * X.card := by exact_mod_cast b2
    have u3' : ((Y ∪ Δ).card : ℝ) ≤ Y.card + Δ.card := by exact_mod_cast u3
    have hn0 : (0 : ℝ) ≤ n := by positivity
    rw [hUc]; push_cast; linarith
  have h3 := h1 X D Y Δ d1 (hU ▸ hU1) (hU ▸ hU2) b2
  rw [← hU] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ hB0)
  have h0 : e X * e Y * e Δ * e D = 0 := by
    rw [he]
    by_cases a1 : X = ∅
    · by_cases a2 : Δ = ∅
      · have a3 : D ≠ ∅ := fun h => c2 ⟨a1, a2, h⟩
        simp [a3]
      · simp [a2]
    · simp [a1]
  rw [hg]
  simp only [h0, sub_zero]
  rw [← pow_add, ← pow_add, ← pow_add]
  refine (pow_le_pow_left₀ ρ0 hρ _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one κ0.le κ1 (by omega)

end
end QGCW
#print axioms QGCW.block_numK
#print axioms QGCW.small_termsK
