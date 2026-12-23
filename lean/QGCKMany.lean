import QGCKTerms

/-! # Absolute terms for `K ≥ 2`: many poor elements, many low elements, not quasi-random -/

namespace QGCW
open Finset Filter
open scoped Classical
noncomputable section

section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The relation "poor pair" is symmetric, so there are closed subsets of every size up to one. -/
theorem closed_sub {K : ℕ} {S : Finset (V × V)} {t : V → ℤ} {Δ : Finset V} (h : Poor K S t Δ) :
    ∀ s ≤ Δ.card, ∃ Δ0 ⊆ Δ, s ≤ Δ0.card ∧ Δ0.card ≤ s + 1 ∧ Poor K S t Δ0 := by
  intro s
  induction s with
  | zero => exact fun _ => ⟨∅, empty_subset _, by simp, by simp, fun x hx => absurd hx (notMem_empty _)⟩
  | succ s ih =>
    intro hs
    obtain ⟨Δ0, h1, h2, h3, h4⟩ := ih (by omega)
    by_cases hc : s + 1 ≤ Δ0.card
    · exact ⟨Δ0, h1, hc, by omega, h4⟩
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Δ, x ∉ Δ0 := by
      by_contra hn
      have h5 : Δ ⊆ Δ0 := fun x hx => by_contra fun k => hn ⟨x, hx, k⟩
      have := card_le_card h5; omega
    obtain ⟨y, hy, k1, k2, k3⟩ := h x hx
    have c1 : (insert x Δ0).card = Δ0.card + 1 := card_insert_of_notMem hx0
    have c2 := card_insert_le y (insert x Δ0)
    have c3 : (insert x Δ0).card ≤ (insert y (insert x Δ0)).card := card_le_card (subset_insert _ _)
    refine ⟨insert y (insert x Δ0), insert_subset hy (insert_subset hx h1), by omega, by omega, fun u hu => ?_⟩
    rcases mem_insert.1 hu with e | hu
    · rw [e]
      obtain ⟨c, hc⟩ := k2
      exact ⟨x, mem_insert_of_mem (mem_insert_self _ _), k1.symm, ⟨-c, by omega⟩, by rwa [inter_comm]⟩
    rcases mem_insert.1 hu with e | hu
    · rw [e]; exact ⟨y, mem_insert_self _ _, k1, k2, k3⟩
    · obtain ⟨v, hv, g⟩ := h4 u hu
      exact ⟨v, mem_insert_of_mem (mem_insert_of_mem hv), g⟩

theorem es_mu {t : V → ℤ} {Th : Finset V} (hr : ∀ v ∈ Th, 0 ≤ t v ∧ t v ≤ 3) {k n : ℕ} (hk : Th.card + k = n) :
    (Es t Th).card + max (side t Th 0).card (side t Th 1).card * k ≤ n ^ 2 / 4 := by
  have h1 := card_Es_levels hr
  have h2 := card_levels hr
  have h3 : (side t Th 0).card ≤ (Lv t Th 1).card + (Lv t Th 3).card := by
    refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
    obtain ⟨a, c, hc⟩ := mem_filter.1 hv
    have := hr v a
    rw [mem_union, mem_Lv, mem_Lv]
    rcases (show t v = 1 ∨ t v = 3 by omega) with h | h
    exacts [Or.inl ⟨a, h⟩, Or.inr ⟨a, h⟩]
  have h4 : (side t Th 1).card ≤ (Lv t Th 0).card + (Lv t Th 2).card := by
    refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
    obtain ⟨a, c, hc⟩ := mem_filter.1 hv
    have := hr v a
    rw [mem_union, mem_Lv, mem_Lv]
    rcases (show t v = 0 ∨ t v = 2 by omega) with h | h
    exacts [Or.inl ⟨a, h⟩, Or.inr ⟨a, h⟩]
  obtain ⟨p, hp⟩ : ∃ p, p = (Lv t Th 0).card + (Lv t Th 2).card := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (Lv t Th 1).card + (Lv t Th 3).card := ⟨_, rfl⟩
  rw [← hp] at h1 h2 h4
  rw [← hq] at h1 h2 h3
  have h5 : (Es t Th).card ≤ p * q := by omega
  rcases le_total p q with h | h
  · have a1 : max (side t Th 0).card (side t Th 1).card ≤ q := max_le h3 (h4.trans h)
    have a2 := Nat.mul_le_mul_right k a1
    have a3 := mul_le_N (show q + (p + k) = n by omega)
    nlinarith
  · have a1 : max (side t Th 0).card (side t Th 1).card ≤ p := max_le (h3.trans h) h4
    have a2 := Nat.mul_le_mul_right k a1
    have a3 := mul_le_N (show p + (q + k) = n by omega)
    nlinarith

end gen

theorem quarter_cast (n : ℕ) : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
  have : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le _ _
  have : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast this
  linarith

/-- The number of admissible diagrams with a poor set of about `n / (4·10^15)` elements. -/
theorem admK_small (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (k0 : ℕ) (X Y0 Δ : Finset (Fin n)) (t : Fin n → ℤ), (∀ v, 0 ≤ t v ∧ t v ≤ 3) →
    Δ ⊆ Xᶜ → (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n → Y0.card ≤ 8 * X.card → 1 / (4 * 10 ^ 15) * (n : ℝ) - 1 ≤ Δ.card →
    (Δ.card : ℝ) ≤ 1 / (4 * 10 ^ 15) * n + 1 →
    ((univ.filter fun H => AdmK (n / 100) k0 K X ∅ Y0 (Y0 ∪ Δ) Δ t H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 20) * (n : ℝ) ^ 2) := by
  filter_upwards [num_bal, num_sig, rho_le K, eventually_ge_atTop (10 ^ 30)] with n h1 h3 hρ hn k0 X Y0 Δ t hr hΔX hX hY hΔ1 hΔ2
  have hn' : (10 : ℝ) ^ 30 ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have n2 : (10 : ℝ) ^ 30 * n ≤ (n : ℝ) ^ 2 := by nlinarith
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Y0 ∪ Δ := ⟨_, rfl⟩
  rw [← hYd]
  have hY0 : Y0 ⊆ Y := hYd ▸ subset_union_left
  have hΔ : Δ ⊆ Y := hYd ▸ subset_union_right
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ (Y ∪ ∅))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ (Y ∪ ∅) := by rw [hTh, compl_compl]
  obtain ⟨k, hkd⟩ : ∃ k, k = Thᶜ.card := ⟨_, rfl⟩
  have hcard : Th.card + k = n := by
    have h := card_le_univ Th
    rw [hkd, card_compl]; rw [Fintype.card_fin] at h ⊢; omega
  have ha : k ≤ (X ∪ ∅ ∪ Δ).card + Y0.card := by
    rw [hkd, hThc, hYd]
    refine (card_le_card fun v => ?_).trans (card_union_le _ _)
    simp only [mem_union]; tauto
  have hX2 : X.card ≤ (X ∪ ∅ ∪ Δ).card := card_le_card (subset_union_left.trans subset_union_left)
  have ha3 : (X ∪ ∅ ∪ Δ).card ≤ X.card + Δ.card := (card_union_le _ _).trans (by rw [union_empty])
  have ha2 : (X ∪ ∅ ∪ Δ).card ≤ k := by
    rw [hkd, hThc, hYd]
    refine card_le_card fun v => ?_
    simp only [mem_union]; tauto
  have hΔk : Δ.card ≤ k := by
    rw [hkd, hThc]; exact card_le_card ((hΔ.trans subset_union_left).trans subset_union_right)
  have hΔk' : (Δ.card : ℝ) ≤ k := by exact_mod_cast hΔk
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk : (k : ℝ) ≤ 1 / 10 ^ 15 * n := by
    have a1 : k ≤ 9 * X.card + Δ.card := by omega
    have a1 : (k : ℝ) ≤ 9 * X.card + Δ.card := by exact_mod_cast a1
    linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈(1 / 10 ^ 7 : ℝ) * n⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 / 10 ^ 7 * (n : ℝ) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 1 / 10 ^ 7 * n + 1 := by rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have q4 := quarter_cast n
  by_cases hB : Bal t Th m
  · obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
    have hd : Thᶜ.card + 10 * m ≤ n / 100 := by
      have : ((k + 10 * m : ℕ) : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by push_cast; linarith [(d_real n).1]
      rw [← hkd]; exact_mod_cast this
    have hμ2 : Th.card ≤ 2 * μ := by rw [hμ]; exact side_two t Th
    have hμn : μ ≤ n := by
      have e : ∀ i, (side t Th i).card ≤ n := fun i => (card_le_univ _).trans (by rw [Fintype.card_fin])
      rw [hμ]; exact max_le (e 0) (e 1)
    obtain ⟨s1, s2⟩ := h3 k Th.card μ m hcard hk hμ2 hm2
    have hσ0 := sgS_pos n
    have g := nineK (d := n / 100) (k0 := k0) (m := m) (μ := μ) (K := K) (D := ∅) hY0 hΔ hΔX hr (nu_bound hn1 K Th) hThc hB hd
      (fun i => by rw [hμ]; exact side_max t Th i) (x := 1 / 10 ^ 7) (by norm_num) (by norm_num) s1
      (s2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)))
    have e1 : Th.card = n - k := by omega
    rw [← hkd, Fintype.card_fin, e1] at g
    have g2 := h1 k 0 (X ∪ ∅ ∪ Δ).card μ m 2 hk1 hk (Nat.zero_le _) (by omega) hμn hm1 (by norm_num) (by norm_num)
    obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, x0 = 2 ^ (k * k) * (12 * (n : ℝ)) ^ k * ((2 ^ μ * sgS n) ^ k * ((1 / 2 : ℝ) ^ (n / 100 - k)) ^ (((X ∪ ∅ ∪ Δ).card + 2) / 3)) +
        4 * ((2 : ℝ) ^ (n - k)) ^ 2 * (1 / 2) ^ (m * m) * 2 ^ (2 * k * n) := ⟨_, rfl⟩
    have hx00 : 0 ≤ x0 := by rw [hx0]; positivity
    rw [← hx0] at g2
    have g3 : x0 ≤ 2 ^ (μ * k) * btS ^ (n * k) := by
      refine le_trans ?_ g2
      have a1 : (1 : ℝ) ≤ (1 + 1 / 10 ^ 6) ^ (4 * k * n) := one_le_pow₀ (by norm_num)
      have a2 : (1 : ℝ) ≤ 2 ^ 0 * (1 + 1 / 10 ^ 6) ^ (2 * k * n) := by rw [pow_zero, one_mul]; exact one_le_pow₀ (by norm_num)
      have a3 : (0 : ℝ) ≤ (1 / 2) ^ (4 * k * n) * 2 ^ (2 * k * n) := by positivity
      have a4 := le_mul_of_one_le_left hx00 a1
      have a5 : x0 ≤ (1 + 1 / 10 ^ 6) ^ (4 * k * n) * x0 + (1 / 2) ^ (4 * k * n) * 2 ^ (2 * k * n) := by linarith
      exact a5.trans (le_mul_of_one_le_left (hx00.trans a5) a2)
    have g4 := loss_all (M := 1) (Q := 1) (O := 1) (P := 2 ^ (k * k)) (G := 12 * (n : ℝ)) (ν := nuS n K) (U := (2 ^ μ * sgS n) ^ k)
      (B := 4 * ((2 : ℝ) ^ (n - k)) ^ 2 * (1 / 2) ^ (m * m) * 2 ^ (2 * k * n)) (C := 0) (T := 2 ^ K) (k := k) (by norm_num) (by norm_num)
      (by norm_num) (by positivity) (by positivity) (nuS_one hn1 K) (by positivity) (by positivity) le_rfl (one_le_pow₀ (by norm_num))
      (half_loss (n / 100) k K (((X ∪ ∅ ∪ Δ).card + 2) / 3) (by omega))
    simp only [one_mul, add_zero] at g4
    rw [← hx0] at g4
    have hW0 : 0 ≤ nuS n K * 2 ^ K := by have := nuS_one hn1 K; positivity
    have g5 := g.trans (mul_le_mul_of_nonneg_left (g4.trans (mul_le_mul_of_nonneg_left g3 (pow_nonneg hW0 k))) (by positivity))
    have hes := es_mu (t := t) (Th := Th) (fun v _ => hr v) hcard
    rw [← hμ] at hes
    have hb := btS_pos
    have g6 : (nuS n K * 2 ^ K * btS ^ n) ^ k ≤ (kS n ^ 2) ^ k := pow_le_pow_left₀ (by positivity) (by
      have : 0 ≤ nuS n K * 2 ^ K * btS ^ n := by positivity
      linarith) k
    have g7 : (kS n ^ 2) ^ k ≤ (2 : ℝ) ^ (-((n : ℝ) / 8500) * 2 * k) := by
      refine pw (by positivity) (le_of_eq ?_) le_rfl
      unfold kS; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have g8 : (2 : ℝ) ^ ((Es t Th).card + μ * k) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4) :=
      (pow_le_pow_right₀ (by norm_num) hes).trans (pw (by norm_num) two_one.le (by linarith))
    refine g5.trans (le_trans (le_of_eq ?_) ((mm g8 (g6.trans g7) (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)))
    · rw [pow_add, mul_pow (nuS n K * 2 ^ K), ← pow_mul]; ring
    · have p1 : (n : ℝ) * (1 / (4 * 10 ^ 15) * n - 1) ≤ n * k := mul_le_mul_of_nonneg_left (hΔ1.trans hΔk') (by linarith)
      nlinarith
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
    have g := adm_countK (d := n / 100) (k0 := k0) (K := K) (D := ∅) (Y0 := Y0) (Δ := Δ) (t := t) hThc
    rw [← hkd, Fintype.card_fin] at g
    have hE' : ((Es t Th).card : ℝ) + m * m ≤ (n : ℝ) ^ 2 / 4 := by
      have : (((Es t Th).card + m * m : ℕ) : ℝ) ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by exact_mod_cast hE
      push_cast at this; push_cast at q4; linarith
    have hmm : 1 / 10 ^ 14 * (n : ℝ) ^ 2 ≤ (m : ℝ) * m := by
      have := mul_le_mul hm1 hm1 (by positivity) (by positivity)
      refine le_trans (le_of_eq ?_) this; ring
    have hkn : (k : ℝ) * n ≤ 1 / 10 ^ 15 * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hk (show (0 : ℝ) ≤ n by linarith)
      refine this.trans (le_of_eq ?_); ring
    refine g.trans ((mm (pw (E := (Es t Th).card) (by norm_num) two_one.le (by linarith)) (pw (E := 2 * (k : ℝ) * n) (by norm_num) two_one.le
      (by push_cast; linarith)) (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))

/-- **Many poor elements.** -/
theorem pair_many (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (k0 : ℕ) (X D Y0 Δ : Finset (Fin n)) (t : Fin n → ℤ), (∀ v, 0 ≤ t v ∧ t v ≤ 3) →
    Δ ⊆ Xᶜ → (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n → Y0.card ≤ 8 * X.card → 1 / (4 * 10 ^ 15) * (n : ℝ) < Δ.card →
    ((univ.filter fun H => AdmK (n / 100) k0 K X D Y0 (Y0 ∪ Δ) Δ t H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 1 / (2 * 10 ^ 20)) * (n : ℝ) ^ 2) := by
  filter_upwards [admK_small K, eventually_ge_atTop (10 ^ 30)] with n h1 hn k0 X D Y0 Δ t hr hΔX hX hY hΔ
  have hn' : (10 : ℝ) ^ 30 ≤ n := by exact_mod_cast hn
  have n2 : (10 : ℝ) ^ 30 * n ≤ (n : ℝ) ^ 2 := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = ⌊1 / (4 * 10 ^ 15) * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  have s1 : (s : ℝ) ≤ 1 / (4 * 10 ^ 15) * n := by rw [hs]; exact Nat.floor_le (by positivity)
  have s2 : 1 / (4 * 10 ^ 15) * (n : ℝ) < s + 1 := by rw [hs]; exact Nat.lt_floor_add_one _
  have s3 : s ≤ Δ.card := by
    have : (s : ℝ) ≤ Δ.card := by linarith
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = Δ.powerset.filter fun A => s ≤ A.card ∧ A.card ≤ s + 1 := ⟨_, rfl⟩
  have hsub : (univ.filter fun H => AdmK (n / 100) k0 K X D Y0 (Y0 ∪ Δ) Δ t H) ⊆
      P.biUnion fun A => univ.filter fun H => AdmK (n / 100) k0 K X ∅ Y0 (Y0 ∪ A) A t H := by
    intro H hH
    have h := (mem_filter.1 hH).2
    obtain ⟨A, a1, a2, a3, a4⟩ := closed_sub h.poor s s3
    refine mem_biUnion.2 ⟨A, by rw [hP]; exact mem_filter.2 ⟨mem_powerset.2 a1, a2, a3⟩, mem_filter.2 ⟨mem_univ _, h.diag, h.std, h.coef, h.par,
      fun u hu => absurd hu (notMem_empty _), fun u hu => h.kept u (union_subset_union subset_rfl a1 hu), a4⟩⟩
  have hone : ∀ A ∈ P, ((univ.filter fun H => AdmK (n / 100) k0 K X ∅ Y0 (Y0 ∪ A) A t H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 20) * (n : ℝ) ^ 2) := by
    intro A hA
    rw [hP] at hA
    obtain ⟨a1, a2, a3⟩ := mem_filter.1 hA
    have a2' : (s : ℝ) ≤ A.card := by exact_mod_cast a2
    have a3' : (A.card : ℝ) ≤ s + 1 := by exact_mod_cast a3
    exact h1 k0 X Y0 A t hr ((mem_powerset.1 a1).trans hΔX) hX hY (by linarith) (by linarith)
  have h2 : ((univ.filter fun H => AdmK (n / 100) k0 K X D Y0 (Y0 ∪ Δ) Δ t H).card : ℝ) ≤
      ∑ A ∈ P, ((univ.filter fun H => AdmK (n / 100) k0 K X ∅ Y0 (Y0 ∪ A) A t H).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 20) * (n : ℝ) ^ 2) := Real.rpow_nonneg (by norm_num) _
  refine h2.trans ((sc P _ hp (cs P) hone).trans ((mm (pw (E := (n : ℝ)) (by norm_num) two_one.le (by linarith)) le_rfl hp).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))))

/-- **Not quasi-random outside `X`.** -/
theorem qr_many : ∀ᶠ n : ℕ in atTop, ∀ (X : Finset (Fin n)) (t : Fin n → ℤ), (∀ v, 0 ≤ t v ∧ t v ≤ 3) →
    (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n →
    (((diags n).filter fun H => (∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) ∧ ¬ QR (inn H Xᶜ) t Xᶜ ⌈(1 / 10 ^ 7 : ℝ) * n⌉₊).card : ℝ) ≤
      (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 15) * (n : ℝ) ^ 2) := by
  filter_upwards [eventually_ge_atTop (10 ^ 30)] with n hn X t hr hX
  have hn' : (10 : ℝ) ^ 30 ≤ n := by exact_mod_cast hn
  have n2 : (10 : ℝ) ^ 30 * n ≤ (n : ℝ) ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈(1 / 10 ^ 7 : ℝ) * n⌉₊ := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : 1 / 10 ^ 7 * (n : ℝ) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = (Es t Xᶜ).powerset.filter fun S => ¬ QR S t Xᶜ m := ⟨_, rfl⟩
  have hsub : ((diags n).filter fun H => (∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) ∧ ¬ QR (inn H Xᶜ) t Xᶜ m) ⊆
      P.biUnion fun S => univ.filter fun H => inn H Xᶜ = S := by
    intro H hH
    obtain ⟨-, a1, a2⟩ := mem_filter.1 hH
    have hin : inn H Xᶜ ⊆ Es t Xᶜ := fun ⟨a, b⟩ e => by
      obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
      exact mem_Es.2 ⟨⟨e2, e3⟩, a1 a b e1 (mem_compl.1 e2) (mem_compl.1 e3)⟩
    have hP' : inn H Xᶜ ∈ P := by rw [hP]; exact mem_filter.2 ⟨mem_powerset.2 hin, a2⟩
    exact mem_biUnion.2 ⟨inn H Xᶜ, hP', mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have h1 : (((diags n).filter fun H => (∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) ∧ ¬ QR (inn H Xᶜ) t Xᶜ m).card : ℝ) ≤
      ∑ S ∈ P, ((univ.filter fun H => inn H Xᶜ = S).card : ℝ) := by exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 : ∀ S ∈ P, ((univ.filter fun H : Finset (Fin n × Fin n) => inn H Xᶜ = S).card : ℝ) ≤ 2 ^ (2 * X.card * n) := fun S _ => by
    have := trivial_count Xᶜ S
    rw [compl_compl, Fintype.card_fin] at this; exact_mod_cast this
  have h3 := not_QR_count (t := t) (Th := Xᶜ) hm0 fun v _ => hr v
  rw [← hP] at h3
  have h4 := sc P _ (r := 2 ^ (2 * X.card * n)) (by positivity) h3 h2
  have hc : Xᶜ.card ≤ n := (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hE : (Es t Xᶜ).card ≤ n ^ 2 / 4 := by
    have := es_mu (t := t) (Th := Xᶜ) (fun v _ => hr v) (k := n - Xᶜ.card) (n := n) (by omega)
    omega
  have q4 := quarter_cast n
  have hE' : ((Es t Xᶜ).card : ℝ) ≤ (n : ℝ) ^ 2 / 4 := le_trans (by exact_mod_cast hE) q4
  have hc' : (Xᶜ.card : ℝ) ≤ n := by exact_mod_cast hc
  have hmm : 1 / 10 ^ 14 * (n : ℝ) ^ 2 ≤ (m : ℝ) * m := by
    have := mul_le_mul hm1 hm1 (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) this; ring
  have hkn : (X.card : ℝ) * n ≤ 1 / (2 * 10 ^ 17) * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hX (show (0 : ℝ) ≤ n by linarith)
    refine this.trans (le_of_eq ?_); ring
  have e4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
  have i1 : ((2 : ℝ) ^ Xᶜ.card) ^ 2 ≤ (2 : ℝ) ^ (2 * (n : ℝ)) := by
    rw [← pow_mul]; exact pw (by norm_num) two_one.le (by push_cast; linarith)
  have i2 : (2 : ℝ) ^ (Es t Xᶜ).card ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4) := pw (by norm_num) two_one.le (by linarith)
  have i3 : (1 / 2 : ℝ) ^ (m * m) ≤ (2 : ℝ) ^ (-(m * m : ℝ)) := pw (by norm_num) half_neg.le (by push_cast; linarith)
  have i4 : (2 : ℝ) ^ (2 * X.card * n) ≤ (2 : ℝ) ^ (2 * (X.card * n : ℝ)) := pw (by norm_num) two_one.le (by push_cast; linarith)
  refine h1.trans (h4.trans ((mm (mm (mm e4 i1 (by positivity)) (mm i2 i3 (by positivity)) (by positivity)) i4 (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))))

theorem lam_ex (K : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ (1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ) ≤ 1 + ε := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 4 ^ (K * K) := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by rw [hG]; exact one_le_pow₀ (by norm_num)
  rw [← hG]
  have e1 : G * (ε / (8 * G)) = ε / 8 := by field_simp
  have e2 : ε / (8 * G) ≤ ε / 8 := div_le_div_of_nonneg_left h0.le (by norm_num) (by linarith)
  have e3 : 0 < ε / (8 * G) := by positivity
  refine ⟨ε / (8 * G), e3, by linarith, ?_⟩
  rw [e1]
  have a1 : (1 + ε / (8 * G)) ^ 2 ≤ (1 + ε / 8) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine (mul_le_mul_of_nonneg_right a1 (by linarith)).trans ?_
  nlinarith [mul_nonneg h0.le h0.le, mul_nonneg (mul_nonneg h0.le h0.le) h0.le, mul_nonneg h0.le (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg h0.le h0.le) (sub_nonneg.2 h1)]

/-- The terms with given `(X, t, Y0, Δ, D)` against the number of admissible diagrams, for all sizes. -/
theorem low_blockK {n : ℕ} {K d k0 : ℕ} {δ ε : ℝ} {w : ℕ → ℂ} {z : ℂ} (h0 : 0 ≤ δ) (h1 : δ ≤ ε) (hε : ε ≤ 1 / 100) (hw : Wt K δ w)
    (hΛ : (1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ) ≤ 1 + ε) (hz : ‖z - 1‖ ≤ δ) (X D Y0 Δ : Finset (Fin n)) {t : Fin n → ℤ}
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) : ∑ J ∈ Js d k0 X Y0 t, ‖termK w d k0 z X t J Δ D‖ ≤
      2 ^ n * ((1 + ε) ^ (3 * (n * n)) * ((univ.filter fun H => AdmK d k0 K X D Y0 (Y0 ∪ Δ) Δ t H).card : ℝ)) := by
  obtain ⟨q1, q2, q3⟩ := norm_facts hz
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Y0 ∪ Δ := ⟨_, rfl⟩
  rw [← hY]
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ (Y ∪ D))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ (Y ∪ D) := by rw [hTh, compl_compl]
  have cn : ∀ S : Finset (Fin n), S.card ≤ n := fun S => (card_le_univ S).trans (by rw [Fintype.card_fin])
  have hL : (1 : ℝ) ≤ 1 + ε := by linarith
  have hf : ∀ J, (Fm X D Y t J).card ≤ n * n := fun J => by
    refine (card_le_card (Fm_sub hThc)).trans ((card_le_card (Es_sub_Eo t Th)).trans ((card_Eo t Th).trans ?_))
    have := Nat.pow_le_pow_left (cn Th) 2
    rw [sq n] at this; omega
  have h1 : ∀ J ∈ Js d k0 X Y0 t, ‖termK w d k0 z X t J Δ D‖ ≤
      2 ^ n * ((1 + ε) ^ (3 * (n * n)) * ∑ _S ∈ SsK K d X D Y Δ t J, (2 : ℝ) ^ (Fm X D Y t J).card) := by
    intro J hJ
    refine (termK_norm h0 (by linarith) hw hr hY hThc q1 (by linarith) hΛ hJ).trans ?_
    have a1 : (2 : ℝ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (cn X)
    have a2 : (1 + ε) ^ (2 * Thᶜ.card * Fintype.card (Fin n)) ≤ (1 + ε) ^ (2 * (n * n)) := by
      refine pow_le_pow_right₀ hL ?_
      rw [Fintype.card_fin]; nlinarith [Nat.mul_le_mul_right n (cn Thᶜ)]
    have a3 : ∑ _S ∈ SsK K d X D Y Δ t J, ‖1 + z‖ ^ (Fm X D Y t J).card ≤
        (1 + ε) ^ (n * n) * ∑ _S ∈ SsK K d X D Y Δ t J, (2 : ℝ) ^ (Fm X D Y t J).card := by
      rw [mul_sum]
      refine sum_le_sum fun S _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (show ‖1 + z‖ ≤ (1 + ε) * 2 by linarith) _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (hf J)) (by positivity)
    have b1 : (0 : ℝ) ≤ ∑ _S ∈ SsK K d X D Y Δ t J, ‖1 + z‖ ^ (Fm X D Y t J).card := sum_nonneg fun _ _ => by positivity
    refine (mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3 b1 (by positivity)).trans (le_of_eq ?_)
    rw [show 3 * (n * n) = 2 * (n * n) + n * n by ring, pow_add]; ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cubes_leK (by rw [hY]; exact subset_union_right)) (by positivity)) (by positivity)

theorem low_partK (K : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 100 ∧ ∀ᶠ n : ℕ in atTop, ∀ (δ : ℝ) (w : ℕ → ℂ), 0 ≤ δ → δ ≤ ε →
    (1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ) ≤ 1 + ε → Wt K δ w → ∀ z : ℂ, ‖z - 1‖ ≤ δ → ∀ k0 : ℕ,
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun _ => True), ∑ D ∈ (Xᶜ \ (Yp (n / 100) k0 X t J ∪ Δ)).powerset.filter
          (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ ¬ ((Δ.card : ℝ) ≤ 1 / (4 * 10 ^ 15) * n ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n)),
          ‖termK w (n / 100) k0 z X t J Δ D‖ ≤ (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * ‖T n z‖ := by
  obtain ⟨c0, hc0, h0⟩ := low_many
  obtain ⟨c, hc⟩ : ∃ c, c = min c0 (1 / (2 * 10 ^ 20)) := ⟨_, rfl⟩
  have c1 : 0 < c := by rw [hc]; exact lt_min hc0 (by norm_num)
  have c2 : c ≤ 1 / (2 * 10 ^ 20) := by rw [hc]; exact min_le_right _ _
  have c4 : c ≤ 1 := c2.trans (by norm_num)
  have c3 : c ≤ c0 := by rw [hc]; exact min_le_left _ _
  refine ⟨c / 2, by positivity, c / 100, by positivity, by linarith, ?_⟩
  filter_upwards [h0, pair_many K, tendsto_natCast_atTop_atTop.eventually_ge_atTop (20 / c)] with n h1 h1' hn δ w hδ0 hδ1 hΛ hw z hz k0
  have hn2 : 20 ≤ c * n := by rw [div_le_iff₀ c1] at hn; linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn1 : (20 : ℝ) ≤ n := by nlinarith
  have f1 : 20 * (n : ℝ) ≤ c * (n : ℝ) ^ 2 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((n : ℝ) + (6 * (c / 100) * (n : ℝ) ^ 2 + (1 / 4 - c) * (n : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.rpow_nonneg (by norm_num) _
  have b1 : ∀ X : Finset (Fin n), (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n → ∀ t ∈ Lev Xᶜ, ∀ Y Δ D : Finset (Fin n), Y.card ≤ 8 * X.card →
      Δ ⊆ Xᶜ → D ⊆ Xᶜ → ¬ ((Δ.card : ℝ) ≤ 1 / (4 * 10 ^ 15) * n ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n) →
      ∑ J ∈ Js (n / 100) k0 X Y t, ‖termK w (n / 100) k0 z X t J Δ D‖ ≤ r := by
    intro X hX t ht Y Δ D hY hΔ hD hno
    have hrt := (mem_Lev.1 ht).1
    have hcount : ((univ.filter fun H => AdmK (n / 100) k0 K X D Y (Y ∪ Δ) Δ t H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2) := by
      by_cases hDc : (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n
      · have hΔc : 1 / (4 * 10 ^ 15) * (n : ℝ) < Δ.card := not_le.1 fun k => hno ⟨k, hDc⟩
        exact (h1' k0 X D Y Δ t hrt hΔ hX hY hΔc).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      · refine le_trans (Nat.cast_le.2 (card_le_card fun H hH => ?_)) ((h1 k0 X t ht D hD hX (not_le.1 hDc) Y).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
        have h := (mem_filter.1 hH).2
        exact mem_filter.2 ⟨mem_univ _, h.diag, h.std, h.coef, h.par, h.low, fun u hu => h.kept u (mem_union_left _ hu)⟩
    refine (low_blockK hδ0 hδ1 (by linarith) hw hΛ hz X D Y Δ hrt).trans ?_
    rw [hr]
    refine mm (pw (by norm_num) two_one.le (by linarith)) (mm (pw (by positivity) (one_add_le (by positivity)) (le_of_eq (by push_cast; ring)))
      hcount (by positivity)) (by positivity)
  have tot := sc (univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n)) (fun X => ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun _ => True), ∑ D ∈ (Xᶜ \ (Yp (n / 100) k0 X t J ∪ Δ)).powerset.filter
          (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ ¬ ((Δ.card : ℝ) ≤ 1 / (4 * 10 ^ 15) * n ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n)),
          ‖termK w (n / 100) k0 z X t J Δ D‖) (r := 4 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * r)))) (by positivity) (cs _)
    fun X hX => sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t ht => by
      rw [regroup2 w (n / 100) k0 z X t (fun _ => True)
        (fun Δ D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ ¬ ((Δ.card : ℝ) ≤ 1 / (4 * 10 ^ 15) * n ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n))]
      refine sc _ _ (by positivity) (cs _) fun Y hY => sc _ _ (by positivity) (cs _) fun Δ hΔ => sc _ _ hr0 (cs _) fun D hD => ?_
      obtain ⟨g1, g2⟩ := mem_filter.1 hD
      exact b1 X (mem_filter.1 hX).2 t ht Y Δ D (mem_filter.1 hY).2.2 (mem_powerset.1 (mem_filter.1 hΔ).1)
        ((mem_powerset.1 g1).trans sdiff_subset) g2.2
  refine tot.trans ?_
  have hT := T_low (by positivity) (by linarith : c / 100 ≤ 1 / 100) (hz.trans hδ1) n
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
  have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n : ℝ) := pw (by norm_num) two_one.le (by linarith)
  refine (mm h2n (mm (pw (E := 2 * (n : ℝ)) (by norm_num) h4 le_rfl) (mm h2n (mm h2n (mm h2n hr.le hr0) (by positivity)) (by positivity))
    (by positivity)) (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans (mml le_rfl hT))
  linarith

end
end QGCW
#print axioms QGCW.pair_many
#print axioms QGCW.qr_many
#print axioms QGCW.low_partK
