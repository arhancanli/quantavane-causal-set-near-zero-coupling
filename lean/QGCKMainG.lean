import QGCKMain

/-! # The theorem for `K ≥ 2` on diagrams -/

namespace QGCW
open Finset Filter Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 1000000 in
/-- **The theorem on diagrams**, every `K`: weight `z^|H| om w H`, with the constant `c = 1/10000` for every `K`. -/
theorem mainG_c (K : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ → ℂ), Wt K δ w → ∀ z : ℂ, ‖z - 1‖ ≤ δ →
    ‖∑ H ∈ diags n, z ^ H.card * om w H - T n z‖ ≤ (2 : ℝ) ^ (-(1 / 10000 * (n : ℝ))) * ‖T n z‖ := by
  obtain ⟨cl, hcl, ε, hε, hε1, hl⟩ := low_partK K
  obtain ⟨δ0, hδ0, hδ1, hδ2⟩ := lam_ex K (lt_min hε (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num)) ((min_le_left _ _).trans (hε1.trans (by norm_num)))
  obtain ⟨ce, hce, hexc⟩ := exc_few (show (0 : ℝ) < 1 / (2 * 10 ^ 22) by norm_num) (by norm_num)
  obtain ⟨cx, hcx, hXm⟩ := X_many
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = min (min ce cx) (1 / 10 ^ 15) := ⟨_, rfl⟩
  have c20 : 0 < c2 := by rw [hc2]; exact lt_min (lt_min hce hcx) (by norm_num)
  have c21 : c2 ≤ ce := by rw [hc2]; exact (min_le_left _ _).trans (min_le_left _ _)
  have c22 : c2 ≤ cx := by rw [hc2]; exact (min_le_left _ _).trans (min_le_right _ _)
  have c23 : c2 ≤ 1 / 10 ^ 15 := by rw [hc2]; exact min_le_right _ _
  obtain ⟨cf, hcf, δf, hδf, hf⟩ := few_gen c20
  obtain ⟨δs, hδs, hs⟩ := few_sum c20 (c23.trans (by norm_num))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ0 (min δf δs) := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; exact lt_min hδ0 (lt_min hδf hδs)
  have d1 : δ ≤ δ0 := by rw [hδ]; exact min_le_left _ _
  have d2 : δ ≤ δf := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ δs := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have d4 : δ ≤ ε := d1.trans (hδ1.trans (min_le_left _ _))
  have d5 : δ ≤ 1 / 10 ^ 6 := d1.trans (hδ1.trans (min_le_right _ _))
  have d6 : (1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ) ≤ 1 + min ε (1 / 10 ^ 6) := by
    refine le_trans ?_ hδ2
    have hG : (0 : ℝ) ≤ 4 ^ (K * K) := by positivity
    have a1 := mul_le_mul_of_nonneg_left d1 hG
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith) (by positivity) (by positivity)
  have d7 : (1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ) ≤ 1 + ε := d6.trans (by linarith [min_le_left ε (1 / 10 ^ 6 : ℝ)])
  have d8 : (1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ) ≤ 1 + 1 / 10 ^ 6 := d6.trans (by linarith [min_le_right ε (1 / 10 ^ 6 : ℝ)])
  refine ⟨δ, d0, ?_⟩
  have ev : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 9000)) := fun c hc => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / c)] with n hn
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : 1 ≤ c * n := by rw [div_le_iff₀ hc] at hn; linarith
    have h2 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  filter_upwards [small_termsK K, hl, hf, hs, hexc, hXm, qr_many, M_near_T, ev cl hcl, ev cf hcf, ev (c2 / 2) (by positivity),
    eventually_ge_atTop (10 ^ 6 * (K + 1))] with n h1 h2 h3 h4 h5 h6 h7 h8 g1 g2 g3 hn w hw z hz
  have hn' : (10 : ℝ) ^ 6 * (K + 1) ≤ n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hn1 : (10 : ℝ) ^ 6 ≤ n := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊(1 / (2 * 10 ^ 22) : ℝ) * n⌋₊ := ⟨_, rfl⟩
  rw [← hk] at h5
  rw [← hk] at h6
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈(1 / 10 ^ 7 : ℝ) * n⌉₊ := ⟨_, rfl⟩
  rw [← hm] at h7
  have m2 : (m : ℝ) ≤ 1 / 10 ^ 7 * n + 1 := by rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have h1 := h1 δ w d0.le d5 d8 hw z hz k
  have h2 := h2 δ w d0.le d4 d7 hw z hz k
  have h3 := h3 z (hz.trans d2)
  have h4 := h4 z (hz.trans d3)
  have h8 := h8 z (hz.trans (d5.trans (by norm_num)))
  obtain ⟨B, hB⟩ : ∃ B, B = univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B, B = univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n) := ⟨_, rfl⟩
  rw [← hB] at h1 h2
  have hBe : ∅ ∈ B := by rw [hB]; exact mem_filter.2 ⟨mem_univ _, by rw [card_empty]; push_cast; positivity⟩
  have hsm := small_part hw (n / 100) k z B hBe (fun Δ => (Δ.card : ℝ) ≤ 1 / (4 * 10 ^ 15) * n) (fun D => (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n) h1 h2
  have ex : ∀ {c' : ℝ}, c2 ≤ c' → (2 : ℝ) ^ ((1 / 4 - c') * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2) := fun {c'} h =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have nψ : ∀ (X : Finset (Fin n)) (t : Fin n → ℤ) (H : Finset (Fin n × Fin n)), ‖(psi (n / 100) k X t H : ℂ)‖ ≤ 2 ^ n := fun X t H => by
    have g1 := psi_abs (n / 100) k X t H
    have g2 : (2 : ℤ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ X)
    rw [Complex.norm_intCast]; exact_mod_cast g1.trans g2
  -- the error of the reduced weight
  have e2 := h3 B (fun X t H => (psi (n / 100) k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H)) ∅
    (fun X t => (diags n).filter fun H => (∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) ∧ ¬ QR (inn H Xᶜ) t Xᶜ m)
    (empty_subset _) (fun X t => filter_subset _ _) (by rw [card_empty, Nat.cast_zero]; exact Real.rpow_nonneg (by norm_num) _)
    (fun X hX t ht => by
      rw [hB] at hX
      exact (h7 X t (mem_Lev.1 ht).1 (mem_filter.1 hX).2).trans (ex c23))
    (fun X t H => by
      show ‖(psi (n / 100) k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H)‖ ≤ 2 * 2 ^ n
      rw [norm_mul, mul_comm (2 : ℝ)]
      refine mul_le_mul (nψ X t H) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
      rw [om_norm hw, omR_norm hw]; norm_num)
    (fun X hX t ht H hH _ hno => by
      show (psi (n / 100) k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H) = 0
      by_cases h0 : psi (n / 100) k X t H = 0
      · rw [h0]; simp
      have hR : Reg (n / 100) X t H := by
        by_contra h; rw [psi_dep, if_neg h] at h0; exact h0 rfl
      have hQ : QR (inn H Xᶜ) t Xᶜ m := by
        by_contra h; exact hno (mem_filter.2 ⟨hH, hR.1, h⟩)
      rw [hB] at hX
      have hXc := (mem_filter.1 hX).2
      have hd : X.card + K + m ≤ n / 100 := by
        have : ((X.card + K + m : ℕ) : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by push_cast; linarith [(d_real n).1]
        exact_mod_cast this
      rw [om_omR hw (mem_Lev.1 ht).1 (mem_diags.1 hH) h0 hd hQ, sub_self, mul_zero])
  -- many exceptional elements
  have e3 := h3 B' (fun X t H => (psi (n / 100) k X t H : ℂ) * om w H) ((diags n).filter fun H => ¬ Good (n / 100) k H)
    (fun X t => (diags n).filter fun H => Good (n / 100) k H ∧ psi (n / 100) k X t H ≠ 0)
    (filter_subset _ _) (fun X t => filter_subset _ _) (h5.trans (ex c21))
    (fun X hX t ht => by
      rw [hB'] at hX
      exact (h6 X t ht (not_le.1 (mem_filter.1 hX).2)).trans (ex c22))
    (fun X t H => by
      show ‖(psi (n / 100) k X t H : ℂ) * om w H‖ ≤ 2 * 2 ^ n
      rw [norm_mul, om_norm hw, mul_one]
      have := nψ X t H; have : (0 : ℝ) ≤ 2 ^ n := by positivity
      linarith)
    (fun X hX t ht H hH hF hG => by
      show (psi (n / 100) k X t H : ℂ) * om w H = 0
      by_contra hne
      refine hF (mem_filter.2 ⟨hH, fun hg => hG (mem_filter.2 ⟨hH, hg, fun h0 => hne ?_⟩)⟩)
      rw [h0]; simp)
  -- exceptional diagrams
  have e4 := h4 ((diags n).filter fun H => ¬ Good (n / 100) k H)
    (fun H => (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi (n / 100) k X t H : ℂ)) * om w H) (filter_subset _ _)
    (fun H _ => by
      show ‖(1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi (n / 100) k X t H : ℂ)) * om w H‖ ≤ 2 ^ (5 * n)
      rw [norm_mul, om_norm hw, mul_one]
      have b1 : ‖∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi (n / 100) k X t H : ℂ)‖ ≤ 2 ^ n * (4 ^ n * 2 ^ n) :=
        (norm_sum_le _ _).trans (sc _ _ (by positivity) (cs _) fun X _ => (norm_sum_le _ _).trans
          (sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t _ => nψ X t H))
      have b2 : (2 : ℝ) ^ n * (4 ^ n * 2 ^ n) = 2 ^ (4 * n) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
      rw [b2] at b1
      have b3 : (2 : ℝ) ^ (4 * n) * 2 ≤ 2 ^ (5 * n) := by
        rw [← pow_succ]; refine pow_le_pow_right₀ (by norm_num) ?_
        have : (1 : ℝ) ≤ n := by linarith
        have : 1 ≤ n := by exact_mod_cast this
        omega
      have b4 : (1 : ℝ) ≤ 2 ^ (4 * n) := one_le_pow₀ (by norm_num)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith) (h5.trans (ex c21))
  have hZ : ∑ H ∈ diags n, z ^ H.card * om w H =
      ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi (n / 100) k X t H : ℂ) * (z ^ H.card * om w H) +
      ∑ H ∈ (diags n).filter (fun H => ¬ Good (n / 100) k H),
        (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi (n / 100) k X t H : ℂ)) * (z ^ H.card * om w H) :=
    Z_expandG (n / 100) k n (fun H => z ^ H.card * om w H)
  rw [← sum_filter_add_sum_filter_not univ (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n), ← hB, ← hB'] at hZ
  have r1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi (n / 100) k X t H : ℂ) * (z ^ H.card * om w H) =
      ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi (n / 100) k X t H : ℂ) * (z ^ H.card * omR w (touch H X) t Xᶜ H) +
      ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi (n / 100) k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H) * z ^ H.card := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun X _ => sum_congr rfl fun t _ => sum_congr rfl fun H _ => by ring
  have r2 : ∑ X ∈ B', ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi (n / 100) k X t H : ℂ) * (z ^ H.card * om w H) =
      ∑ X ∈ B', ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi (n / 100) k X t H : ℂ) * om w H * z ^ H.card :=
    sum_congr rfl fun X _ => sum_congr rfl fun t _ => sum_congr rfl fun H _ => by ring
  have r3 : ∑ H ∈ (diags n).filter (fun H => ¬ Good (n / 100) k H),
      (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi (n / 100) k X t H : ℂ)) * (z ^ H.card * om w H) =
      ∑ H ∈ (diags n).filter (fun H => ¬ Good (n / 100) k H),
      (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi (n / 100) k X t H : ℂ)) * om w H * z ^ H.card := sum_congr rfl fun H _ => by ring
  rw [r1, r2, r3] at hZ
  have hT0 : 0 ≤ ‖T n z‖ := norm_nonneg _
  have h99 : (99 / 100 : ℝ) ^ n ≤ (2 : ℝ) ^ (-((n : ℝ) / 9000)) := by
    have a1 : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 100) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (show (100 : ℕ) ≠ 0 by norm_num) (Real.rpow_nonneg (by norm_num) _) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 100) : ℝ)), ← Real.rpow_mul (by norm_num),
        show (-(1 / 100) : ℝ) * ((100 : ℕ) : ℝ) = -1 by norm_num, ← half_neg]
      norm_num
    exact pw (by norm_num) a1 (by linarith)
  have hfin : 8 * (2 : ℝ) ^ (-((n : ℝ) / 9000)) ≤ (2 : ℝ) ^ (-(1 / 10000 * (n : ℝ))) := by
    have a1 : (8 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (2 : ℝ) ^ (3 : ℝ) = 2 ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast 2 3]; norm_num
    exact (mm a1 le_rfl (Real.rpow_nonneg (by norm_num) _)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have p1 := mul_le_mul_of_nonneg_right h99 hT0
  have p2 := mul_le_mul_of_nonneg_right g1 hT0
  have p3 := mul_le_mul_of_nonneg_right g2 hT0
  have p4 := mul_le_mul_of_nonneg_right g3 hT0
  have p5 := mul_le_mul_of_nonneg_right hfin hT0
  have p6 : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) / 9000)) * ‖T n z‖ := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hT0
  rw [hZ, show ∀ a b c d e : ℂ, a + b + c + d - e = (M n z - e) + (a - M n z) + b + c + d from fun a b c d e => by ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h8 hsm)) e2)) e3)) e4).trans ?_)
  linarith


end
/-- The same with an unspecified constant `c > 0`. -/
theorem mainG (K : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ → ℂ), Wt K δ w → ∀ z : ℂ, ‖z - 1‖ ≤ δ →
    ‖∑ H ∈ diags n, z ^ H.card * om w H - T n z‖ ≤ (2 : ℝ) ^ (-(c * (n : ℝ))) * ‖T n z‖ := by
  obtain ⟨δ, hδ, h⟩ := mainG_c K
  exact ⟨δ, hδ, 1 / 10000, by norm_num, h⟩

end QGCW
#print axioms QGCW.mainG
