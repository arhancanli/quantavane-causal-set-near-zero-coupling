import QGCETerms
import QGCDMain
import QGCKMain

/-! # Every link phase with |b| <= 1/100 and all unit weights `w_1, w_2, w_3`: assembly -/

namespace QGCE
open Finset QGCW QGCD Filter
open scoped Classical Topology
noncomputable section
variable {n : ℕ}

theorem Wt.up {K K' : ℕ} {δ : ℝ} {w : ℕ → ℂ} (h : Wt K δ w) (hK : K ≤ K') : Wt K' δ w := ⟨h.zero, fun j hj => h.big j (hK.trans hj), h.one, h.near⟩

/-- Sums whose coefficients vanish outside few diagrams. -/
theorem few_genE : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 1 / 100 → ∀ (B : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → (Fin n → ℤ) → Finset (Fin n × Fin n) → ℂ) (F0 : Finset (Finset (Fin n × Fin n)))
    (G : Finset (Fin n) → (Fin n → ℤ) → Finset (Finset (Fin n × Fin n))), F0 ⊆ diags n → (∀ X t, G X t ⊆ diags n) →
    (F0.card : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) →
    (∀ X ∈ B, ∀ t ∈ Lev Xᶜ, ((G X t).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 5) * (n : ℝ) ^ 2)) → (∀ X t H, ‖c X t H‖ ≤ 2 * 2 ^ n) →
    (∀ X ∈ B, ∀ t ∈ Lev Xᶜ, ∀ H ∈ diags n, H ∉ F0 → H ∉ G X t → c X t H = 0) →
    ‖∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, c X t H * Complex.exp (b * Complex.I) ^ H.card‖ ≤
      (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [few_vs_T2, eventually_ge_atTop (10 ^ 10)] with n e4 hn b hb B c F0 G hF0 hGd cF cG hc hv
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have f1 : (10 : ℝ) ^ 10 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (b * Complex.I) := ⟨_, rfl⟩
  have e4 := e4 b hb
  rw [← hz] at e4 ⊢
  obtain ⟨a, ha⟩ : ∃ a : Finset (Fin n × Fin n) → ℂ, ∀ H, a H = ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, c X t H := ⟨_, fun _ => rfl⟩
  have s1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, c X t H * z ^ H.card = ∑ H ∈ diags n, a H * z ^ H.card := by
    rw [sum_congr rfl fun X _ => sum_comm, sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [ha, sum_mul]; exact sum_congr rfl fun X _ => by rw [sum_mul]
  obtain ⟨F, hF⟩ : ∃ F, F = F0 ∪ B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t := ⟨_, rfl⟩
  have hFd : F ⊆ diags n := fun H hH => by
    rw [hF] at hH
    rcases mem_union.1 hH with h | h
    · exact hF0 h
    · obtain ⟨X, -, h⟩ := mem_biUnion.1 h
      obtain ⟨t, -, h⟩ := mem_biUnion.1 h
      exact hGd X t h
  have s2 : ∑ H ∈ F, a H * z ^ H.card = ∑ H ∈ diags n, a H * z ^ H.card := by
    refine sum_subset hFd fun H hH hno => ?_
    have h0 : a H = 0 := by
      rw [ha]
      refine sum_eq_zero fun X hX => sum_eq_zero fun t ht => hv X hX t ht H hH (fun k => hno ?_) fun k => hno ?_
      · rw [hF]; exact mem_union_left _ k
      · rw [hF]; exact mem_union_right _ (mem_biUnion.2 ⟨X, hX, mem_biUnion.2 ⟨t, ht, k⟩⟩)
    rw [h0, zero_mul]
  rw [s1, ← s2]
  refine e4 F a (fun H _ => ?_) ?_
  · rw [ha]
    refine (norm_sum_le _ _).trans ((sc B _ (r := 4 ^ n * (2 * 2 ^ n)) (by positivity) (cs B) fun X _ => (norm_sum_le _ _).trans
      (sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t _ => hc X t H)).trans ?_)
    have e : (2 : ℝ) ^ n * (4 ^ n * (2 * 2 ^ n)) = 2 ^ (4 * n + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    rw [e]; exact pow_le_pow_right₀ one_le_two (by omega)
  · have g1 : (F.card : ℝ) ≤ (F0.card : ℝ) + ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
      rw [hF]; exact_mod_cast card_union_le _ _
    have g2 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ 2 ^ n * (4 ^ n * (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 5) * (n : ℝ) ^ 2)) := by
      have r1 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ X ∈ B, (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      refine r1.trans (sc B _ (by positivity) (cs B) fun X hX => ?_)
      have r2 : (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ t ∈ Lev Xᶜ, ((G X t).card : ℝ) := by exact_mod_cast card_biUnion_le
      exact r2.trans (sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t ht => cG X hX t ht)
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
    have p : ∀ {c : ℝ}, 461 / 10 ^ 8 ≤ c → (3 * (n : ℝ) + (1 / 4 - c) * (n : ℝ) ^ 2) ≤ (1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2 - 2 := fun {c} hc => by
      have := mul_le_mul_of_nonneg_right hc (show 0 ≤ (n : ℝ) * n by positivity)
      rw [sq]; linarith
    have q1 : (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2 - 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (le_trans (by linarith) (p (c := 465 / 10 ^ 8) (by norm_num)))
    have q2 : 2 ^ n * (4 ^ n * (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 5) * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2 - 2) := by
      refine (mm (pw (E := (n : ℝ)) (by norm_num) two_one.le (by linarith)) (mm (pw (E := 2 * (n : ℝ)) (by norm_num) h4 le_rfl) le_rfl (by positivity))
        (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_trans (by linarith) (p (c := 1 / 10 ^ 5) (by norm_num))))
    have q3 : (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2) = 4 * (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2 - 2) := by
      rw [Real.rpow_sub two_pos, show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; ring
    have q4 : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2 - 2) := by positivity
    rw [q3]; linarith

theorem QR_inn {H : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {Th : Finset (Fin n)} {m : ℕ} (h : QR H t Th m) : QR (inn H Th) t Th m :=
  fun l A hA B hB h1 h2 => by
    obtain ⟨a, ha, b, hb, e⟩ := h l A hA B hB h1 h2
    exact ⟨a, ha, b, hb, mem_inn.2 ⟨e, (mem_Lv.1 (hA ha)).1, (mem_Lv.1 (hB hb)).1⟩⟩

set_option maxHeartbeats 1000000 in
/-- **Main estimate on diagrams**: weight `z^|H| om w H`, `z = exp(i b)`, `|b| ≤ 1/100`, all `w` of modulus 1 with `w j = 1` for `j = 0`, `j ≥ 4`. -/
theorem mainE : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℂ, Wt 4 2 w → ∀ b : ℝ, |b| ≤ 1 / 100 →
    ‖∑ H ∈ diags n, Complex.exp (b * Complex.I) ^ H.card * om w H - T n (Complex.exp (b * Complex.I))‖ ≤
      (2 : ℝ) ^ (-((n : ℝ) / 700)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [small_termsW, low_termsW, hol_few, few_genE, few_vs_T, exc_few, X_manyD, M_near_T, num_vs_T, eventually_ge_atTop (10 ^ 10)]
    with n h1 h2 h0 h3 h4 h5 h6 h8 h9 hn w hw b hb
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have f1 : (10 : ℝ) ^ 10 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  obtain ⟨z1, z2, z3⟩ := phase_facts hb
  have h3 := h3 b hb
  have h4 := h4 b hb
  have h9 := h9 b hb
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (b * Complex.I) := ⟨_, rfl⟩
  rw [← hz] at z1 z2 z3 h3 h4 h9 ⊢
  have h8 := h8 z z2
  obtain ⟨k, hk⟩ : ∃ k, k = n / 1000 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 3 * n / 25 := ⟨_, rfl⟩
  have h1 := h1 w hw z z1 z2 z3 k
  have h2 := h2 w hw z z1 z3 k
  rw [← hk, ← hd] at h5 h6
  rw [← hd] at h1 h2
  obtain ⟨B, hB⟩ : ∃ B, B = univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B, B = univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 26 / 10000 * n) := ⟨_, rfl⟩
  rw [← hB] at h1 h2
  have hBe : ∅ ∈ B := by rw [hB]; exact mem_filter.2 ⟨mem_univ _, by rw [card_empty]; push_cast; positivity⟩
  have hsm := small_partQ hw d k z B hBe (fun Δ => (Δ.card : ℝ) ≤ 8 / 10000 * n) (fun D => (D.card : ℝ) ≤ 8 / 10000 * n) h1 h2
  have nψ : ∀ (X : Finset (Fin n)) (t : Fin n → ℤ) (H : Finset (Fin n × Fin n)), ‖(psi d k X t H : ℂ)‖ ≤ 2 ^ n := fun X t H => by
    have g1 := psi_abs d k X t H
    have g2 : (2 : ℤ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ X)
    rw [Complex.norm_intCast]; exact_mod_cast g1.trans g2
  have hp0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by positivity
  -- the error of the reduced weight: only diagrams with holes
  have e2 := h3 B (fun X t H => (psi d k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H)) ((diags n).filter fun H => ¬ NF H)
    (fun _ _ => ∅) (filter_subset _ _) (fun _ _ => empty_subset _) (h0.trans (by linarith))
    (fun X _ t _ => by rw [card_empty, Nat.cast_zero]; positivity)
    (fun X t H => by
      show ‖(psi d k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H)‖ ≤ 2 * 2 ^ n
      rw [norm_mul, mul_comm (2 : ℝ)]
      refine mul_le_mul (nψ X t H) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
      rw [om_norm hw, omR_norm hw]; norm_num)
    (fun X hX t ht H hH hno _ => by
      show (psi d k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H) = 0
      by_cases h0 : psi d k X t H = 0
      · rw [h0]; simp
      have hR : Reg d X t H := by
        by_contra h; rw [psi_dep, if_neg h] at h0; exact h0 rfl
      have hF : NF H := by
        by_contra h; exact hno (mem_filter.2 ⟨hH, h⟩)
      rw [hB] at hX
      have hXc := (mem_filter.1 hX).2
      have hr := (mem_Lev.1 ht).1
      have hQ := (base_tight (Th := Xᶜ) (t := t) (le_trans (by norm_num) hn) (mem_diags.1 hH) hF (fun v _ => hr v)
        (fun u v e hu hv => hR.1 u v e (mem_compl.1 hu) (mem_compl.1 hv)) (by rw [compl_compl]; linarith)).1
      have hXn : X.card * 10000 ≤ 26 * n := by
        have : ((X.card * 10000 : ℕ) : ℝ) ≤ ((26 * n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [om_omR hw hr (mem_diags.1 hH) h0 (m := n / 20) (by omega) (QR_inn hQ), sub_self, mul_zero])
  -- many exceptional elements
  have e3 := h3 B' (fun X t H => (psi d k X t H : ℂ) * om w H) ((diags n).filter (fun H => ¬ Good d k H) ∪ (diags n).filter (fun H => ¬ NF H))
    (fun X t => (diags n).filter fun H => (Good d k H ∧ NF H) ∧ psi d k X t H ≠ 0)
    (union_subset (filter_subset _ _) (filter_subset _ _)) (fun X t => filter_subset _ _)
    (by
      have a1 : ((((diags n).filter (fun H => ¬ Good d k H) ∪ (diags n).filter (fun H => ¬ NF H)).card : ℕ) : ℝ) ≤
          (((diags n).filter fun H => ¬ Good d k H).card : ℝ) + hol n := by unfold hol; exact_mod_cast card_union_le _ _
      linarith)
    (fun X hX t ht => by
      rw [hB'] at hX
      exact h6 X t (not_le.1 (mem_filter.1 hX).2))
    (fun X t H => by
      show ‖(psi d k X t H : ℂ) * om w H‖ ≤ 2 * 2 ^ n
      rw [norm_mul, om_norm hw, mul_one]
      have := nψ X t H; have : (0 : ℝ) ≤ 2 ^ n := by positivity
      linarith)
    (fun X hX t ht H hH hF hG => by
      show (psi d k X t H : ℂ) * om w H = 0
      by_contra hne
      have hψ : psi d k X t H ≠ 0 := fun h0 => hne (by rw [h0]; simp)
      by_cases hg : Good d k H
      · by_cases hh : NF H
        · exact hG (mem_filter.2 ⟨hH, ⟨hg, hh⟩, hψ⟩)
        · exact hF (mem_union_right _ (mem_filter.2 ⟨hH, hh⟩))
      · exact hF (mem_union_left _ (mem_filter.2 ⟨hH, hg⟩)))
  -- exceptional diagrams
  have e4 := h4 ((diags n).filter fun H => ¬ Good d k H)
    (fun H => (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ)) * om w H)
    (fun H _ => by
      show ‖(1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ)) * om w H‖ ≤ 2 ^ (5 * n)
      rw [norm_mul, om_norm hw, mul_one]
      exact coef_le (le_trans (by norm_num) hn) d k H) h5
  have hZ : ∑ H ∈ diags n, z ^ H.card * om w H =
      ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * (z ^ H.card * om w H) +
      ∑ H ∈ (diags n).filter (fun H => ¬ Good d k H),
        (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ)) * (z ^ H.card * om w H) :=
    Z_expandG d k n (fun H => z ^ H.card * om w H)
  rw [← sum_filter_add_sum_filter_not univ (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n), ← hB, ← hB'] at hZ
  have r1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * (z ^ H.card * om w H) =
      ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * (z ^ H.card * omR w (touch H X) t Xᶜ H) +
      ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * (om w H - omR w (touch H X) t Xᶜ H) * z ^ H.card := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun X _ => sum_congr rfl fun t _ => sum_congr rfl fun H _ => by ring
  have r2 : ∑ X ∈ B', ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * (z ^ H.card * om w H) =
      ∑ X ∈ B', ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * om w H * z ^ H.card :=
    sum_congr rfl fun X _ => sum_congr rfl fun t _ => sum_congr rfl fun H _ => by ring
  have r3 : ∑ H ∈ (diags n).filter (fun H => ¬ Good d k H),
      (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ)) * (z ^ H.card * om w H) =
      ∑ H ∈ (diags n).filter (fun H => ¬ Good d k H),
      (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ)) * om w H * z ^ H.card := sum_congr rfl fun H _ => by ring
  rw [r1, r2, r3] at hZ
  have hT0 : 0 ≤ ‖T n z‖ := norm_nonneg _
  have hh : 3 * (2 ^ (8 * n) * (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n z‖ := by
    refine le_trans ?_ h9
    have a1 : (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have a2 : (3 : ℝ) * 2 ^ (8 * n) ≤ 2 ^ (10 * n) := by
      have a3 : (2 : ℝ) ^ (8 * n + 2) ≤ 2 ^ (10 * n) := pow_le_pow_right₀ one_le_two (by omega)
      rw [pow_add] at a3
      have a4 : (0 : ℝ) < 2 ^ (8 * n) := by positivity
      linarith
    rw [← mul_assoc]
    exact mul_le_mul a2 a1 (by positivity) (by positivity)
  have hh2 : (2 : ℝ) ^ (8 * n) * hol n ≤ 2 ^ (8 * n) * (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h0 (by positivity)
  have h99 : (99 / 100 : ℝ) ^ n ≤ (2 : ℝ) ^ (-((n : ℝ) / 600)) := by
    have a1 : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 100) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (show (100 : ℕ) ≠ 0 by norm_num) (Real.rpow_nonneg (by norm_num) _) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 100) : ℝ)), ← Real.rpow_mul (by norm_num),
        show (-(1 / 100) : ℝ) * ((100 : ℕ) : ℝ) = -1 by norm_num, ← half_neg]
      norm_num
    exact pw (by norm_num) a1 (by linarith)
  have hq : (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 600)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [sq]; linarith)
  have hfin : 8 * (2 : ℝ) ^ (-((n : ℝ) / 600)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 700)) := by
    have a1 : (8 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (2 : ℝ) ^ (3 : ℝ) = 2 ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast 2 3]; norm_num
    exact (mm a1 le_rfl (Real.rpow_nonneg (by norm_num) _)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have p1 := mul_le_mul_of_nonneg_right h99 hT0
  have p2 := mul_le_mul_of_nonneg_right hq hT0
  have p5 := mul_le_mul_of_nonneg_right hfin hT0
  have p6 : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) / 600)) * ‖T n z‖ := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hT0
  rw [mul_add] at hsm
  rw [hZ, show ∀ a b c d e : ℂ, a + b + c + d - e = (M n z - e) + (a - M n z) + b + c + d from fun a b c d e => by ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h8 hsm)) e2)) e3)) e4).trans ?_)
  linarith

end
end QGCE
#print axioms QGCE.mainE
