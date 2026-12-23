import QGCDTerms
import QGCDMany

/-! # Every link phase with |b| <= 1/100: the theorem

`main`: the path sum over all labelled orders on `n` elements with the link action equals the three-layer sum `T n` up to the
relative error `2^(-n/400)`, uniformly in `|b| ≤ 1/100`. `limit`: the growth constant. -/

namespace QGCD
open Finset QGCW Filter
open scoped Classical Topology
noncomputable section
variable {n : ℕ}

theorem hol_few : ∀ᶠ n : ℕ in atTop, hol n ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  filter_upwards [hole_few] with n h
  refine le_trans (Nat.cast_le.2 (card_le_card fun H hH => ?_)) h
  exact mem_filter.2 (mem_filter.1 hH)

theorem few_vs_T2 : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 1 / 100 → ∀ (F : Finset (Finset (Fin n × Fin n))) (a : Finset (Fin n × Fin n) → ℂ), (∀ H ∈ F, ‖a H‖ ≤ 2 ^ (5 * n)) →
    (F.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2) →
    ‖∑ H ∈ F, a H * Complex.exp (b * Complex.I) ^ H.card‖ ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [num_vs_T] with n hn b hb F a ha hF
  obtain ⟨h0, -, -⟩ := phase_facts hb
  have h1 : ‖∑ H ∈ F, a H * Complex.exp (b * Complex.I) ^ H.card‖ ≤ F.card * 2 ^ (5 * n) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun H hH => ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
    rw [norm_mul, norm_pow, h0, one_pow, mul_one]; exact ha H hH
  refine h1.trans (le_trans ?_ (hn b hb))
  rw [mul_comm]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two (by omega)) hF (Nat.cast_nonneg _) (by positivity)

theorem big_idD (d k0 : ℕ) (z : ℂ) {X : Finset (Fin n)} (hX : X ≠ ∅) (t : Fin n → ℤ) :
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
      ∑ D ∈ (Xᶜ \ Yq d k0 X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term d k0 (Yq d k0) z X t J D =
    ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * z ^ H.card := by
  symm
  unfold diags
  rw [sum_psi]
  refine sum_congr rfl fun J _ => ?_
  have hf : (Xᶜ \ Yq d k0 X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)) = (Xᶜ \ Yq d k0 X t J).powerset :=
    filter_true_of_mem fun D _ h => hX h.1
  rw [hf]
  convert term_sum d k0 (Yq d k0) (fun X t J => Yq_sub d k0 X t J) z X t J using 3

/-- All terms with more than `0.0026 n` elements in `X`. -/
theorem big_partD : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 1 / 100 →
    ‖∑ X ∈ univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
      ∑ H ∈ diags n, (psi (3 * n / 25) (n / 1000) X t H : ℂ) * Complex.exp (b * Complex.I) ^ H.card‖ ≤
      (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [exc_few, hol_few, X_manyD, few_vs_T2, eventually_ge_atTop (10 ^ 10)] with n e1 e2 e3 e4 hn b hb
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have f1 : (10 : ℝ) ^ 10 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (b * Complex.I) := ⟨_, rfl⟩
  have e4 := e4 b hb
  rw [← hz] at e4 ⊢
  obtain ⟨d, hd⟩ : ∃ d, d = 3 * n / 25 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = n / 1000 := ⟨_, rfl⟩
  rw [← hd, ← hk] at e1 e3 ⊢
  obtain ⟨B, hB⟩ : ∃ B, B = univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 26 / 10000 * n) := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨a, ha⟩ : ∃ a : Finset (Fin n × Fin n) → ℂ, ∀ H, a H = ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ) :=
    ⟨_, fun _ => rfl⟩
  have s1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * z ^ H.card = ∑ H ∈ diags n, a H * z ^ H.card := by
    rw [sum_congr rfl fun X _ => sum_comm, sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [ha, sum_mul]; exact sum_congr rfl fun X _ => by rw [sum_mul]
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n) → (Fin n → ℤ) → Finset (Finset (Fin n × Fin n)), G = fun X t =>
    (diags n).filter fun H => (Good d k H ∧ NF H) ∧ psi d k X t H ≠ 0 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = ((diags n).filter (fun H => ¬ Good d k H) ∪ (diags n).filter (fun H => ¬ NF H)) ∪
    B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t := ⟨_, rfl⟩
  have hFd : F ⊆ diags n := fun H hH => by
    rw [hF] at hH
    rcases mem_union.1 hH with h | h
    · rcases mem_union.1 h with h | h <;> exact (mem_filter.1 h).1
    · obtain ⟨X, -, h⟩ := mem_biUnion.1 h
      obtain ⟨t, -, h⟩ := mem_biUnion.1 h
      rw [hG] at h; exact (mem_filter.1 h).1
  have s2 : ∑ H ∈ F, a H * z ^ H.card = ∑ H ∈ diags n, a H * z ^ H.card := by
    refine sum_subset hFd fun H hH hno => ?_
    have h0 : a H = 0 := by
      rw [ha]
      refine sum_eq_zero fun X hX => sum_eq_zero fun t ht => ?_
      by_contra hne
      have hne' : psi d k X t H ≠ 0 := fun h => hne (by rw [h]; simp)
      refine hno ?_
      rw [hF]
      by_cases hg : Good d k H
      · by_cases hh : NF H
        · refine mem_union_right _ (mem_biUnion.2 ⟨X, hX, mem_biUnion.2 ⟨t, ht, ?_⟩⟩)
          rw [hG]; exact mem_filter.2 ⟨hH, ⟨hg, hh⟩, hne'⟩
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hH, hh⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hH, hg⟩))
    rw [h0, zero_mul]
  rw [s1, ← s2]
  refine e4 F a (fun H _ => ?_) ?_
  · rw [ha]
    refine (norm_sum_le _ _).trans ((sc B _ (r := 4 ^ n * 2 ^ n) (by positivity) (cs B) fun X _ => (norm_sum_le _ _).trans
      (sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t _ => ?_)).trans ?_)
    · have g1 := psi_abs d k X t H
      have g2 : (2 : ℤ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ X)
      rw [Complex.norm_intCast]
      exact_mod_cast g1.trans g2
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have g1 : (F.card : ℝ) ≤ (((diags n).filter fun H => ¬ Good d k H).card + hol n) +
        ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
      rw [hF]; unfold hol
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have g2 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ 2 ^ n * (4 ^ n * (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 5) * (n : ℝ) ^ 2)) := by
      have r1 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ X ∈ B, (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      refine r1.trans (sc B _ (by positivity) (cs B) fun X hX => ?_)
      have r2 : (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ t ∈ Lev Xᶜ, ((G X t).card : ℝ) := by exact_mod_cast card_biUnion_le
      refine r2.trans (sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t ht => ?_)
      rw [hB] at hX
      rw [hG]; exact e3 X t (not_le.1 (mem_filter.1 hX).2)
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

/-- **Main estimate.** For all large `n` and every real `b` with `|b| ≤ 1/100`: `|Z_n(b) - T_n(e^{ib})| ≤ 2^(-n/400) |T_n(e^{ib})|`. -/
theorem main : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 1 / 100 →
    ‖Z n (Complex.exp (b * Complex.I)) - T n (Complex.exp (b * Complex.I))‖ ≤
      (2 : ℝ) ^ (-((n : ℝ) / 400)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [small_termsD, low_termsD, hol_few, big_partD, exc_restD, M_near_T, num_vs_T, eventually_ge_atTop (10 ^ 10)]
    with n h1 h2 h0 h3 h4 h5 h6 hn b hb
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  have f1 : (10 : ℝ) ^ 10 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  obtain ⟨z1, z2, z3⟩ := phase_facts hb
  have h3 := h3 b hb
  have h4 := h4 b hb
  have h6 := h6 b hb
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (b * Complex.I) := ⟨_, rfl⟩
  rw [← hz] at z1 z2 z3 h3 h4 h6 ⊢
  have h5 := h5 z z2
  obtain ⟨k, hk⟩ : ∃ k, k = n / 1000 := ⟨_, rfl⟩
  rw [← hk] at h3 h4
  have h1 := h1 z z1 z2 z3 k
  have h2 := h2 z z1 k
  have hZ := Z_total (3 * n / 25) k n (Yq (3 * n / 25) k) (fun X t J => Yq_sub (3 * n / 25) k X t J) (fun t J => Yq_empty (3 * n / 25) k t J) z
  rw [← sum_filter_add_sum_filter_not univ (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n)] at hZ
  have hbig : ∑ X ∈ univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq (3 * n / 25) k X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term (3 * n / 25) k (Yq (3 * n / 25) k) z X t J D =
      ∑ X ∈ univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
        ∑ H ∈ diags n, (psi (3 * n / 25) k X t H : ℂ) * z ^ H.card :=
    sum_congr rfl fun X hX => sum_congr rfl fun t _ => big_idD _ _ _ (fun h => (mem_filter.1 hX).2 (by
      rw [h, card_empty]; push_cast; positivity)) t
  rw [hbig] at hZ
  have hsm : ‖∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq (3 * n / 25) k X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term (3 * n / 25) k (Yq (3 * n / 25) k) z X t J D‖ ≤
      ((2 : ℝ) ^ (-((n : ℝ) / 300)) * ‖T n z‖ + 2 ^ (6 * n) * hol n) +
        2 ^ (6 * n) * ((2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) + hol n) := by
    refine le_trans ?_ (add_le_add h1 h2)
    simp only [← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun X _ => (norm_sum_le _ _).trans (sum_le_sum fun t _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun J _ => (norm_sum_le _ _).trans (le_of_eq ?_))))
    exact filt_split _ (fun D : Finset (Fin n) => ¬ (X = ∅ ∧ D = ∅)) (fun D : Finset (Fin n) => (D.card : ℝ) ≤ 16 / 10000 * n) _
  have hT0 : 0 ≤ ‖T n z‖ := norm_nonneg _
  -- holes
  have hh : 3 * (2 ^ (6 * n) * (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n z‖ := by
    refine le_trans ?_ h6
    have a1 : (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - 460 / 10 ^ 8) * (n : ℝ) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have a2 : (3 : ℝ) * 2 ^ (6 * n) ≤ 2 ^ (10 * n) := by
      have a3 : (2 : ℝ) ^ (6 * n + 2) ≤ 2 ^ (10 * n) := pow_le_pow_right₀ one_le_two (by omega)
      rw [pow_add] at a3
      have a4 : (0 : ℝ) < 2 ^ (6 * n) := by positivity
      linarith
    rw [← mul_assoc]
    exact mul_le_mul a2 a1 (by positivity) (by positivity)
  have hh2 : (2 : ℝ) ^ (6 * n) * hol n ≤ 2 ^ (6 * n) * (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h0 (by positivity)
  have h99 : (99 / 100 : ℝ) ^ n ≤ (2 : ℝ) ^ (-((n : ℝ) / 300)) := by
    have a1 : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 100) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (show (100 : ℕ) ≠ 0 by norm_num) (Real.rpow_nonneg (by norm_num) _) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 100) : ℝ)), ← Real.rpow_mul (by norm_num),
        show (-(1 / 100) : ℝ) * ((100 : ℕ) : ℝ) = -1 by norm_num, ← half_neg]
      norm_num
    exact pw (by norm_num) a1 (by linarith)
  have hq : (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 300)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [sq]; linarith)
  have h8 : 5 * (2 : ℝ) ^ (-((n : ℝ) / 300)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 400)) := by
    have a1 : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (2 : ℝ) ^ (3 : ℝ) = 2 ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast 2 3]; norm_num
    exact (mm a1 le_rfl (Real.rpow_nonneg (by norm_num) _)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have p1 := mul_le_mul_of_nonneg_right h99 hT0
  have p2 := mul_le_mul_of_nonneg_right hq hT0
  have p5 := mul_le_mul_of_nonneg_right h8 hT0
  rw [hZ, show ∀ a b c d e : ℂ, a + (b + c) + d - e = (a - e) + b + c + d from fun a b c d e => by ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h5 hsm)) h3)) h4).trans ?_)
  linarith

/-- The main estimate with an explicit quantifier over `n`. -/
theorem main_n0 : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ b : ℝ, |b| ≤ 1 / 100 →
    ‖Z n (Complex.exp (b * Complex.I)) - T n (Complex.exp (b * Complex.I))‖ ≤
      (2 : ℝ) ^ (-((n : ℝ) / 400)) * ‖T n (Complex.exp (b * Complex.I))‖ := eventually_atTop.1 main

/-- **The limit.** For every real `b` with `|b| ≤ 1/100`: `n^-2 log2 |Z_n(b)| → (1/4) log2 |1 + e^{ib}|`. -/
theorem limit (b : ℝ) (hb : |b| ≤ 1 / 100) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖Z n (Complex.exp (b * Complex.I))‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (b * Complex.I)‖)) := limit_of_main main b hb

end
end QGCD
#print axioms QGCD.big_partD
#print axioms QGCD.main
#print axioms QGCD.main_n0
#print axioms QGCD.limit
