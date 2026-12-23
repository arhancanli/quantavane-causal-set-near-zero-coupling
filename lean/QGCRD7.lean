import QGCRD6
import QGCRAStage1
import QGCRALim

/-! # Range |b| <= 3/25: the theorem for the link action (K = 1)

`main12_link`: `|Z_n(b) - T_n(e^{ib})| ≤ 2^(-n/1000) |T_n(e^{ib})|` for all large `n`, uniformly in `|b| ≤ 3/25`. `limit12_link`: the growth constant. -/

namespace QGCR
open Finset QGCW QGCD Filter
open scoped Classical Topology
noncomputable section
variable {n : ℕ}

/-- Few diagrams against `T`, with a little room below `650e-6`. -/
theorem few_vs_T12' : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 3 / 25 → ∀ (F : Finset (Finset (Fin n × Fin n))) (a : Finset (Fin n × Fin n) → ℂ),
    (∀ H ∈ F, ‖a H‖ ≤ 2 ^ (5 * n)) → (F.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 6499 / 10 ^ 7) * (n : ℝ) ^ 2) →
    ‖∑ H ∈ F, a H * Complex.exp (b * Complex.I) ^ H.card‖ ≤ (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ :=
  few_vs_gen (l := 64985 / 10 ^ 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl fun _ hb => q_low12 hb

/-- Few diagrams with a factor `2^(6n)` against `T`. -/
theorem few_T12 : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 3 / 25 → 3 * (2 ^ (6 * n) * (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2)) ≤
    (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [eventually_ge_atTop (10 ^ 9)] with n hn b hb
  have hn' : (10 : ℝ) ^ 9 ≤ n := by exact_mod_cast hn
  have f1 : (10 : ℝ) ^ 9 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  have h1 := T_low_gen (l := 64985 / 10 ^ 8) hb (by norm_num) (by norm_num) (q_low12 hb) n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h4 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
  have h6 : (2 : ℝ) ^ (6 * n) ≤ (2 : ℝ) ^ (6 * (n : ℝ)) := by
    rw [← Real.rpow_natCast]; push_cast; exact le_rfl
  rw [← Real.rpow_add two_pos]
  refine (mm h4 (mm h6 le_rfl (by positivity)) (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  rw [sq]; linarith

theorem big_id12 (d k0 : ℕ) (z : ℂ) {X : Finset (Fin n)} (hX : X ≠ ∅) (t : Fin n → ℤ) :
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

/-- All terms with more than `0.0278 n` elements in `X` (stage 1), and the diagrams without a unique core. -/
theorem big_part12 : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 3 / 25 → ∀ d k : ℕ, 114 / 1000 * (n : ℝ) ≤ d → (d : ℝ) < 114 / 1000 * n + 1 → k = 77 * n / 10 ^ 4 →
    ‖∑ X ∈ univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 278 / 10 ^ 4 * n), ∑ t ∈ Lev Xᶜ,
      ∑ H ∈ diags n, (psi d k X t H : ℂ) * Complex.exp (b * Complex.I) ^ H.card‖ ≤
      (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [exc12_gen, hol12_few, stage1, few_vs_T12', eventually_ge_atTop (10 ^ 9)] with n e1 e2 e3 e4 hn b hb d k hd hd' hk
  have hn' : (10 : ℝ) ^ 9 ≤ n := by exact_mod_cast hn
  have f1 : (10 : ℝ) ^ 9 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (b * Complex.I) := ⟨_, rfl⟩
  have e4 := e4 b hb
  rw [← hz] at e4 ⊢
  have e1 := e1 d (by linarith) hd'
  rw [← hk] at e1
  have hkR : (k : ℝ) ≤ 77 / 10 ^ 4 * n := by
    have : 10 ^ 4 * k ≤ 77 * n := by omega
    have : (10 : ℝ) ^ 4 * k ≤ 77 * n := by exact_mod_cast this
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 278 / 10 ^ 4 * n) := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨a, ha⟩ : ∃ a : Finset (Fin n × Fin n) → ℂ, ∀ H, a H = ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ) :=
    ⟨_, fun _ => rfl⟩
  have s1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k X t H : ℂ) * z ^ H.card = ∑ H ∈ diags n, a H * z ^ H.card := by
    rw [sum_congr rfl fun X _ => sum_comm, sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [ha, sum_mul]; exact sum_congr rfl fun X _ => by rw [sum_mul]
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n) → (Fin n → ℤ) → Finset (Finset (Fin n × Fin n)), G = fun X t =>
    (diags n).filter fun H => (Good d k H ∧ NoH12 H) ∧ psi d k X t H ≠ 0 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = ((diags n).filter (fun H => ¬ Good d k H) ∪ (diags n).filter (fun H => ¬ NoH12 H)) ∪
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
      · by_cases hh : NoH12 H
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
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; positivity
    rw [← hr] at e1 e2
    have g1 : (F.card : ℝ) ≤ (((diags n).filter fun H => ¬ Good d k H).card + hol12 n) +
        ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
      rw [hF]; unfold hol12
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have g2 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ 2 ^ n * (4 ^ n * r) := by
      have r1 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ X ∈ B, (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      refine r1.trans (sc B _ (by positivity) (cs B) fun X hX => ?_)
      have r2 : (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ t ∈ Lev Xᶜ, ((G X t).card : ℝ) := by exact_mod_cast card_biUnion_le
      refine r2.trans (sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t ht => ?_)
      rw [hB] at hX
      rw [hG, hr]; exact e3 d k X t hd hkR (not_le.1 (mem_filter.1 hX).2).le
    have p1 : (1 : ℝ) ≤ 2 ^ n * 4 ^ n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (by norm_num))
    have p2 := mul_le_mul_of_nonneg_right p1 r0
    have p3 : (F.card : ℝ) ≤ 4 * (2 ^ n * 4 ^ n) * r := by linarith
    refine p3.trans ?_
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
    refine (mm (mm h4 (mm (pw (E := (n : ℝ)) (by norm_num) (show (2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]) (by linarith))
      (pw (E := 2 * (n : ℝ)) (by norm_num) h4 le_rfl) (by positivity)) (by positivity)) hr.le r0).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rw [sq]; linarith

/-- **The theorem for the link action in the range 3/25.** -/
theorem main12_link : ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ 3 / 25 →
    ‖Z n (Complex.exp (b * Complex.I)) - T n (Complex.exp (b * Complex.I))‖ ≤
      (2 : ℝ) ^ (-((n : ℝ) / 1000)) * ‖T n (Complex.exp (b * Complex.I))‖ := by
  filter_upwards [small_terms12, low_terms12, hol12_few, big_part12, few_vs_T12, exc12_gen, M_near12, few_T12, eventually_ge_atTop (10 ^ 9)]
    with n h1 h2 h0 h3 h4 h4' h5 h6 hn b hb
  have hn' : (10 : ℝ) ^ 9 ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := by linarith
  have f1 : (10 : ℝ) ^ 9 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' n0
  obtain ⟨d, hd⟩ : ∃ d, d = ⌈114 / 1000 * (n : ℝ)⌉₊ := ⟨_, rfl⟩
  have d1 : 114 / 1000 * (n : ℝ) ≤ d := by rw [hd]; exact Nat.le_ceil _
  have d2 : (d : ℝ) < 114 / 1000 * n + 1 := by rw [hd]; exact Nat.ceil_lt_add_one (by positivity)
  have dD : Dn n d := ⟨d1, by linarith⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 77 * n / 10 ^ 4 := ⟨_, rfl⟩
  have hkR : (k : ℝ) ≤ 77 / 10 ^ 4 * n := by
    have : 10 ^ 4 * k ≤ 77 * n := by omega
    have : (10 : ℝ) ^ 4 * k ≤ 77 * n := by exact_mod_cast this
    linarith
  have h4 := h4 b hb ((diags n).filter fun H => ¬ Good d k H) (fun H => 1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k X t H : ℂ))
    (fun H _ => coef_le (by omega) _ _ H) (by have := h4' d (by linarith) d2; rwa [← hk] at this)
  have h3 := h3 b hb d k d1 d2 hk
  have h5 := h5 b hb
  have h6 := h6 b hb
  have hz1 : ‖Complex.exp (b * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I b
  obtain ⟨z, hz⟩ : ∃ z, z = Complex.exp (b * Complex.I) := ⟨_, rfl⟩
  have h1 := h1 b hb z hz d k dD
  rw [← hz] at hz1 h3 h4 h5 h6 ⊢
  have h2 := h2 z hz1 d k dD hkR
  have hZ := Z_total d k n (Yq d k) (fun X t J => Yq_sub d k X t J) (fun t J => Yq_empty d k t J) z
  rw [← sum_filter_add_sum_filter_not univ (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 278 / 10 ^ 4 * n)] at hZ
  have hbig : ∑ X ∈ univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 278 / 10 ^ 4 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq d k X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term d k (Yq d k) z X t J D =
      ∑ X ∈ univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 278 / 10 ^ 4 * n), ∑ t ∈ Lev Xᶜ,
        ∑ H ∈ diags n, (psi d k X t H : ℂ) * z ^ H.card :=
    sum_congr rfl fun X hX => sum_congr rfl fun t _ => big_id12 _ _ _ (fun h => (mem_filter.1 hX).2 (by
      rw [h, card_empty]; push_cast; positivity)) t
  rw [hbig] at hZ
  have hsm : ‖∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 278 / 10 ^ 4 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq d k X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term d k (Yq d k) z X t J D‖ ≤
      ((2 : ℝ) ^ (-((n : ℝ) / 900)) * ‖T n z‖ + 2 ^ (6 * n) * hol12 n) +
        2 ^ (6 * n) * ((2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) + hol12 n) := by
    refine le_trans ?_ (add_le_add h1 h2)
    simp only [← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun X _ => (norm_sum_le _ _).trans (sum_le_sum fun t _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun J _ => (norm_sum_le _ _).trans (le_of_eq ?_))))
    exact filt_split _ (fun D : Finset (Fin n) => ¬ (X = ∅ ∧ D = ∅)) (fun D : Finset (Fin n) => (X.card : ℝ) + D.card ≤ 188 / 10 ^ 4 * n) _
  have hT0 : 0 ≤ ‖T n z‖ := norm_nonneg _
  have hh2 : (2 : ℝ) ^ (6 * n) * hol12 n ≤ 2 ^ (6 * n) * (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h0 (by positivity)
  have h99 : (99 / 100 : ℝ) ^ n ≤ (2 : ℝ) ^ (-((n : ℝ) / 900)) := by
    have a1 : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 100) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (show (100 : ℕ) ≠ 0 by norm_num) (Real.rpow_nonneg (by norm_num) _) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 100) : ℝ)), ← Real.rpow_mul (by norm_num),
        show (-(1 / 100) : ℝ) * ((100 : ℕ) : ℝ) = -1 by norm_num, ← half_neg]
      norm_num
    exact pw (by norm_num) a1 (by linarith)
  have hq : (2 : ℝ) ^ (-(1 / 10 ^ 8 * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 900)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [sq]; linarith)
  have h8 : 5 * (2 : ℝ) ^ (-((n : ℝ) / 900)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 1000)) := by
    have a1 : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (2 : ℝ) ^ (3 : ℝ) = 2 ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast 2 3]; norm_num
    exact (mm a1 le_rfl (Real.rpow_nonneg (by norm_num) _)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have p1 := mul_le_mul_of_nonneg_right h99 hT0
  have p2 := mul_le_mul_of_nonneg_right hq hT0
  have p5 := mul_le_mul_of_nonneg_right h8 hT0
  rw [hZ, show ∀ a b c d e : ℂ, a + (b + c) + d - e = (a - e) + b + c + d from fun a b c d e => by ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h5 hsm)) h3)) h4).trans ?_)
  linarith

/-- **The limit** for `|b| ≤ 3/25`. -/
theorem limit12_link (b : ℝ) (hb : |b| ≤ 3 / 25) :
    Tendsto (fun n : ℕ => Real.logb 2 ‖Z n (Complex.exp (b * Complex.I))‖ / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 4 * Real.logb 2 ‖1 + Complex.exp (b * Complex.I)‖)) := by
  refine limit_of12 (F := fun n => Z n (Complex.exp (b * Complex.I))) hb (c := 1 / 1000) (by norm_num) ?_
  filter_upwards [main12_link] with n hn
  refine (hn b hb).trans (le_of_eq ?_)
  congr 2; ring

end
end QGCR
#print axioms QGCR.big_part12
#print axioms QGCR.main12_link
#print axioms QGCR.limit12_link
