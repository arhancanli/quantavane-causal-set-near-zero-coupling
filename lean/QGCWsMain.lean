import QGCWsTerms
import QGCWsMany
import QGCWxRest

/-! # Step S6: the assembly. Theorem 1 of the paper for the link action (`K = 1`)

`Z_total` splits `Z` into the main term `M`, the terms with small exposed sets (`small_terms`), those with many low elements
(`low_part`), those with many exceptional elements (`big_part`) and the exceptional diagrams (`exc_rest`). -/

namespace QGCW
open Finset Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem q_lowd {q δ : ℝ} (hδ : 0 ≤ δ) (hq : 0 ≤ q) (h : 2 ≤ (1 + δ) * q) : (2 : ℝ) ^ (1 - 2 * δ) ≤ q := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ (2 * δ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_le_iff₀ hp]
  have := mul_le_mul_of_nonneg_right (one_add_le hδ) hq
  linarith

theorem norm_facts {z : ℂ} {δ : ℝ} (h : ‖z - 1‖ ≤ δ) : ‖z‖ ≤ 1 + δ ∧ 2 - δ ≤ ‖1 + z‖ ∧ ‖1 + z‖ ≤ 2 + δ := by
  have e : ‖(2 : ℂ)‖ = 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · have : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by
      calc ‖z‖ = ‖(z - 1) + 1‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    rw [norm_one] at this; linarith
  · have : ‖(2 : ℂ)‖ ≤ ‖1 + z‖ + ‖z - 1‖ := by
      calc ‖(2 : ℂ)‖ = ‖(1 + z) - (z - 1)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    rw [e] at this; linarith
  · have : ‖1 + z‖ ≤ ‖z - 1‖ + ‖(2 : ℂ)‖ := by
      calc ‖1 + z‖ = ‖(z - 1) + 2‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    rw [e] at this; linarith

theorem T_low {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 100) {z : ℂ} (hz : ‖z - 1‖ ≤ δ) (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 - δ / 2 * (n : ℝ) ^ 2 - 2) ≤ ‖T n z‖ := by
  obtain ⟨-, q1, -⟩ := norm_facts hz
  have hql := q_lowd h0 (norm_nonneg (1 + z)) (by nlinarith)
  have hN : (n : ℝ) ^ 2 / 4 - 1 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
    have : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 4 := by omega
    have : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast this
    linarith
  have hT := T_lower (n := n) (hz.trans h1)
  have k1 : (1 : ℝ) ≤ (n.choose (n / 2) : ℝ) * 2 ^ (n - n / 2) := by
    have a1 : 1 ≤ n.choose (n / 2) := Nat.choose_pos (Nat.div_le_self _ _)
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast a1) (one_le_pow₀ (by norm_num))
  have k2 : (2 : ℝ) ^ ((1 - 2 * δ) * ((n : ℝ) ^ 2 / 4 - 1)) ≤ ‖1 + z‖ ^ (n ^ 2 / 4) :=
    pwl hql (mul_le_mul_of_nonneg_left hN (by linarith))
  have k4 : (2 : ℝ) ^ (-1 : ℝ) ≤ 3 / 4 := by rw [← half_neg]; norm_num
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans ((mml k4 k2).trans (le_trans ?_ hT))
  · nlinarith
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) k1) (by norm_num)

/-! ## Counting sums -/

theorem sc {α : Type*} (s : Finset α) (f : α → ℝ) {r K : ℝ} (hr : 0 ≤ r) (hc : (s.card : ℝ) ≤ K) (h : ∀ x ∈ s, f x ≤ r) :
    ∑ x ∈ s, f x ≤ K * r := (sum_le_card_nsmul s f r h).trans (by
  rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc hr)

theorem cs (s : Finset (Finset (Fin n))) : (s.card : ℝ) ≤ 2 ^ n := by
  have := card_le_univ s
  rw [Fintype.card_finset, Fintype.card_fin] at this; exact_mod_cast this

theorem filt_split {α : Type*} (s : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] (f : α → ℝ) :
    ∑ x ∈ s.filter p, f x = ∑ x ∈ s.filter (fun x => p x ∧ q x), f x + ∑ x ∈ s.filter (fun x => p x ∧ ¬ q x), f x := by
  rw [← sum_filter_add_sum_filter_not (s.filter p) q, filter_filter, filter_filter]

/-- The sum over `J`, `D` grouped by the set `Y` of partners. -/
theorem regroup (d k0 : ℕ) (z : ℂ) (X : Finset (Fin n)) (t : Fin n → ℤ) (c : Finset (Fin n) → Prop) [DecidablePred c] :
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
      ∑ D ∈ (Xᶜ \ Yp d k0 X t J).powerset.filter c, ‖term d k0 (Yp d k0) z X t J D‖ =
    ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ 8 * X.card), ∑ D ∈ (Xᶜ \ Y).powerset.filter c,
      ∑ J ∈ Js d k0 X Y t, ‖term d k0 (Yp d k0) z X t J D‖ := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ 8 * X.card)
    (g := fun J => Yp d k0 X t J) (fun J _ => mem_filter.2 ⟨mem_univ _, Yp_sub _ _ _ _ _, Yp_card _ _ _ _ _⟩)]
  refine sum_congr rfl fun Y _ => ?_
  have a1 : ∑ J ∈ (univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J)).filter
      (fun J => Yp d k0 X t J = Y), ∑ D ∈ (Xᶜ \ Yp d k0 X t J).powerset.filter c, ‖term d k0 (Yp d k0) z X t J D‖ =
      ∑ J ∈ (univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J)).filter
      (fun J => Yp d k0 X t J = Y), ∑ D ∈ (Xᶜ \ Y).powerset.filter c, ‖term d k0 (Yp d k0) z X t J D‖ :=
    sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2]
  have a2 : ∑ J ∈ Js d k0 X Y t, ∑ D ∈ (Xᶜ \ Y).powerset.filter c, ‖term d k0 (Yp d k0) z X t J D‖ =
      ∑ J ∈ (univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J)).filter
      (fun J => Yp d k0 X t J = Y), ∑ D ∈ (Xᶜ \ Y).powerset.filter c, ‖term d k0 (Yp d k0) z X t J D‖ := by
    refine sum_subset (fun J hJ => ?_) fun J hJ hn => ?_
    · obtain ⟨b1, -, b2⟩ := (mem_filter.1 hJ).2
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, b1⟩, b2⟩
    · obtain ⟨b1, b2⟩ := mem_filter.1 hJ
      have b3 : psiJ d k0 X t J = 0 := by
        by_contra hc; exact hn (mem_filter.2 ⟨mem_univ _, (mem_filter.1 b1).2, hc, b2⟩)
      exact sum_eq_zero fun D _ => by unfold term; rw [b3]; simp
  exact a1.trans (a2.symm.trans sum_comm)

/-! ## Many low elements -/

/-- The terms with given `(X, t, Y, D)` against the number of admissible diagrams, for all sizes. -/
theorem low_block {d k0 : ℕ} {z : ℂ} {δ : ℝ} (h0 : 0 ≤ δ) (hz : ‖z - 1‖ ≤ δ) (X D Y : Finset (Fin n)) (t : Fin n → ℤ) :
    ∑ J ∈ Js d k0 X Y t, ‖term d k0 (Yp d k0) z X t J D‖ ≤
      2 ^ n * ((1 + δ) ^ (3 * (n * n)) * ((univ.filter fun H => Adm d k0 X D Y t H).card : ℝ)) := by
  obtain ⟨q1, -, q3⟩ := norm_facts hz
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ (Y ∪ D))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ (Y ∪ D) := by rw [hTh, compl_compl]
  have cn : ∀ S : Finset (Fin n), S.card ≤ n := fun S => (card_le_univ S).trans (by rw [Fintype.card_fin])
  have hL : (1 : ℝ) ≤ 1 + δ := by linarith
  have hf : ∀ J, (Fm X D Y t J).card ≤ n * n := fun J => by
    refine (card_le_card (Fm_sub hThc)).trans ((card_le_card (Es_sub_Eo t Th)).trans ((card_Eo t Th).trans ?_))
    have := Nat.pow_le_pow_left (cn Th) 2
    rw [sq n] at this; omega
  have h1 : ∀ J ∈ Js d k0 X Y t, ‖term d k0 (Yp d k0) z X t J D‖ ≤
      2 ^ n * ((1 + δ) ^ (3 * (n * n)) * ∑ _S ∈ Ss d X D Y t J, (2 : ℝ) ^ (Fm X D Y t J).card) := by
    intro J hJ
    refine (term_norm hJ hL q1 hThc).trans ?_
    have a1 : (2 : ℝ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (cn X)
    have a2 : (1 + δ) ^ (2 * Thᶜ.card * Fintype.card (Fin n)) ≤ (1 + δ) ^ (2 * (n * n)) := by
      refine pow_le_pow_right₀ hL ?_
      rw [Fintype.card_fin]; nlinarith [Nat.mul_le_mul_right n (cn Thᶜ)]
    have a3 : ∑ _S ∈ Ss d X D Y t J, ‖1 + z‖ ^ (Fm X D Y t J).card ≤
        (1 + δ) ^ (n * n) * ∑ _S ∈ Ss d X D Y t J, (2 : ℝ) ^ (Fm X D Y t J).card := by
      rw [mul_sum]
      refine sum_le_sum fun S _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (show ‖1 + z‖ ≤ (1 + δ) * 2 by linarith) _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (hf J)) (by positivity)
    have b1 : (0 : ℝ) ≤ ∑ _S ∈ Ss d X D Y t J, ‖1 + z‖ ^ (Fm X D Y t J).card := sum_nonneg fun _ _ => by positivity
    refine (mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3 b1 (by positivity)).trans (le_of_eq ?_)
    rw [show 3 * (n * n) = 2 * (n * n) + n * n by ring, pow_add]; ring
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cubes_le_adm d k0 X D Y t) (by positivity)) (by positivity)

theorem low_part : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ δ → ∀ k0 : ℕ,
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yp (n / 100) k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ ¬ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n),
          ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ ≤ (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * ‖T n z‖ := by
  obtain ⟨c0, hc0, h0⟩ := low_many
  obtain ⟨c, hc⟩ : ∃ c, c = min c0 1 := ⟨_, rfl⟩
  have c1 : 0 < c := by rw [hc]; exact lt_min hc0 one_pos
  have c2 : c ≤ 1 := by rw [hc]; exact min_le_right _ _
  have c3 : c ≤ c0 := by rw [hc]; exact min_le_left _ _
  refine ⟨c / 2, by positivity, c / 100, by positivity, ?_⟩
  filter_upwards [h0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (20 / c)] with n h1 hn z hz k0
  have hn2 : 20 ≤ c * n := by rw [div_le_iff₀ c1] at hn; linarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn1 : (20 : ℝ) ≤ n := by nlinarith
  have f1 : 20 * (n : ℝ) ≤ c * (n : ℝ) ^ 2 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((n : ℝ) + (6 * (c / 100) * (n : ℝ) ^ 2 + (1 / 4 - c) * (n : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.rpow_nonneg (by norm_num) _
  have b1 : ∀ X : Finset (Fin n), (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n → ∀ t ∈ Lev Xᶜ, ∀ Y D : Finset (Fin n), D ⊆ Xᶜ →
      1 / (2 * 10 ^ 15) * (n : ℝ) < D.card →
      ∑ J ∈ Js (n / 100) k0 X Y t, ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ ≤ r := by
    intro X hX t ht Y D hD hDc
    refine (low_block (by positivity) hz X D Y t).trans ?_
    rw [hr]
    refine mm (pw (by norm_num) two_one.le (by linarith)) (mm (pw (by positivity) (one_add_le (by positivity)) (le_of_eq (by push_cast; ring)))
      ((h1 k0 X t ht D hD hX hDc Y).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)) (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have tot := sc (univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n)) (fun X => ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yp (n / 100) k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ ¬ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n),
          ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖) (r := 4 ^ n * (2 ^ n * (2 ^ n * r))) (by positivity) (cs _)
    fun X hX => sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t ht => by
      rw [regroup]
      refine sc _ _ (by positivity) (cs _) fun Y _ => sc _ _ hr0 (cs _) fun D hD => ?_
      obtain ⟨g1, g2⟩ := mem_filter.1 hD
      exact b1 X (mem_filter.1 hX).2 t ht Y D ((mem_powerset.1 g1).trans sdiff_subset) (not_le.1 g2.2)
  refine tot.trans ?_
  have hT := T_low (by positivity) (by linarith : c / 100 ≤ 1 / 100) hz n
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
  have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n : ℝ) := pw (by norm_num) two_one.le (by linarith)
  refine (mm h2n (mm (pw (E := 2 * (n : ℝ)) (by norm_num) h4 le_rfl) (mm h2n (mm h2n hr.le hr0) (by positivity)) (by positivity))
    (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans (mml le_rfl hT))
  linarith

/-! ## Many exceptional elements -/

theorem big_id (d k0 : ℕ) (z : ℂ) {X : Finset (Fin n)} (hX : X ≠ ∅) (t : Fin n → ℤ) :
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
      ∑ D ∈ (Xᶜ \ Yp d k0 X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term d k0 (Yp d k0) z X t J D =
    ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * z ^ H.card := by
  symm
  unfold diags
  rw [sum_psi]
  refine sum_congr rfl fun J _ => ?_
  have hf : (Xᶜ \ Yp d k0 X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)) = (Xᶜ \ Yp d k0 X t J).powerset :=
    filter_true_of_mem fun D _ h => hX h.1
  rw [hf]
  convert term_sum d k0 (Yp d k0) (fun X t J => Yp_sub d k0 X t J) z X t J using 3

theorem big_part : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ δ →
    ‖∑ X ∈ univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n), ∑ t ∈ Lev Xᶜ,
      ∑ H ∈ diags n, (psi (n / 100) ⌊(1 / (2 * 10 ^ 22) : ℝ) * n⌋₊ X t H : ℂ) * z ^ H.card‖ ≤
      (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * ‖T n z‖ := by
  obtain ⟨c1, hc1, h1⟩ := exc_few (show (0 : ℝ) < 1 / (2 * 10 ^ 22) by norm_num) (by norm_num)
  obtain ⟨c2, hc2, h2⟩ := X_many
  obtain ⟨c, hc⟩ : ∃ c, c = min (min (c1 / 2) (c2 / 2)) 1 := ⟨_, rfl⟩
  have k0 : 0 < c := by rw [hc]; exact lt_min (lt_min (by linarith) (by linarith)) one_pos
  have k1 : c ≤ 1 := by rw [hc]; exact min_le_right _ _
  have k2 : c ≤ c1 / 2 := by rw [hc]; exact (min_le_left _ _).trans (min_le_left _ _)
  have k3 : c ≤ c2 / 2 := by rw [hc]; exact (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ, h3⟩ := few_sum k0 k1
  refine ⟨c / 2, by positivity, δ, hδ, ?_⟩
  filter_upwards [h1, h2, h3, tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / c), eventually_ge_atTop 1]
    with n e1 e2 e3 hn hn1 z hz
  have hn2 : 8 ≤ c * n := by rw [div_le_iff₀ k0] at hn; linarith
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have f1 : 8 * (n : ℝ) ≤ c * (n : ℝ) ^ 2 := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊(1 / (2 * 10 ^ 22) : ℝ) * n⌋₊ := ⟨_, rfl⟩
  rw [← hk] at e1 ⊢
  rw [← hk] at e2
  obtain ⟨B, hB⟩ : ∃ B, B = univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n) := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨a, ha⟩ : ∃ a : Finset (Fin n × Fin n) → ℂ, ∀ H, a H = ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, (psi (n / 100) k X t H : ℂ) :=
    ⟨_, fun _ => rfl⟩
  have s1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi (n / 100) k X t H : ℂ) * z ^ H.card = ∑ H ∈ diags n, a H * z ^ H.card := by
    rw [sum_congr rfl fun X _ => sum_comm, sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [ha, sum_mul]; exact sum_congr rfl fun X _ => by rw [sum_mul]
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n) → (Fin n → ℤ) → Finset (Finset (Fin n × Fin n)), G = fun X t =>
    (diags n).filter fun H => Good (n / 100) k H ∧ psi (n / 100) k X t H ≠ 0 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (diags n).filter (fun H => ¬ Good (n / 100) k H) ∪ B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t := ⟨_, rfl⟩
  have hFd : F ⊆ diags n := fun H hH => by
    rw [hF] at hH
    rcases mem_union.1 hH with h | h
    · exact (mem_filter.1 h).1
    · obtain ⟨X, -, h⟩ := mem_biUnion.1 h
      obtain ⟨t, -, h⟩ := mem_biUnion.1 h
      rw [hG] at h; exact (mem_filter.1 h).1
  have s2 : ∑ H ∈ F, a H * z ^ H.card = ∑ H ∈ diags n, a H * z ^ H.card := by
    refine sum_subset hFd fun H hH hno => ?_
    have h0 : a H = 0 := by
      rw [ha]
      refine sum_eq_zero fun X hX => sum_eq_zero fun t ht => ?_
      by_contra hne
      have hne' : psi (n / 100) k X t H ≠ 0 := fun h => hne (by rw [h]; simp)
      refine hno ?_
      rw [hF]
      by_cases hg : Good (n / 100) k H
      · refine mem_union_right _ (mem_biUnion.2 ⟨X, hX, mem_biUnion.2 ⟨t, ht, ?_⟩⟩)
        rw [hG]; exact mem_filter.2 ⟨hH, hg, hne'⟩
      · exact mem_union_left _ (mem_filter.2 ⟨hH, hg⟩)
    rw [h0, zero_mul]
  rw [s1, ← s2]
  refine e3 z hz F a hFd (fun H _ => ?_) ?_
  · rw [ha]
    refine (norm_sum_le _ _).trans ((sc B _ (r := 4 ^ n * 2 ^ n) (by positivity) (cs B) fun X _ => (norm_sum_le _ _).trans
      (sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t _ => ?_)).trans ?_)
    · have g1 := psi_abs (n / 100) k X t H
      have g2 : (2 : ℤ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ X)
      rw [Complex.norm_intCast]
      exact_mod_cast g1.trans g2
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have g1 : (F.card : ℝ) ≤ (((diags n).filter fun H => ¬ Good (n / 100) k H).card : ℝ) +
        ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
      rw [hF]; exact_mod_cast card_union_le _ _
    have g2 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ 2 ^ n * (4 ^ n * (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2)) := by
      have r1 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ X ∈ B, (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2) := Real.rpow_nonneg (by norm_num) _
      refine r1.trans (sc B _ (by positivity) (cs B) fun X hX => ?_)
      have r2 : (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ t ∈ Lev Xᶜ, ((G X t).card : ℝ) := by exact_mod_cast card_biUnion_le
      refine r2.trans (sc _ _ hp (Lev_cardR Xᶜ) fun t ht => ?_)
      rw [hB] at hX
      rw [hG]; exact e2 X t ht (not_le.1 (mem_filter.1 hX).2)
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
    have hp : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2) := Real.rpow_nonneg (by norm_num) _
    have q1 : c * (n : ℝ) ^ 2 ≤ c1 / 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right k2 (by positivity)
    have q2 : c * (n : ℝ) ^ 2 ≤ c2 / 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right k3 (by positivity)
    have g3 : (2 : ℝ) ^ ((1 / 4 - c1) * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have g4 : 2 ^ n * (4 ^ n * (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2 - 1) := by
      refine (mm (pw (E := (n : ℝ)) (by norm_num) two_one.le (by linarith)) (mm (pw (E := 2 * (n : ℝ)) (by norm_num) h4 le_rfl) le_rfl hp)
        (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have g5 : (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2) = (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2 - 1) * 2 := by
      rw [← Real.rpow_add_one (by norm_num)]; congr 1; ring
    rw [g5]; linarith

/-! ## The theorem -/

/-- **Theorem 1 of the paper for the link action.** There are `δ > 0` and `c > 0` such that for all large `n` and all
complex `z` with `|z - 1| ≤ δ` the path sum over all labelled orders on `n` elements is the three-layer sum `T n z` up to
a relative error `2 ^ (-c n)`. -/
theorem main : ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ δ →
    ‖Z n z - T n z‖ ≤ (2 : ℝ) ^ (-(c * (n : ℝ))) * ‖T n z‖ := by
  obtain ⟨cl, hcl, δl, hδl, hl⟩ := low_part
  obtain ⟨cb, hcb, δb, hδb, hb⟩ := big_part
  obtain ⟨ce, hce, δe, hδe, he⟩ := exc_rest (η0 := 1 / (2 * 10 ^ 22)) (by norm_num) (by norm_num)
  refine ⟨min (min δl δb) (min δe (1 / 10 ^ 6)), lt_min (lt_min hδl hδb) (lt_min hδe (by norm_num)), 1 / 10000, by norm_num, ?_⟩
  have ev : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 5000)) := fun c hc => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / c)] with n hn
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h1 : 1 ≤ c * n := by rw [div_le_iff₀ hc] at hn; linarith
    have h2 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  filter_upwards [small_terms, hl, hb, he, M_near_T, ev cl hcl, ev cb hcb, ev ce hce, eventually_ge_atTop 30000]
    with n h1 h2 h3 h4 h5 g2 g3 g4 hn z hz
  have z1 : ‖z - 1‖ ≤ δl := hz.trans ((min_le_left _ _).trans (min_le_left _ _))
  have z2 : ‖z - 1‖ ≤ δb := hz.trans ((min_le_left _ _).trans (min_le_right _ _))
  have z3 : ‖z - 1‖ ≤ δe := hz.trans ((min_le_right _ _).trans (min_le_left _ _))
  have z4 : ‖z - 1‖ ≤ 1 / 10 ^ 6 := hz.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h3 := h3 z z2
  have h4 := h4 z z3
  have h5 := h5 z (z4.trans (by norm_num))
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊(1 / (2 * 10 ^ 22) : ℝ) * n⌋₊ := ⟨_, rfl⟩
  rw [← hk] at h3 h4
  have h1 := h1 z z4 k
  have h2 := h2 z z1 k
  have hZ := Z_total (n / 100) k n (Yp (n / 100) k) (fun X t J => Yp_sub (n / 100) k X t J) (fun t J => Yp_empty (n / 100) k t J) z
  rw [← sum_filter_add_sum_filter_not univ (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n)] at hZ
  have hbig : ∑ X ∈ univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yp (n / 100) k X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term (n / 100) k (Yp (n / 100) k) z X t J D =
      ∑ X ∈ univ.filter (fun X : Finset (Fin n) => ¬ (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n), ∑ t ∈ Lev Xᶜ,
        ∑ H ∈ diags n, (psi (n / 100) k X t H : ℂ) * z ^ H.card :=
    sum_congr rfl fun X hX => sum_congr rfl fun t _ => big_id _ _ _ (fun h => (mem_filter.1 hX).2 (by
      rw [h, card_empty]; push_cast; positivity)) t
  rw [hbig] at hZ
  have hsm : ‖∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yp (n / 100) k X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term (n / 100) k (Yp (n / 100) k) z X t J D‖ ≤
      (2 : ℝ) ^ (-((n : ℝ) / 5000)) * ‖T n z‖ + (2 : ℝ) ^ (-(cl * (n : ℝ) ^ 2)) * ‖T n z‖ := by
    refine le_trans ?_ (add_le_add h1 h2)
    simp only [← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun X _ => (norm_sum_le _ _).trans (sum_le_sum fun t _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun J _ => (norm_sum_le _ _).trans (le_of_eq ?_))))
    exact filt_split _ (fun D : Finset (Fin n) => ¬ (X = ∅ ∧ D = ∅)) (fun D : Finset (Fin n) => (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n) _
  have h99 : (99 / 100 : ℝ) ^ n ≤ (2 : ℝ) ^ (-((n : ℝ) / 5000)) := by
    have a1 : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 100) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (show (100 : ℕ) ≠ 0 by norm_num) (Real.rpow_nonneg (by norm_num) _) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 100) : ℝ)), ← Real.rpow_mul (by norm_num),
        show (-(1 / 100) : ℝ) * ((100 : ℕ) : ℝ) = -1 by norm_num, ← half_neg]
      norm_num
    exact pw (by norm_num) a1 (by linarith [show (0 : ℝ) ≤ n by positivity])
  have hT0 : 0 ≤ ‖T n z‖ := norm_nonneg _
  have h8 : 5 * (2 : ℝ) ^ (-((n : ℝ) / 5000)) ≤ (2 : ℝ) ^ (-(1 / 10000 * (n : ℝ))) := by
    have a1 : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (2 : ℝ) ^ (3 : ℝ) = 2 ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast 2 3]; norm_num
    have hn' : (30000 : ℝ) ≤ n := by exact_mod_cast hn
    exact (mm a1 le_rfl (Real.rpow_nonneg (by norm_num) _)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have p1 := mul_le_mul_of_nonneg_right h99 hT0
  have p2 := mul_le_mul_of_nonneg_right g2 hT0
  have p3 := mul_le_mul_of_nonneg_right g3 hT0
  have p4 := mul_le_mul_of_nonneg_right g4 hT0
  have p5 := mul_le_mul_of_nonneg_right h8 hT0
  rw [hZ, show ∀ a b c d e : ℂ, a + (b + c) + d - e = (a - e) + b + c + d from fun a b c d e => by ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h5 hsm)) h3)) h4).trans ?_)
  linarith

/-- **No zeros near `z = 1`** (first half of the corollary on zeros, link action). -/
theorem no_zeros : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ δ → Z n z ≠ 0 := by
  obtain ⟨δ, hδ, c, hc, h⟩ := main
  refine ⟨min δ (1 / 100), lt_min hδ (by norm_num), ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h1 hn z hz h0
  have h2 := h1 z (hz.trans (min_le_left _ _))
  have h3 : 0 < ‖T n z‖ := norm_pos_iff.2 (T_ne_zero (hz.trans (min_le_right _ _)))
  rw [h0, zero_sub, norm_neg] at h2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (2 : ℝ) ^ (-(c * (n : ℝ))) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith)
  nlinarith

end
end QGCW
#print axioms QGCW.low_part
#print axioms QGCW.big_part
#print axioms QGCW.main
#print axioms QGCW.no_zeros
