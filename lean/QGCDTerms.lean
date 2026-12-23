import QGCDNumD

/-! # Range |b| <= 1/100, step 7j: all terms of the expansion with at most `0.0026 n` elements in `X` -/

namespace QGCD
open Finset QGCW Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Number of diagrams with a hole. -/
def hol (n : ℕ) : ℝ := (((diags n).filter fun H => ¬ NF H).card : ℝ)
theorem hol_nonneg (n : ℕ) : 0 ≤ hol n := Nat.cast_nonneg _

theorem pow6 (n : ℕ) : (2 : ℝ) ^ (6 * n) = 2 ^ n * (2 ^ n * (2 ^ n * (4 ^ n * 2 ^ n))) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1; ring

/-- The sum over `J`, `D` grouped by the set `Y` of partners. -/
theorem regroupD (d k0 : ℕ) (z : ℂ) (X : Finset (Fin n)) (t : Fin n → ℤ) (c : Finset (Fin n) → Prop) [DecidablePred c] :
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
      ∑ D ∈ (Xᶜ \ Yq d k0 X t J).powerset.filter c, ‖term d k0 (Yq d k0) z X t J D‖ =
    ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ X.card), ∑ D ∈ (Xᶜ \ Y).powerset.filter c,
      ∑ J ∈ JsD d k0 X Y t, ‖term d k0 (Yq d k0) z X t J D‖ := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ X.card)
    (g := fun J => Yq d k0 X t J) (fun J _ => mem_filter.2 ⟨mem_univ _, Yq_sub _ _ _ _ _, Yq_card _ _ _ _ _⟩)]
  refine sum_congr rfl fun Y _ => ?_
  have a1 : ∑ J ∈ (univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J)).filter
      (fun J => Yq d k0 X t J = Y), ∑ D ∈ (Xᶜ \ Yq d k0 X t J).powerset.filter c, ‖term d k0 (Yq d k0) z X t J D‖ =
      ∑ J ∈ (univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J)).filter
      (fun J => Yq d k0 X t J = Y), ∑ D ∈ (Xᶜ \ Y).powerset.filter c, ‖term d k0 (Yq d k0) z X t J D‖ :=
    sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2]
  have a2 : ∑ J ∈ JsD d k0 X Y t, ∑ D ∈ (Xᶜ \ Y).powerset.filter c, ‖term d k0 (Yq d k0) z X t J D‖ =
      ∑ J ∈ (univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J)).filter
      (fun J => Yq d k0 X t J = Y), ∑ D ∈ (Xᶜ \ Y).powerset.filter c, ‖term d k0 (Yq d k0) z X t J D‖ := by
    refine sum_subset (fun J hJ => ?_) fun J hJ hn => ?_
    · obtain ⟨b1, -, b2⟩ := (mem_filter.1 hJ).2
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, b1⟩, b2⟩
    · obtain ⟨b1, b2⟩ := mem_filter.1 hJ
      have b3 : psiJ d k0 X t J = 0 := by
        by_contra hc; exact hn (mem_filter.2 ⟨mem_univ _, (mem_filter.1 b1).2, hc, b2⟩)
      exact sum_eq_zero fun D _ => by unfold term; rw [b3]; simp
  exact a1.trans (a2.symm.trans sum_comm)

/-- The terms with given exposed sets, summed over the level maps. -/
theorem block_numD : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ‖z - 1‖ ≤ 1 / 100 → 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖ →
    ∀ (k0 : ℕ) (X D Y : Finset (Fin n)), Disjoint D X → Disjoint D Y →
    1 ≤ (X ∪ (Y ∪ D)).card → ((X ∪ (Y ∪ D)).card : ℝ) ≤ 68 / 10000 * n → Y.card ≤ X.card →
    ∑ t ∈ Lev Xᶜ, ∑ J ∈ JsD (3 * n / 25) k0 X Y t, ‖term (3 * n / 25) k0 (Yq (3 * n / 25) k0) z X t J D‖ ≤
      (4 * btD ^ n) ^ (X ∪ (Y ∪ D)).card * (56 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4))) + 4 ^ n * (2 ^ n * hol n) := by
  obtain ⟨C, hC, h9⟩ := nineD_total
  filter_upwards [num_blockD hC, eventually_ge_atTop (10 ^ 7)] with n h1 hn z hz1 hz2 hz3 k0 X D Y dDX dDY hk1 hk hY
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ (Y ∪ D))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ (Y ∪ D) := by rw [hTh, compl_compl]
  obtain ⟨k, hkd⟩ : ∃ k, k = Thᶜ.card := ⟨_, rfl⟩
  rw [← hThc, ← hkd] at hk1 hk ⊢
  have hcard : Th.card + k = n := by rw [hkd, card_add_card_compl, Fintype.card_fin]
  have hXk : X.card ≤ k := by rw [hkd, hThc]; exact card_le_card subset_union_left
  have ha : k ≤ 2 * (X ∪ D).card := by
    have e1 : k ≤ (X ∪ D).card + Y.card := by
      rw [hkd, hThc]
      refine (card_le_card fun v => ?_).trans (card_union_le _ _)
      simp only [mem_union]; tauto
    have e2 : X.card ≤ (X ∪ D).card := card_le_card subset_union_left
    omega
  have hqr := q_range hz2
  have hq2 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hz1]; norm_num)
  have hq3 := q_lowD hz3
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hqd] at hqr hq2 hq3 ⊢
  have hq1 : 1 ≤ q := by linarith [hqr.1]
  have hq0 : 0 < q := by linarith
  have hF := hol_nonneg n
  have hXn : (2 : ℝ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by simpa using card_le_univ X)
  have key : ∀ t ∈ Lev Xᶜ, ∑ J ∈ JsD (3 * n / 25) k0 X Y t, ‖term (3 * n / 25) k0 (Yq (3 * n / 25) k0) z X t J D‖ ≤
      btD ^ (n * k) * q ^ ((Es t Th).card + max (side t Th 0).card (side t Th 1).card * k) + 2 ^ n * hol n := by
    intro t ht
    have hr := (mem_Lev.1 ht).1
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
    rw [← hμ]
    have hμn : μ ≤ n := by
      have e : ∀ i, (side t Th i).card ≤ n := fun i => (card_le_univ _).trans (by rw [Fintype.card_fin])
      rw [hμ]; exact max_le (e 0) (e 1)
    have g1 := blockD (d := 3 * n / 25) (k0 := k0) (t := t) hThc hz1 (by rw [← hqd]; exact hq1) (by rw [← hqd]; exact hq2) (4 * k * n)
    have g2 := h9 n hn k0 X D Y Th t μ hThc dDX dDY hr (by rw [← hkd]; exact hk) fun i => by
      rw [hμ]; exact_mod_cast side_max t Th i
    have g3 := h1 k X.card (X ∪ D).card μ q hk1 hk hXk ha hμn hq3
    rw [← hkd] at g1 g2
    rw [← hqd] at g1
    change _ ≤ (2 : ℝ) ^ X.card * (_ + hol n + _) at g1
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k *
        (2 : ℝ) ^ ((μ : ℝ) * k - 147 / 10000 * n * (X ∪ D).card) := ⟨_, rfl⟩
    rw [← hR] at g2 g3
    have g4 : (q / 2) ^ (Es t Th).card * 2 ^ (Es t Th).card = q ^ (Es t Th).card := by rw [← mul_pow]; congr 1; ring
    have g5 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ (q / 2) ^ (Es t Th).card * (2 / q) ^ (4 * k * n) by positivity)
    have g6 := mul_le_mul_of_nonneg_left g3 (pow_nonneg hq0.le (Es t Th).card)
    have g7 : (0 : ℝ) ≤ 2 ^ X.card := by positivity
    rw [btD_pow]
    refine g1.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add g5 le_rfl) le_rfl) g7).trans ?_)
    calc _ = q ^ (Es t Th).card * (2 ^ X.card * ((2 / q) ^ (4 * k * n) * R + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n))) +
          2 ^ X.card * hol n := by rw [← g4]; ring
      _ ≤ q ^ (Es t Th).card * ((2 : ℝ) ^ (-((n : ℝ) * k / 200)) * q ^ (μ * k)) + 2 ^ n * hol n :=
          add_le_add g6 (mul_le_mul_of_nonneg_right hXn hF)
      _ = _ := by rw [pow_add]; ring
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have s1 := lev_sum X Th hcard hqr.1 hqr.2
  have hb : 0 < btD ^ (n * k) := pow_pos btD_pos _
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (Lev_cardR Xᶜ) (by positivity))
  have c1 : (2 : ℝ) ^ (n - k) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
  calc _ ≤ btD ^ (n * k) * (4 ^ k * (56 * 2 ^ (n - k) * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)))) := mul_le_mul_of_nonneg_left s1 hb.le
    _ ≤ btD ^ (n * k) * (4 ^ k * (56 * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)))) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- **All terms with small `X` and small `D`.** -/
theorem small_termsD : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ‖z - 1‖ ≤ 1 / 100 → 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖ → ∀ k0 : ℕ,
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq (3 * n / 25) k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ (D.card : ℝ) ≤ 16 / 10000 * n),
          ‖term (3 * n / 25) k0 (Yq (3 * n / 25) k0) z X t J D‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 300)) * ‖T n z‖ + 2 ^ (6 * n) * hol n := by
  filter_upwards [block_numD, num_endD] with n h1 h2 z hz1 hz2 hz3 k0
  have h1 := h1 z hz1 hz2 hz3 k0
  have h2 := h2 ‖1 + z‖ (norm_nonneg _)
  have hT := T_lower (n := n) hz2
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 4 * btD ^ n := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 56 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 4 ^ n * (2 ^ n * hol n) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; have := btD_pos; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hF0 : 0 ≤ F := by rw [hF]; have := hol_nonneg n; positivity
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
  have hGs : ∑ X, ∑ Y, ∑ D, G X Y D = (((1 + ρ) ^ n) ^ 3 - 1) * B + 2 ^ (6 * n) * hol n := by
    rw [hG, ← hgs]
    simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    rw [hF, pow6]; push_cast; ring
  refine le_trans ?_ (add_le_add (h2.trans (mul_le_mul_of_nonneg_left hT (by positivity))) le_rfl)
  rw [← hGs]
  refine (sum_le_sum (g := fun X => ∑ Y, ∑ D, G X Y D) fun X hX => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun X _ _ => sum_nonneg fun Y _ => sum_nonneg fun D _ => hG0 X Y D)
  have hXc := (mem_filter.1 hX).2
  rw [sum_congr rfl fun t _ => regroupD (3 * n / 25) k0 z X t _, sum_comm]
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
  have hU2 : ((X ∪ (Y ∪ D)).card : ℝ) ≤ 68 / 10000 * n := by
    have b2' : (Y.card : ℝ) ≤ X.card := by exact_mod_cast b2
    rw [hU]; push_cast; linarith
  refine (h1 X D Y d3.symm d1.symm hU1 hU2 b2).trans (le_of_eq ?_)
  have h0 : e X * e Y * e D = 0 := by
    rw [he]
    by_cases a1 : X = ∅
    · have a3 : D ≠ ∅ := fun h => c2 ⟨a1, h⟩
      simp [a3]
    · simp [a1]
  rw [hG, hg]
  simp only [h0, sub_zero]
  rw [hU, pow_add, pow_add]; ring

/-! ## Many low elements, (A2) -/

/-- (A2): few admissible diagrams without holes if `D` is large, for every partner set `Y`. -/
theorem low_manyD : ∀ᶠ n : ℕ in atTop, ∀ (k0 : ℕ) (X D Y : Finset (Fin n)) (t : Fin n → ℤ), (∀ v, 0 ≤ t v ∧ t v ≤ 3) → Disjoint D X →
    Disjoint D Y → Y.card ≤ X.card → (X.card : ℝ) ≤ 26 / 10000 * n → 16 / 10000 * (n : ℝ) < D.card →
    ((univ.filter fun H => AdmD (3 * n / 25) k0 X D Y t H ∧ NF H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  obtain ⟨C, hC, h9⟩ := nineD_total
  filter_upwards [num_lowD hC, eventually_ge_atTop (10 ^ 7)] with n h1 hn k0 X D Y t hr dDX dDY hY hX hD
  obtain ⟨g, hg⟩ : ∃ g, g = ⌊16 / 10000 * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  have hg1 : (g : ℝ) ≤ 16 / 10000 * n := by rw [hg]; exact Nat.floor_le (by positivity)
  have hg2 : 16 / 10000 * (n : ℝ) - 1 ≤ g := by
    have := Nat.lt_floor_add_one (16 / 10000 * (n : ℝ)); rw [← hg] at this; linarith
  have hgD : g ≤ D.card := by
    have : (g : ℝ) ≤ D.card := by linarith
    exact_mod_cast this
  obtain ⟨D', hD', hDg⟩ := exists_subset_card_eq hgD
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ (Y ∪ D'))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ (Y ∪ D') := by rw [hTh, compl_compl]
  have hk : Thᶜ.card ≤ 2 * X.card + g := by
    rw [hThc]
    have := (card_union_le X (Y ∪ D')).trans (Nat.add_le_add_left (card_union_le Y D') _); omega
  have hk' : (Thᶜ.card : ℝ) ≤ 68 / 10000 * n := by
    have : (Thᶜ.card : ℝ) ≤ 2 * X.card + g := by exact_mod_cast hk
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
  have g2 := h9 n hn k0 X D' Y Th t μ hThc (dDX.mono_left hD') (dDY.mono_left hD') hr hk' fun i => by
    rw [hμ]; exact_mod_cast side_max t Th i
  have g3 := h1 Thᶜ.card X.card g μ (Es t Th).card hk' hk (by rw [hμ]; exact Es_side fun v _ => hr v) hg2
  rw [card_union_of_disjoint (dDX.mono_left hD').symm, hDg] at g2
  refine (Nat.cast_le.2 (card_le_card fun H hH => ?_)).trans (g2.trans g3)
  obtain ⟨-, a1, a2⟩ := mem_filter.1 hH
  exact mem_filter.2 ⟨mem_univ _, ⟨a1.diag, a1.std, a1.coef, a1.par, fun u hu => a1.low u (hD' hu), a1.kept⟩, a2⟩

theorem low_blockD {d k0 : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (X D Y : Finset (Fin n)) (t : Fin n → ℤ) :
    ∑ J ∈ JsD d k0 X Y t, ‖term d k0 (Yq d k0) z X t J D‖ ≤
      2 ^ n * (((univ.filter fun H => AdmD d k0 X D Y t H ∧ NF H).card : ℝ) + hol n) := by
  have hq2 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hz]; norm_num)
  have hXn : (2 : ℝ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by simpa using card_le_univ X)
  refine (sum_le_sum fun J hJ => term_normD (D := D) hJ hz).trans ?_
  rw [← mul_sum]
  refine mul_le_mul hXn ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)
  refine (sum_le_sum fun J _ => sum_le_sum fun S1 _ => ?_).trans ((cubes_sub d k0 X D Y t fun _ => True).trans ?_)
  · refine (pow_le_pow_left₀ (norm_nonneg _) hq2 _).trans (le_of_eq ?_)
    rw [filter_true_of_mem fun _ _ => trivial, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  · unfold hol
    have : (univ.filter fun H => AdmD d k0 X D Y t H ∧ True) ⊆ (univ.filter fun H => AdmD d k0 X D Y t H ∧ NF H) ∪
        (diags n).filter fun H => ¬ NF H := fun H hH => by
      have h1 := (mem_filter.1 hH).2.1
      by_cases h2 : NF H
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_diags.2 h1.diag, h2⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)

/-- **All terms with small `X` and large `D`.** -/
theorem low_termsD : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ∀ k0 : ℕ,
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq (3 * n / 25) k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ ¬ (D.card : ℝ) ≤ 16 / 10000 * n),
          ‖term (3 * n / 25) k0 (Yq (3 * n / 25) k0) z X t J D‖ ≤
      2 ^ (6 * n) * ((2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) + hol n) := by
  filter_upwards [low_manyD] with n h1 z hz k0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) + hol n := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; have := hol_nonneg n; positivity
  rw [← hr]
  have tot := sc (univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n)) (fun X => ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yq (3 * n / 25) k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ ¬ (D.card : ℝ) ≤ 16 / 10000 * n),
          ‖term (3 * n / 25) k0 (Yq (3 * n / 25) k0) z X t J D‖) (r := 4 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * r)))) (by positivity) (cs _)
    fun X hX => sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t ht => by
      rw [regroupD]
      refine sc _ _ (by positivity) (cs _) fun Y hY => sc _ _ (by positivity) (cs _) fun D hD => ?_
      obtain ⟨b1, b2⟩ := (mem_filter.1 hY).2
      obtain ⟨g1, g2⟩ := mem_filter.1 hD
      have c1 := mem_powerset.1 g1
      refine (low_blockD hz X D Y t).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hr]
      exact add_le_add (h1 k0 X D Y t (mem_Lev.1 ht).1 (disjoint_left.2 fun v v1 v2 => mem_compl.1 (mem_sdiff.1 (c1 v1)).1 v2)
        (disjoint_left.2 fun v v1 v2 => (mem_sdiff.1 (c1 v1)).2 v2) b2 (mem_filter.1 hX).2 (not_le.1 g2.2)) le_rfl
  refine tot.trans (le_of_eq ?_)
  rw [pow6]; ring

end
end QGCD
#print axioms QGCD.block_numD
#print axioms QGCD.small_termsD
#print axioms QGCD.low_manyD
#print axioms QGCD.low_termsD
