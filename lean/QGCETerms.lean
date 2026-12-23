import QGCENine
import QGCEWeight
import QGCENum
import QGCDTerms
import QGCKMany

/-! # All terms of the expansion with at most `0.0026 n` elements in `X`, arbitrary phases -/

namespace QGCE
open Finset QGCW QGCD Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem regroupQ (d k0 : ℕ) (X : Finset (Fin n)) (t : Fin n → ℤ) (F : Finset (Fin n × Fin n) → ℝ) (h0 : ∀ J, psiJ d k0 X t J = 0 → F J = 0) :
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J), F J =
    ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ X.card), ∑ J ∈ JsD d k0 X Y t, F J := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ X.card)
    (g := fun J => Yq d k0 X t J) (fun J _ => mem_filter.2 ⟨mem_univ _, Yq_sub _ _ _ _ _, Yq_card _ _ _ _ _⟩)]
  refine sum_congr rfl fun Y _ => (sum_subset (fun J hJ => ?_) fun J hJ hn => ?_).symm
  · obtain ⟨b1, -, b2⟩ := (mem_filter.1 hJ).2
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, b1⟩, b2⟩
  · obtain ⟨b1, b2⟩ := mem_filter.1 hJ
    exact h0 J (by_contra fun hc => hn (mem_filter.2 ⟨mem_univ _, (mem_filter.1 b1).2, hc, b2⟩))

theorem regroupQ2 (w : ℕ → ℂ) (d k0 : ℕ) (z : ℂ) (X : Finset (Fin n)) (t : Fin n → ℤ) (c1 : Finset (Fin n) → Prop)
    (c2 : Finset (Fin n) → Finset (Fin n) → Prop) [DecidablePred c1] [∀ Δ, DecidablePred (c2 Δ)] :
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset.filter c1,
      ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset.filter (c2 Δ), ‖termQ w d k0 z X t J Δ D‖ =
    ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ X.card), ∑ Δ ∈ Xᶜ.powerset.filter c1,
      ∑ D ∈ (Xᶜ \ (Y ∪ Δ)).powerset.filter (c2 Δ), ∑ J ∈ JsD d k0 X Y t, ‖termQ w d k0 z X t J Δ D‖ := by
  rw [regroupQ d k0 X t _ fun J h => sum_eq_zero fun Δ _ => sum_eq_zero fun D _ => by unfold termQ; rw [h]; simp]
  refine sum_congr rfl fun Y _ => ?_
  have h1 : ∑ J ∈ JsD d k0 X Y t, ∑ Δ ∈ Xᶜ.powerset.filter c1, ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset.filter (c2 Δ),
      ‖termQ w d k0 z X t J Δ D‖ = ∑ J ∈ JsD d k0 X Y t, ∑ Δ ∈ Xᶜ.powerset.filter c1, ∑ D ∈ (Xᶜ \ (Y ∪ Δ)).powerset.filter (c2 Δ),
      ‖termQ w d k0 z X t J Δ D‖ := sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2.2.2]
  rw [h1, sum_comm]
  exact sum_congr rfl fun Δ _ => sum_comm

/-- The terms with given exposed sets, summed over the level maps. -/
theorem block_numW : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℂ, Wt 4 2 w → ∀ z : ℂ, ‖z‖ = 1 → ‖z - 1‖ ≤ 1 / 100 → 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖ →
    ∀ (k0 : ℕ) (X D Y Δ : Finset (Fin n)), Disjoint D X → Disjoint D (Y ∪ Δ) → Δ ⊆ Xᶜ →
    1 ≤ (X ∪ ((Y ∪ Δ) ∪ D)).card → ((X ∪ ((Y ∪ Δ) ∪ D)).card : ℝ) ≤ 68 / 10000 * n → Y.card ≤ X.card →
    ∑ t ∈ Lev Xᶜ, ∑ J ∈ JsD (3 * n / 25) k0 X Y t, ‖termQ w (3 * n / 25) k0 z X t J Δ D‖ ≤
      (4 * btW ^ n) ^ (X ∪ ((Y ∪ Δ) ∪ D)).card * (56 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4))) + 4 ^ n * (4 ^ n * hol n) := by
  obtain ⟨C, hC, h9⟩ := nineW_total
  filter_upwards [num_blockW hC, eventually_ge_atTop (10 ^ 7)] with n h1 hn w hw z hz1 hz2 hz3 k0 X D Y Δ dDX dDY hΔX hk1 hk hY
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ ((Y ∪ Δ) ∪ D))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ ((Y ∪ Δ) ∪ D) := by rw [hTh, compl_compl]
  obtain ⟨k, hkd⟩ : ∃ k, k = Thᶜ.card := ⟨_, rfl⟩
  rw [← hThc, ← hkd] at hk1 hk ⊢
  have hcard : Th.card + k = n := by rw [hkd, card_add_card_compl, Fintype.card_fin]
  have hXk : X.card ≤ k := by rw [hkd, hThc]; exact card_le_card subset_union_left
  have hΔk : Δ.card ≤ k := by rw [hkd, hThc]; exact card_le_card fun v hv => by simp only [mem_union]; tauto
  have hXa : X.card ≤ (X ∪ D ∪ Δ).card := card_le_card fun v hv => by simp only [mem_union]; tauto
  have hak : (X ∪ D ∪ Δ).card ≤ k := by rw [hkd, hThc]; exact card_le_card fun v hv => by simp only [mem_union] at hv ⊢; tauto
  have ha : k ≤ 2 * (X ∪ D ∪ Δ).card := by
    have e1 : k ≤ (X ∪ D ∪ Δ).card + Y.card := by
      rw [hkd, hThc]
      refine (card_le_card fun v => ?_).trans (card_union_le _ _)
      simp only [mem_union]; tauto
    omega
  have hqr := q_range hz2
  have hq3 := q_lowD hz3
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  have hF := hol_nonneg n
  have hXn : (2 : ℝ) ^ X.card * 2 ^ Δ.card ≤ 4 ^ n := by
    have e : ∀ A : Finset (Fin n), (2 : ℝ) ^ A.card ≤ 2 ^ n := fun A => pow_le_pow_right₀ one_le_two (by simpa using card_le_univ A)
    refine (mul_le_mul (e X) (e Δ) (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow]; norm_num
  have key : ∀ t ∈ Lev Xᶜ, ∑ J ∈ JsD (3 * n / 25) k0 X Y t, ‖termQ w (3 * n / 25) k0 z X t J Δ D‖ ≤
      btW ^ (n * k) * q ^ ((Es t Th).card + max (side t Th 0).card (side t Th 1).card * k) + 4 ^ n * hol n := by
    intro t ht
    have hr := (mem_Lev.1 ht).1
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
    rw [← hμ]
    have hμn : μ ≤ n := by
      have e : ∀ i, (side t Th i).card ≤ n := fun i => (card_le_univ _).trans (by rw [Fintype.card_fin])
      rw [hμ]; exact max_le (e 0) (e 1)
    have g1 := blockW hw (d := 3 * n / 25) (k0 := k0) hr hThc hz1 hz3 (4 * k * n)
    have g2 := h9 n hn k0 X D Y Δ Th t μ hThc dDX dDY hΔX hr (by rw [← hkd]; exact hk) fun i => by
      rw [hμ]; exact_mod_cast side_max t Th i
    have g3 := h1 k X.card Δ.card (X ∪ D ∪ Δ).card μ q hk1 hk hXk hΔk hXa hak ha hμn (hqd ▸ hq3)
    rw [← hkd] at g1 g2
    rw [← hqd] at g1
    rw [← hqd] at hqr
    have hq0 : 0 < q := by linarith [hqr.1]
    change _ ≤ (2 : ℝ) ^ X.card * (2 ^ Δ.card * (gG ^ (2 * X.card * n) * _ + hol n)) at g1
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k *
        (2 : ℝ) ^ ((μ : ℝ) * k - 147 / 10000 * n * (X ∪ D ∪ Δ).card) := ⟨_, rfl⟩
    rw [← hR] at g2 g3
    obtain ⟨G, hG⟩ : ∃ G, G = gG ^ (2 * X.card * n) := ⟨_, rfl⟩
    have hG0 : 0 ≤ G := by rw [hG]; exact pow_nonneg gG_pos.le _
    rw [← hG] at g1 g3
    have g4 : (q / 2) ^ (Es t Th).card * 2 ^ (Es t Th).card = q ^ (Es t Th).card := by rw [← mul_pow]; congr 1; ring
    have g5 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ (q / 2) ^ (Es t Th).card * (2 / q) ^ (4 * k * n) by positivity)
    have g6 := mul_le_mul_of_nonneg_left g3 (pow_nonneg hq0.le (Es t Th).card)
    have g7 : (0 : ℝ) ≤ 2 ^ X.card := by positivity
    have g8 : (0 : ℝ) ≤ 2 ^ Δ.card := by positivity
    rw [btW_pow]
    refine g1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add g5 le_rfl) hG0) le_rfl) g8) g7).trans ?_)
    calc _ = q ^ (Es t Th).card * (2 ^ X.card * (2 ^ Δ.card * (G * ((2 / q) ^ (4 * k * n) * R + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n))))) +
          2 ^ X.card * 2 ^ Δ.card * hol n := by rw [← g4]; ring
      _ ≤ q ^ (Es t Th).card * ((2 : ℝ) ^ (-((n : ℝ) * k / 250)) * q ^ (μ * k)) + 4 ^ n * hol n :=
          add_le_add g6 (mul_le_mul_of_nonneg_right hXn hF)
      _ = _ := by rw [pow_add]; ring
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hqd]
  rw [← hqd] at hqr
  have hq0 : 0 < q := by linarith [hqr.1]
  have s1 := lev_sum X Th hcard hqr.1 hqr.2
  have hb : 0 < btW ^ (n * k) := pow_pos btW_pos _
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (Lev_cardR Xᶜ) (by positivity))
  have c1 : (2 : ℝ) ^ (n - k) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
  calc _ ≤ btW ^ (n * k) * (4 ^ k * (56 * 2 ^ (n - k) * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)))) := mul_le_mul_of_nonneg_left s1 hb.le
    _ ≤ btW ^ (n * k) * (4 ^ k * (56 * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)))) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

theorem pow8 (n : ℕ) : (2 : ℝ) ^ (8 * n) = 2 ^ n * (4 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * 2 ^ n))))) := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1; ring

set_option maxHeartbeats 1000000 in
/-- **All terms with small exposed sets.** -/
theorem small_termsW : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℂ, Wt 4 2 w → ∀ z : ℂ, ‖z‖ = 1 → ‖z - 1‖ ≤ 1 / 100 → 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖ →
    ∀ k0 : ℕ, ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun Δ => (Δ.card : ℝ) ≤ 8 / 10000 * n),
          ∑ D ∈ (Xᶜ \ (Yq (3 * n / 25) k0 X t J ∪ Δ)).powerset.filter
            (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ (D.card : ℝ) ≤ 8 / 10000 * n),
            ‖termQ w (3 * n / 25) k0 z X t J Δ D‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 600)) * ‖T n z‖ + 2 ^ (8 * n) * hol n := by
  filter_upwards [block_numW, kW_end, rho_leW, eventually_ge_atTop 1] with n h1 h2 hρ hn w hw z hz1 hz2 hz3 k0
  have h1 := h1 w hw z hz1 hz2 hz3 k0
  have h2 := h2 ‖1 + z‖ (norm_nonneg _)
  have hT := T_lower (n := n) hz2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 56 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 4 ^ n * (4 ^ n * hol n) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hF0 : 0 ≤ F := by rw [hF]; have := hol_nonneg n; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = kW n := ⟨_, rfl⟩
  have κ0 : 0 < κ := hκ ▸ kW_pos n
  have κ1 : κ ≤ 1 := hκ ▸ kW_le n
  have ρ0 : 0 ≤ 4 * btW ^ n := by have := btW_pos; positivity
  simp only [← hB, ← hF] at h1 h2
  rw [← hκ] at h2 hρ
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
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ, G = fun X Y Δ D => g X Y Δ D * B + F := ⟨_, rfl⟩
  have hG0 : ∀ X Y Δ D, 0 ≤ G X Y Δ D := fun X Y Δ D => by rw [hG]; exact add_nonneg (mul_nonneg (hg0 X Y Δ D) hB0) hF0
  have hGs : ∑ X, ∑ Y, ∑ Δ, ∑ D, G X Y Δ D = (((1 + κ) ^ n) ^ 4 - 1) * B + 2 ^ (8 * n) * hol n := by
    rw [hG, ← hgs]
    simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    rw [hF, pow8, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]; push_cast; ring
  refine le_trans ?_ (add_le_add (h2.trans (mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg (by norm_num) _))) le_rfl)
  rw [← hGs]
  refine (sum_le_sum (g := fun X => ∑ Y, ∑ Δ, ∑ D, G X Y Δ D) fun X hX => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun X _ _ =>
      sum_nonneg fun Y _ => sum_nonneg fun Δ _ => sum_nonneg fun D _ => hG0 X Y Δ D)
  have hXc := (mem_filter.1 hX).2
  rw [sum_congr rfl fun t _ => regroupQ2 w (3 * n / 25) k0 z X t (fun Δ => (Δ.card : ℝ) ≤ 8 / 10000 * n)
    (fun Δ D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ (D.card : ℝ) ≤ 8 / 10000 * n), sum_comm]
  refine (sum_le_sum (g := fun Y => ∑ Δ, ∑ D, G X Y Δ D) fun Y hY => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Y _ _ => sum_nonneg fun Δ _ => sum_nonneg fun D _ => hG0 X Y Δ D)
  rw [sum_comm]
  refine (sum_le_sum (g := fun Δ => ∑ D, G X Y Δ D) fun Δ hΔ => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Δ _ _ => sum_nonneg fun D _ => hG0 X Y Δ D)
  rw [sum_comm]
  refine (sum_le_sum (g := fun D => G X Y Δ D) fun D hD => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun D _ _ => hG0 X Y Δ D)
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
  have hU2 : (U.card : ℝ) ≤ 68 / 10000 * n := by
    have b2' : (Y.card : ℝ) ≤ X.card := by exact_mod_cast b2
    have u3' : ((Y ∪ Δ).card : ℝ) ≤ Y.card + Δ.card := by exact_mod_cast u3
    rw [hUc]; push_cast; linarith
  have h3 := h1 X D Y Δ (disjoint_left.2 fun v v1 v2 => mem_compl.1 (mem_sdiff.1 (c1 v1)).1 v2) dj1.symm d1 (hU ▸ hU1) (hU ▸ hU2) b2
  rw [← hU] at h3
  have h0 : e X * e Y * e Δ * e D = 0 := by
    rw [he]
    by_cases a1 : X = ∅
    · by_cases a2 : Δ = ∅
      · have a3 : D ≠ ∅ := fun h => c2 ⟨a1, a2, h⟩
        simp [a3]
      · simp [a2]
    · simp [a1]
  rw [hG, hg]
  simp only [h0, sub_zero]
  refine h3.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hB0) le_rfl)
  rw [← pow_add, ← pow_add, ← pow_add]
  refine (pow_le_pow_left₀ ρ0 hρ _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one κ0.le κ1 (by omega)

/-! ## Many low or poor elements -/

/-- One set `Δ0`, `D'` with `g` or `g + 1` elements together. -/
theorem low_oneW : ∀ᶠ n : ℕ in atTop, ∀ (k0 : ℕ) (X D Y Δ : Finset (Fin n)) (t : Fin n → ℤ), (∀ v, 0 ≤ t v ∧ t v ≤ 3) → Disjoint D X →
    Disjoint D (Y ∪ Δ) → Δ ⊆ Xᶜ → Y.card ≤ X.card → (X.card : ℝ) ≤ 26 / 10000 * n → 8 / 10000 * (n : ℝ) - 1 ≤ (D ∪ Δ).card →
    ((D ∪ Δ).card : ℝ) ≤ 16 / 10000 * n →
    ((univ.filter fun H => AdmW (3 * n / 25) k0 X D Y Δ t H ∧ NF H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 600 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  obtain ⟨C, hC, h9⟩ := nineW_total
  filter_upwards [num_lowW hC, eventually_ge_atTop (10 ^ 7)] with n h1 hn k0 X D Y Δ t hr dDX dDY hΔX hY hX hD1 hD2
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ ((Y ∪ Δ) ∪ D))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ ((Y ∪ Δ) ∪ D) := by rw [hTh, compl_compl]
  have hk : Thᶜ.card ≤ 2 * X.card + (D ∪ Δ).card := by
    rw [hThc, show X ∪ ((Y ∪ Δ) ∪ D) = X ∪ (Y ∪ (D ∪ Δ)) by ext v; simp only [mem_union]; tauto]
    have := (card_union_le X (Y ∪ (D ∪ Δ))).trans (Nat.add_le_add_left (card_union_le Y (D ∪ Δ)) _); omega
  have hk' : (Thᶜ.card : ℝ) ≤ 68 / 10000 * n := by
    have : (Thᶜ.card : ℝ) ≤ 2 * X.card + (D ∪ Δ).card := by exact_mod_cast hk
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
  have g2 := h9 n hn k0 X D Y Δ Th t μ hThc dDX dDY hΔX hr hk' fun i => by
    rw [hμ]; exact_mod_cast side_max t Th i
  have g3 := h1 Thᶜ.card X.card (D ∪ Δ).card μ (Es t Th).card hk' hk (by rw [hμ]; exact Es_side fun v _ => hr v) hD1
  have e : (X ∪ D ∪ Δ).card = X.card + (D ∪ Δ).card := by
    rw [union_assoc, card_union_of_disjoint]
    exact disjoint_left.2 fun v v1 v2 => (mem_union.1 v2).elim (fun v2 => disjoint_left.1 dDX v2 v1) fun v2 => mem_compl.1 (hΔX v2) v1
  rw [e] at g2
  exact g2.trans g3

theorem low_manyW : ∀ᶠ n : ℕ in atTop, ∀ (k0 : ℕ) (X D Y Δ : Finset (Fin n)) (t : Fin n → ℤ), (∀ v, 0 ≤ t v ∧ t v ≤ 3) → Disjoint D X →
    Disjoint D (Y ∪ Δ) → Δ ⊆ Xᶜ → Y.card ≤ X.card → (X.card : ℝ) ≤ 26 / 10000 * n →
    (8 / 10000 * (n : ℝ) < D.card ∨ 8 / 10000 * (n : ℝ) < Δ.card) →
    ((univ.filter fun H => AdmW (3 * n / 25) k0 X D Y Δ t H ∧ NF H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  filter_upwards [low_oneW, eventually_ge_atTop (10 ^ 7)] with n h1 hn k0 X D Y Δ t hr dDX dDY hΔX hY hX hD
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have f1 : (10 : ℝ) ^ 7 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  obtain ⟨g, hg⟩ : ∃ g, g = ⌊8 / 10000 * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  have hg1 : (g : ℝ) ≤ 8 / 10000 * n := by rw [hg]; exact Nat.floor_le (by positivity)
  have hg2 : 8 / 10000 * (n : ℝ) - 1 ≤ g := by
    have := Nat.lt_floor_add_one (8 / 10000 * (n : ℝ)); rw [← hg] at this; linarith
  have hexp : 2 ^ n * (2 : ℝ) ^ ((1 / 4 - 600 / 10 ^ 8) * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
    refine (mm (pw (E := (n : ℝ)) (by norm_num) two_one.le (by linarith)) le_rfl (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rw [sq]; linarith
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 600 / 10 ^ 8) * (n : ℝ) ^ 2) := by positivity
  rcases hD with hD | hD
  · have hgD : g ≤ D.card := by
      have : (g : ℝ) ≤ D.card := by linarith
      exact_mod_cast this
    obtain ⟨D', hD', hDg⟩ := exists_subset_card_eq hgD
    have g1 := h1 k0 X D' Y ∅ t hr (dDX.mono_left hD') (by
      rw [union_empty]; exact (dDY.mono_left hD').mono_right subset_union_left) (empty_subset _) hY hX (by rw [union_empty, hDg]; exact hg2)
      (by rw [union_empty, hDg]; linarith)
    refine (Nat.cast_le.2 (card_le_card fun H hH => ?_)).trans (g1.trans ((le_mul_of_one_le_left hr0 (one_le_pow₀ one_le_two)).trans hexp))
    obtain ⟨-, a1, a2⟩ := mem_filter.1 hH
    exact mem_filter.2 ⟨mem_univ _, ⟨a1.diag, a1.std, a1.coef, a1.par, fun u hu => a1.low u (hD' hu),
      fun u hu => a1.kept u (by rw [union_empty] at hu; exact mem_union_left _ hu), fun x hx => absurd hx (notMem_empty _)⟩, a2⟩
  · have hgD : g ≤ Δ.card := by
      have : (g : ℝ) ≤ Δ.card := by linarith
      exact_mod_cast this
    have hsub : (univ.filter fun H => AdmW (3 * n / 25) k0 X D Y Δ t H ∧ NF H) ⊆ (Δ.powerset.filter fun Δ0 => g ≤ Δ0.card ∧ Δ0.card ≤ g + 1).biUnion
        fun Δ0 => univ.filter fun H => AdmW (3 * n / 25) k0 X ∅ Y Δ0 t H ∧ NF H := fun H hH => by
      obtain ⟨-, a1, a2⟩ := mem_filter.1 hH
      obtain ⟨Δ0, b1, b2, b3, b4⟩ := closed_sub a1.poor g hgD
      exact mem_biUnion.2 ⟨Δ0, mem_filter.2 ⟨mem_powerset.2 b1, b2, b3⟩, mem_filter.2 ⟨mem_univ _, ⟨a1.diag, a1.std, a1.coef, a1.par,
        fun u hu => absurd hu (notMem_empty _), fun u hu => a1.kept u ((mem_union.1 hu).elim (mem_union_left _) fun k => mem_union_right _ (b1 k)), b4⟩, a2⟩⟩
    have h2 : ((univ.filter fun H => AdmW (3 * n / 25) k0 X D Y Δ t H ∧ NF H).card : ℝ) ≤
        ∑ Δ0 ∈ Δ.powerset.filter (fun Δ0 => g ≤ Δ0.card ∧ Δ0.card ≤ g + 1),
          ((univ.filter fun H => AdmW (3 * n / 25) k0 X ∅ Y Δ0 t H ∧ NF H).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    refine h2.trans ((sc _ _ hr0 (cs _) fun Δ0 hΔ0 => ?_).trans hexp)
    obtain ⟨b1, b2, b3⟩ := mem_filter.1 hΔ0
    have b2' : (g : ℝ) ≤ Δ0.card := by exact_mod_cast b2
    have b3' : (Δ0.card : ℝ) ≤ g + 1 := by exact_mod_cast b3
    exact h1 k0 X ∅ Y Δ0 t hr (disjoint_empty_left _) (disjoint_empty_left _) ((mem_powerset.1 b1).trans hΔX) hY hX
      (by rw [empty_union]; linarith) (by rw [empty_union]; linarith)

/-- **All terms with small `X` and many low or poor elements.** -/
theorem low_termsW : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℂ, Wt 4 2 w → ∀ z : ℂ, ‖z‖ = 1 → 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖ → ∀ k0 : ℕ,
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun _ => True), ∑ D ∈ (Xᶜ \ (Yq (3 * n / 25) k0 X t J ∪ Δ)).powerset.filter
          (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ ¬ ((Δ.card : ℝ) ≤ 8 / 10000 * n ∧ (D.card : ℝ) ≤ 8 / 10000 * n)),
          ‖termQ w (3 * n / 25) k0 z X t J Δ D‖ ≤ 2 ^ (8 * n) * ((2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) + hol n) := by
  filter_upwards [low_manyW] with n h1 w hw z hz hz3 k0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) + hol n := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; have := hol_nonneg n; positivity
  rw [← hr]
  have tot := sc (univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n)) (fun X => ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun _ => True), ∑ D ∈ (Xᶜ \ (Yq (3 * n / 25) k0 X t J ∪ Δ)).powerset.filter
          (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ ¬ ((Δ.card : ℝ) ≤ 8 / 10000 * n ∧ (D.card : ℝ) ≤ 8 / 10000 * n)),
          ‖termQ w (3 * n / 25) k0 z X t J Δ D‖) (r := 4 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * r)))))) (by positivity) (cs _)
    fun X hX => sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t ht => by
      rw [regroupQ2 w (3 * n / 25) k0 z X t (fun _ => True)
        (fun Δ D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ ¬ ((Δ.card : ℝ) ≤ 8 / 10000 * n ∧ (D.card : ℝ) ≤ 8 / 10000 * n))]
      refine sc _ _ (by positivity) (cs _) fun Y hY => sc _ _ (by positivity) (cs _) fun Δ hΔ => sc _ _ (by positivity) (cs _) fun D hD => ?_
      obtain ⟨b1, b2⟩ := (mem_filter.1 hY).2
      have d1 := mem_powerset.1 (mem_filter.1 hΔ).1
      obtain ⟨g1, g2⟩ := mem_filter.1 hD
      have c1 := mem_powerset.1 g1
      refine (low_blockW hw X D Y Δ (mem_Lev.1 ht).1 hz hz3).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
      rw [hr]
      refine add_le_add (h1 k0 X D Y Δ t (mem_Lev.1 ht).1 (disjoint_left.2 fun v v1 v2 => mem_compl.1 (mem_sdiff.1 (c1 v1)).1 v2)
        (disjoint_left.2 fun v v1 v2 => (mem_sdiff.1 (c1 v1)).2 v2) d1 b2 (mem_filter.1 hX).2 ?_) le_rfl
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact g2.2 ⟨hc.2, hc.1⟩
  refine tot.trans (le_of_eq ?_)
  rw [pow8]; ring

end
end QGCE
#print axioms QGCE.small_termsW
#print axioms QGCE.low_termsW
