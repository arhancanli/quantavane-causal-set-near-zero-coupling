import QGCUNine
import QGCUWeight
import QGCUNum
import QGCETerms

/-! # Isomorphism classes, step 7: all terms with at most `0.0026 n` elements in `X`, for one permutation `α ≠ 1` that moves at most `n/10^4` points -/

namespace QGCU
open Finset QGCW QGCD QGCE Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem regroupU2 (α : Equiv.Perm (Fin n)) (w : ℕ → ℂ) (d k0 : ℕ) (z : ℂ) (X : Finset (Fin n)) (t : Fin n → ℤ) (c1 : Finset (Fin n) → Prop)
    (c2 : Finset (Fin n) → Finset (Fin n) → Prop) [DecidablePred c1] [∀ Δ, DecidablePred (c2 Δ)] :
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset.filter c1,
      ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset.filter (c2 Δ), ‖termU α w d k0 z X t J Δ D‖ =
    ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ X.card), ∑ Δ ∈ Xᶜ.powerset.filter c1,
      ∑ D ∈ (Xᶜ \ (Y ∪ Δ)).powerset.filter (c2 Δ), ∑ J ∈ JsD d k0 X Y t, ‖termU α w d k0 z X t J Δ D‖ := by
  rw [regroupQ d k0 X t _ fun J h => sum_eq_zero fun Δ _ => sum_eq_zero fun D _ => by unfold termU; rw [h]; simp]
  refine sum_congr rfl fun Y _ => ?_
  have h1 : ∑ J ∈ JsD d k0 X Y t, ∑ Δ ∈ Xᶜ.powerset.filter c1, ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset.filter (c2 Δ),
      ‖termU α w d k0 z X t J Δ D‖ = ∑ J ∈ JsD d k0 X Y t, ∑ Δ ∈ Xᶜ.powerset.filter c1, ∑ D ∈ (Xᶜ \ (Y ∪ Δ)).powerset.filter (c2 Δ),
      ‖termU α w d k0 z X t J Δ D‖ := sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2.2.2]
  rw [h1, sum_comm]
  exact sum_congr rfl fun Δ _ => sum_comm

theorem block_numU : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℂ, Wt 4 2 w → ∀ z : ℂ, ‖z‖ = 1 → ‖z - 1‖ ≤ 1 / 100 → 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖ →
    ∀ (α : Equiv.Perm (Fin n)) (k0 : ℕ) (X D Y Δ : Finset (Fin n)), Disjoint D X → Disjoint D (Y ∪ Δ) → Δ ⊆ Xᶜ →
    1 ≤ α.support.card → (α.support.card : ℝ) ≤ n / 10 ^ 4 → ((X ∪ ((Y ∪ Δ) ∪ D)).card : ℝ) ≤ 68 / 10000 * n → Y.card ≤ X.card →
    ∑ t ∈ Lev Xᶜ, ∑ J ∈ JsD (3 * n / 25) k0 X Y t, ‖termU α w (3 * n / 25) k0 z X t J Δ D‖ ≤
      (4 * btU ^ n) ^ (X ∪ (((Y ∪ Δ) ∪ D) ∪ α.support)).card * (56 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4))) + 4 ^ n * (4 ^ n * hol n) := by
  obtain ⟨C, hC, h9⟩ := nineU_total
  filter_upwards [num_blockU hC, eventually_ge_atTop (10 ^ 7)] with n h1 hn w hw z hz1 hz2 hz3 α k0 X D Y Δ dDX dDY hΔX hs1 hs2 hk0 hY
  obtain ⟨E, hEd⟩ : ∃ E, E = ((Y ∪ Δ) ∪ D) ∪ α.support := ⟨_, rfl⟩
  rw [← hEd]
  have hE : (Y ∪ Δ) ∪ D ⊆ E := hEd ▸ subset_union_left
  have hM : α.support ⊆ X ∪ E := hEd ▸ subset_union_right.trans subset_union_right
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ E)ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ E := by rw [hTh, compl_compl]
  obtain ⟨U, hU⟩ : ∃ U, U = X ∪ ((Y ∪ Δ) ∪ D) := ⟨_, rfl⟩
  have hUT : U ⊆ Thᶜ := by rw [hU, hThc]; exact union_subset_union_right hE
  -- moved points outside `U`, and the set `I`
  obtain ⟨I, hI1, hI3, hIα⟩ := indep (fun v => α v) (α.support \ U).card (α.support \ U) le_rfl fun v hv => Equiv.Perm.mem_support.1 (mem_sdiff.1 hv).1
  have hIU : Disjoint I U := disjoint_left.2 fun v v1 v2 => (mem_sdiff.1 (hI1 v1)).2 v2
  have hIT : I ⊆ Thᶜ := fun v hv => by rw [hThc]; exact hM (mem_sdiff.1 (hI1 hv)).1
  have hTU : Thᶜ.card = U.card + (α.support \ U).card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union, hThc, hU, hEd]
    congr 1; ext v; simp only [mem_union]; tauto
  have hMU : (α.support \ U).card ≤ α.support.card := card_le_card sdiff_subset
  obtain ⟨G0, hG0⟩ : ∃ G0, G0 = X ∪ D ∪ Δ := ⟨_, rfl⟩
  have hG0U : G0 ⊆ U := by rw [hG0, hU]; intro v hv; simp only [mem_union] at hv ⊢; tauto
  have hUG : U.card ≤ 2 * G0.card := by
    have e1 : U.card ≤ G0.card + Y.card := by
      rw [hU, hG0]
      refine (card_le_card fun v => ?_).trans (card_union_le _ _)
      simp only [mem_union]; tauto
    have e2 : X.card ≤ G0.card := card_le_card fun v hv => by rw [hG0]; simp only [mem_union]; tauto
    omega
  have hGI : (G0 ∪ I).card = G0.card + I.card := card_union_of_disjoint (hIU.symm.mono_left hG0U)
  obtain ⟨k, hkd⟩ : ∃ k, k = Thᶜ.card := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by
    have : α.support.card ≤ Thᶜ.card := card_le_card (hThc ▸ hM)
    omega
  have hk : (k : ℝ) ≤ 69 / 10000 * n := by
    have e1 : (k : ℝ) ≤ U.card + α.support.card := by exact_mod_cast (show k ≤ U.card + α.support.card by omega)
    rw [← hU] at hk0; linarith
  rw [← hThc, ← hkd]
  have hcard : Th.card + k = n := by rw [hkd, card_add_card_compl, Fintype.card_fin]
  have hXk : X.card ≤ k := by rw [hkd, hThc]; exact card_le_card subset_union_left
  have hΔk : Δ.card ≤ k := by rw [hkd]; exact card_le_card (Subset.trans (fun v hv => by rw [hU]; simp only [mem_union]; tauto) hUT)
  have hXa : X.card ≤ (G0 ∪ I).card := card_le_card fun v hv => by rw [hG0]; simp only [mem_union]; tauto
  have hak : (G0 ∪ I).card ≤ k := by rw [hkd]; exact card_le_card (union_subset (hG0U.trans hUT) hIT)
  have ha : k ≤ 3 * (G0 ∪ I).card := by omega
  have hUT' := hU ▸ hUT
  have hIU' := hU ▸ hIU
  have hMT : α.support ⊆ Thᶜ := hThc ▸ hM
  have hqr := q_range hz2
  have hq3 := q_lowD hz3
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  have hF := hol_nonneg n
  have hXn : (2 : ℝ) ^ X.card * 2 ^ Δ.card ≤ 4 ^ n := by
    have e : ∀ A : Finset (Fin n), (2 : ℝ) ^ A.card ≤ 2 ^ n := fun A => pow_le_pow_right₀ one_le_two (by simpa using card_le_univ A)
    refine (mul_le_mul (e X) (e Δ) (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow]; norm_num
  have key : ∀ t ∈ Lev Xᶜ, ∑ J ∈ JsD (3 * n / 25) k0 X Y t, ‖termU α w (3 * n / 25) k0 z X t J Δ D‖ ≤
      btU ^ (n * k) * q ^ ((Es t Th).card + max (side t Th 0).card (side t Th 1).card * k) + 4 ^ n * hol n := by
    intro t ht
    have hr := (mem_Lev.1 ht).1
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
    rw [← hμ]
    have hμn : μ ≤ n := by
      have e : ∀ i, (side t Th i).card ≤ n := fun i => (card_le_univ _).trans (by rw [Fintype.card_fin])
      rw [hμ]; exact max_le (e 0) (e 1)
    have g1 := blockU (α := α) hw (d := 3 * n / 25) (k0 := k0) hM hE hr hThc hz1 hz3 (4 * k * n)
    have g2 := h9 n hn α k0 X D Y Δ Th I t μ hUT' hMT hIT hIU' hIα dDX dDY hΔX hr (by rw [← hkd]; exact hk) fun i => by
      rw [hμ]; exact_mod_cast side_max t Th i
    have g3 := h1 k X.card Δ.card (G0 ∪ I).card μ q hk1 hk hXk hΔk hXa hak ha hμn (hqd ▸ hq3)
    rw [← hkd] at g1 g2
    rw [← hG0] at g2
    rw [← hqd] at g1
    rw [← hqd] at hqr
    have hq0 : 0 < q := by linarith [hqr.1]
    change _ ≤ (2 : ℝ) ^ X.card * (2 ^ Δ.card * (gG ^ (2 * X.card * n) * _ + hol n)) at g1
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (36 * (n : ℝ)) ^ k *
        (2 : ℝ) ^ ((μ : ℝ) * k - 147 / 10000 * n * (G0 ∪ I).card) := ⟨_, rfl⟩
    rw [← hR] at g2 g3
    obtain ⟨G, hG⟩ : ∃ G, G = gG ^ (2 * X.card * n) := ⟨_, rfl⟩
    have hG0 : 0 ≤ G := by rw [hG]; exact pow_nonneg gG_pos.le _
    rw [← hG] at g1 g3
    have g4 : (q / 2) ^ (Es t Th).card * 2 ^ (Es t Th).card = q ^ (Es t Th).card := by rw [← mul_pow]; congr 1; ring
    have g5 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ (q / 2) ^ (Es t Th).card * (2 / q) ^ (4 * k * n) by positivity)
    have g6 := mul_le_mul_of_nonneg_left g3 (pow_nonneg hq0.le (Es t Th).card)
    have g7 : (0 : ℝ) ≤ 2 ^ X.card := by positivity
    have g8 : (0 : ℝ) ≤ 2 ^ Δ.card := by positivity
    rw [btU_pow]
    refine g1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add g5 le_rfl) hG0) le_rfl) g8) g7).trans ?_)
    calc _ = q ^ (Es t Th).card * (2 ^ X.card * (2 ^ Δ.card * (G * ((2 / q) ^ (4 * k * n) * R + (1 / q) ^ (4 * k * n) * 2 ^ (2 * k * n))))) +
          2 ^ X.card * 2 ^ Δ.card * hol n := by rw [← g4]; ring
      _ ≤ q ^ (Es t Th).card * ((2 : ℝ) ^ (-((n : ℝ) * k / 500)) * q ^ (μ * k)) + 4 ^ n * hol n :=
          add_le_add g6 (mul_le_mul_of_nonneg_right hXn hF)
      _ = _ := by rw [pow_add]; ring
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hqd]
  rw [← hqd] at hqr
  have hq0 : 0 < q := by linarith [hqr.1]
  have s1 := lev_sum X Th hcard hqr.1 hqr.2
  have hb : 0 < btU ^ (n * k) := pow_pos btU_pos _
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (Lev_cardR Xᶜ) (by positivity))
  have c1 : (2 : ℝ) ^ (n - k) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
  calc _ ≤ btU ^ (n * k) * (4 ^ k * (56 * 2 ^ (n - k) * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)))) := mul_le_mul_of_nonneg_left s1 hb.le
    _ ≤ btU ^ (n * k) * (4 ^ k * (56 * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)))) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

set_option maxHeartbeats 1000000 in
/-- **All terms with small exposed sets.** -/
theorem small_termsU : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℂ, Wt 4 2 w → ∀ z : ℂ, ‖z‖ = 1 → ‖z - 1‖ ≤ 1 / 100 → 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖ →
    ∀ (α : Equiv.Perm (Fin n)) (k0 : ℕ), 1 ≤ α.support.card → (α.support.card : ℝ) ≤ n / 10 ^ 4 → ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun Δ => (Δ.card : ℝ) ≤ 8 / 10000 * n),
          ∑ D ∈ (Xᶜ \ (Yq (3 * n / 25) k0 X t J ∪ Δ)).powerset.filter
            (fun D => True ∧ (D.card : ℝ) ≤ 8 / 10000 * n),
            ‖termU α w (3 * n / 25) k0 z X t J Δ D‖ ≤ kU n ^ α.support.card * (300 * n) * ‖T n z‖ + 2 ^ (8 * n) * hol n := by
  filter_upwards [block_numU, kU_end, rho_leU, eventually_ge_atTop 1] with n h1 h2 hρ hn w hw z hz1 hz2 hz3 α k0 hs1 hs2
  have h1 := h1 w hw z hz1 hz2 hz3 α k0
  have h2 := h2 ‖1 + z‖ (norm_nonneg _)
  have hT := T_lower (n := n) hz2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 56 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 4 ^ n * (4 ^ n * hol n) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hF0 : 0 ≤ F := by rw [hF]; have := hol_nonneg n; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = kU n := ⟨_, rfl⟩
  have κ0 : 0 < κ := hκ ▸ kU_pos n
  have κ1 : κ ≤ 1 := hκ ▸ kU_le n
  have ρ0 : 0 ≤ 4 * btU ^ n := by have := btU_pos; positivity
  simp only [← hB, ← hF] at h1 h2
  rw [← hκ] at h2 hρ ⊢
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = α.support.card := ⟨_, rfl⟩
  rw [← hξ]
  obtain ⟨g, hg⟩ : ∃ g : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ, g = fun X Y Δ D =>
    κ ^ X.card * κ ^ Y.card * κ ^ Δ.card * κ ^ D.card := ⟨_, rfl⟩
  have hg0 : ∀ X Y Δ D, 0 ≤ g X Y Δ D := fun X Y Δ D => by rw [hg]; positivity
  have hgs : ∑ X, ∑ Y, ∑ Δ, ∑ D, g X Y Δ D = ((1 + κ) ^ n) ^ 4 := by
    have a1 : ∑ X : Finset (Fin n), κ ^ X.card = (1 + κ) ^ n := by
      have := sum_pow_card (univ : Finset (Fin n)) κ
      rwa [powerset_univ, card_univ, Fintype.card_fin] at this
    rw [hg, quad_sum, a1]; ring
  have hκξ : 0 ≤ κ ^ ξ := by positivity
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ, G = fun X Y Δ D => κ ^ ξ * (g X Y Δ D * B) + F := ⟨_, rfl⟩
  have hG0 : ∀ X Y Δ D, 0 ≤ G X Y Δ D := fun X Y Δ D => by rw [hG]; exact add_nonneg (mul_nonneg hκξ (mul_nonneg (hg0 X Y Δ D) hB0)) hF0
  have hGs : ∑ X, ∑ Y, ∑ Δ, ∑ D, G X Y Δ D = κ ^ ξ * (((1 + κ) ^ n) ^ 4 * B) + 2 ^ (8 * n) * hol n := by
    rw [hG, ← hgs]
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    rw [hF, pow8, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]; push_cast; ring
  refine le_trans ?_ (add_le_add ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hT (by positivity))) hκξ).trans
    (le_of_eq (show κ ^ ξ * (300 * (n : ℝ) * ‖T n z‖) = κ ^ ξ * (300 * n) * ‖T n z‖ by ring))) le_rfl)
  rw [← hGs]
  refine (sum_le_sum (g := fun X => ∑ Y, ∑ Δ, ∑ D, G X Y Δ D) fun X hX => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun X _ _ =>
      sum_nonneg fun Y _ => sum_nonneg fun Δ _ => sum_nonneg fun D _ => hG0 X Y Δ D)
  have hXc := (mem_filter.1 hX).2
  rw [sum_congr rfl fun t _ => regroupU2 α w (3 * n / 25) k0 z X t (fun Δ => (Δ.card : ℝ) ≤ 8 / 10000 * n)
    (fun Δ D => True ∧ (D.card : ℝ) ≤ 8 / 10000 * n), sum_comm]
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
  obtain ⟨c1, -, c3⟩ := mem_filter.1 hD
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
  have u1 : Y.card ≤ (Y ∪ Δ).card := card_le_card subset_union_left
  have u2 : Δ.card ≤ (Y ∪ Δ).card := card_le_card subset_union_right
  have u3 : (Y ∪ Δ).card ≤ Y.card + Δ.card := card_union_le _ _
  have hU2 : (U.card : ℝ) ≤ 68 / 10000 * n := by
    have b2' : (Y.card : ℝ) ≤ X.card := by exact_mod_cast b2
    have u3' : ((Y ∪ Δ).card : ℝ) ≤ Y.card + Δ.card := by exact_mod_cast u3
    rw [hUc]; push_cast; linarith
  have h3 := h1 X D Y Δ (disjoint_left.2 fun v v1 v2 => mem_compl.1 (mem_sdiff.1 (c1 v1)).1 v2) dj1.symm d1 hs1 hs2 (hU ▸ hU2) b2
  have hV : X ∪ (((Y ∪ Δ) ∪ D) ∪ α.support) = U ∪ α.support := by rw [hU]; ext v; simp only [mem_union]; tauto
  rw [hV] at h3
  have v1 : U.card ≤ (U ∪ α.support).card := card_le_card subset_union_left
  have v2 : ξ ≤ (U ∪ α.support).card := hξ ▸ card_le_card subset_union_right
  rw [hG, hg]
  dsimp only
  refine h3.trans (add_le_add ?_ le_rfl)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hB0
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  refine (pow_le_pow_left₀ ρ0 hρ _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one κ0.le κ1 (by omega)

/-- **All terms with small `X` and many low or poor elements.** -/
theorem low_termsU : ∀ᶠ n : ℕ in atTop, ∀ w : ℕ → ℂ, Wt 4 2 w → ∀ z : ℂ, ‖z‖ = 1 → 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖ → ∀ (α : Equiv.Perm (Fin n)) (k0 : ℕ),
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun _ => True), ∑ D ∈ (Xᶜ \ (Yq (3 * n / 25) k0 X t J ∪ Δ)).powerset.filter
          (fun D => True ∧ ¬ ((Δ.card : ℝ) ≤ 8 / 10000 * n ∧ (D.card : ℝ) ≤ 8 / 10000 * n)),
          ‖termU α w (3 * n / 25) k0 z X t J Δ D‖ ≤ 2 ^ (8 * n) * ((2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) + hol n) := by
  filter_upwards [low_manyW] with n h1 w hw z hz hz3 α k0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) + hol n := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; have := hol_nonneg n; positivity
  rw [← hr]
  have tot := sc (univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 26 / 10000 * n)) (fun X => ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun _ => True), ∑ D ∈ (Xᶜ \ (Yq (3 * n / 25) k0 X t J ∪ Δ)).powerset.filter
          (fun D => True ∧ ¬ ((Δ.card : ℝ) ≤ 8 / 10000 * n ∧ (D.card : ℝ) ≤ 8 / 10000 * n)),
          ‖termU α w (3 * n / 25) k0 z X t J Δ D‖) (r := 4 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * (2 ^ n * r)))))) (by positivity) (cs _)
    fun X hX => sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t ht => by
      rw [regroupU2 α w (3 * n / 25) k0 z X t (fun _ => True)
        (fun Δ D => True ∧ ¬ ((Δ.card : ℝ) ≤ 8 / 10000 * n ∧ (D.card : ℝ) ≤ 8 / 10000 * n))]
      refine sc _ _ (by positivity) (cs _) fun Y hY => sc _ _ (by positivity) (cs _) fun Δ hΔ => sc _ _ (by positivity) (cs _) fun D hD => ?_
      obtain ⟨b1, b2⟩ := (mem_filter.1 hY).2
      have d1 := mem_powerset.1 (mem_filter.1 hΔ).1
      obtain ⟨g1, g2⟩ := mem_filter.1 hD
      have c1 := mem_powerset.1 g1
      refine (low_blockU α hw X D Y Δ (mem_Lev.1 ht).1 hz hz3).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
      rw [hr]
      refine add_le_add (h1 k0 X D Y Δ t (mem_Lev.1 ht).1 (disjoint_left.2 fun v v1 v2 => mem_compl.1 (mem_sdiff.1 (c1 v1)).1 v2)
        (disjoint_left.2 fun v v1 v2 => (mem_sdiff.1 (c1 v1)).2 v2) d1 b2 (mem_filter.1 hX).2 ?_) le_rfl
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact g2.2 ⟨hc.2, hc.1⟩
  refine tot.trans (le_of_eq ?_)
  rw [pow8]; ring

end
end QGCU
#print axioms QGCU.small_termsU
#print axioms QGCU.low_termsU
