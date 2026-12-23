import QGCRD4
import QGCRAEnds

/-! # Range |b| <= 3/25: the terms with given exposed sets, summed over the level maps (K = 1) -/

namespace QGCR
open Finset Filter QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem two_mk {q : ℝ} (hq : 2 * (9982 / 10000) ≤ q) (m k : ℕ) : (2 : ℝ) ^ ((m : ℝ) * k) ≤ q ^ (m * k) * (2 : ℝ) ^ (1 / 384 * ((m : ℝ) * k)) := by
  have e : ((m : ℝ) * k) = ((m * k : ℕ) : ℝ) := by push_cast; ring
  rw [e, Real.rpow_mul two_pos.le, Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]
  exact pow_le_pow_left₀ two_pos.le (two_le_mul12 hq) _

/-- All exponents for `k` exposed elements, `a >= k / 2` of them with gain `0.0254 n`. -/
theorem num_gain12 {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ (k x a m : ℕ) (q : ℝ), 1 ≤ k → (k : ℝ) ≤ 376 / 10 ^ 4 * n → x ≤ k → k ≤ 2 * a →
    (m : ℝ) ≤ 52805 / 10 ^ 5 * n → 2 * (9982 / 10000) ≤ q →
    (2 : ℝ) ^ x * (3 * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (30 * (n : ℝ)) ^ k * (2 : ℝ) ^ ((m : ℝ) * k - 254 / 10 ^ 4 * n * a))) ≤
      (2 : ℝ) ^ (-(14 / 10 ^ 4 * (n : ℝ) * k)) * q ^ (m * k) := by
  filter_upwards [lin_exp (720 * (C + 1)) (ε := 1 / 2000) (by norm_num)] with n hl k x a m q hk1 hk hx ha hm hq
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have q0 : 0 < q := by linarith
  have s1 : (2 : ℝ) ^ x * (3 * C) * (2 : ℝ) ^ (2 * (k : ℝ)) * (30 * (n : ℝ)) ^ k ≤ (2 : ℝ) ^ (1 / 2000 * (n : ℝ) * k) := by
    have a1 : (2 : ℝ) ^ x ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hx
    have a2 : 3 * C ≤ (3 * (C + 1)) ^ k := (by linarith : 3 * C ≤ 3 * (C + 1)).trans (le_self_pow₀ (by linarith) (by omega))
    have a3 : (2 : ℝ) ^ (2 * (k : ℝ)) = 4 ^ k := by
      rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]; congr 1
      rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
    rw [a3]
    calc (2 : ℝ) ^ x * (3 * C) * 4 ^ k * (30 * (n : ℝ)) ^ k ≤ 2 ^ k * (3 * (C + 1)) ^ k * 4 ^ k * (30 * (n : ℝ)) ^ k := by gcongr
      _ = (720 * (C + 1) * n) ^ k := by rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ ((2 : ℝ) ^ (1 / 2000 * (n : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hl _
      _ = _ := by rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2000 * (n : ℝ))), ← Real.rpow_mul two_pos.le]
  have s2 := two_mk hq m k
  have e1 : (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) = (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4) * (2 : ℝ) ^ (2 * (k : ℝ)) := Real.rpow_add two_pos _ _
  have e2 : (2 : ℝ) ^ ((m : ℝ) * k - 254 / 10 ^ 4 * n * a) = (2 : ℝ) ^ ((m : ℝ) * k) * (2 : ℝ) ^ (-(254 / 10 ^ 4 * (n : ℝ) * a)) := by
    rw [← Real.rpow_add two_pos, sub_eq_add_neg]
  rw [e1, e2]
  calc _ = ((2 : ℝ) ^ x * (3 * C) * (2 : ℝ) ^ (2 * (k : ℝ)) * (30 * (n : ℝ)) ^ k) * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4) * (2 : ℝ) ^ (-(254 / 10 ^ 4 * (n : ℝ) * a)) *
        (2 : ℝ) ^ ((m : ℝ) * k) := by ring
    _ ≤ (2 : ℝ) ^ (1 / 2000 * (n : ℝ) * k) * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4) * (2 : ℝ) ^ (-(254 / 10 ^ 4 * (n : ℝ) * a)) *
        (q ^ (m * k) * (2 : ℝ) ^ (1 / 384 * ((m : ℝ) * k))) := by gcongr
    _ = (2 : ℝ) ^ (1 / 2000 * (n : ℝ) * k + (k : ℝ) ^ 2 / 4 + -(254 / 10 ^ 4 * (n : ℝ) * a) + 1 / 384 * ((m : ℝ) * k)) * q ^ (m * k) := by
        rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
        have b1 := mul_le_mul_of_nonneg_right hk k0
        have b2 := mul_le_mul_of_nonneg_right hm k0
        have b3 : (n : ℝ) * k ≤ n * (2 * a) := mul_le_mul_of_nonneg_left (by exact_mod_cast ha) n0
        have b4 : 0 ≤ (n : ℝ) * k := mul_nonneg n0 k0
        rw [sq]; linarith

/-- Number of diagrams in F0. -/
def hol12 (n : ℕ) : ℝ := (((diags n).filter fun H => ¬ NoH12 H).card : ℝ)
theorem hol12_nonneg (n : ℕ) : 0 ≤ hol12 n := Nat.cast_nonneg _

theorem good1_mem {d k0 : ℕ} {X D Y Th : Finset (Fin n)} {t : Fin n → ℤ} (hTh : Thᶜ = X ∪ (Y ∪ D)) {J S1 : Finset (Fin n × Fin n)}
    (g1 : J ∈ JsD d k0 X Y t) (g3 : S1 ∈ Ss d X D Y t J) (g : ∃ S2 ⊆ Fm X D Y t J, NoH12 (J ∪ (S1 ∪ S2))) : J ∪ S1 ∈ Good1 d k0 X D Y Th t := by
  obtain ⟨S2, g4, g5⟩ := g
  obtain ⟨a1, a2, a3, -, -⟩ := glueD g1 g3 g4
  refine mem_image.2 ⟨J ∪ (S1 ∪ S2), mem_filter.2 ⟨mem_univ _, a1, g5⟩, ?_⟩
  ext ⟨a, b⟩
  have hS2 : (a, b) ∈ S2 → a ∈ Th ∧ b ∈ Th := fun e => (mem_Es.1 (Fm_sub hTh (g4 e))).1
  have hJX : (a, b) ∈ J → a ∈ X ∨ b ∈ X := fun e => by rw [← a2, mem_touch] at e; exact e.2
  have hS1 : (a, b) ∈ S1 → a ∈ Y ∪ D ∨ b ∈ Y ∪ D := fun e => by rw [← a3, mem_touch] at e; exact e.2
  have hc : ∀ v, v ∉ Th ↔ v ∈ X ∨ v ∈ Y ∪ D := fun v => by rw [← mem_compl, hTh, mem_union]
  rw [mem_touch, mem_union, mem_union, mem_union, mem_compl, mem_compl]
  constructor
  · rintro ⟨e | e | e, h⟩
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd (hS2 e) fun k => h.elim (fun h => h k.1) fun h => h k.2
  · rintro (e | e)
    · exact ⟨Or.inl e, (hJX e).imp (fun k => (hc a).2 (Or.inl k)) fun k => (hc b).2 (Or.inl k)⟩
    · exact ⟨Or.inr (Or.inl e), (hS1 e).imp (fun k => (hc a).2 (Or.inr k)) fun k => (hc b).2 (Or.inr k)⟩

/-- **The terms of one block for K = 1**: good exposed sets with weight, diagrams in F0 by their number. -/
theorem block1 {d k0 : ℕ} {X D Y Th : Finset (Fin n)} {t : Fin n → ℤ} (hTh : Thᶜ = X ∪ (Y ∪ D)) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ J ∈ JsD d k0 X Y t, ‖term d k0 (Yq d k0) z X t J D‖ ≤
      2 ^ X.card * (∑ J' ∈ Good1 d k0 X D Y Th t, ‖1 + z‖ ^ (FreeX X D Y t J').card + hol12 n) := by
  have hq2 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hz]; norm_num)
  refine (sum_le_sum fun J hJ => term_normD (D := D) hJ hz).trans ?_
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hqd]; positivity
  rw [← mul_sum, ← hqd]; rw [← hqd] at hq2
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨SG, hSG⟩ : ∃ SG : Finset (Fin n × Fin n) → Finset (Finset (Fin n × Fin n)),
      SG = fun J => (Ss d X D Y t J).filter fun S1 => ∃ S2 ⊆ Fm X D Y t J, NoH12 (J ∪ (S1 ∪ S2)) := ⟨_, rfl⟩
  have h1 : ∀ J ∈ JsD d k0 X Y t, ∑ _S ∈ Ss d X D Y t J, q ^ (Fm X D Y t J).card ≤ ∑ _S ∈ SG J, q ^ (Fm X D Y t J).card +
      ∑ S1 ∈ Ss d X D Y t J, (((Fm X D Y t J).powerset.filter fun S2 => ¬ NoH12 (J ∪ (S1 ∪ S2))).card : ℝ) := by
    intro J _
    rw [hSG]; dsimp only
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun S1 _ => ?_
    by_cases h : ∃ S2 ⊆ Fm X D Y t J, NoH12 (J ∪ (S1 ∪ S2))
    · rw [if_pos h]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · rw [if_neg h, zero_add, filter_true_of_mem (p := fun S2 => ¬ NoH12 (J ∪ (S1 ∪ S2))) (fun S2 hS2 k => h ⟨S2, mem_powerset.1 hS2, k⟩), card_powerset]
      push_cast; exact pow_le_pow_left₀ hq0 hq2 _
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ((cubes_sub d k0 X D Y t fun H => ¬ NoH12 H).trans (Nat.cast_le.2 (card_le_card fun H hH => ?_)))
  · refine pair_sum (JsD d k0 X Y t) SG (fun J S => J ∪ S) (Good1 d k0 X D Y Th t) (fun J => q ^ (Fm X D Y t J).card)
      (fun J' => q ^ (FreeX X D Y t J').card) (fun _ => pow_nonneg hq0 _) (fun J hJ S hS => ?_) (fun J hJ S hS J' hJ' S' hS' e => ?_)
    · rw [hSG] at hS
      obtain ⟨s1, s2⟩ := mem_filter.1 hS
      have h := (glueD hJ s1 (empty_subset _)).2.1
      rw [union_empty] at h
      exact ⟨good1_mem hTh hJ s1 s2, by show q ^ (Fm X D Y t (touch (J ∪ S) X)).card = _; rw [h]⟩
    · rw [hSG] at hS hS'
      have h := glue_inj hJ (mem_filter.1 hS).1 (empty_subset _) hJ' (mem_filter.1 hS').1 (empty_subset _) (by
        rw [union_empty, union_empty]; exact e)
      exact ⟨h.1, h.2.1⟩
  · obtain ⟨-, g1, g2⟩ := mem_filter.1 hH
    exact mem_filter.2 ⟨mem_diags.2 g1.diag, g2⟩

theorem EE_pow {q : ℝ} (hq : 1 ≤ q) (t : Fin n → ℤ) (Th : Finset (Fin n)) :
    q ^ EE t Th ≤ q ^ ((side t Th 0).card * (side t Th 1).card) * (q ^ (-(1 / 50) : ℝ)) ^ ((Lv t Th 0).card * (Lv t Th 3).card) := by
  have q0 : 0 < q := by linarith
  have a1 : (Lv t Th 0).card ≤ (side t Th 1).card := card_le_card fun v hv => by
    obtain ⟨h1, h2⟩ := mem_Lv.1 hv; exact mem_filter.2 ⟨h1, by rw [h2]; decide⟩
  have a2 : (Lv t Th 3).card ≤ (side t Th 0).card := card_le_card fun v hv => by
    obtain ⟨h1, h2⟩ := mem_Lv.1 hv; exact mem_filter.2 ⟨h1, by rw [h2]; decide⟩
  have a3 : ((Lv t Th 0).card : ℝ) * (Lv t Th 3).card ≤ (side t Th 0).card * (side t Th 1).card := by
    rw [mul_comm ((side t Th 0).card : ℝ)]; exact_mod_cast Nat.mul_le_mul a1 a2
  have a4 : (0 : ℝ) ≤ (Lv t Th 0).card * (Lv t Th 3).card := by positivity
  have a5 := Nat.floor_le (show (0 : ℝ) ≤ ((side t Th 0).card : ℝ) * (side t Th 1).card - 1 / 50 * ((Lv t Th 0).card * (Lv t Th 3).card) by linarith)
  rw [← Real.rpow_natCast q (EE t Th), ← Real.rpow_natCast q (_ * _), ← Real.rpow_natCast (q ^ (-(1 / 50) : ℝ)), ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
  refine Real.rpow_le_rpow_of_exponent_le hq (a5.trans (le_of_eq ?_))
  push_cast; ring

set_option maxHeartbeats 800000 in
/-- **The terms with given exposed sets, summed over the level maps.** -/
theorem block_num12 : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → 2 * (9982 / 10000) ≤ ‖1 + z‖ → ∀ (d k0 : ℕ) (X D Y : Finset (Fin n)),
    114 / 1000 * (n : ℝ) ≤ d → (d : ℝ) ≤ 115 / 1000 * n → Disjoint D X → Disjoint D Y → 1 ≤ (X ∪ (Y ∪ D)).card →
    (X.card : ℝ) + D.card ≤ 188 / 10 ^ 4 * n → Y.card ≤ X.card →
    ∑ t ∈ Lev Xᶜ, ∑ J ∈ JsD d k0 X Y t, ‖term d k0 (Yq d k0) z X t J D‖ ≤
      (4 * (2 : ℝ) ^ (-(14 / 10 ^ 4 * (n : ℝ)))) ^ (X ∪ (Y ∪ D)).card *
        (6 * (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4))) + 4 ^ n * (2 ^ n * hol12 n) := by
  obtain ⟨C, hC, hg⟩ := gain_keys
  filter_upwards [num_gain12 hC, lev_tau, eventually_ge_atTop (10 ^ 6)] with n h1 hlev hn z hz hq d k0 X D Y hd hd' dDX dDY hk1 hXD hY
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ (Y ∪ D))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ (Y ∪ D) := by rw [hTh, compl_compl]
  obtain ⟨k, hkd⟩ : ∃ k, k = Thᶜ.card := ⟨_, rfl⟩
  rw [← hThc, ← hkd] at hk1 ⊢
  have hcard : Th.card + k = n := by rw [hkd, card_add_card_compl, Fintype.card_fin]
  have hXk : X.card ≤ k := by rw [hkd, hThc]; exact card_le_card subset_union_left
  have hu : (X ∪ D).card = X.card + D.card := card_union_of_disjoint dDX.symm
  have hk2 : k ≤ X.card + (Y.card + D.card) := by
    rw [hkd, hThc]; exact (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  have ha : k ≤ 2 * (X ∪ D).card := by omega
  have hD0 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
  have hkR : (k : ℝ) ≤ 376 / 10 ^ 4 * n := by
    have : (k : ℝ) ≤ 2 * (X.card + D.card) := by rw [hu] at ha; exact_mod_cast ha
    linarith
  have hq2 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hz]; norm_num)
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  have hb1 := fun t : Fin n → ℤ => block1 (d := d) (k0 := k0) (X := X) (D := D) (Y := Y) (Th := Th) (t := t) hThc hz
  rw [← hqd] at hq hq2 ⊢
  simp only [← hqd] at hb1
  have hq1 : 1 ≤ q := by linarith
  have q0 : 0 < q := by linarith
  have hF := hol12_nonneg n
  have hXn : (2 : ℝ) ^ X.card ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by simpa using card_le_univ X)
  obtain ⟨A, hA⟩ : ∃ A : (Fin n → ℤ) → ℝ, A = fun t => q ^ ((side t Th 0).card * (side t Th 1).card + max (side t Th 0).card (side t Th 1).card * k) *
        (q ^ (-(1 / 50) : ℝ)) ^ ((Lv t Th 0).card * (Lv t Th 3).card) := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : ℝ, g = (2 : ℝ) ^ (-(14 / 10 ^ 4 * (n : ℝ) * k)) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hgd]; positivity
  have key : ∀ t ∈ Lev Xᶜ, ∑ J ∈ JsD d k0 X Y t, ‖term d k0 (Yq d k0) z X t J D‖ ≤
      g * (if 2 * n ≤ 5 * (side t Th 0).card ∧ 2 * n ≤ 5 * (side t Th 1).card then A t else 0) + 2 ^ n * hol12 n := by
    intro t ht
    have hr := (mem_Lev.1 ht).1
    refine (hb1 t).trans ?_
    rw [mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right hXn hF)
    have A0 : 0 ≤ g * (if 2 * n ≤ 5 * (side t Th 0).card ∧ 2 * n ≤ 5 * (side t Th 1).card then A t else 0) := by
      refine mul_nonneg g0.le ?_
      split_ifs
      · rw [hA]; positivity
      · exact le_rfl
    rcases (Good1 d k0 X D Y Th t).eq_empty_or_nonempty with he | ⟨J, hJ⟩
    · rw [he, sum_empty, mul_zero]; exact A0
    obtain ⟨H, hH, -⟩ := mem_image.1 hJ
    obtain ⟨-, h, hNF⟩ := mem_filter.1 hH
    have hThX : ∀ {v}, v ∈ Th → v ∉ X := fun {v} hv hx => mem_compl.1 (hThc ▸ mem_union_left _ hx : v ∈ Thᶜ) hv
    obtain ⟨-, s1, s2⟩ := TT_of n0 hNF (Th := Th) (s := t) (by rw [← hkd]; linarith) fun u v e hu hv => h.std u v e (hThX hu) (hThX hv)
    rw [← hkd, Pev_side] at s1
    rw [← hkd, Pod_side0] at s2
    have s3 : ((side t Th 0).card : ℝ) + (side t Th 1).card = n - k := by
      have e1 : ((side t Th 0).card : ℝ) + (side t Th 1).card = Th.card := by exact_mod_cast side_split t Th
      have e2 : (Th.card : ℝ) + k = n := by exact_mod_cast hcard
      linarith
    have s4 : 2 * n ≤ 5 * (side t Th 0).card ∧ 2 * n ≤ 5 * (side t Th 1).card := by
      constructor
      · have : 2 * (n : ℝ) ≤ 5 * (side t Th 0).card := by linarith
        exact_mod_cast this
      · have : 2 * (n : ℝ) ≤ 5 * (side t Th 1).card := by linarith
        exact_mod_cast this
    rw [if_pos s4]
    obtain ⟨m, hm⟩ : ∃ m, m = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
    have hmR : (m : ℝ) ≤ 52805 / 10 ^ 5 * n := by
      rcases max_choice (side t Th 0).card (side t Th 1).card with e | e <;> rw [hm, e] <;> linarith
    have g2 := hg n hn d k0 X D Y Th t q hd hd' hThc dDX dDY hr (by linarith) (by rw [← hkd]; exact hkR) hq
    have g3 := h1 k X.card (X ∪ D).card m q hk1 hkR hXk ha hmR hq
    rw [← hkd, ← hm] at g2
    rw [← hgd] at g3
    have g4 := EE_pow hq1 t Th
    have p1 : (0 : ℝ) ≤ 2 ^ X.card := by positivity
    calc _ ≤ 2 ^ X.card * (3 * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (30 * (n : ℝ)) ^ k *
          (2 : ℝ) ^ ((m : ℝ) * k - 254 / 10 ^ 4 * n * (X ∪ D).card)) * q ^ EE t Th) := mul_le_mul_of_nonneg_left g2 p1
      _ = (2 ^ X.card * (3 * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (30 * (n : ℝ)) ^ k *
          (2 : ℝ) ^ ((m : ℝ) * k - 254 / 10 ^ 4 * n * (X ∪ D).card)))) * q ^ EE t Th := by ring
      _ ≤ (g * q ^ (m * k)) * (q ^ ((side t Th 0).card * (side t Th 1).card) * (q ^ (-(1 / 50) : ℝ)) ^ ((Lv t Th 0).card * (Lv t Th 3).card)) :=
          mul_le_mul g3 g4 (by positivity) (by positivity)
      _ = g * A t := by rw [hA, hm]; dsimp only; rw [pow_add]; ring
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_filter]
  have s1 := hlev k X Th hcard q (by linarith)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (Lev_cardR Xᶜ) (by positivity))
  have c1 : (2 : ℝ) ^ (n - k) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
  have c2 : (4 * (2 : ℝ) ^ (-(14 / 10 ^ 4 * (n : ℝ)))) ^ k = 4 ^ k * g := by
    rw [mul_pow, hgd, ← Real.rpow_natCast ((2 : ℝ) ^ (-(14 / 10 ^ 4 * (n : ℝ)))), ← Real.rpow_mul two_pos.le]
    congr 2; ring
  have s1' : ∑ t ∈ (Lev Xᶜ).filter (fun t => 2 * n ≤ 5 * (side t Th 0).card ∧ 2 * n ≤ 5 * (side t Th 1).card), A t ≤
      4 ^ k * (6 * (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) * 2 ^ (n - k) * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) := by rw [hA]; exact s1
  calc _ ≤ g * (4 ^ k * (6 * (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) * 2 ^ (n - k) * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)))) := mul_le_mul_of_nonneg_left s1' g0.le
    _ ≤ g * (4 ^ k * (6 * (2 : ℝ) ^ ((n : ℝ) / 10 ^ 4) * 2 ^ n * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4)))) := by gcongr
    _ = _ := by rw [c2]; ring

end
end QGCR
#print axioms QGCR.num_gain12
#print axioms QGCR.block1
#print axioms QGCR.block_num12
