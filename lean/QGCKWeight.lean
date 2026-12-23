import QGCKExp
import QGCKRows
import QGCWBlock

/-! # From the terms `(X, t, J, Δ, D)` to the count of admissible diagrams (`K ≥ 2`) -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} {δ : ℝ} {w : ℕ → ℂ}

def SsK (K d : ℕ) (X D Y Δ : Finset V) (t : V → ℤ) (J : Finset (V × V)) : Finset (Finset (V × V)) :=
  (Ss d X D Y t J).filter fun S => Poor K S t Δ

theorem AS_norm (h0 : 0 ≤ δ) (hw : Wt K δ w) {d : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 2) (hq : 3 / 2 ≤ ‖1 + z‖) {X Y Δ D : Finset V} {t : V → ℤ}
    {J : Finset (V × V)} (hC : Cub J ∅ t Xᶜ) (hΔ : Δ ⊆ Y) : ‖AS w d z X t J Y Δ D‖ ≤ ∑ S ∈ SsK K d X D Y Δ t J, ‖z‖ ^ S.card *
      ((1 + δ) ^ ((X ∪ Δ).card * (X ∪ Δ).card) * (‖1 + z‖ ^ (Fm X D Y t J).card * (1 + 4 ^ (K * K) * δ) ^ (P1 J t Xᶜ).card)) := by
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = touch (Fr J t Xᶜ) (Y ∪ D) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2, F2 = Fm X D Y t J := ⟨_, rfl⟩
  have hF2' : F2 = Fr J t Xᶜ \ F1 := by rw [hF2, hF1]; rfl
  have hs1 : F1 ⊆ Fr J t Xᶜ := hF1 ▸ touch_sub _ _
  have hu : F1 ∪ F2 = Fr J t Xᶜ := by rw [hF2', union_sdiff_of_subset hs1]
  have hd : Disjoint F1 F2 := by rw [hF2']; exact disjoint_sdiff
  have hs2 : F2 ⊆ Fr J t Xᶜ := hF2' ▸ sdiff_subset
  have hT : ∀ C ⊆ F1, ∀ S ⊆ F2, touch (C ∪ S) (Y ∪ D) = C := by
    intro C hCF S hS
    ext ⟨a, b⟩
    rw [mem_touch, mem_union]
    constructor
    · rintro ⟨g | g, g'⟩
      · exact g
      · have k := hS g; rw [hF2', hF1] at k
        exact absurd (mem_touch.2 ⟨(mem_sdiff.1 k).1, g'⟩) (mem_sdiff.1 k).2
    · intro g; have k := hCF g; rw [hF1] at k; exact ⟨Or.inl g, (mem_touch.1 k).2⟩
  have hL : ∀ C ⊆ F1, ∀ S ⊆ F2, (LowC d J Y D (C ∪ S) ↔ LowC d J Y D C) := by
    intro C hCF S hS
    have h3 : ∀ u ∈ Y ∪ D, nb (J ∪ (C ∪ S)) u = nb (J ∪ C) u := fun u hu => by rw [nb_union_touch hu, hT C hCF S hS]
    unfold LowC
    constructor
    · rintro ⟨a, b⟩
      exact ⟨fun u hu => by rw [← h3 u (mem_union_right _ hu)]; exact a u hu, fun u hu => by rw [← h3 u (mem_union_left _ hu)]; exact b u hu⟩
    · rintro ⟨a, b⟩
      exact ⟨fun u hu => by rw [h3 u (mem_union_right _ hu)]; exact a u hu, fun u hu => by rw [h3 u (mem_union_left _ hu)]; exact b u hu⟩
  have hH : ∀ C ⊆ F1, ∀ S ⊆ F2, hD w J t Xᶜ Δ (C ∪ S) = hD w J t Xᶜ Δ C := fun C hCF S hS => by
    rw [hD_loc w (hC.of (union_subset (hCF.trans hs1) (hS.trans hs2))) (B := Y ∪ D) (hΔ.trans subset_union_left), hT C hCF S hS]
  have e0 : AS w d z X t J Y Δ D = ∑ C ∈ F1.powerset, if LowC d J Y D C then z ^ C.card * hD w J t Xᶜ Δ C *
      ∑ S ∈ F2.powerset, z ^ S.card * ∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ (C ∪ S)) p else 0 := by
    unfold AS
    rw [sum_filter, ← hu, pow_split F1 F2 _ hd]
    refine sum_congr rfl fun C hCm => ?_
    have hCF := mem_powerset.1 hCm
    by_cases hl : LowC d J Y D C
    · rw [if_pos hl, mul_sum]
      refine sum_congr rfl fun S hSm => ?_
      have hS := mem_powerset.1 hSm
      rw [if_pos ((hL C hCF S hS).2 hl), hH C hCF S hS,
        card_union_of_disjoint (disjoint_of_subset_left hCF (disjoint_of_subset_right hS hd)), pow_add]; ring
    · rw [if_neg hl]
      exact sum_eq_zero fun S hSm => if_neg fun k => hl ((hL C hCF S (mem_powerset.1 hSm)).1 k)
  rw [e0]
  unfold SsK Ss
  rw [sum_filter, sum_filter, ← hF1, ← hF2]
  refine (norm_sum_le _ _).trans (sum_le_sum fun C hCm => ?_)
  have hCF := mem_powerset.1 hCm
  by_cases hl : LowC d J Y D C
  swap
  · rw [if_neg hl, if_neg hl, norm_zero]
  rw [if_pos hl, if_pos hl]
  by_cases h1 : hD w J t Xᶜ Δ C = 0
  · rw [h1, mul_zero, zero_mul, norm_zero]; split_ifs <;> positivity
  have hCC := hC.of (hCF.trans hs1)
  rw [if_pos (hD_poor hw hCC h1).1, norm_mul, norm_mul, norm_pow]
  have h2 := hD_norm h0 hw hCC Δ
  rw [compl_compl] at h2
  have h3 := abs_blk h0 hz hq (P1 J t Xᶜ) F2 (fun p S => Fac w (J ∪ (C ∪ S)) p) fun p hp =>
    (P1_blk h0 hw hC hp).shift (hCF.trans hs1) hs2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)) (by positivity)

theorem termK_norm (h0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hw : Wt K δ w) {d k0 : ℕ} {X D Y0 Y Δ Th : Finset V} {t : V → ℤ} {J : Finset (V × V)}
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (hY : Y = Y0 ∪ Δ) (hTh : Thᶜ = X ∪ (Y ∪ D)) {z : ℂ} {Λ : ℝ} (hz : ‖z‖ ≤ 1 + δ) (hq : 3 / 2 ≤ ‖1 + z‖)
    (hΛ : (1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ) ≤ Λ) (hJ : J ∈ Js d k0 X Y0 t) : ‖termK w d k0 z X t J Δ D‖ ≤
      2 ^ X.card * Λ ^ (2 * Thᶜ.card * Fintype.card V) * ∑ _S ∈ SsK K d X D Y Δ t J, ‖1 + z‖ ^ (Fm X D Y t J).card := by
  obtain ⟨⟨hJD, hJX⟩, hne, hYp⟩ := (mem_filter.1 hJ).2
  have hC := cub_of hr hJD hJX hne
  have hA := AS_norm (d := d) (D := D) h0 hw (hz.trans (by linarith)) hq hC (show Δ ⊆ Y by rw [hY]; exact subset_union_right)
  unfold termK
  rw [hYp, ← hY, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod,
    prod_eq_one fun p _ => Fac_norm hw J p, mul_one]
  have h1 : ‖(psiJ d k0 X t J : ℂ)‖ ≤ 2 ^ X.card := by
    rw [Complex.norm_intCast]; exact_mod_cast alt_abs _ _
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * Thᶜ.card * Fintype.card V := ⟨_, rfl⟩
  rw [← hE]
  have c0 : (X ∪ Δ).card ≤ Thᶜ.card := card_le_card (by
    rw [hTh, hY]; intro v hv; simp only [mem_union] at hv ⊢; tauto)
  have c1 : (X ∪ Δ).card * (X ∪ Δ).card ≤ E := by
    have := Nat.mul_le_mul c0 (card_le_univ (X ∪ Δ))
    rw [hE]; nlinarith
  have c2 : (P1 J t Xᶜ).card ≤ E := by
    have k1 : P1 J t Xᶜ ⊆ touch univ X := fun ⟨a, b⟩ hp => by
      have := (mem_filter.1 hp).2.2
      rw [mem_compl, mem_compl] at this
      exact mem_touch.2 ⟨mem_univ _, by tauto⟩
    have k2 := (card_le_card k1).trans (card_touch_le univ X)
    have k3 : X.card ≤ Thᶜ.card := (card_le_card subset_union_left).trans c0
    rw [hE]; exact k2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ k3))
  have hb : ∀ S ∈ SsK K d X D Y Δ t J, ‖z‖ ^ J.card * (‖z‖ ^ S.card * ((1 + δ) ^ ((X ∪ Δ).card * (X ∪ Δ).card) *
      (‖1 + z‖ ^ (Fm X D Y t J).card * (1 + 4 ^ (K * K) * δ) ^ (P1 J t Xᶜ).card))) ≤ Λ ^ E * ‖1 + z‖ ^ (Fm X D Y t J).card := by
    intro S hS
    have hS1 := mem_powerset.1 (mem_filter.1 (mem_filter.1 hS).1).1
    have hSF := hC.of (hS1.trans (touch_sub _ _))
    have c3 : J.card + S.card ≤ E := by
      rw [← card_union_of_disjoint hSF.dj, hE]
      refine le_trans (card_le_card fun ⟨a, b⟩ e => ?_) (card_touch_le univ Thᶜ)
      refine mem_touch.2 ⟨mem_univ _, ?_⟩
      rw [hTh]; simp only [mem_union]
      rcases mem_union.1 e with e | e
      · rw [← hJX, mem_touch] at e; tauto
      · have := (mem_touch.1 (hS1 e)).2
        simp only [mem_union] at this; tauto
    have p1 : (1 : ℝ) ≤ 1 + δ := by linarith
    have p2 : (1 : ℝ) ≤ 1 + 4 ^ (K * K) * δ := by
      have : (0 : ℝ) ≤ 4 ^ (K * K) * δ := by positivity
      linarith
    have d1 : ‖z‖ ^ (J.card + S.card) ≤ (1 + δ) ^ E := (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ p1 c3)
    have d2 : (1 + δ) ^ ((X ∪ Δ).card * (X ∪ Δ).card) ≤ (1 + δ) ^ E := pow_le_pow_right₀ p1 c1
    have d3 : (1 + 4 ^ (K * K) * δ) ^ (P1 J t Xᶜ).card ≤ (1 + 4 ^ (K * K) * δ) ^ E := pow_le_pow_right₀ p2 c2
    calc _ = (‖z‖ ^ (J.card + S.card) * (1 + δ) ^ ((X ∪ Δ).card * (X ∪ Δ).card) * (1 + 4 ^ (K * K) * δ) ^ (P1 J t Xᶜ).card) *
          ‖1 + z‖ ^ (Fm X D Y t J).card := by rw [pow_add]; ring
      _ ≤ ((1 + δ) ^ E * (1 + δ) ^ E * (1 + 4 ^ (K * K) * δ) ^ E) * ‖1 + z‖ ^ (Fm X D Y t J).card := by gcongr
      _ = ((1 + δ) ^ 2 * (1 + 4 ^ (K * K) * δ)) ^ E * ‖1 + z‖ ^ (Fm X D Y t J).card := by rw [mul_pow, ← pow_mul, ← pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hΛ _) (by positivity)
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul h1 ?_ (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_
  rw [mul_sum, mul_sum]
  exact sum_le_sum hb

theorem glueK {d k0 K : ℕ} {X D Y0 Y Δ : Finset V} {t : V → ℤ} {J S1 S2 : Finset (V × V)} (hΔ : Δ ⊆ Y) (hJ : J ∈ Js d k0 X Y0 t)
    (h1 : S1 ∈ SsK K d X D Y Δ t J) (h2 : S2 ⊆ Fm X D Y t J) : AdmK d k0 K X D Y0 Y Δ t (J ∪ (S1 ∪ S2)) ∧
      touch (J ∪ (S1 ∪ S2)) X = J ∧ touch ((J ∪ (S1 ∪ S2)) \ J) (Y ∪ D) = S1 ∧ Disjoint S1 S2 ∧ Disjoint J (S1 ∪ S2) := by
  obtain ⟨⟨hJD, hJX⟩, h0, hY⟩ := (mem_filter.1 hJ).2
  obtain ⟨h1', hpoor⟩ := mem_filter.1 h1
  obtain ⟨h3, h4⟩ := mem_filter.1 h1'
  have h3 := mem_powerset.1 h3
  have hF : S1 ∪ S2 ⊆ Fr J t Xᶜ := union_subset (h3.trans (touch_sub _ _)) (h2.trans sdiff_subset)
  have hE : S1 ∪ S2 ⊆ Es t Xᶜ := hF.trans (filter_subset _ _)
  have hT : ∀ u v, (u, v) ∈ J → u ∈ Xᶜ → v ∉ Xᶜ := fun u v e hu hv => by
    rw [← hJX, mem_touch] at e; rw [mem_compl] at hu hv; tauto
  have hN := psiJ_noConf hJX h0
  have hX : touch (J ∪ (S1 ∪ S2)) X = J := by have := touch_union hT hE; rwa [compl_compl] at this
  have hd : Disjoint J (S1 ∪ S2) := disjoint_left.2 fun ⟨a, b⟩ g1 g2 => by
    have := (mem_Es.1 (hE g2)).1; exact hT a b g1 this.1 this.2
  have hS : touch (S1 ∪ S2) (Y ∪ D) = S1 := by
    ext ⟨a, b⟩
    rw [mem_touch, mem_union]
    constructor
    · rintro ⟨g | g, g'⟩
      · exact g
      · exact absurd (mem_touch.2 ⟨(mem_sdiff.1 (h2 g)).1, g'⟩) (mem_sdiff.1 (h2 g)).2
    · exact fun g => ⟨Or.inl g, (mem_touch.1 (h3 g)).2⟩
  have hnb : ∀ u ∈ Y ∪ D, nb (J ∪ (S1 ∪ S2)) u = nb (J ∪ S1) u := fun u hu => by rw [nb_union_touch hu, hS]
  refine ⟨⟨(cube hJD hT hN hE).2 hF, fun u v e hu hv => ?_, by rwa [hX], by rwa [hX], fun u hu => ?_, fun u hu => ?_, ?_⟩, hX, ?_, ?_, hd⟩
  · rcases mem_union.1 e with e | e
    · exact absurd (mem_compl.2 hv) (hT u v e (mem_compl.2 hu))
    · exact (mem_Es.1 (hE e)).2
  · rw [hnb u (mem_union_right _ hu)]; exact h4.1 u hu
  · rw [hnb u (mem_union_left _ hu)]; exact h4.2 u hu
  · have g1 : inn (J ∪ (S1 ∪ S2)) Xᶜ = S1 ∪ S2 := by
      ext ⟨a, b⟩
      rw [mem_inn, mem_union]
      constructor
      · rintro ⟨g | g, g1, g2⟩
        · exact absurd g2 (hT a b g g1)
        · exact g
      · exact fun g => ⟨Or.inr g, (mem_Es.1 (hE g)).1⟩
    have g2 : ∀ x ∈ Δ, nb (S1 ∪ S2) x = nb S1 x := fun x hx => by
      have k := nb_touch (H := S1 ∪ S2) (X := Y ∪ D) (u := x) (mem_union_left _ (hΔ hx))
      rw [hS] at k; exact k.symm
    rw [g1]
    intro x hx
    obtain ⟨y, hy, k1, k2, k3⟩ := hpoor x hx
    exact ⟨y, hy, k1, k2, by rw [g2 x hx, g2 y hy]; exact k3⟩
  · rw [union_sdiff_cancel_left hd, hS]
  · exact disjoint_left.2 fun e g1 g2 => (mem_sdiff.1 (h2 g2)).2 (h3 g1)

theorem cubes_leK {d k0 K : ℕ} {X D Y0 Y Δ : Finset V} {t : V → ℤ} (hΔ : Δ ⊆ Y) :
    ∑ J ∈ Js d k0 X Y0 t, ∑ _S ∈ SsK K d X D Y Δ t J, (2 : ℝ) ^ (Fm X D Y t J).card ≤
      ((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).card : ℝ) := by
  have h1 : ((Js d k0 X Y0 t).sigma fun J => SsK K d X D Y Δ t J ×ˢ (Fm X D Y t J).powerset).card ≤
      (univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).card := by
    refine card_le_card_of_injOn (fun p => p.1 ∪ (p.2.1 ∪ p.2.2)) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_product.1 g2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (glueK hΔ g1 g3 (mem_powerset.1 g4)).1⟩)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_product.1 g2
      obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hp')
      obtain ⟨g3', g4'⟩ := mem_product.1 g2'
      obtain ⟨-, a1, a2, a3, a4⟩ := glueK hΔ g1 g3 (mem_powerset.1 g4)
      obtain ⟨-, b1, b2, b3, b4⟩ := glueK hΔ g1' g3' (mem_powerset.1 g4')
      obtain ⟨J, S1, S2⟩ := p
      obtain ⟨J', S1', S2'⟩ := p'
      simp only at a1 a2 a3 a4 b1 b2 b3 b4 e
      have c1 : J = J' := by rw [← a1, ← b1, e]
      subst c1
      have c2 : S1 = S1' := by rw [← a2, ← b2, e]
      subst c2
      have c3 : S1 ∪ S2 = S1 ∪ S2' := by
        rw [← union_sdiff_cancel_left a4, ← union_sdiff_cancel_left b4, e]
      have c4 : S2 = S2' := by rw [← union_sdiff_cancel_left a3, ← union_sdiff_cancel_left b3, c3]
      rw [c4]
  rw [card_sigma] at h1
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 h1)
  push_cast
  refine sum_congr rfl fun J _ => ?_
  rw [card_product, card_powerset, sum_const, nsmul_eq_mul]; push_cast; rfl

theorem exposed_countK {d k0 K : ℕ} {X D Y0 Y Δ Th : Finset V} {t : V → ℤ} (hΔ : Δ ⊆ Y) (hTh : Thᶜ = X ∪ (Y ∪ D)) :
    ∑ J ∈ Js d k0 X Y0 t, ∑ _S ∈ SsK K d X D Y Δ t J, (1 : ℝ) ≤ 2 ^ (2 * Thᶜ.card * Fintype.card V) := by
  have h1 : ((Js d k0 X Y0 t).sigma fun J => SsK K d X D Y Δ t J).card ≤ (touch univ Thᶜ).powerset.card := by
    refine card_le_card_of_injOn (fun p => p.1 ∪ p.2) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      refine mem_coe.2 (mem_powerset.2 fun ⟨a, b⟩ e => mem_touch.2 ⟨mem_univ _, ?_⟩)
      rw [hTh]; simp only [mem_union]
      rcases mem_union.1 e with e | e
      · have hJX := (mem_filter.1 g1).2.1.2
        rw [← hJX, mem_touch] at e; tauto
      · have := (mem_touch.1 (mem_powerset.1 (mem_filter.1 (mem_filter.1 g2).1).1 e)).2
        simp only [mem_union] at this; tauto
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hp')
      obtain ⟨-, a1, a2, -, -⟩ := glueK hΔ g1 g2 (empty_subset _)
      obtain ⟨-, b1, b2, -, -⟩ := glueK hΔ g1' g2' (empty_subset _)
      rw [union_empty] at a1 a2 b1 b2
      obtain ⟨J, S⟩ := p
      obtain ⟨J', S'⟩ := p'
      simp only at a1 a2 b1 b2 e
      have c1 : J = J' := by rw [← a1, ← b1, e]
      subst c1
      have c2 : S = S' := by rw [← a2, ← b2, e]
      rw [c2]
  rw [card_sigma, card_powerset] at h1
  have h2 := h1.trans (Nat.pow_le_pow_right (by norm_num) (card_touch_le univ Thᶜ))
  refine le_trans (le_of_eq ?_) (show ((∑ J ∈ Js d k0 X Y0 t, (SsK K d X D Y Δ t J).card : ℕ) : ℝ) ≤ _ by exact_mod_cast h2)
  push_cast
  exact sum_congr rfl fun J _ => by rw [sum_const, nsmul_eq_mul, mul_one]

/-- The sum of the terms of one block against the number of admissible diagrams. -/
theorem blockK {d k0 K : ℕ} {X D Y0 Y Δ Th : Finset V} {t : V → ℤ} (hΔ : Δ ⊆ Y) {a : Finset (V × V) → ℝ} (hTh : Thᶜ = X ∪ (Y ∪ D)) {z : ℂ} {Λ ω : ℝ}
    (hΛ : 1 ≤ Λ) (ha : ∀ J ∈ Js d k0 X Y0 t, a J ≤ 2 ^ X.card * Λ ^ (2 * Thᶜ.card * Fintype.card V) *
      ∑ _S ∈ SsK K d X D Y Δ t J, ‖1 + z‖ ^ (Fm X D Y t J).card)
    (hq : 1 ≤ ‖1 + z‖) (hω : 1 ≤ ω) (hωq : 2 ≤ ω * ‖1 + z‖) (N : ℕ) :
    ∑ J ∈ Js d k0 X Y0 t, a J ≤ 2 ^ X.card * Λ ^ (2 * Thᶜ.card * Fintype.card V) *
      ((‖1 + z‖ / 2) ^ (Es t Th).card * ω ^ N * ((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).card : ℝ) +
        ‖1 + z‖ ^ (Es t Th).card * (1 / ‖1 + z‖) ^ N * 2 ^ (2 * Thᶜ.card * Fintype.card V)) := by
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hqd] at hq hωq ⊢
  have hq0 : 0 < q := by linarith
  refine (sum_le_sum ha).trans ?_
  rw [← mul_sum, ← hqd]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∀ J ∈ Js d k0 X Y0 t, ∑ _S ∈ SsK K d X D Y Δ t J, q ^ (Fm X D Y t J).card ≤
      (q / 2) ^ (Es t Th).card * ω ^ N * (∑ _S ∈ SsK K d X D Y Δ t J, (2 : ℝ) ^ (Fm X D Y t J).card) +
        q ^ (Es t Th).card * (1 / q) ^ N * ∑ _S ∈ SsK K d X D Y Δ t J, (1 : ℝ) := by
    intro J _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    rw [mul_one]; exact weight_conv hq hω hωq (card_le_card (Fm_sub hTh)) N
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (cubes_leK hΔ) (by positivity))
    (mul_le_mul_of_nonneg_left (exposed_countK hΔ hTh) (by positivity))

theorem adm_countK {d k0 K : ℕ} {X D Y0 Y Δ Th : Finset V} {t : V → ℤ}
    (hTh : Thᶜ = X ∪ (Y ∪ D)) : ((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).card : ℝ) ≤
      2 ^ (Es t Th).card * 2 ^ (2 * Thᶜ.card * Fintype.card V) := by
  have hThX : ∀ {v}, v ∈ Th → v ∉ X := fun {v} hv hx => by
    have : v ∈ Thᶜ := by rw [hTh]; exact mem_union_left _ hx
    exact mem_compl.1 this hv
  have hmap : ∀ H ∈ univ.filter (fun H => AdmK d k0 K X D Y0 Y Δ t H), inn H Th ∈ (Es t Th).powerset := fun H hH =>
    mem_powerset.2 fun ⟨a, b⟩ e => by
      obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
      exact mem_Es.2 ⟨⟨e2, e3⟩, (mem_filter.1 hH).2.std a b e1 (hThX e2) (hThX e3)⟩
  have h2 : (univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).card =
      ∑ S ∈ (Es t Th).powerset, ((univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).filter fun H => inn H Th = S).card :=
    card_eq_sum_card_fiberwise hmap
  have h3 : (univ.filter fun H => AdmK d k0 K X D Y0 Y Δ t H).card ≤ ∑ _S ∈ (Es t Th).powerset, 2 ^ (2 * Thᶜ.card * Fintype.card V) := by
    rw [h2]
    exact sum_le_sum fun S _ => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (trivial_count Th S)
  rw [sum_const, card_powerset, smul_eq_mul] at h3
  exact_mod_cast h3


end
end QGCW
#print axioms QGCW.termK_norm
#print axioms QGCW.blockK
#print axioms QGCW.adm_countK
