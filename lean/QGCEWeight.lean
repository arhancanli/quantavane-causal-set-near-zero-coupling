import QGCEBlk
import QGCEFac
import QGCEExp
import QGCERow
import QGCDWeight
import QGCKWeight

/-! # The weights: terms `(X, t, J, Δ, D)` for arbitrary phases against the number of admissible diagrams

The modulus of a cube with `f` free pairs is at most `2^f` and at most `q^f gG^(2|X|n)` (Lemma G). Cubes are split into diagrams without
and with holes as in `QGCDWeight` (`weight_splitB`). -/

namespace QGCE
open Finset QGCW QGCD
open scoped Classical
noncomputable section
section gen
variable {V : Type*} [Fintype V] [DecidableEq V] {w : ℕ → ℂ}

theorem AS_normW (hw : Wt 4 2 w) {d : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (hq : 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖) {X Y Δ D : Finset V} {t : V → ℤ}
    {J : Finset (V × V)} (hC : Cub J ∅ t Xᶜ) (hΔ : Δ ⊆ Y) {B : ℝ} (hB : gG ^ (P1 J t Xᶜ).card ≤ B) :
    ‖AS w d z X t J Y Δ D‖ ≤ ∑ S ∈ SsK 4 d X D Y Δ t J, 2 ^ Δ.card * min (2 ^ (Fm X D Y t J).card) (‖1 + z‖ ^ (Fm X D Y t J).card * B) := by
  have hb0 : 0 ≤ 2 ^ Δ.card * min (2 ^ (Fm X D Y t J).card) (‖1 + z‖ ^ (Fm X D Y t J).card * B) :=
    mul_nonneg (by positivity) (le_min (by positivity) (mul_nonneg (by positivity) ((pow_nonneg gG_pos.le _).trans hB)))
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
  rw [← hF2] at hb0
  rw [sum_filter, sum_filter, ← hF1, ← hF2]
  refine (norm_sum_le _ _).trans (sum_le_sum fun C hCm => ?_)
  have hCF := mem_powerset.1 hCm
  by_cases hl : LowC d J Y D C
  swap
  · rw [if_neg hl, if_neg hl, norm_zero]
  rw [if_pos hl, if_pos hl]
  by_cases h1 : hD w J t Xᶜ Δ C = 0
  · rw [h1, mul_zero, zero_mul, norm_zero]; split_ifs <;> first | exact hb0 | exact le_rfl
  have hCC := hC.of (hCF.trans hs1)
  rw [if_pos (hD_poor hw hCC h1).1, norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul]
  have h2 := hD_normU hw J t Xᶜ Δ C
  have h5 : ‖∑ S ∈ F2.powerset, z ^ S.card * ∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ (C ∪ S)) p‖ ≤ 2 ^ F2.card := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun S _ => ?_).trans (le_of_eq ?_))
    · rw [norm_mul, norm_pow, hz, one_pow, one_mul, norm_prod, prod_eq_one fun p _ => Fac_norm hw _ p]
    · rw [card_powerset, nsmul_eq_mul, mul_one]; push_cast; rfl
  have h3 := (lemmaG hz hq (P1 J t Xᶜ) F2 (fun p S => Fac w (J ∪ (C ∪ S)) p) fun p hp =>
    BlkU.shift (f := fun S => Fac w (J ∪ S) p) (hCF.trans hs1) hs2 ⟨P1_blk two_pos.le hw hC hp, fun S _ => (Fac_norm hw _ p).le⟩).trans
      (mul_le_mul_of_nonneg_left hB (by positivity))
  exact mul_le_mul h2 (le_min h5 h3) (norm_nonneg _) (by positivity)

theorem weight_splitB {q a b B x : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) {f E : ℕ} (hf : f ≤ E) (N : ℕ)
    (hab : a + b = 2 ^ f) (h1 : x ≤ 2 ^ f) (h2 : x ≤ q ^ f * B) :
    x ≤ B * ((q / 2) ^ E * (2 / q) ^ N * a + q ^ E * (1 / q) ^ N) + b := by
  have hq0 : 0 < q := by linarith
  have e0 : q ^ f = (q / 2) ^ f * (a + b) := by rw [hab, ← mul_pow]; congr 1; ring
  obtain ⟨l, hl⟩ : ∃ l, l = (q / 2) ^ E * (2 / q) ^ N := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have p1 : (0 : ℝ) ≤ q ^ E * (1 / q) ^ N := by positivity
  rw [← hl]
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hf
  rcases le_total g N with h | h
  · have k1 : (q / 2) ^ f ≤ l := by
      have h2 : (q / 2) ^ g * (2 / q) ^ g = 1 := by
        rw [← mul_pow, show q / 2 * (2 / q) = 1 by field_simp, one_pow]
      have h3 : (2 / q) ^ g ≤ (2 / q) ^ N := pow_le_pow_right₀ (by rw [le_div_iff₀ hq0]; linarith) h
      calc (q / 2) ^ f = (q / 2) ^ f * ((q / 2) ^ g * (2 / q) ^ g) := by rw [h2, mul_one]
        _ ≤ (q / 2) ^ f * ((q / 2) ^ g * (2 / q) ^ N) := by gcongr
        _ = _ := by rw [hl, pow_add]; ring
    have k2 : x ≤ B * l * (a + b) := by
      refine h2.trans (le_trans (le_of_eq (show q ^ f * B = B * (q / 2) ^ f * (a + b) by rw [e0]; ring)) ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 hB) (add_nonneg ha hb)
    have k3 : 0 ≤ B * (q ^ (f + g) * (1 / q) ^ N) := mul_nonneg hB p1
    rw [mul_add B, ← mul_assoc B]
    rcases le_total (B * l) 1 with g1 | g1
    · have := mul_le_mul_of_nonneg_right g1 hb
      rw [mul_add] at k2; linarith
    · have := mul_le_mul_of_nonneg_right g1 ha
      rw [← hab] at h1; linarith
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    have k1 : q ^ f ≤ q ^ (f + (N + r)) * (1 / q) ^ N := by
      have h2 : q ^ (f + (N + r)) * (1 / q) ^ N = q ^ (f + r) * (q * (1 / q)) ^ N := by
        rw [mul_pow, pow_add, pow_add, pow_add]; ring
      rw [h2, mul_one_div_cancel hq0.ne', one_pow, mul_one]
      exact pow_le_pow_right₀ hq (by omega)
    have k2 := mul_le_mul_of_nonneg_left k1 hB
    have k3 : 0 ≤ B * (l * a) := mul_nonneg hB (mul_nonneg hl0 ha)
    rw [mul_add]; linarith

end gen

variable {n : ℕ} {w : ℕ → ℂ}

theorem glueW {d k0 : ℕ} {X D Y0 Δ : Finset (Fin n)} {t : Fin n → ℤ} {J S1 S2 : Finset (Fin n × Fin n)} (hJ : J ∈ JsD d k0 X Y0 t)
    (h1 : S1 ∈ SsK 4 d X D (Y0 ∪ Δ) Δ t J) (h2 : S2 ⊆ Fm X D (Y0 ∪ Δ) t J) : AdmW d k0 X D Y0 Δ t (J ∪ (S1 ∪ S2)) ∧
      touch (J ∪ (S1 ∪ S2)) X = J ∧ touch ((J ∪ (S1 ∪ S2)) \ J) ((Y0 ∪ Δ) ∪ D) = S1 ∧ Disjoint S1 S2 ∧ Disjoint J (S1 ∪ S2) := by
  obtain ⟨⟨hJD, hJX⟩, h0, hY⟩ := (mem_filter.1 hJ).2
  obtain ⟨h1', hpoor⟩ := mem_filter.1 h1
  obtain ⟨h3, h4⟩ := mem_filter.1 h1'
  have h3 := mem_powerset.1 h3
  have hF : S1 ∪ S2 ⊆ Fr J t Xᶜ := union_subset (h3.trans (touch_sub _ _)) (h2.trans sdiff_subset)
  have hE : S1 ∪ S2 ⊆ Es t Xᶜ := hF.trans Fr_sub
  have hT : ∀ u v, (u, v) ∈ J → u ∈ Xᶜ → v ∉ Xᶜ := fun u v e hu hv => by
    rw [← hJX, mem_touch] at e; rw [mem_compl] at hu hv; tauto
  have hN := psiJ_noConf hJX h0
  have hX : touch (J ∪ (S1 ∪ S2)) X = J := by have := touch_union hT hE; rwa [compl_compl] at this
  have hd : Disjoint J (S1 ∪ S2) := disjoint_left.2 fun ⟨a, b⟩ g1 g2 => by
    have := (mem_Es.1 (hE g2)).1; exact hT a b g1 this.1 this.2
  have hS : touch (S1 ∪ S2) ((Y0 ∪ Δ) ∪ D) = S1 := by
    ext ⟨a, b⟩
    rw [mem_touch, mem_union]
    constructor
    · rintro ⟨g | g, g'⟩
      · exact g
      · exact absurd (mem_touch.2 ⟨(mem_sdiff.1 (h2 g)).1, g'⟩) (mem_sdiff.1 (h2 g)).2
    · exact fun g => ⟨Or.inl g, (mem_touch.1 (h3 g)).2⟩
  have hnb : ∀ u ∈ (Y0 ∪ Δ) ∪ D, nb (J ∪ (S1 ∪ S2)) u = nb (J ∪ S1) u := fun u hu => by rw [nb_union_touch hu, hS]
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
      have k := nb_touch (H := S1 ∪ S2) (X := (Y0 ∪ Δ) ∪ D) (u := x) (mem_union_left _ (subset_union_right hx))
      rw [hS] at k; exact k.symm
    rw [g1]
    intro x hx
    obtain ⟨y, hy, k1, k2, k3⟩ := hpoor x hx
    exact ⟨y, hy, k1, k2, by rw [g2 x hx, g2 y hy]; exact k3⟩
  · rw [union_sdiff_cancel_left hd, hS]
  · exact disjoint_left.2 fun e g1 g2 => (mem_sdiff.1 (h2 g2)).2 (h3 g1)

theorem glue_injW {d k0 : ℕ} {X D Y0 Δ : Finset (Fin n)} {t : Fin n → ℤ} {J S1 S2 J' S1' S2' : Finset (Fin n × Fin n)}
    (hJ : J ∈ JsD d k0 X Y0 t) (h1 : S1 ∈ SsK 4 d X D (Y0 ∪ Δ) Δ t J) (h2 : S2 ⊆ Fm X D (Y0 ∪ Δ) t J) (hJ' : J' ∈ JsD d k0 X Y0 t)
    (h1' : S1' ∈ SsK 4 d X D (Y0 ∪ Δ) Δ t J') (h2' : S2' ⊆ Fm X D (Y0 ∪ Δ) t J') (e : J ∪ (S1 ∪ S2) = J' ∪ (S1' ∪ S2')) :
    J = J' ∧ S1 = S1' ∧ S2 = S2' := by
  obtain ⟨-, a1, a2, a3, a4⟩ := glueW hJ h1 h2
  obtain ⟨-, b1, b2, b3, b4⟩ := glueW hJ' h1' h2'
  have c1 : J = J' := by rw [← a1, ← b1, e]
  subst c1
  have c2 : S1 = S1' := by rw [← a2, ← b2, e]
  subst c2
  have c3 : S1 ∪ S2 = S1 ∪ S2' := by rw [← union_sdiff_cancel_left a4, ← union_sdiff_cancel_left b4, e]
  exact ⟨rfl, rfl, by rw [← union_sdiff_cancel_left a3, ← union_sdiff_cancel_left b3, c3]⟩

/-- The points with property `P` of the cubes over the exposed parts are different admissible diagrams. -/
theorem cubes_subW (d k0 : ℕ) (X D Y0 Δ : Finset (Fin n)) (t : Fin n → ℤ) (P : Finset (Fin n × Fin n) → Prop)
    [DecidablePred P] :
    ∑ J ∈ JsD d k0 X Y0 t, ∑ S1 ∈ SsK 4 d X D (Y0 ∪ Δ) Δ t J, (((Fm X D (Y0 ∪ Δ) t J).powerset.filter fun S2 => P (J ∪ (S1 ∪ S2))).card : ℝ) ≤
      ((univ.filter fun H => AdmW d k0 X D Y0 Δ t H ∧ P H).card : ℝ) := by
  have h1 : ((JsD d k0 X Y0 t).sigma fun J => (SsK 4 d X D (Y0 ∪ Δ) Δ t J).sigma fun S1 =>
      (Fm X D (Y0 ∪ Δ) t J).powerset.filter fun S2 => P (J ∪ (S1 ∪ S2))).card ≤ (univ.filter fun H => AdmW d k0 X D Y0 Δ t H ∧ P H).card := by
    refine card_le_card_of_injOn (fun p => p.1 ∪ (p.2.1 ∪ p.2.2)) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_sigma.1 g2
      obtain ⟨g5, g6⟩ := mem_filter.1 g4
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (glueW g1 g3 (mem_powerset.1 g5)).1, g6⟩)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_sigma.1 g2
      obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hp')
      obtain ⟨g3', g4'⟩ := mem_sigma.1 g2'
      obtain ⟨J, S1, S2⟩ := p
      obtain ⟨J', S1', S2'⟩ := p'
      obtain ⟨rfl, rfl, rfl⟩ := glue_injW g1 g3 (mem_powerset.1 (mem_filter.1 g4).1) g1' g3' (mem_powerset.1 (mem_filter.1 g4').1) e
      rfl
  simp only [card_sigma] at h1
  exact_mod_cast h1

theorem exposed_countW {d k0 : ℕ} {X D Y0 Δ Th : Finset (Fin n)} {t : Fin n → ℤ} (hTh : Thᶜ = X ∪ ((Y0 ∪ Δ) ∪ D)) :
    ∑ J ∈ JsD d k0 X Y0 t, ∑ _S ∈ SsK 4 d X D (Y0 ∪ Δ) Δ t J, (1 : ℝ) ≤ 2 ^ (2 * Thᶜ.card * n) := by
  have h1 : ((JsD d k0 X Y0 t).sigma fun J => SsK 4 d X D (Y0 ∪ Δ) Δ t J).card ≤ (touch univ Thᶜ).powerset.card := by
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
      obtain ⟨J, S⟩ := p
      obtain ⟨J', S'⟩ := p'
      obtain ⟨rfl, rfl, -⟩ := glue_injW g1 g2 (empty_subset _) g1' g2' (empty_subset _) (by
        rw [union_empty, union_empty]; exact e)
      rfl
  rw [card_sigma, card_powerset] at h1
  have h2 := h1.trans (Nat.pow_le_pow_right (by norm_num) (card_touch_le univ Thᶜ))
  rw [Fintype.card_fin] at h2
  refine le_trans (le_of_eq ?_) (show ((∑ J ∈ JsD d k0 X Y0 t, (SsK 4 d X D (Y0 ∪ Δ) Δ t J).card : ℕ) : ℝ) ≤ _ by exact_mod_cast h2)
  push_cast
  exact sum_congr rfl fun J _ => by rw [sum_const, nsmul_eq_mul, mul_one]

theorem termQ_norm (hw : Wt 4 2 w) {d k0 : ℕ} {X D Y0 Δ : Finset (Fin n)} {t : Fin n → ℤ} {J : Finset (Fin n × Fin n)}
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) {z : ℂ} (hz : ‖z‖ = 1) (hq : 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖) (hJ : J ∈ JsD d k0 X Y0 t) :
    ‖termQ w d k0 z X t J Δ D‖ ≤ 2 ^ X.card * ∑ _S ∈ SsK 4 d X D (Y0 ∪ Δ) Δ t J,
      2 ^ Δ.card * min (2 ^ (Fm X D (Y0 ∪ Δ) t J).card) (‖1 + z‖ ^ (Fm X D (Y0 ∪ Δ) t J).card * gG ^ (2 * X.card * n)) := by
  obtain ⟨⟨hJD, hJX⟩, hne, hYq⟩ := (mem_filter.1 hJ).2
  have hC := cub_of hr hJD hJX hne
  have c2 : (P1 J t Xᶜ).card ≤ 2 * X.card * n := by
    have k1 : P1 J t Xᶜ ⊆ touch univ X := fun ⟨a, b⟩ hp => by
      have := (mem_filter.1 hp).2.2
      rw [mem_compl, mem_compl] at this
      exact mem_touch.2 ⟨mem_univ _, by tauto⟩
    have k2 := (card_le_card k1).trans (card_touch_le univ X)
    rwa [Fintype.card_fin] at k2
  have hA := AS_normW (d := d) (D := D) hw hz hq hC (show Δ ⊆ Y0 ∪ Δ from subset_union_right) (pow_le_pow_right₀ gG_one c2)
  have h1 : ‖(psiJ d k0 X t J : ℂ)‖ ≤ 2 ^ X.card := by
    rw [Complex.norm_intCast]; exact_mod_cast alt_abs _ _
  have h2 : ‖termQ w d k0 z X t J Δ D‖ = ‖(psiJ d k0 X t J : ℂ)‖ * ‖AS w d z X t J (Y0 ∪ Δ) Δ D‖ := by
    unfold termQ
    rw [hYq]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hz, norm_prod, Fac_norm hw, prod_const_one, mul_one]
  rw [h2]
  exact mul_le_mul h1 hA (norm_nonneg _) (by positivity)

set_option maxHeartbeats 1000000 in
/-- **The terms of one block.** -/
theorem blockW (hw : Wt 4 2 w) {d k0 : ℕ} {X D Y0 Δ Th : Finset (Fin n)} {t : Fin n → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3)
    (hTh : Thᶜ = X ∪ ((Y0 ∪ Δ) ∪ D)) {z : ℂ} (hz : ‖z‖ = 1) (hq3 : 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖) (N : ℕ) :
    ∑ J ∈ JsD d k0 X Y0 t, ‖termQ w d k0 z X t J Δ D‖ ≤ 2 ^ X.card * (2 ^ Δ.card *
      (gG ^ (2 * X.card * n) * ((‖1 + z‖ / 2) ^ (Es t Th).card * (2 / ‖1 + z‖) ^ N *
        ((univ.filter fun H => AdmW d k0 X D Y0 Δ t H ∧ NF H).card : ℝ) + ‖1 + z‖ ^ (Es t Th).card * (1 / ‖1 + z‖) ^ N * 2 ^ (2 * Thᶜ.card * n)) +
          (((diags n).filter fun H => ¬ NF H).card : ℝ))) := by
  have hq2 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hz]; norm_num)
  have hq : 1 ≤ ‖1 + z‖ := le_trans (by norm_num) hq3
  refine (sum_le_sum fun J hJ => termQ_norm (D := D) (Δ := Δ) hw hr hz hq3 hJ).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hqd] at hq hq2 ⊢
  have hq0 : 0 < q := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = gG ^ (2 * X.card * n) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact pow_nonneg gG_pos.le _
  rw [← hB]
  obtain ⟨l, hl⟩ : ∃ l, l = (q / 2) ^ (Es t Th).card * (2 / q) ^ N := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = q ^ (Es t Th).card * (1 / q) ^ N := ⟨_, rfl⟩
  rw [← hl, ← hv]
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have h1 : ∀ J ∈ JsD d k0 X Y0 t, ∀ S1 ∈ SsK 4 d X D (Y0 ∪ Δ) Δ t J,
      2 ^ Δ.card * min (2 ^ (Fm X D (Y0 ∪ Δ) t J).card) (q ^ (Fm X D (Y0 ∪ Δ) t J).card * B) ≤ 2 ^ Δ.card * (B * (l *
        (((Fm X D (Y0 ∪ Δ) t J).powerset.filter fun S2 => NF (J ∪ (S1 ∪ S2))).card : ℝ) + v * 1) +
        (((Fm X D (Y0 ∪ Δ) t J).powerset.filter fun S2 => ¬ NF (J ∪ (S1 ∪ S2))).card : ℝ)) := by
    intro J _ S1 _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_one, hl, hv]
    refine weight_splitB hq hq2 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB0 (card_le_card (Fm_sub hTh)) N ?_ (min_le_left _ _) (min_le_right _ _)
    have h := sum_filter_add_sum_filter_not (Fm X D (Y0 ∪ Δ) t J).powerset (fun S2 => NF (J ∪ (S1 ∪ S2))) fun _ => (1 : ℝ)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  refine (sum_le_sum fun J hJ => sum_le_sum (h1 J hJ)).trans ?_
  have c1 := cubes_subW d k0 X D Y0 Δ t NF
  have c2 := (cubes_subW d k0 X D Y0 Δ t fun H => ¬ NF H).trans (Nat.cast_le.2 (card_le_card
    (show (univ.filter fun H => AdmW d k0 X D Y0 Δ t H ∧ ¬ NF H) ⊆ (diags n).filter fun H => ¬ NF H from fun H hH => by
      obtain ⟨-, g1, g2⟩ := mem_filter.1 hH
      exact mem_filter.2 ⟨mem_diags.2 g1.diag, g2⟩)))
  have c3 := exposed_countW (d := d) (k0 := k0) (t := t) hTh
  simp only [← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left c1 hl0)
    (mul_le_mul_of_nonneg_left c3 hv0)) hB0) c2) (by positivity)

/-- The terms of one block, absolute values only. -/
theorem low_blockW (hw : Wt 4 2 w) {d k0 : ℕ} (X D Y0 Δ : Finset (Fin n)) {t : Fin n → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3)
    {z : ℂ} (hz : ‖z‖ = 1) (hq3 : 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖) :
    ∑ J ∈ JsD d k0 X Y0 t, ‖termQ w d k0 z X t J Δ D‖ ≤ 2 ^ n * (2 ^ n *
      (((univ.filter fun H => AdmW d k0 X D Y0 Δ t H ∧ NF H).card : ℝ) + (((diags n).filter fun H => ¬ NF H).card : ℝ))) := by
  have hXn : ∀ X : Finset (Fin n), (2 : ℝ) ^ X.card ≤ 2 ^ n := fun X => pow_le_pow_right₀ one_le_two (by simpa using card_le_univ X)
  refine (sum_le_sum fun J hJ => termQ_norm (D := D) (Δ := Δ) hw hr hz hq3 hJ).trans ?_
  rw [← mul_sum]
  have m0 : ∀ m : ℕ, 0 ≤ min ((2 : ℝ) ^ m) (‖1 + z‖ ^ m * gG ^ (2 * X.card * n)) := fun m =>
    le_min (by positivity) (mul_nonneg (by positivity) (pow_nonneg gG_pos.le _))
  refine mul_le_mul (hXn X) ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (m0 _)) (by positivity)
  simp only [← mul_sum]
  refine mul_le_mul (hXn Δ) ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => m0 _) (by positivity)
  refine (sum_le_sum fun J _ => sum_le_sum fun S1 _ => ?_).trans ((cubes_subW d k0 X D Y0 Δ t fun _ => True).trans ?_)
  · refine (min_le_left _ _).trans (le_of_eq ?_)
    rw [filter_true_of_mem fun _ _ => trivial, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  · have : (univ.filter fun H => AdmW d k0 X D Y0 Δ t H ∧ True) ⊆ (univ.filter fun H => AdmW d k0 X D Y0 Δ t H ∧ NF H) ∪
        (diags n).filter fun H => ¬ NF H := fun H hH => by
      have h1 := (mem_filter.1 hH).2.1
      by_cases h2 : NF H
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_diags.2 h1.diag, h2⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)

end
end QGCE
#print axioms QGCE.blockW
#print axioms QGCE.low_blockW
