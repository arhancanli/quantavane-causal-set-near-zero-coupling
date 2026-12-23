import QGCUInv
import QGCEWeight

/-! # Isomorphism classes, step 5: terms and weights with the indicator of the invariant diagrams

`E`: all exposed elements outside `X`; it contains `Y ∪ Δ ∪ D` and the moved points outside `X`. The indicator `Inv α` depends only on the
edges at `X ∪ E`, so the sum over the free pairs outside `X ∪ E` is a sum over a complete cube. -/

namespace QGCU
open Finset QGCW QGCD QGCE
open scoped Classical
noncomputable section
section gen
variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} {δ : ℝ} {w : ℕ → ℂ}

/-- `termQ` with the indicator of a set `P` of diagrams. -/
def termP (P : Finset (V × V) → Prop) (w : ℕ → ℂ) (d k0 : ℕ) (z : ℂ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) (Δ D : Finset V) : ℂ :=
  (psiJ d k0 X t J : ℂ) * (z ^ J.card * ∏ p ∈ P0 J t Xᶜ, Fac w J p) * ((-1) ^ D.card *
    ∑ S ∈ (Fr J t Xᶜ).powerset.filter (LowC d J (Yq d k0 X t J ∪ Δ) D), if P (J ∪ S) then z ^ S.card * ((∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ S) p) * hD w J t Xᶜ Δ S) else 0)

theorem sum_omRP (P : Finset (V × V) → Prop) (hw : Wt K δ w) (d k0 : ℕ) (z : ℂ) {X : Finset V} {t : V → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) :
    ∑ H ∈ univ.filter (fun H : Finset (V × V) => IsDiag H), (psi d k0 X t H : ℂ) * (if P H then z ^ H.card * omR w (touch H X) t Xᶜ H else 0) =
    ∑ J ∈ univ.filter (fun J : Finset (V × V) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset,
      ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset, termP P w d k0 z X t J Δ D := by
  rw [sum_psiG]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨hJD, hJX⟩ := (mem_filter.1 hJ).2
  by_cases h0 : psiJ d k0 X t J = 0
  · rw [h0, Int.cast_zero, zero_mul]
    exact (sum_eq_zero fun Δ _ => sum_eq_zero fun D _ => by unfold termP; rw [h0]; simp).symm
  have hC := cub_of hr hJD hJX h0
  obtain ⟨c, hc⟩ : ∃ c, c = z ^ J.card * ∏ p ∈ P0 J t Xᶜ, Fac w J p := ⟨_, rfl⟩
  have hf : (Fr J t Xᶜ).powerset.filter (fun S => ∀ u, u ∉ X → d ≤ (nb (J ∪ S) u).card) =
      (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card) := by
    ext S; simp only [mem_filter, mem_compl]
  rw [hf]
  have e1 : ∀ S ∈ (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card),
      (if P (J ∪ S) then z ^ (J ∪ S).card * omR w (touch (J ∪ S) X) t Xᶜ (J ∪ S) else 0) =
      c * ∑ Δ ∈ Xᶜ.powerset, if P (J ∪ S) then z ^ S.card * ((∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ S) p) * hD w J t Xᶜ Δ S) else 0 := by
    intro S hS
    by_cases hi : P (J ∪ S)
    swap
    · simp only [if_neg hi, sum_const_zero, mul_zero]
    simp only [if_pos hi]
    have h := hC.of (mem_powerset.1 (mem_filter.1 hS).1)
    have h1 := h.tch
    rw [compl_compl] at h1
    rw [h1, omR_expand hw h, card_union_of_disjoint h.dj, pow_add, hc]
    simp only [mul_sum]
    exact sum_congr rfl fun Δ _ => by ring
  have e2 : ∀ Δ ∈ Xᶜ.powerset, ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset, termP P w d k0 z X t J Δ D =
      (psiJ d k0 X t J : ℂ) * c * ∑ S ∈ (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card),
        (if P (J ∪ S) then z ^ S.card * ((∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ S) p) * hD w J t Xᶜ Δ S) else 0) := by
    intro Δ hΔ
    rw [low_expandG (Fr J t Xᶜ) J (union_subset (Yq_sub d k0 X t J) (mem_powerset.1 hΔ)) d, mul_sum, hc]
    rfl
  rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ← mul_sum, sum_comm, mul_assoc]

end gen

variable {n : ℕ} {w : ℕ → ℂ}

def ASU (α : Equiv.Perm (Fin n)) (w : ℕ → ℂ) (d : ℕ) (z : ℂ) (X : Finset (Fin n)) (t : Fin n → ℤ) (J : Finset (Fin n × Fin n)) (Y Δ D : Finset (Fin n)) : ℂ :=
  ∑ S ∈ (Fr J t Xᶜ).powerset.filter (LowC d J Y D), if Inv α (J ∪ S) then z ^ S.card * ((∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ S) p) * hD w J t Xᶜ Δ S) else 0

def termU (α : Equiv.Perm (Fin n)) (w : ℕ → ℂ) (d k0 : ℕ) (z : ℂ) (X : Finset (Fin n)) (t : Fin n → ℤ) (J : Finset (Fin n × Fin n)) (Δ D : Finset (Fin n)) : ℂ :=
  (psiJ d k0 X t J : ℂ) * (z ^ J.card * ∏ p ∈ P0 J t Xᶜ, Fac w J p) * ((-1) ^ D.card * ASU α w d z X t J (Yq d k0 X t J ∪ Δ) Δ D)

/-- Free pairs without an end in `E`. -/
def FE (X E : Finset (Fin n)) (t : Fin n → ℤ) (J : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := Fr J t Xᶜ \ touch (Fr J t Xᶜ) E

/-- The possible sets of free pairs at `E`. -/
def SU (α : Equiv.Perm (Fin n)) (d : ℕ) (X E D Y Δ : Finset (Fin n)) (t : Fin n → ℤ) (J : Finset (Fin n × Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  (touch (Fr J t Xᶜ) E).powerset.filter fun C => (LowC d J Y D C ∧ Poor 4 C t Δ) ∧ Inv α (J ∪ C)

theorem FE_sub {X E Th : Finset (Fin n)} {t : Fin n → ℤ} {J : Finset (Fin n × Fin n)} (hTh : Thᶜ = X ∪ E) : FE X E t J ⊆ Es t Th := fun ⟨a, b⟩ e => by
  obtain ⟨e1, e2⟩ := mem_sdiff.1 e
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Es.1 (Fr_sub e1)
  have h4 : ∀ v, v ∈ Xᶜ → v ∉ E → v ∈ Th := fun v g1 g2 => by
    by_contra h
    have : v ∈ X ∪ E := hTh ▸ mem_compl.2 h
    exact (mem_union.1 this).elim (mem_compl.1 g1) g2
  exact mem_Es.2 ⟨⟨h4 a h1 fun k => e2 (mem_touch.2 ⟨e1, Or.inl k⟩), h4 b h2 fun k => e2 (mem_touch.2 ⟨e1, Or.inr k⟩)⟩, h3⟩

/-- Pairs outside `X ∪ E` do not matter for the invariance. -/
theorem Inv_glue {α : Equiv.Perm (Fin n)} {X E : Finset (Fin n)} (hM : α.support ⊆ X ∪ E) {t : Fin n → ℤ} {J C S : Finset (Fin n × Fin n)}
    (hS : S ⊆ FE X E t J) : Inv α (J ∪ (C ∪ S)) ↔ Inv α (J ∪ C) := by
  have h : touch (J ∪ (C ∪ S)) (X ∪ E) = touch (J ∪ C) (X ∪ E) := by
    ext ⟨a, b⟩
    simp only [mem_touch, mem_union]
    constructor
    · rintro ⟨g | g | g, k⟩
      · exact ⟨Or.inl g, k⟩
      · exact ⟨Or.inr g, k⟩
      · exfalso
        obtain ⟨g1, g2⟩ := mem_sdiff.1 (hS g)
        obtain ⟨⟨g3, g4⟩, -⟩ := mem_Es.1 (Fr_sub g1)
        rw [mem_compl] at g3 g4
        rw [mem_touch] at g2; tauto
    · rintro ⟨g | g, k⟩
      · exact ⟨Or.inl g, k⟩
      · exact ⟨Or.inr (Or.inl g), k⟩
  rw [← Inv_touch hM, h, Inv_touch hM]

theorem sum_omRU (α : Equiv.Perm (Fin n)) (hw : Wt 4 2 w) (d k0 : ℕ) (z : ℂ) {X : Finset (Fin n)} {t : Fin n → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) :
    ∑ H ∈ univ.filter (fun H : Finset (Fin n × Fin n) => IsDiag H), (psi d k0 X t H : ℂ) * (if Inv α H then z ^ H.card * omR w (touch H X) t Xᶜ H else 0) =
    ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset,
      ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset, termU α w d k0 z X t J Δ D := sum_omRP (Inv α) hw d k0 z hr

theorem AS_normU {α : Equiv.Perm (Fin n)} (hw : Wt 4 2 w) {d : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (hq : 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖) {X E Y Δ D : Finset (Fin n)} {t : Fin n → ℤ}
    {J : Finset (Fin n × Fin n)} (hM : α.support ⊆ X ∪ E) (hE : Y ∪ D ⊆ E) (hC : Cub J ∅ t Xᶜ) (hΔ : Δ ⊆ Y) {B : ℝ} (hB : gG ^ (P1 J t Xᶜ).card ≤ B) :
    ‖ASU α w d z X t J Y Δ D‖ ≤ ∑ S ∈ SU α d X E D Y Δ t J, 2 ^ Δ.card * min (2 ^ (FE X E t J).card) (‖1 + z‖ ^ (FE X E t J).card * B) := by
  have hb0 : 0 ≤ 2 ^ Δ.card * min (2 ^ (FE X E t J).card) (‖1 + z‖ ^ (FE X E t J).card * B) :=
    mul_nonneg (by positivity) (le_min (by positivity) (mul_nonneg (by positivity) ((pow_nonneg gG_pos.le _).trans hB)))
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = touch (Fr J t Xᶜ) E := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2, F2 = FE X E t J := ⟨_, rfl⟩
  have hF2' : F2 = Fr J t Xᶜ \ F1 := by rw [hF2, hF1]; rfl
  have hs1 : F1 ⊆ Fr J t Xᶜ := hF1 ▸ touch_sub _ _
  have hu : F1 ∪ F2 = Fr J t Xᶜ := by rw [hF2', union_sdiff_of_subset hs1]
  have hd : Disjoint F1 F2 := by rw [hF2']; exact disjoint_sdiff
  have hs2 : F2 ⊆ Fr J t Xᶜ := hF2' ▸ sdiff_subset
  have hT : ∀ C ⊆ F1, ∀ S ⊆ F2, touch (C ∪ S) E = C := by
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
    have h3 : ∀ u ∈ Y ∪ D, nb (J ∪ (C ∪ S)) u = nb (J ∪ C) u := fun u hu => by rw [nb_union_touch (hE hu), hT C hCF S hS]
    unfold LowC
    constructor
    · rintro ⟨a, b⟩
      exact ⟨fun u hu => by rw [← h3 u (mem_union_right _ hu)]; exact a u hu, fun u hu => by rw [← h3 u (mem_union_left _ hu)]; exact b u hu⟩
    · rintro ⟨a, b⟩
      exact ⟨fun u hu => by rw [h3 u (mem_union_right _ hu)]; exact a u hu, fun u hu => by rw [h3 u (mem_union_left _ hu)]; exact b u hu⟩
  have hH : ∀ C ⊆ F1, ∀ S ⊆ F2, hD w J t Xᶜ Δ (C ∪ S) = hD w J t Xᶜ Δ C := fun C hCF S hS => by
    rw [hD_loc w (hC.of (union_subset (hCF.trans hs1) (hS.trans hs2))) (B := E) (hΔ.trans (subset_union_left.trans hE)), hT C hCF S hS]
  have hI : ∀ C, ∀ S ⊆ F2, (Inv α (J ∪ (C ∪ S)) ↔ Inv α (J ∪ C)) := fun C S hS => Inv_glue hM (hF2 ▸ hS)
  have e0 : ASU α w d z X t J Y Δ D = ∑ C ∈ F1.powerset, if LowC d J Y D C ∧ Inv α (J ∪ C) then z ^ C.card * hD w J t Xᶜ Δ C *
      ∑ S ∈ F2.powerset, z ^ S.card * ∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ (C ∪ S)) p else 0 := by
    unfold ASU
    rw [sum_filter, ← hu, pow_split F1 F2 _ hd]
    refine sum_congr rfl fun C hCm => ?_
    have hCF := mem_powerset.1 hCm
    by_cases hl : LowC d J Y D C ∧ Inv α (J ∪ C)
    · rw [if_pos hl, mul_sum]
      refine sum_congr rfl fun S hSm => ?_
      have hS := mem_powerset.1 hSm
      rw [if_pos ((hL C hCF S hS).2 hl.1), if_pos ((hI C S hS).2 hl.2), hH C hCF S hS,
        card_union_of_disjoint (disjoint_of_subset_left hCF (disjoint_of_subset_right hS hd)), pow_add]; ring
    · rw [if_neg hl]
      refine sum_eq_zero fun S hSm => ?_
      have hS := mem_powerset.1 hSm
      by_cases h1 : LowC d J Y D C
      · rw [if_pos ((hL C hCF S hS).2 h1), if_neg fun k => hl ⟨h1, (hI C S hS).1 k⟩]
      · exact if_neg fun k => h1 ((hL C hCF S hS).1 k)
  rw [e0]
  unfold SU
  rw [← hF2] at hb0
  rw [sum_filter, ← hF1, ← hF2]
  refine (norm_sum_le _ _).trans (sum_le_sum fun C hCm => ?_)
  have hCF := mem_powerset.1 hCm
  by_cases hl : LowC d J Y D C ∧ Inv α (J ∪ C)
  swap
  · rw [if_neg hl, if_neg fun k => hl ⟨k.1.1, k.2⟩, norm_zero]
  rw [if_pos hl]
  by_cases h1 : hD w J t Xᶜ Δ C = 0
  · rw [h1, mul_zero, zero_mul, norm_zero]; split_ifs <;> first | exact hb0 | exact le_rfl
  have hCC := hC.of (hCF.trans hs1)
  rw [if_pos ⟨⟨hl.1, (hD_poor hw hCC h1).1⟩, hl.2⟩, norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul]
  have h2 := hD_normU hw J t Xᶜ Δ C
  have h5 : ‖∑ S ∈ F2.powerset, z ^ S.card * ∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ (C ∪ S)) p‖ ≤ 2 ^ F2.card := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun S _ => ?_).trans (le_of_eq ?_))
    · rw [norm_mul, norm_pow, hz, one_pow, one_mul, norm_prod, prod_eq_one fun p _ => Fac_norm hw _ p]
    · rw [card_powerset, nsmul_eq_mul, mul_one]; push_cast; rfl
  have h3 := (lemmaG hz hq (P1 J t Xᶜ) F2 (fun p S => Fac w (J ∪ (C ∪ S)) p) fun p hp =>
    BlkU.shift (f := fun S => Fac w (J ∪ S) p) (hCF.trans hs1) hs2 ⟨P1_blk two_pos.le hw hC hp, fun S _ => (Fac_norm hw _ p).le⟩).trans
      (mul_le_mul_of_nonneg_left hB (by positivity))
  exact mul_le_mul h2 (le_min h5 h3) (norm_nonneg _) (by positivity)

theorem glueU {α : Equiv.Perm (Fin n)} {d k0 : ℕ} {X E D Y0 Δ : Finset (Fin n)} {t : Fin n → ℤ} {J S1 S2 : Finset (Fin n × Fin n)}
    (hM : α.support ⊆ X ∪ E) (hE : (Y0 ∪ Δ) ∪ D ⊆ E) (hJ : J ∈ JsD d k0 X Y0 t)
    (h1 : S1 ∈ SU α d X E D (Y0 ∪ Δ) Δ t J) (h2 : S2 ⊆ FE X E t J) : (AdmW d k0 X D Y0 Δ t (J ∪ (S1 ∪ S2)) ∧ Inv α (J ∪ (S1 ∪ S2))) ∧
      touch (J ∪ (S1 ∪ S2)) X = J ∧ touch ((J ∪ (S1 ∪ S2)) \ J) E = S1 ∧ Disjoint S1 S2 ∧ Disjoint J (S1 ∪ S2) := by
  obtain ⟨⟨hJD, hJX⟩, h0, hY⟩ := (mem_filter.1 hJ).2
  obtain ⟨h3, ⟨h4, hpoor⟩, hinv⟩ := mem_filter.1 h1
  have h3 := mem_powerset.1 h3
  have hF : S1 ∪ S2 ⊆ Fr J t Xᶜ := union_subset (h3.trans (touch_sub _ _)) (h2.trans sdiff_subset)
  have hEs : S1 ∪ S2 ⊆ Es t Xᶜ := hF.trans Fr_sub
  have hT : ∀ u v, (u, v) ∈ J → u ∈ Xᶜ → v ∉ Xᶜ := fun u v e hu hv => by
    rw [← hJX, mem_touch] at e; rw [mem_compl] at hu hv; tauto
  have hN := psiJ_noConf hJX h0
  have hX : touch (J ∪ (S1 ∪ S2)) X = J := by have := touch_union hT hEs; rwa [compl_compl] at this
  have hd : Disjoint J (S1 ∪ S2) := disjoint_left.2 fun ⟨a, b⟩ g1 g2 => by
    have := (mem_Es.1 (hEs g2)).1; exact hT a b g1 this.1 this.2
  have hS : touch (S1 ∪ S2) E = S1 := by
    ext ⟨a, b⟩
    rw [mem_touch, mem_union]
    constructor
    · rintro ⟨g | g, g'⟩
      · exact g
      · exact absurd (mem_touch.2 ⟨(mem_sdiff.1 (h2 g)).1, g'⟩) (mem_sdiff.1 (h2 g)).2
    · exact fun g => ⟨Or.inl g, (mem_touch.1 (h3 g)).2⟩
  have hnb : ∀ u ∈ E, nb (J ∪ (S1 ∪ S2)) u = nb (J ∪ S1) u := fun u hu => by rw [nb_union_touch hu, hS]
  refine ⟨⟨⟨(cube hJD hT hN hEs).2 hF, fun u v e hu hv => ?_, by rwa [hX], by rwa [hX], fun u hu => ?_, fun u hu => ?_, ?_⟩, (Inv_glue hM h2).2 hinv⟩, hX, ?_, ?_, hd⟩
  · rcases mem_union.1 e with e | e
    · exact absurd (mem_compl.2 hv) (hT u v e (mem_compl.2 hu))
    · exact (mem_Es.1 (hEs e)).2
  · rw [hnb u (hE (mem_union_right _ hu))]; exact h4.1 u hu
  · rw [hnb u (hE (mem_union_left _ hu))]; exact h4.2 u hu
  · have g1 : inn (J ∪ (S1 ∪ S2)) Xᶜ = S1 ∪ S2 := by
      ext ⟨a, b⟩
      rw [mem_inn, mem_union]
      constructor
      · rintro ⟨g | g, g1, g2⟩
        · exact absurd g2 (hT a b g g1)
        · exact g
      · exact fun g => ⟨Or.inr g, (mem_Es.1 (hEs g)).1⟩
    have g2 : ∀ x ∈ Δ, nb (S1 ∪ S2) x = nb S1 x := fun x hx => by
      have k := nb_touch (H := S1 ∪ S2) (X := E) (u := x) (hE (mem_union_left _ (subset_union_right hx)))
      rw [hS] at k; exact k.symm
    rw [g1]
    intro x hx
    obtain ⟨y, hy, k1, k2, k3⟩ := hpoor x hx
    exact ⟨y, hy, k1, k2, by rw [g2 x hx, g2 y hy]; exact k3⟩
  · rw [union_sdiff_cancel_left hd, hS]
  · exact disjoint_left.2 fun e g1 g2 => (mem_sdiff.1 (h2 g2)).2 (h3 g1)

theorem glue_injU {α : Equiv.Perm (Fin n)} {d k0 : ℕ} {X E D Y0 Δ : Finset (Fin n)} {t : Fin n → ℤ} {J S1 S2 J' S1' S2' : Finset (Fin n × Fin n)}
    (hM : α.support ⊆ X ∪ E) (hE : (Y0 ∪ Δ) ∪ D ⊆ E)
    (hJ : J ∈ JsD d k0 X Y0 t) (h1 : S1 ∈ SU α d X E D (Y0 ∪ Δ) Δ t J) (h2 : S2 ⊆ FE X E t J) (hJ' : J' ∈ JsD d k0 X Y0 t)
    (h1' : S1' ∈ SU α d X E D (Y0 ∪ Δ) Δ t J') (h2' : S2' ⊆ FE X E t J') (e : J ∪ (S1 ∪ S2) = J' ∪ (S1' ∪ S2')) :
    J = J' ∧ S1 = S1' ∧ S2 = S2' := by
  obtain ⟨-, a1, a2, a3, a4⟩ := glueU hM hE hJ h1 h2
  obtain ⟨-, b1, b2, b3, b4⟩ := glueU hM hE hJ' h1' h2'
  have c1 : J = J' := by rw [← a1, ← b1, e]
  subst c1
  have c2 : S1 = S1' := by rw [← a2, ← b2, e]
  subst c2
  have c3 : S1 ∪ S2 = S1 ∪ S2' := by rw [← union_sdiff_cancel_left a4, ← union_sdiff_cancel_left b4, e]
  exact ⟨rfl, rfl, by rw [← union_sdiff_cancel_left a3, ← union_sdiff_cancel_left b3, c3]⟩

/-- The points with property `P` of the cubes over the exposed parts are different admissible diagrams. -/
theorem cubes_subU {α : Equiv.Perm (Fin n)} (d k0 : ℕ) {X E D Y0 Δ : Finset (Fin n)} (hM : α.support ⊆ X ∪ E) (hE : (Y0 ∪ Δ) ∪ D ⊆ E) (t : Fin n → ℤ) (P : Finset (Fin n × Fin n) → Prop)
    [DecidablePred P] :
    ∑ J ∈ JsD d k0 X Y0 t, ∑ S1 ∈ SU α d X E D (Y0 ∪ Δ) Δ t J, (((FE X E t J).powerset.filter fun S2 => P (J ∪ (S1 ∪ S2))).card : ℝ) ≤
      ((univ.filter fun H => (AdmW d k0 X D Y0 Δ t H ∧ Inv α H) ∧ P H).card : ℝ) := by
  have h1 : ((JsD d k0 X Y0 t).sigma fun J => (SU α d X E D (Y0 ∪ Δ) Δ t J).sigma fun S1 =>
      (FE X E t J).powerset.filter fun S2 => P (J ∪ (S1 ∪ S2))).card ≤ (univ.filter fun H => (AdmW d k0 X D Y0 Δ t H ∧ Inv α H) ∧ P H).card := by
    refine card_le_card_of_injOn (fun p => p.1 ∪ (p.2.1 ∪ p.2.2)) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_sigma.1 g2
      obtain ⟨g5, g6⟩ := mem_filter.1 g4
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (glueU hM hE g1 g3 (mem_powerset.1 g5)).1, g6⟩)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_sigma.1 g2
      obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hp')
      obtain ⟨g3', g4'⟩ := mem_sigma.1 g2'
      obtain ⟨J, S1, S2⟩ := p
      obtain ⟨J', S1', S2'⟩ := p'
      obtain ⟨rfl, rfl, rfl⟩ := glue_injU hM hE g1 g3 (mem_powerset.1 (mem_filter.1 g4).1) g1' g3' (mem_powerset.1 (mem_filter.1 g4').1) e
      rfl
  simp only [card_sigma] at h1
  exact_mod_cast h1

theorem exposed_countU {α : Equiv.Perm (Fin n)} {d k0 : ℕ} {X E D Y0 Δ Th : Finset (Fin n)} {t : Fin n → ℤ} (hM : α.support ⊆ X ∪ E) (hE : (Y0 ∪ Δ) ∪ D ⊆ E)
    (hTh : Thᶜ = X ∪ E) :
    ∑ J ∈ JsD d k0 X Y0 t, ∑ _S ∈ SU α d X E D (Y0 ∪ Δ) Δ t J, (1 : ℝ) ≤ 2 ^ (2 * Thᶜ.card * n) := by
  have h1 : ((JsD d k0 X Y0 t).sigma fun J => SU α d X E D (Y0 ∪ Δ) Δ t J).card ≤ (touch univ Thᶜ).powerset.card := by
    refine card_le_card_of_injOn (fun p => p.1 ∪ p.2) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      refine mem_coe.2 (mem_powerset.2 fun ⟨a, b⟩ e => mem_touch.2 ⟨mem_univ _, ?_⟩)
      rw [hTh, mem_union, mem_union]
      rcases mem_union.1 e with e | e
      · have hJX := (mem_filter.1 g1).2.1.2
        rw [← hJX, mem_touch] at e; tauto
      · have := (mem_touch.1 (mem_powerset.1 (mem_filter.1 g2).1 e)).2; tauto
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hp')
      obtain ⟨J, S⟩ := p
      obtain ⟨J', S'⟩ := p'
      obtain ⟨rfl, rfl, -⟩ := glue_injU hM hE g1 g2 (empty_subset _) g1' g2' (empty_subset _) (by
        rw [union_empty, union_empty]; exact e)
      rfl
  rw [card_sigma, card_powerset] at h1
  have h2 := h1.trans (Nat.pow_le_pow_right (by norm_num) (card_touch_le univ Thᶜ))
  rw [Fintype.card_fin] at h2
  refine le_trans (le_of_eq ?_) (show ((∑ J ∈ JsD d k0 X Y0 t, (SU α d X E D (Y0 ∪ Δ) Δ t J).card : ℕ) : ℝ) ≤ _ by exact_mod_cast h2)
  push_cast
  exact sum_congr rfl fun J _ => by rw [sum_const, nsmul_eq_mul, mul_one]

theorem termU_norm {α : Equiv.Perm (Fin n)} (hw : Wt 4 2 w) {d k0 : ℕ} {X E D Y0 Δ : Finset (Fin n)} {t : Fin n → ℤ} {J : Finset (Fin n × Fin n)}
    (hM : α.support ⊆ X ∪ E) (hE : (Y0 ∪ Δ) ∪ D ⊆ E) (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) {z : ℂ} (hz : ‖z‖ = 1) (hq : 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖) (hJ : J ∈ JsD d k0 X Y0 t) :
    ‖termU α w d k0 z X t J Δ D‖ ≤ 2 ^ X.card * ∑ _S ∈ SU α d X E D (Y0 ∪ Δ) Δ t J,
      2 ^ Δ.card * min (2 ^ (FE X E t J).card) (‖1 + z‖ ^ (FE X E t J).card * gG ^ (2 * X.card * n)) := by
  obtain ⟨⟨hJD, hJX⟩, hne, hYq⟩ := (mem_filter.1 hJ).2
  have hC := cub_of hr hJD hJX hne
  have c2 : (P1 J t Xᶜ).card ≤ 2 * X.card * n := by
    have k1 : P1 J t Xᶜ ⊆ touch univ X := fun ⟨a, b⟩ hp => by
      have := (mem_filter.1 hp).2.2
      rw [mem_compl, mem_compl] at this
      exact mem_touch.2 ⟨mem_univ _, by tauto⟩
    have k2 := (card_le_card k1).trans (card_touch_le univ X)
    rwa [Fintype.card_fin] at k2
  have hA := AS_normU (α := α) (d := d) (D := D) hw hz hq hM hE hC (show Δ ⊆ Y0 ∪ Δ from subset_union_right) (pow_le_pow_right₀ gG_one c2)
  have h1 : ‖(psiJ d k0 X t J : ℂ)‖ ≤ 2 ^ X.card := by
    rw [Complex.norm_intCast]; exact_mod_cast alt_abs _ _
  have h2 : ‖termU α w d k0 z X t J Δ D‖ = ‖(psiJ d k0 X t J : ℂ)‖ * ‖ASU α w d z X t J (Y0 ∪ Δ) Δ D‖ := by
    unfold termU
    rw [hYq]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hz, norm_prod, Fac_norm hw, prod_const_one, mul_one]
  rw [h2]
  exact mul_le_mul h1 hA (norm_nonneg _) (by positivity)

set_option maxHeartbeats 1000000 in
/-- **The terms of one block.** -/
theorem blockU {α : Equiv.Perm (Fin n)} (hw : Wt 4 2 w) {d k0 : ℕ} {X E D Y0 Δ Th : Finset (Fin n)} {t : Fin n → ℤ}
    (hM : α.support ⊆ X ∪ E) (hE : (Y0 ∪ Δ) ∪ D ⊆ E) (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3)
    (hTh : Thᶜ = X ∪ E) {z : ℂ} (hz : ‖z‖ = 1) (hq3 : 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖) (N : ℕ) :
    ∑ J ∈ JsD d k0 X Y0 t, ‖termU α w d k0 z X t J Δ D‖ ≤ 2 ^ X.card * (2 ^ Δ.card *
      (gG ^ (2 * X.card * n) * ((‖1 + z‖ / 2) ^ (Es t Th).card * (2 / ‖1 + z‖) ^ N *
        ((univ.filter fun H => (AdmW d k0 X D Y0 Δ t H ∧ Inv α H) ∧ NF H).card : ℝ) + ‖1 + z‖ ^ (Es t Th).card * (1 / ‖1 + z‖) ^ N * 2 ^ (2 * Thᶜ.card * n)) +
          (((diags n).filter fun H => ¬ NF H).card : ℝ))) := by
  have hq2 : ‖1 + z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hz]; norm_num)
  have hq : 1 ≤ ‖1 + z‖ := le_trans (by norm_num) hq3
  refine (sum_le_sum fun J hJ => termU_norm (D := D) (Δ := Δ) hw hM hE hr hz hq3 hJ).trans ?_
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
  have h1 : ∀ J ∈ JsD d k0 X Y0 t, ∀ S1 ∈ SU α d X E D (Y0 ∪ Δ) Δ t J,
      2 ^ Δ.card * min (2 ^ (FE X E t J).card) (q ^ (FE X E t J).card * B) ≤ 2 ^ Δ.card * (B * (l *
        (((FE X E t J).powerset.filter fun S2 => NF (J ∪ (S1 ∪ S2))).card : ℝ) + v * 1) +
        (((FE X E t J).powerset.filter fun S2 => ¬ NF (J ∪ (S1 ∪ S2))).card : ℝ)) := by
    intro J _ S1 _
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_one, hl, hv]
    refine weight_splitB hq hq2 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB0 (card_le_card (FE_sub hTh)) N ?_ (min_le_left _ _) (min_le_right _ _)
    have h := sum_filter_add_sum_filter_not (FE X E t J).powerset (fun S2 => NF (J ∪ (S1 ∪ S2))) fun _ => (1 : ℝ)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  refine (sum_le_sum fun J hJ => sum_le_sum (h1 J hJ)).trans ?_
  have c1 := cubes_subU d k0 hM hE t NF
  have c2 := (cubes_subU d k0 hM hE t fun H => ¬ NF H).trans (Nat.cast_le.2 (card_le_card
    (show (univ.filter fun H => (AdmW d k0 X D Y0 Δ t H ∧ Inv α H) ∧ ¬ NF H) ⊆ (diags n).filter fun H => ¬ NF H from fun H hH => by
      obtain ⟨-, ⟨g1, -⟩, g2⟩ := mem_filter.1 hH
      exact mem_filter.2 ⟨mem_diags.2 g1.diag, g2⟩)))
  have c3 := exposed_countU (d := d) (k0 := k0) (t := t) hM hE hTh
  simp only [← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left c1 hl0)
    (mul_le_mul_of_nonneg_left c3 hv0)) hB0) c2) (by positivity)

/-- The terms of one block, absolute values only. -/
theorem low_blockU (α : Equiv.Perm (Fin n)) (hw : Wt 4 2 w) {d k0 : ℕ} (X D Y0 Δ : Finset (Fin n)) {t : Fin n → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3)
    {z : ℂ} (hz : ‖z‖ = 1) (hq3 : 2 * (1 - 12501 / 10 ^ 9) ≤ ‖1 + z‖) :
    ∑ J ∈ JsD d k0 X Y0 t, ‖termU α w d k0 z X t J Δ D‖ ≤ 2 ^ n * (2 ^ n *
      (((univ.filter fun H => AdmW d k0 X D Y0 Δ t H ∧ NF H).card : ℝ) + (((diags n).filter fun H => ¬ NF H).card : ℝ))) := by
  obtain ⟨E, hEd⟩ : ∃ E, E = ((Y0 ∪ Δ) ∪ D) ∪ α.support := ⟨_, rfl⟩
  have hE : (Y0 ∪ Δ) ∪ D ⊆ E := hEd ▸ subset_union_left
  have hM : α.support ⊆ X ∪ E := hEd ▸ subset_union_right.trans subset_union_right
  have hXn : ∀ X : Finset (Fin n), (2 : ℝ) ^ X.card ≤ 2 ^ n := fun X => pow_le_pow_right₀ one_le_two (by simpa using card_le_univ X)
  refine (sum_le_sum fun J hJ => termU_norm (D := D) (Δ := Δ) hw hM hE hr hz hq3 hJ).trans ?_
  rw [← mul_sum]
  have m0 : ∀ m : ℕ, 0 ≤ min ((2 : ℝ) ^ m) (‖1 + z‖ ^ m * gG ^ (2 * X.card * n)) := fun m =>
    le_min (by positivity) (mul_nonneg (by positivity) (pow_nonneg gG_pos.le _))
  refine mul_le_mul (hXn X) ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (m0 _)) (by positivity)
  simp only [← mul_sum]
  refine mul_le_mul (hXn Δ) ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => m0 _) (by positivity)
  refine (sum_le_sum fun J _ => sum_le_sum fun S1 _ => ?_).trans ((cubes_subU d k0 hM hE t fun _ => True).trans ?_)
  · refine (min_le_left _ _).trans (le_of_eq ?_)
    rw [filter_true_of_mem fun _ _ => trivial, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  · have : (univ.filter fun H => (AdmW d k0 X D Y0 Δ t H ∧ Inv α H) ∧ True) ⊆ (univ.filter fun H => AdmW d k0 X D Y0 Δ t H ∧ NF H) ∪
        (diags n).filter fun H => ¬ NF H := fun H hH => by
      have h1 := (mem_filter.1 hH).2.1.1
      by_cases h2 : NF H
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_diags.2 h1.diag, h2⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)

end
end QGCU
#print axioms QGCU.sum_omRU
#print axioms QGCU.blockU
#print axioms QGCU.low_blockU
