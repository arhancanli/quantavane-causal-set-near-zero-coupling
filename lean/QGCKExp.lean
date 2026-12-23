import QGCKFac
import QGCWReason

/-! # The exact expansion for `K ≥ 2`

`sum_psiG`, `Z_expandG`, `low_expandG`: the exact formulas of `QGCWExp`, `QGCWLow` for an arbitrary weight. `sum_omR`: the terms
`(X, t, J, Δ, D)` for the reduced weight. -/

namespace QGCW
open Finset Relation
open scoped Classical
noncomputable section
section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Formula (5.1).** For fixed `X` and level map `t` on `[n] \ X`. -/
theorem sum_psiG (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (g : Finset (V × V) → ℂ) :
    ∑ H ∈ univ.filter (fun H : Finset (V × V) => IsDiag H), (psi d k0 X t H : ℂ) * g H =
    ∑ J ∈ univ.filter (fun J : Finset (V × V) => IsDiag J ∧ touch J X = J), (psiJ d k0 X t J : ℂ) *
      ∑ S ∈ (Fr J t Xᶜ).powerset.filter (fun S => ∀ u, u ∉ X → d ≤ (nb (J ∪ S) u).card), g (J ∪ S) := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun J : Finset (V × V) => IsDiag J ∧ touch J X = J)
    (g := fun H => touch H X) (fun H hH => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hH).2.sub (touch_sub _ _),
      touch_touch subset_rfl⟩)]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨hJD, hJX⟩ := (mem_filter.1 hJ).2
  by_cases h0 : psiJ d k0 X t J = 0
  · rw [h0]; simp only [Int.cast_zero, zero_mul]
    refine sum_eq_zero fun H hH => ?_
    rw [psi_dep, (mem_filter.1 hH).2, h0]; simp
  have hN := psiJ_noConf hJX h0
  have hT : ∀ u v, (u, v) ∈ J → u ∈ Xᶜ → v ∉ Xᶜ := fun u v e hu hv => by
    rw [← hJX, mem_touch] at e; rw [mem_compl] at hu hv; tauto
  have h1 : ∀ H ∈ (univ.filter fun H : Finset (V × V) => IsDiag H).filter (fun H => touch H X = J),
      (psi d k0 X t H : ℂ) * g H = if Reg d X t H then (psiJ d k0 X t J : ℂ) * g H else 0 := by
    intro H hH
    rw [psi_dep, (mem_filter.1 hH).2]
    by_cases hR : Reg d X t H <;> simp [hR]
  rw [sum_congr rfl h1, ← sum_filter, mul_sum]
  have hdisj : ∀ S ⊆ Es t Xᶜ, Disjoint J S := fun S hS => disjoint_left.2 fun ⟨a, b⟩ h2 h3 => by
    have := (mem_Es.1 (hS h3)).1; exact hT a b h2 this.1 this.2
  have hFE : Fr J t Xᶜ ⊆ Es t Xᶜ := filter_subset _ _
  have hback : ∀ H, touch H X = J → J ∪ (H \ J) = H := fun H h =>
    union_sdiff_of_subset (h ▸ touch_sub _ _)
  refine sum_nbij' (fun H => H \ J) (fun S => J ∪ S) ?_ ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨hH1, hR⟩ := mem_filter.1 hH
    obtain ⟨hH2, hH3⟩ := mem_filter.1 hH1
    have hH4 := (mem_filter.1 hH2).2
    have hS : H \ J ⊆ Es t Xᶜ := by
      rintro ⟨a, b⟩ hab
      obtain ⟨e, ne⟩ := mem_sdiff.1 hab
      rw [← hH3, mem_touch] at ne
      have ha : a ∉ X := fun h => ne ⟨e, Or.inl h⟩
      have hb : b ∉ X := fun h => ne ⟨e, Or.inr h⟩
      exact mem_Es.2 ⟨⟨mem_compl.2 ha, mem_compl.2 hb⟩, hR.1 a b e ha hb⟩
    refine mem_filter.2 ⟨mem_powerset.2 ((cube hJD hT hN hS).1 (by rwa [hback H hH3])), ?_⟩
    rw [hback H hH3]; exact hR.2
  · intro S hS
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    have hS3 := mem_powerset.1 hS1
    have hS4 := hS3.trans hFE
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (cube hJD hT hN hS4).2 hS3⟩, ?_⟩, ?_, hS2⟩
    · have := touch_union hT hS4; rwa [compl_compl] at this
    · intro u v e hu hv
      rcases mem_union.1 e with e | e
      · exact absurd (mem_compl.2 hv) (hT u v e (mem_compl.2 hu))
      · exact (mem_Es.1 (hS4 e)).2
  · intro H hH; exact hback H (mem_filter.1 (mem_filter.1 hH).1).2
  · intro S hS
    exact union_sdiff_cancel_left (hdisj S ((mem_powerset.1 (mem_filter.1 hS).1).trans hFE))
  · intro H hH
    show _ = (psiJ d k0 X t J : ℂ) * g (J ∪ (H \ J))
    rw [hback H (mem_filter.1 (mem_filter.1 hH).1).2]

theorem low_expandG (F J : Finset (V × V)) {O Y : Finset V} (hY : Y ⊆ O) (d : ℕ) (g : Finset (V × V) → ℂ) :
    ∑ S ∈ F.powerset.filter (fun S => ∀ u ∈ O, d ≤ (nb (J ∪ S) u).card), g S =
    ∑ D ∈ (O \ Y).powerset, (-1) ^ D.card * ∑ S ∈ F.powerset.filter (LowC d J Y D), g S := by
  have h1' : ∑ D ∈ (O \ Y).powerset, (-1 : ℂ) ^ D.card * ∑ S ∈ F.powerset.filter (LowC d J Y D), g S =
      ∑ D ∈ (O \ Y).powerset, ∑ S ∈ F.powerset, (-1 : ℂ) ^ D.card * (if LowC d J Y D S then g S else 0) :=
    sum_congr rfl fun D _ => by rw [sum_filter, mul_sum]
  rw [h1', sum_comm, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  obtain ⟨L, hL⟩ : ∃ L, L = (O \ Y).filter fun u => (nb (J ∪ S) u).card < d := ⟨_, rfl⟩
  have h2 : ∑ D ∈ (O \ Y).powerset, (-1 : ℂ) ^ D.card * (if LowC d J Y D S then g S else 0) =
      ∑ D ∈ L.powerset, (-1 : ℂ) ^ D.card * (if ∀ u ∈ Y, d ≤ (nb (J ∪ S) u).card then g S else 0) := by
    symm
    refine (sum_congr rfl fun D hD => ?_).trans (sum_subset (powerset_mono.2 (hL ▸ filter_subset _ _)) fun D hD hn => ?_)
    · have h3 : ∀ u ∈ D, (nb (J ∪ S) u).card < d := fun u hu => by
        have := mem_powerset.1 hD hu; rw [hL] at this; exact (mem_filter.1 this).2
      have h4 : LowC d J Y D S ↔ ∀ u ∈ Y, d ≤ (nb (J ∪ S) u).card := ⟨fun h => h.2, fun h => ⟨h3, h⟩⟩
      simp only [h4]
    · rw [if_neg, mul_zero]
      intro h
      exact hn (mem_powerset.2 fun u hu => by rw [hL]; exact mem_filter.2 ⟨mem_powerset.1 hD hu, h.1 u hu⟩)
  have h3 : ∑ D ∈ L.powerset, (-1 : ℂ) ^ D.card = if L = ∅ then 1 else 0 := by
    have := Finset.sum_powerset_neg_one_pow_card (x := L)
    have h4 : ((∑ m ∈ L.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℂ) = ((if L = ∅ then 1 else 0 : ℤ) : ℂ) := by rw [this]
    push_cast at h4; exact h4
  rw [h2, ← sum_mul, h3]
  by_cases h4 : ∀ u ∈ O, d ≤ (nb (J ∪ S) u).card
  · have h5 : L = ∅ := by
      rw [hL]; exact filter_eq_empty_iff.2 fun u hu => not_lt.2 (h4 u (mem_sdiff.1 hu).1)
    rw [if_pos h4, if_pos h5, if_pos fun u hu => h4 u (hY hu), one_mul]
  · rw [if_neg h4]
    by_cases h5 : L = ∅
    · rw [if_pos h5, one_mul, if_neg]
      intro h6
      refine h4 fun u hu => ?_
      by_cases h7 : u ∈ Y
      · exact h6 u h7
      · rw [hL] at h5
        exact not_lt.1 (filter_eq_empty_iff.1 h5 (mem_sdiff.2 ⟨hu, h7⟩))
    · rw [if_neg h5, zero_mul]


variable {K : ℕ} {δ : ℝ} {w : ℕ → ℂ}

/-- The sum over the free links for one `(X, t, J, Δ, D)`; `Y` is the kept set. -/
def AS (w : ℕ → ℂ) (d : ℕ) (z : ℂ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) (Y Δ D : Finset V) : ℂ :=
  ∑ S ∈ (Fr J t Xᶜ).powerset.filter (LowC d J Y D), z ^ S.card * ((∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ S) p) * hD w J t Xᶜ Δ S)

def termK (w : ℕ → ℂ) (d k0 : ℕ) (z : ℂ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) (Δ D : Finset V) : ℂ :=
  (psiJ d k0 X t J : ℂ) * (z ^ J.card * ∏ p ∈ P0 J t Xᶜ, Fac w J p) * ((-1) ^ D.card * AS w d z X t J (Yp d k0 X t J ∪ Δ) Δ D)

theorem cub_of {d k0 : ℕ} {X : Finset V} {t : V → ℤ} {J : Finset (V × V)} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (hJD : IsDiag J)
    (hJX : touch J X = J) (h : psiJ d k0 X t J ≠ 0) : Cub J ∅ t Xᶜ :=
  ⟨hJD, fun u v e hu hv => by rw [← hJX, mem_touch] at e; rw [mem_compl] at hu hv; tauto, psiJ_noConf hJX h, hr, empty_subset _⟩

theorem Cub.dj {J S : Finset (V × V)} {t : V → ℤ} {W : Finset V} (h : Cub J S t W) : Disjoint J S :=
  disjoint_left.2 fun ⟨a, b⟩ h2 h3 => h.tr a b h2 (h.std h3).1.1 (h.std h3).1.2

theorem sum_omR (hw : Wt K δ w) (d k0 : ℕ) (z : ℂ) {X : Finset V} {t : V → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) :
    ∑ H ∈ univ.filter (fun H : Finset (V × V) => IsDiag H), (psi d k0 X t H : ℂ) * (z ^ H.card * omR w (touch H X) t Xᶜ H) =
    ∑ J ∈ univ.filter (fun J : Finset (V × V) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset,
      ∑ D ∈ (Xᶜ \ (Yp d k0 X t J ∪ Δ)).powerset, termK w d k0 z X t J Δ D := by
  rw [sum_psiG]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨hJD, hJX⟩ := (mem_filter.1 hJ).2
  by_cases h0 : psiJ d k0 X t J = 0
  · rw [h0, Int.cast_zero, zero_mul]
    exact (sum_eq_zero fun Δ _ => sum_eq_zero fun D _ => by unfold termK; rw [h0]; simp).symm
  have hC := cub_of hr hJD hJX h0
  obtain ⟨c, hc⟩ : ∃ c, c = z ^ J.card * ∏ p ∈ P0 J t Xᶜ, Fac w J p := ⟨_, rfl⟩
  have hf : (Fr J t Xᶜ).powerset.filter (fun S => ∀ u, u ∉ X → d ≤ (nb (J ∪ S) u).card) =
      (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card) := by
    ext S; simp only [mem_filter, mem_compl]
  rw [hf]
  have e1 : ∀ S ∈ (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card),
      z ^ (J ∪ S).card * omR w (touch (J ∪ S) X) t Xᶜ (J ∪ S) =
      c * ∑ Δ ∈ Xᶜ.powerset, z ^ S.card * ((∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ S) p) * hD w J t Xᶜ Δ S) := by
    intro S hS
    have h := hC.of (mem_powerset.1 (mem_filter.1 hS).1)
    have h1 := h.tch
    rw [compl_compl] at h1
    rw [h1, omR_expand hw h, card_union_of_disjoint h.dj, pow_add, hc]
    simp only [mul_sum]
    exact sum_congr rfl fun Δ _ => by ring
  have e2 : ∀ Δ ∈ Xᶜ.powerset, ∑ D ∈ (Xᶜ \ (Yp d k0 X t J ∪ Δ)).powerset, termK w d k0 z X t J Δ D =
      (psiJ d k0 X t J : ℂ) * c * ∑ S ∈ (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card),
        z ^ S.card * ((∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ S) p) * hD w J t Xᶜ Δ S) := by
    intro Δ hΔ
    rw [low_expandG (Fr J t Xᶜ) J (union_subset (Yp_sub d k0 X t J) (mem_powerset.1 hΔ)) d, mul_sum, hc]
    rfl
  rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ← mul_sum, sum_comm, mul_assoc]

/-- The term without exposed elements. -/
theorem termK_empty (hw : Wt K δ w) (d k0 : ℕ) (z : ℂ) {t : V → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) :
    termK w d k0 z (∅ : Finset V) t ∅ ∅ ∅ = (1 + z) ^ (Es t univ).card := by
  have h0 : ∀ {a b : V}, ¬ Rp (∅ : Finset (V × V)) a b := fun h => by
    obtain ⟨m, h1, -⟩ := Relation.TransGen.head'_iff.1 h; exact absurd h1 (notMem_empty _)
  have hC : Cub (∅ : Finset (V × V)) ∅ t (∅ : Finset V)ᶜ :=
    cub_of (d := d) (k0 := k0) hr ⟨fun a h => h0 h, fun p q h => absurd h (notMem_empty _)⟩ (by simp [touch]) (by rw [psiJ_empty d k0 hr]; norm_num)
  have h1 : ∏ p ∈ P0 (∅ : Finset (V × V)) t (∅ : Finset V)ᶜ, Fac w ∅ p = 1 := prod_eq_one fun p _ => by unfold Fac; rw [if_neg h0]
  have h2 : P1 (∅ : Finset (V × V)) t (∅ : Finset V)ᶜ = ∅ := filter_eq_empty_iff.2 fun p _ h => h.2 (by simp)
  unfold termK AS
  rw [psiJ_empty d k0 hr, h1, h2, Yp_empty, filter_true_of_mem (fun S _ => ⟨fun u h => absurd h (notMem_empty _), fun u h => by simp at h⟩)]
  have h3 : ∀ S ∈ (Fr (∅ : Finset (V × V)) t (∅ : Finset V)ᶜ).powerset, z ^ S.card * ((∏ p ∈ (∅ : Finset (V × V)), Fac w (∅ ∪ S) p) *
      hD w ∅ t (∅ : Finset V)ᶜ ∅ S) = z ^ S.card := fun S hS => by
    rw [hD_empty w (hC.of (mem_powerset.1 hS)), prod_empty]; ring
  rw [sum_congr rfl h3, Fr_empty, compl_empty]
  have h4 : ∑ S ∈ (Es t (univ : Finset V)).powerset, z ^ S.card = (1 + z) ^ (Es t univ).card := by
    rw [add_comm, ← Finset.sum_pow_mul_eq_add_pow]; simp
  rw [h4]; simp

end gen

variable {n : ℕ}

/-- **The exact expansion.** `Z` is the signed sum over `(X, t)`, up to the exceptional diagrams. -/
theorem Z_expandG (d k0 n : ℕ) (g : Finset (Fin n × Fin n) → ℂ) : ∑ H ∈ diags n, g H =
    ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * g H +
    ∑ H ∈ (diags n).filter (fun H => ¬ Good d k0 H),
      (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k0 X t H : ℂ)) * g H := by
  have h1 : ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * g H =
      ∑ H ∈ diags n, (∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k0 X t H : ℂ)) * g H := by
    rw [sum_congr rfl fun X _ => sum_comm, sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun X _ => by rw [sum_mul]
  rw [h1, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun H _ => ?_
  by_cases hG : Good d k0 H
  · have h2 : ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k0 X t H : ℂ) = 1 := by
      exact_mod_cast psi_total hG
    rw [h2]; simp [hG]
  · simp only [hG, not_false_eq_true, if_true]; ring

end
end QGCW
#print axioms QGCW.Z_expandG
#print axioms QGCW.sum_omR
#print axioms QGCW.termK_empty
