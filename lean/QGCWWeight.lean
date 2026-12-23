import QGCWNineAll

/-! # From the terms of the expansion to the count of admissible diagrams

The terms with given `(X, t, D, Y)`: weights `z`, `1 + z` against the plain number of diagrams. -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `J` that occur with partner set `Y`. -/
def Js (d k0 : ℕ) (X Y : Finset V) (t : V → ℤ) : Finset (Finset (V × V)) :=
  univ.filter fun J => (IsDiag J ∧ touch J X = J) ∧ psiJ d k0 X t J ≠ 0 ∧ Yp d k0 X t J = Y

/-- The exposed free links, and the remaining ones. -/
def Ss (d : ℕ) (X D Y : Finset V) (t : V → ℤ) (J : Finset (V × V)) : Finset (Finset (V × V)) :=
  (touch (Fr J t Xᶜ) (Y ∪ D)).powerset.filter (LowC d J Y D)
def Fm (X D Y : Finset V) (t : V → ℤ) (J : Finset (V × V)) : Finset (V × V) := Fr J t Xᶜ \ touch (Fr J t Xᶜ) (Y ∪ D)

theorem glue {d k0 : ℕ} {X D Y : Finset V} {t : V → ℤ} {J S1 S2 : Finset (V × V)} (hJ : J ∈ Js d k0 X Y t)
    (h1 : S1 ∈ Ss d X D Y t J) (h2 : S2 ⊆ Fm X D Y t J) : Adm d k0 X D Y t (J ∪ (S1 ∪ S2)) ∧
      touch (J ∪ (S1 ∪ S2)) X = J ∧ touch ((J ∪ (S1 ∪ S2)) \ J) (Y ∪ D) = S1 ∧ Disjoint S1 S2 ∧ Disjoint J (S1 ∪ S2) := by
  obtain ⟨⟨hJD, hJX⟩, h0, hY⟩ := (mem_filter.1 hJ).2
  obtain ⟨h3, h4⟩ := mem_filter.1 h1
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
  refine ⟨⟨(cube hJD hT hN hE).2 hF, fun u v e hu hv => ?_, by rwa [hX], by rwa [hX], fun u hu => ?_, fun u hu => ?_⟩, hX, ?_, ?_, hd⟩
  · rcases mem_union.1 e with e | e
    · exact absurd (mem_compl.2 hv) (hT u v e (mem_compl.2 hu))
    · exact (mem_Es.1 (hE e)).2
  · rw [hnb u (mem_union_right _ hu)]; exact h4.1 u hu
  · rw [hnb u (mem_union_left _ hu)]; exact h4.2 u hu
  · rw [union_sdiff_cancel_left hd, hS]
  · exact disjoint_left.2 fun e g1 g2 => (mem_sdiff.1 (h2 g2)).2 (h3 g1)

/-- The cubes over the exposed parts are disjoint sets of admissible diagrams. -/
theorem cubes_le_adm (d k0 : ℕ) (X D Y : Finset V) (t : V → ℤ) :
    ∑ J ∈ Js d k0 X Y t, ∑ _S ∈ Ss d X D Y t J, (2 : ℝ) ^ (Fm X D Y t J).card ≤
      ((univ.filter fun H => Adm d k0 X D Y t H).card : ℝ) := by
  have h1 : ((Js d k0 X Y t).sigma fun J => Ss d X D Y t J ×ˢ (Fm X D Y t J).powerset).card ≤
      (univ.filter fun H => Adm d k0 X D Y t H).card := by
    refine card_le_card_of_injOn (fun p => p.1 ∪ (p.2.1 ∪ p.2.2)) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_product.1 g2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (glue g1 g3 (mem_powerset.1 g4)).1⟩)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_product.1 g2
      obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hp')
      obtain ⟨g3', g4'⟩ := mem_product.1 g2'
      obtain ⟨-, a1, a2, a3, a4⟩ := glue g1 g3 (mem_powerset.1 g4)
      obtain ⟨-, b1, b2, b3, b4⟩ := glue g1' g3' (mem_powerset.1 g4')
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

/-- One weight: either few links are not free, or the loss is large. -/
theorem weight_conv {q ω : ℝ} (hq : 1 ≤ q) (hω : 1 ≤ ω) (hωq : 2 ≤ ω * q) {f E : ℕ} (hf : f ≤ E) (N : ℕ) :
    q ^ f ≤ (q / 2) ^ E * ω ^ N * 2 ^ f + q ^ E * (1 / q) ^ N := by
  have hq0 : 0 < q := by linarith
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hf
  rcases le_total g N with h | h
  · have h1 : q ^ f ≤ (q / 2) ^ (f + g) * ω ^ N * 2 ^ f := by
      have h2 : (1 : ℝ) ≤ (q / 2) ^ g * ω ^ g := by
        rw [← mul_pow]; exact one_le_pow₀ (by linarith)
      have h3 : ω ^ g ≤ ω ^ N := pow_le_pow_right₀ hω h
      have h4 : (q / 2) ^ (f + g) * ω ^ N * 2 ^ f = q ^ f * ((q / 2) ^ g * ω ^ N) := by
        have : (q / 2) ^ f * 2 ^ f = q ^ f := by rw [← mul_pow]; congr 1; ring
        rw [pow_add, ← this]; ring
      rw [h4]
      have h5 : (q / 2) ^ g * ω ^ g ≤ (q / 2) ^ g * ω ^ N := mul_le_mul_of_nonneg_left h3 (by positivity)
      exact le_mul_of_one_le_right (by positivity) (h2.trans h5)
    have h6 : 0 ≤ q ^ (f + g) * (1 / q) ^ N := by positivity
    linarith
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : q ^ f ≤ q ^ (f + (N + r)) * (1 / q) ^ N := by
      have h2 : q ^ (f + (N + r)) * (1 / q) ^ N = q ^ (f + r) * (q * (1 / q)) ^ N := by
        rw [mul_pow, pow_add, pow_add, pow_add]; ring
      rw [h2, mul_one_div_cancel hq0.ne', one_pow, mul_one]
      exact pow_le_pow_right₀ hq (by omega)
    have h3 : 0 ≤ (q / 2) ^ (f + (N + r)) * ω ^ N * 2 ^ f := by positivity
    linarith

theorem term_norm {d k0 : ℕ} {X D Y Th : Finset V} {t : V → ℤ} {J : Finset (V × V)} (hJ : J ∈ Js d k0 X Y t) {z : ℂ}
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hz : ‖z‖ ≤ Λ) (hTh : Thᶜ = X ∪ (Y ∪ D)) : ‖term d k0 (Yp d k0) z X t J D‖ ≤
      2 ^ X.card * Λ ^ (2 * Thᶜ.card * Fintype.card V) * ∑ _S ∈ Ss d X D Y t J, ‖1 + z‖ ^ (Fm X D Y t J).card := by
  obtain ⟨-, h0, hY⟩ := (mem_filter.1 hJ).2
  unfold term
  rw [hY, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h1 : ‖(psiJ d k0 X t J : ℂ)‖ ≤ 2 ^ X.card := by
    rw [Complex.norm_intCast]; exact_mod_cast alt_abs _ _
  have h2 : ‖z‖ ^ J.card * ‖∑ S ∈ (touch (Fr J t Xᶜ) (Y ∪ D)).powerset.filter (LowC d J Y D), z ^ S.card *
      (1 + z) ^ (Fr J t Xᶜ \ touch (Fr J t Xᶜ) (Y ∪ D)).card‖ ≤
      Λ ^ (2 * Thᶜ.card * Fintype.card V) * ∑ _S ∈ Ss d X D Y t J, ‖1 + z‖ ^ (Fm X D Y t J).card := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun S hS => ?_
    obtain ⟨-, -, -, -, a4⟩ := glue hJ hS (empty_subset (Fm X D Y t J))
    rw [union_empty] at a4
    have h3 : J.card + S.card ≤ 2 * Thᶜ.card * Fintype.card V := by
      rw [← card_union_of_disjoint a4]
      refine le_trans (card_le_card fun ⟨a, b⟩ e => ?_) (card_touch_le univ Thᶜ)
      refine mem_touch.2 ⟨mem_univ _, ?_⟩
      rw [hTh]; simp only [mem_union]
      rcases mem_union.1 e with e | e
      · have hJX := (mem_filter.1 hJ).2.1.2
        rw [← hJX, mem_touch] at e; tauto
      · have := (mem_touch.1 (mem_powerset.1 (mem_filter.1 hS).1 e)).2
        simp only [mem_union] at this; tauto
    rw [norm_mul, norm_pow, norm_pow, ← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hΛ h3)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

end
end QGCW
#print axioms QGCW.cubes_le_adm
#print axioms QGCW.weight_conv
#print axioms QGCW.term_norm
