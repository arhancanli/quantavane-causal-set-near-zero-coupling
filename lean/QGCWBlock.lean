import QGCWWeight

/-! # One block of the expansion

`block_nine`: the sum of `|term|` over all `J` with given `(X, t, D, Y)` and balanced `t`, against `|1+z|^|E_t(Th)|`.
`unbal`: an unbalanced level map has few standard pairs. -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Fm_sub {X D Y Th : Finset V} {t : V → ℤ} {J : Finset (V × V)} (hTh : Thᶜ = X ∪ (Y ∪ D)) :
    Fm X D Y t J ⊆ Es t Th := fun ⟨a, b⟩ e => by
  obtain ⟨e1, e2⟩ := mem_sdiff.1 e
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Es.1 (filter_subset _ _ e1)
  have h4 : ∀ v, v ∉ X → v ∉ Y ∪ D → v ∈ Th := fun v g1 g2 => by
    by_contra h
    have : v ∈ X ∪ (Y ∪ D) := hTh ▸ mem_compl.2 h
    rcases mem_union.1 this with h | h
    exacts [g1 h, g2 h]
  refine mem_Es.2 ⟨⟨h4 a (mem_compl.1 h1) fun g => e2 (mem_touch.2 ⟨e1, Or.inl g⟩),
    h4 b (mem_compl.1 h2) fun g => e2 (mem_touch.2 ⟨e1, Or.inr g⟩)⟩, h3⟩

/-- The number of exposed parts. -/
theorem exposed_count {d k0 : ℕ} {X D Y Th : Finset V} {t : V → ℤ} (hTh : Thᶜ = X ∪ (Y ∪ D)) :
    ∑ J ∈ Js d k0 X Y t, ∑ _S ∈ Ss d X D Y t J, (1 : ℝ) ≤ 2 ^ (2 * Thᶜ.card * Fintype.card V) := by
  have h1 : ((Js d k0 X Y t).sigma fun J => Ss d X D Y t J).card ≤ (touch univ Thᶜ).powerset.card := by
    refine card_le_card_of_injOn (fun p => p.1 ∪ p.2) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      refine mem_coe.2 (mem_powerset.2 fun ⟨a, b⟩ e => mem_touch.2 ⟨mem_univ _, ?_⟩)
      rw [hTh]; simp only [mem_union]
      rcases mem_union.1 e with e | e
      · have hJX := (mem_filter.1 g1).2.1.2
        rw [← hJX, mem_touch] at e; tauto
      · have := (mem_touch.1 (mem_powerset.1 (mem_filter.1 g2).1 e)).2
        simp only [mem_union] at this; tauto
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hp')
      obtain ⟨-, a1, a2, -, -⟩ := glue g1 g2 (empty_subset _)
      obtain ⟨-, b1, b2, -, -⟩ := glue g1' g2' (empty_subset _)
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
  refine le_trans (le_of_eq ?_) (show ((∑ J ∈ Js d k0 X Y t, (Ss d X D Y t J).card : ℕ) : ℝ) ≤ _ by exact_mod_cast h2)
  push_cast
  exact sum_congr rfl fun J _ => by rw [sum_const, nsmul_eq_mul, mul_one]

/-- The sum of the terms of one block against the number of admissible diagrams. -/
theorem block {d k0 : ℕ} {X D Y Th : Finset V} {t : V → ℤ} (hTh : Thᶜ = X ∪ (Y ∪ D)) {z : ℂ} {Λ ω : ℝ}
    (hΛ : 1 ≤ Λ) (hz : ‖z‖ ≤ Λ) (hq : 1 ≤ ‖1 + z‖) (hω : 1 ≤ ω) (hωq : 2 ≤ ω * ‖1 + z‖) (N : ℕ) :
    ∑ J ∈ Js d k0 X Y t, ‖term d k0 (Yp d k0) z X t J D‖ ≤ 2 ^ X.card * Λ ^ (2 * Thᶜ.card * Fintype.card V) *
      ((‖1 + z‖ / 2) ^ (Es t Th).card * ω ^ N * ((univ.filter fun H => Adm d k0 X D Y t H).card : ℝ) +
        ‖1 + z‖ ^ (Es t Th).card * (1 / ‖1 + z‖) ^ N * 2 ^ (2 * Thᶜ.card * Fintype.card V)) := by
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hqd] at hq hωq ⊢
  have hq0 : 0 < q := by linarith
  refine (sum_le_sum fun J hJ => term_norm (z := z) hJ hΛ hz hTh).trans ?_
  rw [← mul_sum, ← hqd]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∀ J ∈ Js d k0 X Y t, ∑ _S ∈ Ss d X D Y t J, q ^ (Fm X D Y t J).card ≤
      (q / 2) ^ (Es t Th).card * ω ^ N * (∑ _S ∈ Ss d X D Y t J, (2 : ℝ) ^ (Fm X D Y t J).card) +
        q ^ (Es t Th).card * (1 / q) ^ N * ∑ _S ∈ Ss d X D Y t J, (1 : ℝ) := by
    intro J _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    rw [mul_one]; exact weight_conv hq hω hωq (card_le_card (Fm_sub hTh)) N
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (cubes_le_adm d k0 X D Y t) (by positivity))
    (mul_le_mul_of_nonneg_left (exposed_count hTh) (by positivity))

/-- **Lemma 9 for the terms of the expansion** (balanced level map). -/
theorem block_nine {d k0 m μ : ℕ} {X D Y Th : Finset V} {t : V → ℤ} (hTh : Thᶜ = X ∪ (Y ∪ D)) (hB : Bal t Th m)
    (hd : Thᶜ.card + 10 * m ≤ d) (hμ : ∀ i, (side t Th i).card ≤ μ) {σ x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1)
    (hσ : (x⁻¹ ^ (8 * m) * (1 + x) ^ Th.card) ^ 2 ≤ σ)
    (hlow : ((16 : ℝ) ^ d * (17 / 16) ^ Th.card) ^ 2 ≤ 2 ^ μ * σ * (1 / 2) ^ (d - Thᶜ.card))
    {z : ℂ} {Λ ω : ℝ} (hΛ : 1 ≤ Λ) (hz : ‖z‖ ≤ Λ) (hq : 1 ≤ ‖1 + z‖) (hω : 1 ≤ ω) (hωq : 2 ≤ ω * ‖1 + z‖) (N : ℕ) :
    ∑ J ∈ Js d k0 X Y t, ‖term d k0 (Yp d k0) z X t J D‖ ≤ 2 ^ X.card * Λ ^ (2 * Thᶜ.card * Fintype.card V) *
      (‖1 + z‖ ^ (Es t Th).card * (ω ^ N *
        (2 ^ (Thᶜ.card * Thᶜ.card) * (12 * (Fintype.card V : ℝ)) ^ Thᶜ.card *
          ((2 ^ μ * σ) ^ Thᶜ.card * ((1 / 2 : ℝ) ^ (d - Thᶜ.card)) ^ (((X ∪ D).card + 2) / 3)) +
        4 * ((2 : ℝ) ^ Th.card) ^ 2 * (1 / 2) ^ (m * m) * 2 ^ (2 * Thᶜ.card * Fintype.card V)) +
        (1 / ‖1 + z‖) ^ N * 2 ^ (2 * Thᶜ.card * Fintype.card V))) := by
  refine (block hTh hΛ hz hq hω hωq N).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  have hq0 : 0 < q := by linarith
  have h2 := nine (d := d) (k0 := k0) hTh hB hd hμ h0 h1 hσ hlow
  have h3 : (q / 2) ^ (Es t Th).card * 2 ^ (Es t Th).card = q ^ (Es t Th).card := by rw [← mul_pow]; congr 1; ring
  refine (add_le_add_left (mul_le_mul_of_nonneg_left h2 (by positivity)) _).trans (le_of_eq ?_)
  rw [← h3]; ring

/-! ## Standard pairs of an unbalanced map -/

theorem card_Es_levels {t : V → ℤ} {Th : Finset V} (hr : ∀ v ∈ Th, 0 ≤ t v ∧ t v ≤ 3) :
    (Es t Th).card + (Lv t Th 0).card * (Lv t Th 3).card =
      ((Lv t Th 0).card + (Lv t Th 2).card) * ((Lv t Th 1).card + (Lv t Th 3).card) := by
  have h : Es t Th = (Lv t Th 0 ×ˢ Lv t Th 1) ∪ ((Lv t Th 1 ×ˢ Lv t Th 2) ∪ (Lv t Th 2 ×ˢ Lv t Th 3)) := by
    ext ⟨u, v⟩
    simp only [mem_Es, mem_union, mem_product, mem_Lv]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := hr u h1; have := hr v h2
      simp only [h1, h2, true_and]; omega
    · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) <;> exact ⟨⟨h1, h3⟩, by omega⟩
  have d1 : Disjoint (Lv t Th 1 ×ˢ Lv t Th 2) (Lv t Th 2 ×ˢ Lv t Th 3) := disjoint_left.2 fun ⟨u, v⟩ h1 h2 => by
    have := (mem_Lv.1 (mem_product.1 h1).1).2; have := (mem_Lv.1 (mem_product.1 h2).1).2; omega
  have d2 : Disjoint (Lv t Th 0 ×ˢ Lv t Th 1) ((Lv t Th 1 ×ˢ Lv t Th 2) ∪ (Lv t Th 2 ×ˢ Lv t Th 3)) :=
    disjoint_left.2 fun ⟨u, v⟩ h1 h2 => by
      have := (mem_Lv.1 (mem_product.1 h1).1).2
      rcases mem_union.1 h2 with h2 | h2 <;> have := (mem_Lv.1 (mem_product.1 h2).1).2 <;> omega
  rw [h, card_union_of_disjoint d2, card_union_of_disjoint d1, card_product, card_product, card_product]; ring

theorem card_levels {t : V → ℤ} {Th : Finset V} (hr : ∀ v ∈ Th, 0 ≤ t v ∧ t v ≤ 3) :
    ((Lv t Th 0).card + (Lv t Th 2).card) + ((Lv t Th 1).card + (Lv t Th 3).card) = Th.card := by
  have h := card_eq_sum_card_fiberwise (f := t) (s := Th) (t := Icc (0 : ℤ) 3) fun v hv => mem_coe.2 (mem_Icc.2 (hr v hv))
  have h2 : (Icc (0 : ℤ) 3) = {0, 1, 2, 3} := by decide
  rw [h2] at h
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  unfold Lv; ring

/-- An unbalanced level map has at most `n²/4 - m²` or at most `4 m n` standard pairs. -/
theorem unbal {t : V → ℤ} {Th : Finset V} {m : ℕ} (hr : ∀ v ∈ Th, 0 ≤ t v ∧ t v ≤ 3) (h : ¬ Bal t Th m) :
    (Es t Th).card + m * m ≤ Th.card ^ 2 / 4 ∨ (Es t Th).card ≤ 4 * m * Th.card := by
  have h1 := card_Es_levels hr
  have h2 := card_levels hr
  by_cases e : m * m ≤ (Lv t Th 0).card * (Lv t Th 3).card
  · left; have := mul_le_N h2; omega
  · right
    have h3 : (Lv t Th 0).card + (Lv t Th 2).card < 4 * m ∨ (Lv t Th 1).card + (Lv t Th 3).card < 4 * m := by
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact h ⟨hr, hc.1, hc.2, not_le.1 e⟩
    have h4 : (Es t Th).card ≤ ((Lv t Th 0).card + (Lv t Th 2).card) * ((Lv t Th 1).card + (Lv t Th 3).card) := by omega
    refine h4.trans ?_
    rcases h3 with h3 | h3
    · exact Nat.mul_le_mul h3.le (by omega)
    · rw [mul_comm]; exact Nat.mul_le_mul h3.le (by omega)

end
end QGCW
#print axioms QGCW.block_nine
#print axioms QGCW.unbal
