import QGCWExp
import QGCFAsymp
import QGCFTools

/-! # Lemma 3, first part: two cores whose levels do not agree

`U = W ∩ W'`, `C = {v ∈ U : s v - s' v = c}`. No edge inside `U` joins `C` to `U \ C`, and both contain at least
`d - 2 k0` elements of each parity. So `H` has few standard pairs inside `U`. -/

namespace QGCW
open Finset Relation Filter QGCF
open scoped Classical
noncomputable section

section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A nonempty set closed under adjacency inside `U` has at least `D` elements of each parity. -/
theorem comp_big {H : Finset (V × V)} {t : V → ℤ} {U C : Finset V} {D : ℕ} (hdeg : ∀ u ∈ U, D ≤ (nb H u ∩ U).card)
    (hD : 1 ≤ D) (hcl : ∀ u v, (u, v) ∈ H → u ∈ U → v ∈ U → (u ∈ C ↔ v ∈ C) ∧ t v = t u + 1) (hs : C ⊆ U)
    (hne : C.Nonempty) : D ≤ (C.filter fun v => Even (t v)).card ∧ D ≤ (C.filter fun v => ¬ Even (t v)).card := by
  have h0 : ∀ u ∈ C, ∀ v ∈ nb H u ∩ U, v ∈ C ∧ (Even (t v) ↔ ¬ Even (t u)) := by
    intro u hu v hv
    obtain ⟨h1, h2⟩ := mem_inter.1 hv
    rcases mem_nb.1 h1 with h | h
    · obtain ⟨h3, h4⟩ := hcl u v h (hs hu) h2
      refine ⟨h3.1 hu, ?_⟩
      rw [h4, Int.even_add_one]
    · obtain ⟨h3, h4⟩ := hcl v u h h2 (hs hu)
      refine ⟨h3.2 hu, ?_⟩
      rw [h4, Int.even_add_one, not_not]
  have h1 : ∀ u ∈ C, Even (t u) → D ≤ (C.filter fun v => ¬ Even (t v)).card := fun u hu he =>
    (hdeg u (hs hu)).trans (card_le_card fun v hv => by
      obtain ⟨a, b⟩ := h0 u hu v hv
      exact mem_filter.2 ⟨a, fun k => b.1 k he⟩)
  have h2 : ∀ u ∈ C, ¬ Even (t u) → D ≤ (C.filter fun v => Even (t v)).card := fun u hu he =>
    (hdeg u (hs hu)).trans (card_le_card fun v hv => by
      obtain ⟨a, b⟩ := h0 u hu v hv
      exact mem_filter.2 ⟨a, b.2 he⟩)
  obtain ⟨u, hu⟩ := hne
  by_cases he : Even (t u)
  · have k := h1 u hu he
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le hD k)
    exact ⟨h2 v (mem_filter.1 hv).1 (mem_filter.1 hv).2, k⟩
  · have k := h2 u hu he
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le hD k)
    exact ⟨k, h1 v (mem_filter.1 hv).1 (mem_filter.1 hv).2⟩

/-- Standard pairs inside `U` that do not join `C` to `U \ C`. -/
def Bs (t : V → ℤ) (U C : Finset V) : Finset (V × V) := (Es t U).filter fun e => e.1 ∈ C ↔ e.2 ∈ C

theorem Bs_card {t : V → ℤ} {U C : Finset V} (hC : C ⊆ U) :
    (Bs t U C).card ≤ (C.filter fun v => Even (t v)).card * (C.filter fun v => ¬ Even (t v)).card +
      ((U \ C).filter fun v => Even (t v)).card * ((U \ C).filter fun v => ¬ Even (t v)).card := by
  rw [← card_product, ← card_product]
  refine le_trans (card_le_card_of_injOn (fun e => if Even (t e.1) then (e.1, e.2) else (e.2, e.1))
    (t := (C.filter fun v => Even (t v)) ×ˢ (C.filter fun v => ¬ Even (t v)) ∪
      ((U \ C).filter fun v => Even (t v)) ×ˢ ((U \ C).filter fun v => ¬ Even (t v))) ?_ ?_) (card_union_le _ _)
  · rintro ⟨u, v⟩ he
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
    obtain ⟨⟨h3, h4⟩, h5⟩ := mem_Es.1 h1
    have h6 : Even (t v) ↔ ¬ Even (t u) := by rw [h5, Int.even_add_one]
    have h2 : u ∈ C ↔ v ∈ C := h2
    refine mem_coe.2 (mem_union.2 ?_)
    by_cases hu : u ∈ C
    · left
      have hv := h2.1 hu
      by_cases hp : Even (t u)
      · simp only [hp, if_true]
        exact mem_product.2 ⟨mem_filter.2 ⟨hu, hp⟩, mem_filter.2 ⟨hv, fun k => h6.1 k hp⟩⟩
      · simp only [hp, if_false]
        exact mem_product.2 ⟨mem_filter.2 ⟨hv, h6.2 hp⟩, mem_filter.2 ⟨hu, hp⟩⟩
    · right
      have hv : v ∉ C := fun k => hu (h2.2 k)
      by_cases hp : Even (t u)
      · simp only [hp, if_true]
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨h3, hu⟩, hp⟩,
          mem_filter.2 ⟨mem_sdiff.2 ⟨h4, hv⟩, fun k => h6.1 k hp⟩⟩
      · simp only [hp, if_false]
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨h4, hv⟩, h6.2 hp⟩, mem_filter.2 ⟨mem_sdiff.2 ⟨h3, hu⟩, hp⟩⟩
  · rintro ⟨u, v⟩ he ⟨u', v'⟩ he' h
    have h5 := (mem_Es.1 (mem_filter.1 (mem_coe.1 he)).1).2
    have h5' := (mem_Es.1 (mem_filter.1 (mem_coe.1 he')).1).2
    dsimp only at h
    split_ifs at h with a b b
    · exact h
    · obtain ⟨e1, e2⟩ := Prod.mk.inj h
      rw [e1, e2] at h5; omega
    · obtain ⟨e1, e2⟩ := Prod.mk.inj h
      rw [e1, e2] at h5; omega
    · obtain ⟨e1, e2⟩ := Prod.mk.inj h
      rw [e1, e2]

/-- `|Bs| ≤ |U|² / 4 - 2 D²`. -/
theorem Bs_le {t : V → ℤ} {U C : Finset V} (hC : C ⊆ U) {D : ℕ} (h1 : D ≤ (C.filter fun v => Even (t v)).card)
    (h2 : D ≤ (C.filter fun v => ¬ Even (t v)).card) (h3 : D ≤ ((U \ C).filter fun v => Even (t v)).card)
    (h4 : D ≤ ((U \ C).filter fun v => ¬ Even (t v)).card) :
    ((Bs t U C).card : ℝ) + 2 * (D : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 / 4 := by
  have a1 := Bs_card (t := t) hC
  have a2 := card_filter_add_card_filter_not (s := C) (fun v => Even (t v))
  have a3 := card_filter_add_card_filter_not (s := U \ C) (fun v => Even (t v))
  have a4 := card_sdiff_add_card_eq_card hC
  generalize (C.filter fun v => Even (t v)).card = p at *
  generalize (C.filter fun v => ¬ Even (t v)).card = q at *
  generalize ((U \ C).filter fun v => Even (t v)).card = p' at *
  generalize ((U \ C).filter fun v => ¬ Even (t v)).card = q' at *
  have b1 : ((Bs t U C).card : ℝ) ≤ p * q + p' * q' := by exact_mod_cast a1
  have b2 : (U.card : ℝ) = p + q + (p' + q') := by
    have : U.card = p + q + (p' + q') := by omega
    exact_mod_cast this
  have c1 : (D : ℝ) ≤ p := by exact_mod_cast h1
  have c2 : (D : ℝ) ≤ q := by exact_mod_cast h2
  have c3 : (D : ℝ) ≤ p' := by exact_mod_cast h3
  have c4 : (D : ℝ) ≤ q' := by exact_mod_cast h4
  have c0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have d1 := mul_le_mul c1 c4 c0 (c0.trans c1)
  have d2 := mul_le_mul c3 c2 c0 (c0.trans c3)
  rw [b2]
  nlinarith [sq_nonneg ((p : ℝ) + p' - q - q')]

/-- Two cores that do not agree: `H` lies in a small set of pairs, given by `U`, `t`, `C`. -/
theorem two_cores {d k0 : ℕ} {H : Finset (V × V)} {s s' : V → ℤ} {W W' : Finset V} (h : Core d k0 H s W)
    (h' : Core d k0 H s' W') (hne : ¬ Eqv (W ∩ W') s s') (hd : 2 * k0 + 1 ≤ d) :
    ∃ (U : Finset V) (t : V → ℤ) (C : Finset V), Uᶜ.card ≤ 2 * k0 ∧ (∀ v, 0 ≤ t v ∧ t v ≤ 3) ∧
      ((Bs t U C).card : ℝ) + 2 * ((d - 2 * k0 : ℕ) : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 / 4 ∧
      H ⊆ touch univ Uᶜ ∪ Bs t U C := by
  obtain ⟨U, hU⟩ : ∃ U, U = W ∩ W' := ⟨_, rfl⟩
  have hUW : U ⊆ W := by rw [hU]; exact inter_subset_left
  have hUW' : U ⊆ W' := by rw [hU]; exact inter_subset_right
  have hUc : Uᶜ.card ≤ 2 * k0 := by
    have h1 : Uᶜ ⊆ Wᶜ ∪ W'ᶜ := by
      rw [hU]; intro v hv
      simp only [mem_compl, mem_inter, mem_union, not_and_or] at hv ⊢; exact hv
    have := (card_le_card h1).trans (card_union_le _ _)
    have := h.size; have := h'.size; omega
  obtain ⟨m, hm⟩ := h.lev
  obtain ⟨t, ht, c1, hc1⟩ := exists_lev (O := U) ⟨m, fun v hv => hm v (hUW hv)⟩
  rw [← hU] at hne
  have hUne : ∃ u0, u0 ∈ U := by
    by_contra hc
    exact hne ⟨0, fun v hv => absurd ⟨v, hv⟩ hc⟩
  obtain ⟨u0, hu0⟩ := hUne
  obtain ⟨v0, hv0, hv0'⟩ : ∃ v0 ∈ U, s v0 - s' v0 ≠ s u0 - s' u0 := by
    by_contra hc
    push_neg at hc
    exact hne ⟨s u0 - s' u0, fun v hv => by have := hc v hv; omega⟩
  obtain ⟨C, hC⟩ : ∃ C, C = U.filter fun v => s v - s' v = s u0 - s' u0 := ⟨_, rfl⟩
  have hCU : C ⊆ U := by rw [hC]; exact filter_subset _ _
  have hcl : ∀ u v, (u, v) ∈ H → u ∈ U → v ∈ U → (u ∈ C ↔ v ∈ C) ∧ t v = t u + 1 := by
    intro u v e hu hv
    have e1 := h.lay.std u v e (hUW hu) (hUW hv)
    have e2 := h'.lay.std u v e (hUW' hu) (hUW' hv)
    have e3 := hc1 u hu; have e4 := hc1 v hv
    refine ⟨?_, by omega⟩
    rw [hC, mem_filter, mem_filter]
    constructor
    · rintro ⟨-, k⟩; exact ⟨hv, by omega⟩
    · rintro ⟨-, k⟩; exact ⟨hu, by omega⟩
  have hcl' : ∀ u v, (u, v) ∈ H → u ∈ U → v ∈ U → (u ∈ U \ C ↔ v ∈ U \ C) ∧ t v = t u + 1 := by
    intro u v e hu hv
    obtain ⟨k1, k2⟩ := hcl u v e hu hv
    refine ⟨?_, k2⟩
    rw [Finset.mem_sdiff, Finset.mem_sdiff, k1]
    exact ⟨fun k => ⟨hv, k.2⟩, fun k => ⟨hu, k.2⟩⟩
  have hdeg : ∀ u ∈ U, d - 2 * k0 ≤ (nb H u ∩ U).card := by
    intro u hu
    have k1 := h.deg u (hUW hu)
    have k2 := card_sdiff_add_card_inter (nb H u) U
    have k3 : (nb H u \ U).card ≤ Uᶜ.card := card_le_card fun v hv => mem_compl.2 (mem_sdiff.1 hv).2
    omega
  obtain ⟨b1, b2⟩ := comp_big hdeg (by omega) hcl hCU ⟨u0, by rw [hC]; exact mem_filter.2 ⟨hu0, rfl⟩⟩
  obtain ⟨b3, b4⟩ := comp_big hdeg (by omega) hcl' sdiff_subset
    ⟨v0, mem_sdiff.2 ⟨hv0, by rw [hC, mem_filter]; exact fun k => hv0' k.2⟩⟩
  refine ⟨U, t, C, hUc, (mem_Lev.1 ht).1, Bs_le hCU b1 b2 b3 b4, ?_⟩
  rintro ⟨a, b⟩ hab
  by_cases k : a ∈ U ∧ b ∈ U
  · obtain ⟨k1, k2⟩ := hcl a b hab k.1 k.2
    exact mem_union_right _ (mem_filter.2 ⟨mem_Es.2 ⟨k, k2⟩, k1⟩)
  · refine mem_union_left _ (mem_touch.2 ⟨mem_univ _, ?_⟩)
    rw [mem_compl, mem_compl]; tauto

theorem touch_univ_le (W : Finset V) : (touch (univ : Finset (V × V)) W).card ≤ 2 * W.card * Fintype.card V := by
  have h1 : touch (univ : Finset (V × V)) W ⊆ W ×ˢ univ ∪ univ ×ˢ W := by
    rintro ⟨a, b⟩ h
    have := (mem_touch.1 h).2
    simp only [mem_union, mem_product, mem_univ, and_true, true_and]; exact this
  refine (card_le_card h1).trans ((card_union_le _ _).trans (le_of_eq ?_))
  rw [card_product, card_product, card_univ]; ring

end gen

/-- **Lemma 3, two cores.** -/
theorem two_cores_few {η0 : ℝ} (h0 : 0 < η0) (h1 : η0 ≤ 1 / 100000) : ∀ᶠ n : ℕ in atTop,
    (((diags n).filter fun H => ∃ s W s' W', Core (n / 100) ⌊η0 * n⌋₊ H s W ∧ Core (n / 100) ⌊η0 * n⌋₊ H s' W' ∧
      ¬ Eqv (W ∩ W') s s').card : ℝ) ≤ 2 ^ ((1 / 4 - 1 / 20000 : ℝ) * (n : ℝ) ^ 2) := by
  filter_upwards [ev_ge 100000000] with n hn
  obtain ⟨d, hd⟩ : ∃ d, d = n / 100 := ⟨_, rfl⟩
  obtain ⟨k0, hk⟩ : ∃ k0, k0 = ⌊η0 * n⌋₊ := ⟨_, rfl⟩
  rw [← hd, ← hk]
  have hk1 : (k0 : ℝ) ≤ 1 / 100000 * n := by
    rw [hk]; refine (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n))
  have hd1 : (n : ℝ) / 100 - 1 ≤ d := by
    have : n < 100 * d + 100 := by omega
    have : (n : ℝ) < 100 * d + 100 := by exact_mod_cast this
    linarith
  have hdk : 2 * k0 + 1 ≤ d := by
    have : (2 * k0 + 1 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hD : (97 / 10000 : ℝ) * n ≤ ((d - 2 * k0 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  obtain ⟨I, hI⟩ : ∃ I : Finset (Finset (Fin n) × (Fin n → ℤ) × Finset (Fin n)), I =
    ((univ : Finset (Finset (Fin n))) ×ˢ ((Fintype.piFinset fun _ => Icc (0 : ℤ) 3) ×ˢ
      (univ : Finset (Finset (Fin n))))).filter fun q => q.1ᶜ.card ≤ 2 * k0 ∧
      ((Bs q.2.1 q.1 q.2.2).card : ℝ) + 2 * ((d - 2 * k0 : ℕ) : ℝ) ^ 2 ≤ (q.1.card : ℝ) ^ 2 / 4 := ⟨_, rfl⟩
  have hIc : (I.card : ℝ) ≤ 2 ^ (4 * (n : ℝ)) := by
    have a : I.card ≤ 2 ^ n * (4 ^ n * 2 ^ n) := by
      rw [hI]; refine (card_filter_le _ _).trans (le_of_eq ?_)
      rw [card_product, card_product, card_univ, Fintype.card_finset, Fintype.card_fin, Fintype.card_piFinset,
        prod_const, card_univ, Fintype.card_fin]
      simp
    have b : (2 : ℝ) ^ (4 * (n : ℝ)) = 2 ^ n * (4 ^ n * 2 ^ n) := by
      rw [show (4 : ℝ) * n = ((4 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    rw [b]; exact_mod_cast a
  have hsub : ((diags n).filter fun H => ∃ s W s' W', Core d k0 H s W ∧ Core d k0 H s' W' ∧ ¬ Eqv (W ∩ W') s s') ⊆
      I.biUnion fun q => (touch univ q.1ᶜ ∪ Bs q.2.1 q.1 q.2.2).powerset := by
    intro H hH
    obtain ⟨-, s, W, s', W', a1, a2, a3⟩ := mem_filter.1 hH
    obtain ⟨U, t, C, b1, b2, b3, b4⟩ := two_cores a1 a2 a3 hdk
    refine mem_biUnion.2 ⟨(U, t, C), ?_, mem_powerset.2 b4⟩
    rw [hI]
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_product.2 ⟨Fintype.mem_piFinset.2 fun v => mem_Icc.2 (b2 v),
      mem_univ _⟩⟩, b1, b3⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hone : ∀ q ∈ I, (((touch univ q.1ᶜ ∪ Bs q.2.1 q.1 q.2.2).powerset.card : ℕ) : ℝ) ≤
      2 ^ ((1 / 4 : ℝ) * (n : ℝ) ^ 2 - 147 / 1000000 * (n : ℝ) ^ 2) := by
    intro q hq
    rw [hI] at hq
    obtain ⟨-, a1, a2⟩ := mem_filter.1 hq
    rw [card_powerset]; push_cast
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have b1 : ((touch univ q.1ᶜ ∪ Bs q.2.1 q.1 q.2.2).card : ℝ) ≤ 4 * k0 * n + (Bs q.2.1 q.1 q.2.2).card := by
      have k1 := touch_univ_le q.1ᶜ
      rw [Fintype.card_fin] at k1
      have k2 : (touch univ q.1ᶜ).card ≤ 4 * k0 * n := k1.trans (Nat.mul_le_mul_right n (by omega))
      have k3 := (card_union_le (touch univ q.1ᶜ) (Bs q.2.1 q.1 q.2.2)).trans (Nat.add_le_add_right k2 _)
      exact_mod_cast k3
    have b2 : (q.1.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_le_n _) 2
    have b3 := pow_le_pow_left₀ (by positivity) hD 2
    have b4 := mul_le_mul_of_nonneg_right hk1 hn0
    rw [mul_pow] at b3
    norm_num at b3
    nlinarith
  calc _ ≤ ((I.biUnion fun q => (touch univ q.1ᶜ ∪ Bs q.2.1 q.1 q.2.2).powerset).card : ℝ) := card_mono_real hsub
    _ ≤ ∑ q ∈ I, (((touch univ q.1ᶜ ∪ Bs q.2.1 q.1 q.2.2).powerset.card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ I.card * 2 ^ ((1 / 4 : ℝ) * (n : ℝ) ^ 2 - 147 / 1000000 * (n : ℝ) ^ 2) := by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ hone
    _ ≤ 2 ^ (4 * (n : ℝ)) * 2 ^ ((1 / 4 : ℝ) * (n : ℝ) ^ 2 - 147 / 1000000 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hIc (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      nlinarith

end
end QGCW
#print axioms QGCW.two_cores_few
