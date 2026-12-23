import QGCWsReason

/-! # Step S4: many exceptional elements, case (A1)

Every diagram of the case has a core `(s, W)`; then either the standard pairs are few, or the base is not quasi-random, or
`g` elements of `W` have low degree, or `g` elements of `W` are paired with partners outside the set. -/

namespace QGCW
open Finset Filter
open scoped Classical
noncomputable section
section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem few_std {E : Finset (V × V)} {W : Finset V} {k0 : ℕ} (hk : Wᶜ.card ≤ k0) (𝓗 : Finset (Finset (V × V)))
    (h : ∀ H ∈ 𝓗, inn H W ⊆ E) : 𝓗.card ≤ 2 ^ (2 * k0 * Fintype.card V + E.card) := by
  have h1 : 𝓗 ⊆ (touch univ Wᶜ ∪ E).powerset := fun H hH => mem_powerset.2 fun ⟨a, b⟩ e => by
    by_cases hab : a ∈ W ∧ b ∈ W
    · exact mem_union_right _ (h H hH (mem_inn.2 ⟨e, hab⟩))
    · refine mem_union_left _ (mem_touch.2 ⟨mem_univ _, ?_⟩)
      rw [mem_compl, mem_compl]; tauto
  refine (card_le_card h1).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_touch_le _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))) _))

theorem few_notQR {s : V → ℤ} {W : Finset V} {k0 m : ℕ} (hm : 0 < m) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) (hk : Wᶜ.card ≤ k0)
    (𝓗 : Finset (Finset (V × V))) (h : ∀ H ∈ 𝓗, inn H W ⊆ Es s W ∧ ¬ QR (inn H W) s W m) :
    (𝓗.card : ℝ) ≤ 4 * ((2 : ℝ) ^ W.card) ^ 2 * (2 ^ (Es s W).card * (1 / 2) ^ (m * m)) * 2 ^ (2 * k0 * Fintype.card V) := by
  have h1 : 𝓗.card = ∑ S ∈ (Es s W).powerset.filter (fun S => ¬ QR S s W m), (𝓗.filter fun H => inn H W = S).card :=
    card_eq_sum_card_fiberwise fun H hH => mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 (h H hH).1, (h H hH).2⟩)
  have h2 : 𝓗.card ≤ ((Es s W).powerset.filter fun S => ¬ QR S s W m).card * 2 ^ (2 * k0 * Fintype.card V) :=
    h1.trans_le ((sum_le_sum fun S _ => (card_le_card (filter_subset_filter _ (subset_univ _))).trans
      ((trivial_count W S).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))))).trans
      (le_of_eq (by rw [sum_const, smul_eq_mul])))
  refine (Nat.cast_le.2 h2).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (not_QR_count hm hr) (by positivity)

theorem bd {β : Type*} (A : Finset β) {r : ℝ} (hr : 0 ≤ r) (h : A.Nonempty → (A.card : ℝ) ≤ r) : (A.card : ℝ) ≤ r := by
  rcases A.eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simpa using hr
  · exact h h0

/-- `d - 2 k0` pairs at `x` are known not to be edges. -/
def Pair (d k0 : ℕ) (s : V → ℤ) (W : Finset V) (H : Finset (V × V)) (x y : V) : Prop :=
  ∃ R : Finset V, R.card ≤ k0 ∧ d ≤ (nb H y ∩ (W \ R)).card + 2 * k0 ∧
    ∀ w ∈ nb H y ∩ (W \ R), Odd (s w - s x) ∧ (x, w) ∉ H ∧ (w, x) ∉ H

/-- The four cases for one choice of `(s, W, I, y)`. -/
def Case (d k0 m g N : ℕ) (s : V → ℤ) (W I : Finset V) (y : V → V) (H : Finset (V × V)) : Prop :=
  (Wᶜ.card ≤ k0 ∧ (∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) ∧ inn H W ⊆ Es s W) ∧
  ((Es s W).card + m * m ≤ N ∨ ¬ QR (inn H W) s W m ∨ ((I ⊆ W ∧ I.card = g) ∧ ∀ u ∈ I, (nb H u).card < d) ∨
    ((I ⊆ W ∧ I.card = g ∧ ∀ x ∈ I, y x ∉ I) ∧ ∀ x ∈ I, Pair d k0 s W H x (y x)))

/-- Every diagram of (A1) is in one of the cases. -/
theorem cover {d k0 m g N : ℕ} {X : Finset V} {t : V → ℤ} {H : Finset (V × V)} (hD : IsDiag H) (hG : Good d k0 H)
    (hψ : psi d k0 X t H ≠ 0) (w1 : 2 * k0 + 2 * m ≤ d) (w3 : 4 * g + k0 ≤ X.card) (w4 : k0 ≤ 2 * m)
    (w5 : Fintype.card V ^ 2 / 4 ≤ N) (w6 : 8 * m * Fintype.card V + m * m ≤ N) :
    ∃ s : V → ℤ, (∀ v, 0 ≤ s v ∧ s v ≤ 3) ∧ ∃ W I y, Case d k0 m g N s W I y H := by
  obtain ⟨s', W, hc'⟩ := hG.1
  obtain ⟨c, hc⟩ := hc'.lev
  obtain ⟨s, hs⟩ : ∃ s : V → ℤ, s = fun v => if v ∈ W then s' v - c else 0 := ⟨_, rfl⟩
  have hsW : ∀ v ∈ W, s v = s' v + -c := fun v hv => by rw [hs]; simp only [hv, if_true]; ring
  have hcs : Core d k0 H s W := core_J.2 ((core_J.1 hc').shift (-c) hsW)
  have hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3 := fun v hv => by have := hc v hv; rw [hsW v hv]; omega
  have hr' : ∀ v, 0 ≤ s v ∧ s v ≤ 3 := fun v => by
    by_cases hv : v ∈ W
    · exact hr v hv
    · rw [hs]; simp only [hv, if_false]; omega
  have hstd : inn H W ⊆ Es s W := fun ⟨a, b⟩ e => by
    obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
    exact mem_Es.2 ⟨⟨e2, e3⟩, hcs.lay.std a b e1 e2 e3⟩
  have h0 : Wᶜ.card ≤ k0 ∧ (∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) ∧ inn H W ⊆ Es s W := ⟨hcs.size, hr, hstd⟩
  refine ⟨s, hr', W, ?_⟩
  by_cases hA : (Es s W).card + m * m ≤ N
  · exact ⟨∅, id, h0, Or.inl hA⟩
  by_cases hQ : QR (inn H W) s W m
  swap
  · exact ⟨∅, id, h0, Or.inr (Or.inl hQ)⟩
  have hQ' : QR H s W m := fun l A hA' B hB' h1 h2 => by
    obtain ⟨a, ha, b, hb, e⟩ := hQ l A hA' B hB' h1 h2
    exact ⟨a, ha, b, hb, (mem_inn.1 e).1⟩
  have hWn := card_le_univ W
  have hWN : W.card ^ 2 / 4 ≤ N := (Nat.div_le_div_right (Nat.pow_le_pow_left hWn 2)).trans w5
  have hmW : m * W.card ≤ m * Fintype.card V := Nat.mul_le_mul_left m hWn
  have B1 : Bal s W m := by
    by_contra h
    rcases unbal hr h with h | h
    · exact hA (h.trans hWN)
    · exact hA (by nlinarith)
  have B2 : Bal s W (2 * m) := by
    by_contra h
    rcases unbal hr h with h | h
    · exact hA (by nlinarith [h.trans hWN])
    · exact hA (by nlinarith)
  have hB : ∀ Th ⊆ W, (W \ Th).card ≤ k0 → Bal s Th m := fun Th hT hT2 => by
    have lv : ∀ l, (Lv s W l).card ≤ (Lv s Th l).card + k0 := fun l => by
      refine (card_le_card (t := Lv s Th l ∪ (W \ Th)) fun v hv => ?_).trans ((card_union_le _ _).trans (by omega))
      obtain ⟨h1, h2⟩ := mem_Lv.1 hv
      by_cases h3 : v ∈ Th
      · exact mem_union_left _ (mem_Lv.2 ⟨h3, h2⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨h1, h3⟩)
    refine ⟨fun v hv => hr v (hT hv), ?_, ?_, lt_of_le_of_lt (Nat.mul_le_mul (card_le_card (filter_subset_filter _ hT))
      (card_le_card (filter_subset_filter _ hT))) B1.ends⟩
    · have := lv 0; have := lv 2; have := B2.even; omega
    · have := lv 1; have := lv 3; have := B2.odd; omega
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = (X ∩ W).filter fun x => (nb H x).card < d := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = (X ∩ W).filter fun x => ¬ (nb H x).card < d := ⟨_, rfl⟩
  have c1 : (X ∩ W).card ≤ A1.card + A2.card := by
    refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
    rw [mem_union, hA1, hA2, mem_filter, mem_filter]; tauto
  have c2 : X.card ≤ (X ∩ W).card + k0 := by
    have h1 := card_sdiff_add_card_inter X W
    have h2 : (X \ W).card ≤ Wᶜ.card := card_le_card fun v hv => mem_compl.2 (mem_sdiff.1 hv).2
    have := hcs.size; omega
  by_cases h1 : g ≤ A1.card
  · obtain ⟨I, hI, hIg⟩ := exists_subset_card_eq h1
    refine ⟨I, id, h0, Or.inr (Or.inr (Or.inl ⟨⟨fun v hv => ?_, hIg⟩, fun u hu => ?_⟩))⟩
    · have := hI hv; rw [hA1] at this; exact (mem_inter.1 (mem_filter.1 this).1).2
    · have := hI hu; rw [hA1] at this; exact (mem_filter.1 this).2
  · have hy : ∀ x, ∃ y, x ∈ A2 → y ≠ x ∧ Pair d k0 s W H x y := fun x => by
      by_cases hx : x ∈ A2
      · have h2 := hx
        rw [hA2] at h2
        obtain ⟨h3, h4⟩ := mem_filter.1 h2
        obtain ⟨h5, h6⟩ := mem_inter.1 h3
        rcases reason_core hD hG hψ hcs hr hB hQ' w1 h5 h6 with h | ⟨y, h7, h8⟩
        · exact absurd h h4
        · exact ⟨y, fun _ => ⟨h7, h8⟩⟩
      · exact ⟨x, fun h => absurd h hx⟩
    choose y hy using hy
    obtain ⟨I0, hI0, hI1, hI2⟩ := indep y A2.card A2 le_rfl fun x hx => (hy x hx).1
    obtain ⟨I, hI, hIg⟩ := exists_subset_card_eq (show g ≤ I0.card by omega)
    refine ⟨I, y, h0, Or.inr (Or.inr (Or.inr ⟨⟨fun v hv => ?_, hIg, fun x hx h => hI2 x (hI hx) (hI h)⟩,
      fun x hx => (hy x (hI0 (hI hx))).2⟩))⟩
    have := hI0 (hI hv); rw [hA2] at this; exact (mem_inter.1 (mem_filter.1 this).1).2

set_option maxHeartbeats 2000000 in
/-- The number of diagrams in the four cases, for one choice of `(s, W, I, y)`. -/
theorem case_count {d k0 m g N : ℕ} (hm : 0 < m) (hgd : 2 * k0 + g ≤ d) {R : ℝ}
    (w5 : Fintype.card V ^ 2 / 4 ≤ N)
    (e1 : 2 * (k0 : ℝ) * Fintype.card V + N - (m : ℝ) * m + (2 + 2 * Fintype.card V) ≤ R)
    (e2 : 2 * (k0 : ℝ) * Fintype.card V + (Fintype.card V : ℝ) ^ 2 / 4 - 9 / 40 * (Fintype.card V : ℝ) * g + 4 * (2 * d * g) ≤ R)
    (e3 : 2 * (k0 : ℝ) * Fintype.card V + (Fintype.card V : ℝ) ^ 2 / 4 + 8 * k0 * g - 9 / 10 * (g : ℝ) * (d - 2 * k0 - g) ≤ R)
    (s : V → ℤ) (W I : Finset V) (y : V → V) :
    ((univ.filter fun H => Case d k0 m g N s W I y H).card : ℝ) ≤ 4 * (2 : ℝ) ^ R := by
  have hR : (0 : ℝ) ≤ (2 : ℝ) ^ R := Real.rpow_nonneg (by norm_num) _
  have hn0 : (0 : ℝ) ≤ Fintype.card V := by positivity
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : Finset (V × V) → Prop, Z0 = fun H => Wᶜ.card ≤ k0 ∧ (∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) ∧ inn H W ⊆ Es s W := ⟨_, rfl⟩
  obtain ⟨fA, hfA⟩ : ∃ f, f = univ.filter fun H => Z0 H ∧ (Es s W).card + m * m ≤ N := ⟨_, rfl⟩
  obtain ⟨fB, hfB⟩ : ∃ f, f = univ.filter fun H => Z0 H ∧ ¬ QR (inn H W) s W m := ⟨_, rfl⟩
  obtain ⟨fC, hfC⟩ : ∃ f, f = univ.filter fun H => Z0 H ∧ (I ⊆ W ∧ I.card = g) ∧ ∀ u ∈ I, (nb H u).card < d := ⟨_, rfl⟩
  obtain ⟨fD, hfD⟩ : ∃ f, f = univ.filter fun H => Z0 H ∧ (I ⊆ W ∧ I.card = g ∧ ∀ x ∈ I, y x ∉ I) ∧ ∀ x ∈ I, Pair d k0 s W H x (y x) := ⟨_, rfl⟩
  have hsub : (univ.filter fun H => Case d k0 m g N s W I y H) ⊆ (fA ∪ fB) ∪ (fC ∪ fD) := fun H hH => by
    obtain ⟨h1, h2⟩ := (mem_filter.1 hH).2
    rw [mem_union, mem_union, mem_union, hfA, hfB, hfC, hfD, hZ0]
    simp only [mem_filter, mem_univ, true_and]
    tauto
  have hEs : (Es s W).card ≤ N :=
    (card_le_card (Es_sub_Eo s W)).trans ((card_Eo s W).trans ((Nat.div_le_div_right (Nat.pow_le_pow_left (card_le_univ W) 2)).trans w5))
  have bA : (fA.card : ℝ) ≤ (2 : ℝ) ^ R := bd _ hR fun ⟨H0, h0⟩ => by
    rw [hfA] at h0
    obtain ⟨h1, h2⟩ := (mem_filter.1 h0).2
    rw [hZ0] at h1
    have h3 := few_std (E := Es s W) h1.1 fA fun H hH => by
      rw [hfA] at hH; have := (mem_filter.1 hH).2.1; rw [hZ0] at this; exact this.2.2
    have h4 : (fA.card : ℝ) ≤ 2 ^ (2 * k0 * Fintype.card V + (Es s W).card) := by exact_mod_cast h3
    refine h4.trans (pw (by norm_num) two_one.le ?_)
    have h5 : ((Es s W).card : ℝ) + m * m ≤ N := by exact_mod_cast h2
    push_cast; linarith
  have bB : (fB.card : ℝ) ≤ (2 : ℝ) ^ R := bd _ hR fun ⟨H0, h0⟩ => by
    rw [hfB] at h0
    obtain ⟨h1, h2⟩ := (mem_filter.1 h0).2
    rw [hZ0] at h1
    refine (few_notQR (k0 := k0) hm h1.2.1 h1.1 fB fun H hH => ?_).trans ?_
    · rw [hfB] at hH; obtain ⟨g1, g2⟩ := (mem_filter.1 hH).2; rw [hZ0] at g1; exact ⟨g1.2.2, g2⟩
    · have h5 : ((Es s W).card : ℝ) ≤ N := by exact_mod_cast hEs
      have h6 : (W.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ W
      have h7 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
      refine (mm (mm (mm h7 (pw (E := 2 * (W.card : ℝ)) (by positivity)
        (pw (E := (W.card : ℝ)) (by norm_num) two_one.le (by linarith)) (le_of_eq (by push_cast; ring))) (by positivity))
        (mm (pw (E := ((Es s W).card : ℝ)) (by norm_num) two_one.le (by linarith))
          (pw (E := -((m : ℝ) * m)) (by norm_num) half_neg.le (le_of_eq (by push_cast; ring))) (by positivity)) (by positivity))
        (pw (E := 2 * (k0 : ℝ) * Fintype.card V) (by norm_num) two_one.le (le_of_eq (by push_cast; ring))) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have bC : (fC.card : ℝ) ≤ (2 : ℝ) ^ R := bd _ hR fun ⟨H0, h0⟩ => by
    rw [hfC] at h0
    obtain ⟨h1, ⟨h2, h3⟩, -⟩ := (mem_filter.1 h0).2
    rw [hZ0] at h1
    refine (few_low (s := s) h2 (k0 := k0) (M := 2 * d * g) h1.1 fC fun H hH => ?_).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    · rw [hfC] at hH
      obtain ⟨g1, -, g2⟩ := (mem_filter.1 hH).2
      rw [hZ0] at g1
      refine ⟨g1.2.2.trans (Es_sub_Eo s W), (touch_card_le H I).trans ?_⟩
      refine (sum_le_card_nsmul I _ (2 * d) fun u hu => Nat.mul_le_mul_left 2 (g2 u hu).le).trans ?_
      rw [smul_eq_mul, h3, mul_comm]
    · rw [h3]; push_cast; exact e2
  have bD : (fD.card : ℝ) ≤ (2 : ℝ) ^ R := bd _ hR fun ⟨H0, h0⟩ => by
    rw [hfD] at h0
    obtain ⟨h1, ⟨h2, h3, h4⟩, -⟩ := (mem_filter.1 h0).2
    rw [hZ0] at h1
    refine (few_part (s := s) (d := d) h1.2.1 h2 h4 h1.1 (by rw [h3]; exact hgd) fD fun H hH => ?_).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    · rw [hfD] at hH
      obtain ⟨g1, -, g2⟩ := (mem_filter.1 hH).2
      rw [hZ0] at g1
      exact ⟨g1.2.2.trans (Es_sub_Eo s W), g2⟩
    · rw [h3]; exact e3
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have h2 : ((univ.filter fun H => Case d k0 m g N s W I y H).card : ℝ) ≤ (fA.card + fB.card) + (fC.card + fD.card) := by
    exact_mod_cast h1
  linarith

end gen

/-- (A1) for every bound `k0` on the size of the complement of a core. -/
theorem X_many_k : ∀ᶠ n : ℕ in atTop, ∀ k0 : ℕ, (k0 : ℝ) ≤ 1 / (2 * 10 ^ 22) * n → ∀ (X : Finset (Fin n)) (t : Fin n → ℤ),
    1 / (2 * 10 ^ 17) * (n : ℝ) < X.card →
    (((diags n).filter fun H => Good (n / 100) k0 H ∧ psi (n / 100) k0 X t H ≠ 0).card : ℝ) ≤
      (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 21) * (n : ℝ) ^ 2) := by
  filter_upwards [lin_exp 1 (show (0 : ℝ) < 1 / 10 ^ 22 by norm_num), eventually_ge_atTop (10 ^ 30)] with n hln hn k0 hk0 X t hX
  have hn' : (10 : ℝ) ^ 30 ≤ n := by exact_mod_cast hn
  rw [one_mul] at hln
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈(1 / 10 ^ 7 : ℝ) * n⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 / 10 ^ 7 * (n : ℝ) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 1 / 10 ^ 7 * n + 1 := by rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨g, hg⟩ : ∃ g, g = ⌊(1 / (16 * 10 ^ 17) : ℝ) * n⌋₊ := ⟨_, rfl⟩
  have hg1 : (g : ℝ) ≤ 1 / (16 * 10 ^ 17) * n := by rw [hg]; exact Nat.floor_le (by positivity)
  have hg2 : 1 / (16 * 10 ^ 17) * (n : ℝ) - 1 ≤ g := by
    have := Nat.lt_floor_add_one ((1 / (16 * 10 ^ 17) : ℝ) * n); rw [← hg] at this; linarith
  obtain ⟨hd1, hd2⟩ := d_real n
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hg0 : (0 : ℝ) ≤ g := by positivity
  have nn : (n : ℝ) * 10 ^ 30 ≤ n * n := mul_le_mul_of_nonneg_left hn' hn0
  have w1 : 2 * k0 + 2 * m ≤ n / 100 := by
    have : ((2 * k0 + 2 * m : ℕ) : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have w2 : 2 * k0 + g ≤ n / 100 := by
    have : ((2 * k0 + g : ℕ) : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have w3 : 4 * g + k0 ≤ X.card := by
    have : ((4 * g + k0 : ℕ) : ℝ) ≤ X.card := by push_cast; linarith
    exact_mod_cast this
  have w4 : k0 ≤ 2 * m := by
    have : ((k0 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have w5 : m * 10 ^ 6 ≤ n := by
    have : ((m * 10 ^ 6 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have w6 : 8 * m * n + m * m ≤ n ^ 2 / 4 := by
    have a1 := Nat.mul_le_mul_right n w5
    have a2 : m * m ≤ m * n := Nat.mul_le_mul_left m (by omega)
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (n : ℝ) ^ 2 / 4 - 2 / 10 ^ 21 * (n * n) := ⟨_, rfl⟩
  have p1 : (k0 : ℝ) * n ≤ 1 / (2 * 10 ^ 22) * (n * n) := by have := mul_le_mul_of_nonneg_right hk0 hn0; linarith
  have p2 : 1 / 10 ^ 14 * ((n : ℝ) * n) ≤ (m : ℝ) * m := by
    have := mul_le_mul hm1 hm1 (by positivity) (by positivity); linarith
  have p3 : 1 / (16 * 10 ^ 17) * ((n : ℝ) * n) - n ≤ n * g := by have := mul_le_mul_of_nonneg_left hg2 hn0; linarith
  have p4 : ((n / 100 : ℕ) : ℝ) * g ≤ 1 / 100 * (n * g) := by have := mul_le_mul_of_nonneg_right hd2 hg0; linarith
  have p5 : (k0 : ℝ) * g ≤ 1 / (2 * 10 ^ 22) * (n * g) := by have := mul_le_mul_of_nonneg_right hk0 hg0; linarith
  have p6 : 1 / 120 * ((n : ℝ) * g) ≤ g * (((n / 100 : ℕ) : ℝ) - 2 * k0 - g) := by
    have := mul_le_mul_of_nonneg_left (show 1 / 120 * (n : ℝ) ≤ ((n / 100 : ℕ) : ℝ) - 2 * k0 - g by linarith) hg0; linarith
  have p7 : (0 : ℝ) ≤ n * g := by positivity
  have hN : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have := Nat.cast_div_le (α := ℝ) (m := n ^ 2) (n := 4); push_cast at this; exact this
  obtain ⟨f, hf⟩ : ∃ f : ((Fin n → ℤ) × Finset (Fin n)) × (Finset (Fin n) × (Fin n → Fin n)) → Finset (Finset (Fin n × Fin n)),
    f = fun q => univ.filter fun H => Case (n / 100) k0 m g (n ^ 2 / 4) q.1.1 q.1.2 q.2.1 q.2.2 H := ⟨_, rfl⟩
  have hsub : ((diags n).filter fun H => Good (n / 100) k0 H ∧ psi (n / 100) k0 X t H ≠ 0) ⊆
      ((F4 n ×ˢ univ) ×ˢ (univ ×ˢ univ)).biUnion f := fun H hH => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hH
    obtain ⟨s, hs, W, I, y, hc⟩ := cover (N := n ^ 2 / 4) (mem_diags.1 h1) h2 h3 w1 w3 w4 (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]; exact w6)
    refine mem_biUnion.2 ⟨((s, W), (I, y)), mem_product.2 ⟨mem_product.2 ⟨Fintype.mem_piFinset.2 fun v => mem_Icc.2 (hs v), mem_univ _⟩,
      mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩, ?_⟩
    rw [hf]; exact mem_filter.2 ⟨mem_univ _, hc⟩
  have hone : ∀ q ∈ ((F4 n ×ˢ univ) ×ˢ (univ ×ˢ univ)), ((f q).card : ℝ) ≤ 4 * (2 : ℝ) ^ R := fun q _ => by
    rw [hf]
    refine case_count (N := n ^ 2 / 4) hm0 w2 (by rw [Fintype.card_fin]) ?_ ?_ ?_ q.1.1 q.1.2 q.2.1 q.2.2 <;> rw [Fintype.card_fin, hR]
    · linarith
    · linarith
    · linarith
  have h1 : (((diags n).filter fun H => Good (n / 100) k0 H ∧ psi (n / 100) k0 X t H ≠ 0).card : ℝ) ≤
      ∑ _q ∈ ((F4 n ×ˢ univ) ×ˢ (univ ×ˢ univ) : Finset (((Fin n → ℤ) × Finset (Fin n)) × (Finset (Fin n) × (Fin n → Fin n)))), 4 * (2 : ℝ) ^ R := by
    refine le_trans ?_ (sum_le_sum hone)
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine h1.trans ?_
  have hF : (F4 n).card = 4 ^ n := by unfold F4; simp [Fintype.card_piFinset]
  rw [sum_const, nsmul_eq_mul, card_product, card_product, card_product, hF, card_univ, card_univ, Fintype.card_finset, Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
  refine (mm (mm (mm (pw (E := 2 * (n : ℝ)) (by norm_num) h4 le_rfl) (pw (E := (n : ℝ)) (by norm_num) two_one.le (by linarith)) (by positivity))
    (mm (pw (E := (n : ℝ)) (by norm_num) two_one.le (by linarith)) (pw (E := 1 / 10 ^ 22 * ((n : ℝ) * n)) hn0 hln (le_of_eq (by ring)))
      (by positivity)) (by positivity)) (mm h4 (le_refl ((2 : ℝ) ^ R)) (Real.rpow_nonneg (by norm_num) _))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [hR, sq]; linarith

/-- **S4. Many exceptional elements, case (A1).** -/
theorem X_many : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ (X : Finset (Fin n)), ∀ t ∈ Lev Xᶜ, 1 / (2 * 10 ^ 17) * (n : ℝ) < X.card →
    (((diags n).filter fun H => Good (n / 100) ⌊(1 / (2 * 10 ^ 22) : ℝ) * n⌋₊ H ∧
      psi (n / 100) ⌊(1 / (2 * 10 ^ 22) : ℝ) * n⌋₊ X t H ≠ 0).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2) := by
  refine ⟨1 / 10 ^ 21, by norm_num, ?_⟩
  filter_upwards [X_many_k] with n h X t _ hX
  exact h _ (Nat.floor_le (by positivity)) X t hX

end
end QGCW
#print axioms QGCW.case_count
#print axioms QGCW.cover
#print axioms QGCW.X_many_k
#print axioms QGCW.X_many
