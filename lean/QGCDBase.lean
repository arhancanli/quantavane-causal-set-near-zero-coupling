import QGCDDens
import QGCFLayers
import QGCWxCore

/-! # Range |b| <= 1/100, step 5: the rough base (Lemma B)

A diagram with a good frame has three layers on all but `0.053 n` elements. -/

namespace QGCD
open Finset Filter QGCF QGCW Relation
open scoped Classical
noncomputable section

section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of neighbours of `u` in `O`. -/
def dg (H : Finset (V × V)) (u : V) (O : Finset V) : ℕ := (O.filter fun w => Aj H u w).card

theorem eb_sum (H : Finset (V × V)) (Y O : Finset V) : eb H Y O = ∑ u ∈ Y, dg H u O := by
  unfold eb; rw [card_filter, sum_product]
  exact sum_congr rfl fun u _ => by rw [dg, card_filter]

theorem cb_sum (H : Finset (V × V)) (g : V → V) (Y O : Finset V) :
    cb H g Y O = ∑ u ∈ Y, (O.filter fun w => Aj H u w ∧ Aj H (g u) w).card := by
  unfold cb; rw [card_filter, sum_product]
  exact sum_congr rfl fun u _ => by rw [card_filter]

theorem sum_dens (Y : Finset V) (f : V → ℕ) {θ o : ℝ} (h : ∀ u ∈ Y, (f u : ℝ) ≤ θ * o) :
    ((∑ u ∈ Y, f u : ℕ) : ℝ) ≤ θ * ((Y.card : ℝ) * o) := by
  push_cast
  refine (sum_le_card_nsmul Y (fun u => (f u : ℝ)) _ h).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]; ring

/-- Elements with a small degree into a set of the other part are few. -/
theorem Dn.low {H : Finset (V × V)} {A Y O : Finset V} {θ c : ℝ} (h : Dn H A θ c) (hY : Y ⊆ A) (hO : O ⊆ Aᶜ)
    (hd : ∀ u ∈ Y, (dg H u O : ℝ) ≤ θ * O.card) : (Y.card : ℝ) * O.card < c := by
  by_contra k
  have h1 := h Y hY O hO (not_lt.1 k)
  rw [eb_sum] at h1
  exact absurd (sum_dens Y _ hd) (not_le.2 h1)

/-- A set `C` of at most `2 L` elements meets all pairs `F u v` of one part, if such pairs have few common neighbours. -/
theorem few_pairs {H : Finset (V × V)} {S Y O : Finset V} {c : ℝ} (h : Dp H S (1 / 100) c) (hY : Y ⊆ S) (hO : O ⊆ Sᶜ) {L : ℕ}
    (hL : c ≤ (L : ℝ) * O.card) (F : V → V → Prop)
    (hF : ∀ u ∈ Y, ∀ v ∈ Y, F u v → ((O.filter fun w => Aj H u w ∧ Aj H v w).card : ℝ) ≤ 1 / 100 * O.card) :
    ∃ C : Finset V, C.card ≤ 2 * L ∧ ∀ u ∈ Y, ∀ v ∈ Y, u ∉ C → v ∉ C → u ≠ v → ¬ F u v := by
  refine matching Y F L ?_
  rintro ⟨Ys, g, h1, ⟨h2, h3, h4⟩, h5⟩
  have h6 := h Ys (h2.trans hY) O hO g (fun u hu => ⟨hY (h3 u hu).1, (h3 u hu).2⟩) h4
    (hL.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h1) (Nat.cast_nonneg _)))
  rw [cb_sum] at h6
  exact absurd (sum_dens Ys _ fun u hu => hF u (h2 hu) (g u) (h3 u hu).1 (h5 u hu)) (not_le.2 h6)

/-- A diagram has no triangle. -/
theorem no_tri {H : Finset (V × V)} (hD : IsDiag H) {u v w : V} (h1 : Aj H u v) (h2 : Aj H u w) (h3 : Aj H v w) : False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact hD.2 _ _ h2 v (.single h1) (.single h3)
  · exact hD.2 _ _ h1 w (.single h2) (.single h3)
  · exact hD.1 u (.head h1 (.head h3 (.single h2)))
  · exact hD.2 _ _ h3 u (.single h2) (.single h1)
  · exact hD.2 _ _ h3 u (.single h1) (.single h2)
  · exact hD.1 u (.head h2 (.head h3 (.single h1)))
  · exact hD.2 _ _ h1 w (.single h3) (.single h2)
  · exact hD.2 _ _ h2 v (.single h3) (.single h1)

end gen

variable {n : ℕ}

theorem prod_ge {c d x y N : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c) (hd : d ≤ c * c) (h1 : c * N ≤ x) (h2 : c * N ≤ y) : d * N ^ 2 ≤ x * y := by
  have h3 := mul_le_mul h1 h2 (mul_nonneg hc hN) ((mul_nonneg hc hN).trans h1)
  have h4 := mul_le_mul_of_nonneg_right hd (sq_nonneg N)
  nlinarith

/-- No four large sets, alternating between the parts, in increasing position. -/
theorem no_four {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} {H : Rel n} (hD : IsDiag H) (hup : UpS σ H) (hG : GF H S n) (hn : 1 ≤ n)
    {X1 X2 X3 X4 : Finset (Fin n)} (h1 : X1 ⊆ S) (h2 : X2 ⊆ Sᶜ) (h3 : X3 ⊆ S) (h4 : X4 ⊆ Sᶜ)
    (o12 : ∀ a ∈ X1, ∀ b ∈ X2, σ a < σ b) (o23 : ∀ a ∈ X2, ∀ b ∈ X3, σ a < σ b) (o34 : ∀ a ∈ X3, ∀ b ∈ X4, σ a < σ b)
    (o14 : ∀ a ∈ X1, ∀ b ∈ X4, σ a < σ b) (c1 : 13 / 1000 * (n : ℝ) ≤ X1.card) (c2 : 13 / 1000 * (n : ℝ) ≤ X2.card)
    (c3 : 13 / 1000 * (n : ℝ) ≤ X3.card) (c4 : 13 / 1000 * (n : ℝ) ≤ X4.card) : False := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have edge : ∀ {a b : Fin n}, σ a < σ b → Aj H a b → (a, b) ∈ H := fun h e =>
    e.resolve_right fun k => absurd (hup _ _ k) (not_lt.2 h.le)
  have big : ∀ {S X Y : Finset (Fin n)}, GF H S n → X ⊆ S → Y ⊆ Sᶜ → 13 / 1000 * (n : ℝ) ≤ X.card → 13 / 1000 * (n : ℝ) ≤ Y.card →
      88 / 10000 * (n : ℝ) ≤ (X.filter fun u => ¬ (dg H u Y : ℝ) ≤ 1 / 4 * Y.card).card := by
    intro S X Y hG hX hY cX cY
    have k1 := hG.quarter.low (Y := X.filter fun u => (dg H u Y : ℝ) ≤ 1 / 4 * Y.card) ((filter_subset _ _).trans hX) hY
      fun u hu => (mem_filter.1 hu).2
    have k2 := div_aux (c := 13 / 1000) (by norm_num) hn0 (Nat.cast_nonneg _) cY (by rw [mul_comm]; exact k1.le)
    have k3 : ((X.filter fun u => (dg H u Y : ℝ) ≤ 1 / 4 * Y.card).card : ℝ) +
        (X.filter fun u => ¬ (dg H u Y : ℝ) ≤ 1 / 4 * Y.card).card = X.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := X) (fun u => (dg H u Y : ℝ) ≤ 1 / 4 * Y.card)
    norm_num at k2; linarith
  have b1 := big hG h1 h2 c1 c2
  have b4 := big hG.compl h4 (by rw [compl_compl]; exact h3) c4 c3
  obtain ⟨x, hx, y, hy, e⟩ := hG.hole _ ((filter_subset _ _).trans h1) _ ((filter_subset _ _).trans h4)
    (prod_ge hn0.le (by norm_num) (by norm_num) b1 b4)
  obtain ⟨x1, x2⟩ := mem_filter.1 hx
  obtain ⟨y1, y2⟩ := mem_filter.1 hy
  have exy := edge (o14 x x1 y y1) e
  have x3 : 325 / 100000 * (n : ℝ) ≤ (X2.filter fun w => Aj H x w).card := by
    have : 1 / 4 * (X2.card : ℝ) < (X2.filter fun w => Aj H x w).card := not_le.1 x2
    linarith
  have y3 : 325 / 100000 * (n : ℝ) ≤ (X3.filter fun w => Aj H y w).card := by
    have : 1 / 4 * (X3.card : ℝ) < (X3.filter fun w => Aj H y w).card := not_le.1 y2
    linarith
  obtain ⟨y', hy', x', hx', e'⟩ := hG.hole (X3.filter fun w => Aj H y w) ((filter_subset _ _).trans h3)
    (X2.filter fun w => Aj H x w) ((filter_subset _ _).trans h2)
    (prod_ge hn0.le (by norm_num) (by norm_num) y3 x3)
  obtain ⟨a1, a2⟩ := mem_filter.1 hx'
  obtain ⟨a3, a4⟩ := mem_filter.1 hy'
  exact hD.2 _ _ exy x' (.single (edge (o12 x x1 x' a1) a2))
    (.head (edge (o23 x' a1 y' a3) e'.symm) (.single (edge (o34 y' a3 y y1) a4.symm)))

theorem slab_lt {σ : Equiv.Perm (Fin n)} {P Q : Finset (Fin n)} {i j k l : ℕ} (h : j ≤ k) :
    ∀ a ∈ slab σ P i j, ∀ b ∈ slab σ Q k l, σ a < σ b := by
  intro a ha b hb
  have h3 := (mem_filter.1 ha).2.2
  have h4 := (mem_filter.1 hb).2.1
  exact Fin.lt_def.2 (by omega)

/-- Three cuts along `σ`: three layers on all but `4 q` elements, if there are no four alternating sets of `q` elements. -/
theorem cuts {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} {q i1 : ℕ} (hq : 1 ≤ q) (h1 : cnt σ S i1 = q) (h2 : cnt σ Sᶜ i1 ≤ q)
    (hS : 2 * q ≤ Sᶜ.card)
    (hno : ∀ X1 X2 X3 X4 : Finset (Fin n), X1 ⊆ S → X2 ⊆ Sᶜ → X3 ⊆ S → X4 ⊆ Sᶜ → (∀ a ∈ X1, ∀ b ∈ X2, σ a < σ b) →
      (∀ a ∈ X2, ∀ b ∈ X3, σ a < σ b) → (∀ a ∈ X3, ∀ b ∈ X4, σ a < σ b) → (∀ a ∈ X1, ∀ b ∈ X4, σ a < σ b) →
      q ≤ X1.card → q ≤ X2.card → q ≤ X3.card → q ≤ X4.card → False) :
    ∃ L1 M L3 : Finset (Fin n), L1 ⊆ S ∧ M ⊆ Sᶜ ∧ L3 ⊆ S ∧ (∀ a ∈ L1, ∀ b ∈ M, σ a < σ b) ∧ (∀ a ∈ M, ∀ b ∈ L3, σ a < σ b) ∧
      (L1 ∪ M ∪ L3)ᶜ.card ≤ 4 * q := by
  have k2 : cnt σ Sᶜ i1 + q ≤ cnt σ Sᶜ n := by rw [cnt_top]; omega
  obtain ⟨i2, hi2, e2⟩ := cnt_ivt σ Sᶜ _ n k2
  have h12 : i1 ≤ i2 := by
    by_contra h
    have := cnt_mono σ Sᶜ (by omega : i2 ≤ i1); omega
  have sub : ∀ (Q : Finset (Fin n)) (i j : ℕ), slab σ Q i j ⊆ Q := fun Q i j => filter_subset _ _
  obtain ⟨i3, hi3, h23, f1, f2⟩ : ∃ i3 ≤ n, i2 ≤ i3 ∧ (slab σ S i2 i3).card ≤ q ∧ (slab σ Sᶜ i3 n).card ≤ q := by
    by_cases hcase : cnt σ S i2 + q ≤ cnt σ S n
    · obtain ⟨i3, hi3, e3⟩ := cnt_ivt σ S _ n hcase
      have h23 : i2 ≤ i3 := by
        by_contra h
        have := cnt_mono σ S (by omega : i3 ≤ i2); omega
      have g2 := slab_card σ S h23
      refine ⟨i3, hi3, h23, by omega, ?_⟩
      by_contra hc
      have g0 := slab_card σ S (Nat.zero_le i1)
      have g0' : cnt σ S 0 = 0 := by unfold cnt; simp
      have g1 := slab_card σ Sᶜ h12
      exact hno (slab σ S 0 i1) (slab σ Sᶜ i1 i2) (slab σ S i2 i3) (slab σ Sᶜ i3 n) (sub _ _ _) (sub _ _ _) (sub _ _ _) (sub _ _ _)
        (slab_lt le_rfl) (slab_lt le_rfl) (slab_lt le_rfl) (slab_lt (h12.trans h23)) (by omega) (by omega) (by omega) (by omega)
    · refine ⟨n, le_rfl, hi2, ?_, ?_⟩
      · have := slab_card σ S hi2; omega
      · have : slab σ Sᶜ n n = ∅ := filter_eq_empty_iff.2 fun v _ h => by omega
        rw [this, card_empty]; omega
  have hrest : (slab σ S 0 i2 ∪ slab σ Sᶜ i2 i3 ∪ slab σ S i3 n)ᶜ ⊆
      (Sᶜ.filter fun v => (σ v).val < i2) ∪ (slab σ S i2 i3 ∪ slab σ Sᶜ i3 n) := by
    intro v hv
    have hv := mem_compl.1 hv
    have hvn := (σ v).isLt
    simp only [slab, mem_union, mem_filter, not_or, not_and, mem_compl] at hv ⊢
    obtain ⟨⟨v1, v2⟩, v3⟩ := hv
    by_cases h : v ∈ S
    · right; left
      refine ⟨h, ?_, ?_⟩
      · by_contra k; exact v1 h (Nat.zero_le _) (by omega)
      · by_contra k; exact v3 h (by omega) hvn
    · by_cases k1 : (σ v).val < i2
      · exact Or.inl ⟨h, k1⟩
      · right; right
        refine ⟨h, ?_, hvn⟩
        by_contra k; exact v2 h (by omega) (by omega)
  refine ⟨slab σ S 0 i2, slab σ Sᶜ i2 i3, slab σ S i3 n, sub _ _ _, sub _ _ _, sub _ _ _, slab_lt le_rfl, slab_lt le_rfl, ?_⟩
  have h3 := (card_le_card hrest).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have h4 : (Sᶜ.filter fun v => (σ v).val < i2).card = cnt σ Sᶜ i2 := rfl
  omega

/-- The rough base: levels 1, 3 in `S`, level 2 outside. -/
structure Base (H : Rel n) (S Th : Finset (Fin n)) (s : Fin n → ℤ) : Prop where
  gf : GF H S n
  c1 : 62 / 125 * (n : ℝ) ≤ S.card
  c2 : 62 / 125 * (n : ℝ) ≤ Sᶜ.card
  rest : (Thᶜ.card : ℝ) ≤ 53 / 1000 * n
  rng : ∀ v, 1 ≤ s v ∧ s v ≤ 3
  mid : ∀ v ∈ Th, (s v = 2 ↔ v ∉ S)
  std : ∀ u v, (u, v) ∈ H → u ∈ Th → v ∈ Th → s v = s u + 1

/-- **Lemma B.** -/
theorem rough_base : ∀ᶠ n : ℕ in atTop, ∀ (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (H : Rel n), IsDiag H → UpS σ H →
    62 / 125 * (n : ℝ) ≤ A.card → 62 / 125 * (n : ℝ) ≤ Aᶜ.card → GF H A n → ∃ S Th s, Base H S Th s := by
  filter_upwards [eventually_ge_atTop 100000] with n hn σ A H hD hup hA hA' hG
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈13 / 1000 * (n : ℝ)⌉₊ := ⟨_, rfl⟩
  have q1 : 13 / 1000 * (n : ℝ) ≤ q := by rw [hq]; exact Nat.le_ceil _
  have q2 : (q : ℝ) < 13 / 1000 * n + 1 := by rw [hq]; exact Nat.ceil_lt_add_one (by positivity)
  have q3 : 1 ≤ q := by
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈61 / 10 ^ 6 * (n : ℝ)⌉₊ := ⟨_, rfl⟩
  have l1 : 61 / 10 ^ 6 * (n : ℝ) ≤ L := by rw [hL]; exact Nat.le_ceil _
  have l2 : (L : ℝ) < 61 / 10 ^ 6 * n + 1 := by rw [hL]; exact Nat.ceil_lt_add_one (by positivity)
  -- the part that is first to have `q` elements
  have two : ∀ {S : Finset (Fin n)}, 62 / 125 * (n : ℝ) ≤ S.card → 2 * q ≤ S.card := fun {S} h => by
    have : ((2 * q : ℕ) : ℝ) ≤ S.card := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨S, i1, hS, hS', hGS, a1, a2⟩ : ∃ (S : Finset (Fin n)) (i1 : ℕ), 62 / 125 * (n : ℝ) ≤ S.card ∧ 62 / 125 * (n : ℝ) ≤ Sᶜ.card ∧
      GF H S n ∧ cnt σ S i1 = q ∧ cnt σ Sᶜ i1 ≤ q := by
    obtain ⟨i, -, hi⟩ := cnt_ivt σ A q n (by rw [cnt_top]; have := two hA; omega)
    obtain ⟨j, -, hj⟩ := cnt_ivt σ Aᶜ q n (by rw [cnt_top]; have := two hA'; omega)
    rcases le_total i j with h | h
    · exact ⟨A, i, hA, hA', hG, hi, (cnt_mono σ Aᶜ h).trans hj.le⟩
    · refine ⟨Aᶜ, j, hA', by rw [compl_compl]; exact hA, hG.compl, hj, ?_⟩
      rw [compl_compl]; exact (cnt_mono σ A h).trans hi.le
  have cq : ∀ {X : Finset (Fin n)}, q ≤ X.card → 13 / 1000 * (n : ℝ) ≤ X.card := fun h => q1.trans (Nat.cast_le.2 h)
  obtain ⟨L1, M, L3, s1, s2, s3, o1, o2, hr⟩ := cuts q3 a1 a2 (two hS') fun X1 X2 X3 X4 h1 h2 h3 h4 o12 o23 o34 o14 c1 c2 c3 c4 =>
    no_four hD hup hGS (by omega) h1 h2 h3 h4 o12 o23 o34 o14 (cq c1) (cq c2) (cq c3) (cq c4)
  -- edges inside the parts
  have zero : ∀ (Y O : Finset (Fin n)), ∀ u ∈ Y, ∀ v ∈ Y, Aj H u v →
      ((O.filter fun w => Aj H u w ∧ Aj H v w).card : ℝ) ≤ 1 / 100 * O.card := by
    intro Y O u _ v _ e
    rw [filter_eq_empty_iff.2 fun w _ k => no_tri hD e k.1 k.2, card_empty, Nat.cast_zero]; positivity
  have cost : ∀ {O : Finset (Fin n)}, 62 / 125 * (n : ℝ) ≤ O.card → 3 / 10 ^ 5 * (n : ℝ) ^ 2 ≤ (L : ℝ) * O.card := fun h => by nlinarith
  obtain ⟨C1, c1, d1⟩ := few_pairs hGS.pairs subset_rfl subset_rfl (cost hS') (Aj H) (zero S Sᶜ)
  obtain ⟨C2, c2, d2⟩ := few_pairs hGS.pairs' subset_rfl (by rw [compl_compl]) (cost hS) (Aj H) (zero Sᶜ S)
  obtain ⟨Th, hTh⟩ : ∃ Th : Finset (Fin n), Th = (L1 ∪ M ∪ L3) \ (C1 ∪ C2) := ⟨_, rfl⟩
  have mTh : ∀ {v}, v ∈ Th → (v ∈ L1 ∨ v ∈ M ∨ v ∈ L3) ∧ v ∉ C1 ∧ v ∉ C2 := fun {v} hv => by
    rw [hTh] at hv; simp only [Finset.mem_sdiff, mem_union, not_or] at hv; tauto
  have notS : ∀ {v}, v ∈ M → v ∉ S := fun h => mem_compl.1 (s2 h)
  refine ⟨S, Th, fun v => if v ∈ M then 2 else if v ∈ L1 then 1 else 3, hGS, hS, hS', ?_, ?_, ?_, ?_⟩
  · have e1 : Thᶜ ⊆ (L1 ∪ M ∪ L3)ᶜ ∪ (C1 ∪ C2) := by
      intro v hv
      rw [hTh, mem_compl, Finset.mem_sdiff] at hv
      rw [mem_union, mem_compl]; tauto
    have e2 : Thᶜ.card ≤ 4 * q + 4 * L := (card_le_card e1).trans ((card_union_le _ _).trans (by
      have := card_union_le C1 C2; omega))
    have e3 : (Thᶜ.card : ℝ) ≤ 4 * q + 4 * L := by exact_mod_cast e2
    linarith
  · intro v
    by_cases k1 : v ∈ M
    · simp only [if_pos k1]; norm_num
    · by_cases k2 : v ∈ L1
      · simp only [if_neg k1, if_pos k2]; norm_num
      · simp only [if_neg k1, if_neg k2]; norm_num
  · intro v hv
    obtain ⟨h1, -, -⟩ := mTh hv
    try dsimp only
    by_cases hM : v ∈ M
    · rw [if_pos hM]; exact iff_of_true rfl (notS hM)
    · rw [if_neg hM]
      have : v ∈ S := h1.elim (fun h => s1 h) fun h => h.elim (fun h => absurd h hM) fun h => s3 h
      refine iff_of_false ?_ (not_not.2 this)
      split_ifs <;> norm_num
  · intro u v e hu hv
    obtain ⟨u1, u2, u3⟩ := mTh hu
    obtain ⟨v1, v2, v3⟩ := mTh hv
    have hlt := hup _ _ e
    have hne : u ≠ v := fun k => by rw [k] at hlt; exact lt_irrefl _ hlt
    have inS : ¬ (u ∈ S ∧ v ∈ S) := fun k => d1 u k.1 v k.2 u2 v2 hne (Or.inl e)
    have inT : ¬ (u ∉ S ∧ v ∉ S) := fun k => d2 u (mem_compl.2 k.1) v (mem_compl.2 k.2) u3 v3 hne (Or.inl e)
    try dsimp only
    by_cases uM : u ∈ M
    · have vS : v ∈ S := by by_contra k; exact inT ⟨notS uM, k⟩
      have vM : v ∉ M := fun k => notS k vS
      have vL : v ∉ L1 := fun k => absurd hlt (not_lt.2 (o1 v k u uM).le)
      rw [if_pos uM, if_neg vM, if_neg vL]; norm_num
    · have uS : u ∈ S := u1.elim (fun h => s1 h) fun h => h.elim (fun h => absurd h uM) fun h => s3 h
      have vS : v ∉ S := fun k => inS ⟨uS, k⟩
      have vM : v ∈ M := v1.elim (fun h => absurd (s1 h) vS) fun h => h.elim id fun h => absurd (s3 h) vS
      have uL : u ∈ L1 := by
        rcases u1 with h | h | h
        · exact h
        · exact absurd h uM
        · exact absurd hlt (not_lt.2 (o2 v vM u h).le)
      rw [if_neg uM, if_pos uL, if_pos vM]; norm_num

end
end QGCD
#print axioms QGCD.rough_base
