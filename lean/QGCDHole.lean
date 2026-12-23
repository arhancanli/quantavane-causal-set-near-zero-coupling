import QGCDFrame
import QGCWxPair
import QGCWStruct

/-! # Range |b| <= 1/100, step 2: holes measured by their area (the set F0, Lemma 3) and Lemma 5

`NoHole H A r`: no `A' ⊆ A`, `B' ⊆ Aᶜ` with `|A'| |B'| >= r` and no edge between them. `Tight`: the same between the levels of a
level map, for sets of at most `p` elements. Numbers (units: n², n): area of a hole `1e-5`, `1.5e-5` in levels; cap `1/10`;
the sides of a level map agree with `A`, `Aᶜ` up to `2.1e-5 n` elements. -/

namespace QGCD
open Finset Filter QGCF QGCW
open scoped Classical
noncomputable section

section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

def NoHole (H : Finset (V × V)) (A : Finset V) (r : ℝ) : Prop :=
  ∀ A' ⊆ A, ∀ B' ⊆ Aᶜ, r ≤ (A'.card : ℝ) * B'.card → ∃ a ∈ A', ∃ b ∈ B', (a, b) ∈ H ∨ (b, a) ∈ H

theorem NoHole.compl {H : Finset (V × V)} {A : Finset V} {r : ℝ} (h : NoHole H A r) : NoHole H Aᶜ r := by
  intro A' hA B' hB hr
  rw [compl_compl] at hB
  obtain ⟨a, ha, b, hb, e⟩ := h B' hB A' hA (by rwa [mul_comm])
  exact ⟨b, hb, a, ha, e.symm⟩

theorem NoHole.mono {H H' : Finset (V × V)} {A : Finset V} {r : ℝ} (h : NoHole H A r) (hs : H ⊆ H') : NoHole H' A r := by
  intro A' hA B' hB hr
  obtain ⟨a, ha, b, hb, e⟩ := h A' hA B' hB hr
  exact ⟨a, ha, b, hb, e.imp (fun k => hs k) fun k => hs k⟩

/-- Elements of `Th` on even, on odd levels. -/
def Pev (s : V → ℤ) (Th : Finset V) : Finset V := Th.filter fun v => Even (s v)
def Pod (s : V → ℤ) (Th : Finset V) : Finset V := Th.filter fun v => ¬ Even (s v)

/-- Tight: an edge between any two sets of at most `p` elements in consecutive levels whose sizes have a product `>= r`;
such sets do not exist in the levels 0 and 3. -/
def Tight (H : Finset (V × V)) (s : V → ℤ) (Th : Finset V) (r p : ℝ) : Prop :=
  (∀ l : ℤ, ∀ A ⊆ Lv s Th l, ∀ B ⊆ Lv s Th (l + 1), (A.card : ℝ) ≤ p → (B.card : ℝ) ≤ p → r ≤ (A.card : ℝ) * B.card →
    ∃ a ∈ A, ∃ b ∈ B, (a, b) ∈ H) ∧
  ∀ A ⊆ Lv s Th 0, ∀ B ⊆ Lv s Th 3, (A.card : ℝ) ≤ p → (B.card : ℝ) ≤ p → (A.card : ℝ) * B.card < r

theorem div_aux {c d u v N : ℝ} (hc : 0 < c) (hN : 0 < N) (hv : 0 ≤ v) (hu : c * N ≤ u) (h : u * v ≤ d * N ^ 2) :
    v ≤ d / c * N := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have h1 : c * N * v ≤ d * N ^ 2 := (mul_le_mul_of_nonneg_right hu hv).trans h
  have h2 : N * (v * c) ≤ N * (d * N) := by nlinarith
  exact le_of_mul_le_mul_left h2 hN

theorem sides_near {N a1 a2 b1 b2 : ℝ} (hN : 0 < N) (p1 : 0 ≤ a1) (p2 : 0 ≤ a2) (p3 : 0 ≤ b1) (p4 : 0 ≤ b2)
    (h1 : 243 / 500 * N ≤ a1 + a2) (h2 : 243 / 500 * N ≤ b1 + b2) (h3 : a1 * b1 ≤ 1 / 10 ^ 5 * N ^ 2)
    (h4 : a2 * b2 ≤ 1 / 10 ^ 5 * N ^ 2) :
    (a2 ≤ 21 / 10 ^ 6 * N ∧ b1 ≤ 21 / 10 ^ 6 * N) ∨ (a1 ≤ 21 / 10 ^ 6 * N ∧ b2 ≤ 21 / 10 ^ 6 * N) := by
  have key : ∀ a1 a2 b1 b2 : ℝ, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ b1 → 0 ≤ b2 → 243 / 500 * N ≤ a1 + a2 → 243 / 500 * N ≤ b1 + b2 →
      a1 * b1 ≤ 1 / 10 ^ 5 * N ^ 2 → a2 * b2 ≤ 1 / 10 ^ 5 * N ^ 2 → a2 ≤ a1 →
      a2 ≤ 21 / 10 ^ 6 * N ∧ b1 ≤ 21 / 10 ^ 6 * N := by
    intro a1 a2 b1 b2 p1 p2 p3 p4 h1 h2 h3 h4 h
    have g1 := div_aux (c := 243 / 1000) (by norm_num) hN p3 (by linarith) h3
    have g2 : 485 / 1000 * N ≤ b2 := by norm_num at g1; linarith
    have g3 := div_aux (c := 485 / 1000) (by norm_num) hN p2 g2 (by rw [mul_comm]; exact h4)
    have g4 : 485 / 1000 * N ≤ a1 := by norm_num at g3; linarith
    have g5 := div_aux (c := 485 / 1000) (by norm_num) hN p3 g4 h3
    norm_num at g3 g5 ⊢
    constructor <;> linarith
  rcases le_total a2 a1 with h | h
  · exact Or.inl (key a1 a2 b1 b2 p1 p2 p3 p4 h1 h2 h3 h4 h)
  · exact Or.inr (key a2 a1 b2 b1 p2 p1 p4 p3 (by linarith) (by linarith) h4 h3 h)

theorem split_A (X A : Finset V) : (X.card : ℝ) = (X ∩ A).card + (X ∩ Aᶜ).card := by
  rw [← Nat.cast_add, ← card_union_of_disjoint, ← inter_union_distrib_left, union_compl, inter_univ]
  exact (disjoint_compl_right).mono inter_subset_right inter_subset_right

variable {H : Finset (V × V)} {A Th : Finset V} {s : V → ℤ} {N : ℝ}

/-- An edge between sets of the two sides of a level map. -/
theorem hit (hN : 0 < N) (hH : NoHole H A (1 / 10 ^ 5 * N ^ 2)) (ho : ((Pod s Th ∩ A).card : ℝ) ≤ 21 / 10 ^ 6 * N)
    (he : ((Pev s Th ∩ Aᶜ).card : ℝ) ≤ 21 / 10 ^ 6 * N) {X Y : Finset V} (hX : X ⊆ Pev s Th) (hY : Y ⊆ Pod s Th)
    (hXc : (X.card : ℝ) ≤ N / 10) (hYc : (Y.card : ℝ) ≤ N / 10) (hr : 15 / 10 ^ 6 * N ^ 2 ≤ (X.card : ℝ) * Y.card) :
    ∃ a ∈ X, ∃ b ∈ Y, (a, b) ∈ H ∨ (b, a) ∈ H := by
  have h1 := split_A X A
  have h2 := split_A Y A
  have h3 := card_mono_real (inter_subset_inter_right hX : X ∩ Aᶜ ⊆ Pev s Th ∩ Aᶜ)
  have h4 := card_mono_real (inter_subset_inter_right hY : Y ∩ A ⊆ Pod s Th ∩ A)
  have h5 : (0 : ℝ) ≤ ((Y ∩ A).card : ℝ) := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ ((Y ∩ Aᶜ).card : ℝ) := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
  have key : 1 / 10 ^ 5 * N ^ 2 ≤ ((X ∩ A).card : ℝ) * (Y ∩ Aᶜ).card := by
    generalize ((X ∩ A).card : ℝ) = x1 at *
    generalize ((Y ∩ Aᶜ).card : ℝ) = y1 at *
    generalize ((X ∩ Aᶜ).card : ℝ) = x2 at *
    generalize ((Y ∩ A).card : ℝ) = y2 at *
    generalize (X.card : ℝ) = x at *
    generalize (Y.card : ℝ) = y at *
    have g1 : 0 ≤ (x1 + 21 / 10 ^ 6 * N - x) * y1 := mul_nonneg (by linarith) h6
    have g2 : 0 ≤ x * (y1 + 21 / 10 ^ 6 * N - y) := mul_nonneg h7 (by linarith)
    have g3 : N * (x + y1) ≤ N * (N / 10 + N / 10) := mul_le_mul_of_nonneg_left (by linarith) hN.le
    nlinarith
  obtain ⟨a, ha, b, hb, e⟩ := hH _ inter_subset_right _ inter_subset_right key
  exact ⟨a, (mem_inter.1 ha).1, b, (mem_inter.1 hb).1, e⟩

theorem tight_aux (hN : 0 < N) (hstd : ∀ u v, (u, v) ∈ H → u ∈ Th → v ∈ Th → s v = s u + 1)
    (hH : NoHole H A (1 / 10 ^ 5 * N ^ 2)) (ho : ((Pod s Th ∩ A).card : ℝ) ≤ 21 / 10 ^ 6 * N)
    (he : ((Pev s Th ∩ Aᶜ).card : ℝ) ≤ 21 / 10 ^ 6 * N) : Tight H s Th (15 / 10 ^ 6 * N ^ 2) (N / 10) := by
  have hev : ∀ {l : ℤ} {X : Finset V}, X ⊆ Lv s Th l → Even l → X ⊆ Pev s Th := fun h hl v hv => by
    obtain ⟨h1, h2⟩ := mem_Lv.1 (h hv); exact mem_filter.2 ⟨h1, h2 ▸ hl⟩
  have hod : ∀ {l : ℤ} {X : Finset V}, X ⊆ Lv s Th l → ¬ Even l → X ⊆ Pod s Th := fun h hl v hv => by
    obtain ⟨h1, h2⟩ := mem_Lv.1 (h hv); exact mem_filter.2 ⟨h1, h2 ▸ hl⟩
  refine ⟨fun l X hX Y hY h1 h2 h3 => ?_, fun X hX Y hY h1 h2 => ?_⟩
  · have fin : ∀ a ∈ X, ∀ b ∈ Y, (a, b) ∈ H ∨ (b, a) ∈ H → (a, b) ∈ H := by
      intro a ha b hb e
      obtain ⟨c1, c2⟩ := mem_Lv.1 (hX ha); obtain ⟨c3, c4⟩ := mem_Lv.1 (hY hb)
      refine e.resolve_right fun k => ?_
      have := hstd b a k c3 c1; omega
    by_cases hl : Even l
    · obtain ⟨a, ha, b, hb, e⟩ := hit hN hH ho he (hev hX hl) (hod hY (by rw [Int.even_add_one]; exact not_not.2 hl)) h1 h2 h3
      exact ⟨a, ha, b, hb, fin a ha b hb e⟩
    · obtain ⟨b, hb, a, ha, e⟩ := hit hN hH ho he (hev hY (by rw [Int.even_add_one]; exact hl)) (hod hX hl) h2 h1
        (by rw [mul_comm (Y.card : ℝ)]; exact h3)
      exact ⟨a, ha, b, hb, fin a ha b hb e.symm⟩
  · by_contra hc
    obtain ⟨a, ha, b, hb, e⟩ := hit hN hH ho he (hev hX (by decide)) (hod hY (by decide)) h1 h2 (not_lt.1 hc)
    obtain ⟨c1, c2⟩ := mem_Lv.1 (hX ha); obtain ⟨c3, c4⟩ := mem_Lv.1 (hY hb)
    rcases e with e | e
    · have := hstd a b e c1 c3; omega
    · have := hstd b a e c3 c1; omega

/-- **Lemma 5.** A level map on all but `n / 100` elements in which all edges are standard: up to `2.1e-5 n` elements its sides are
the two parts, both sides have at least `0.48 n` elements, and it is tight for the area `1.5e-5 n²`. -/
theorem tight_of_noHole (hN : 0 < N) (hA : 62 / 125 * N ≤ A.card) (hA' : 62 / 125 * N ≤ Aᶜ.card) (hT : (Thᶜ.card : ℝ) ≤ N / 100)
    (hstd : ∀ u v, (u, v) ∈ H → u ∈ Th → v ∈ Th → s v = s u + 1) (hH : NoHole H A (1 / 10 ^ 5 * N ^ 2)) :
    ∃ B, (B = A ∨ B = Aᶜ) ∧ ((Pod s Th ∩ B).card : ℝ) ≤ 21 / 10 ^ 6 * N ∧ ((Pev s Th ∩ Bᶜ).card : ℝ) ≤ 21 / 10 ^ 6 * N ∧
      Tight H s Th (15 / 10 ^ 6 * N ^ 2) (N / 10) ∧ 12 / 25 * N ≤ (Pev s Th).card ∧ 12 / 25 * N ≤ (Pod s Th).card := by
  have cov : ∀ B : Finset V, (B.card : ℝ) ≤ (Pev s Th ∩ B).card + ((Pod s Th ∩ B).card + (Thᶜ).card) := fun B =>
    card_le_add3 fun v hv => by
      by_cases h1 : v ∈ Th
      · by_cases h2 : Even (s v)
        · exact mem_union_left _ (mem_inter.2 ⟨mem_filter.2 ⟨h1, h2⟩, hv⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_inter.2 ⟨mem_filter.2 ⟨h1, h2⟩, hv⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_compl.2 h1))
  have ne : ∀ (P : Finset V), (∀ u ∈ P, u ∈ Th) → (∀ u ∈ P, ∀ v ∈ P, (Even (s u) ↔ Even (s v))) →
      ((P ∩ A).card : ℝ) * (P ∩ Aᶜ).card ≤ 1 / 10 ^ 5 * N ^ 2 := by
    intro P h1 h2
    by_contra hc
    obtain ⟨a, ha, b, hb, e⟩ := hH _ inter_subset_right _ inter_subset_right (not_le.1 hc).le
    have a1 := (mem_inter.1 ha).1; have b1 := (mem_inter.1 hb).1
    have a2 := h2 a a1 b b1
    rcases e with e | e
    · rw [hstd a b e (h1 a a1) (h1 b b1), Int.even_add_one] at a2; tauto
    · rw [hstd b a e (h1 b b1) (h1 a a1), Int.even_add_one] at a2; tauto
  have n1 := ne (Pev s Th) (fun u hu => (mem_filter.1 hu).1) fun u hu v hv =>
    iff_of_true (mem_filter.1 hu).2 (mem_filter.1 hv).2
  have n2 := ne (Pod s Th) (fun u hu => (mem_filter.1 hu).1) fun u hu v hv =>
    iff_of_false (mem_filter.1 hu).2 (mem_filter.1 hv).2
  have c1 := cov A; have c2 := cov Aᶜ
  have s1 := split_A (Pev s Th) A; have s2 := split_A (Pod s Th) A
  rcases sides_near hN (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by linarith) (by linarith) n1 n2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨A, Or.inl rfl, h1, h2, tight_aux hN hstd hH h1 h2, ?_, ?_⟩
    · linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Pev s Th ∩ Aᶜ).card : ℝ))]
    · linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Pod s Th ∩ A).card : ℝ))]
  · have h1' : ((Pev s Th ∩ Aᶜᶜ).card : ℝ) ≤ 21 / 10 ^ 6 * N := by rw [compl_compl]; exact h1
    refine ⟨Aᶜ, Or.inr rfl, h2, h1', tight_aux hN hstd hH.compl h2 h1', ?_, ?_⟩
    · linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Pev s Th ∩ A).card : ℝ))]
    · linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Pod s Th ∩ Aᶜ).card : ℝ))]

end gen

variable {n : ℕ}

/-- Cost (C1): no edge between two given sets. -/
theorem hole_fixed {σ : Equiv.Perm (Fin n)} {A A' B' : Finset (Fin n)} (hA : A' ⊆ A) (hB : B' ⊆ Aᶜ) :
    (((cross σ A).powerset.filter fun R => ∀ a ∈ A', ∀ b ∈ B', ¬ ((a, b) ∈ R ∨ (b, a) ∈ R)).card : ℝ) ≤
      (2 : ℝ) ^ (((cross σ A).card : ℝ) - A'.card * B'.card) := by
  have ho : Opp A A' B' := fun u hu w hw k => (mem_compl.1 (hB hw)) (k.1 (hA hu))
  obtain ⟨Q, hQ⟩ : ∃ Q : Rel n, Q = (A' ×ˢ B').image fun e => ed σ e.1 e.2 := ⟨_, rfl⟩
  have q1 : Q ⊆ cross σ A := by
    rw [hQ]; intro e he
    obtain ⟨⟨u, w⟩, hj, rfl⟩ := mem_image.1 he
    exact ed_mem ho (mem_product.1 hj).1 (mem_product.1 hj).2
  have q2 : Q.card = A'.card * B'.card := by
    rw [hQ, card_image_of_injOn, card_product]
    rintro ⟨u, w⟩ hi ⟨u', w'⟩ hj e
    obtain ⟨hu, hw⟩ := mem_product.1 (mem_coe.1 hi)
    obtain ⟨hu', hw'⟩ := mem_product.1 (mem_coe.1 hj)
    obtain ⟨h1, h2⟩ := ed_inj ho hu hw hu' hw' e
    exact Prod.ext h1 h2
  have h := miss_count (cross σ A) Q q1
  rw [q2] at h; push_cast at h
  refine (Nat.cast_le.2 (card_le_card fun R hR => ?_)).trans h
  obtain ⟨h1, h2⟩ := mem_filter.1 hR
  refine mem_filter.2 ⟨h1, disjoint_left.2 fun p hp hpQ => ?_⟩
  rw [hQ] at hpQ
  obtain ⟨⟨u, w⟩, hj, rfl⟩ := mem_image.1 hpQ
  refine h2 u (mem_product.1 hj).1 w (mem_product.1 hj).2 ?_
  unfold ed at hp
  split_ifs at hp
  · exact Or.inl hp
  · exact Or.inr hp

/-- The subsets of `cross σ A` with a hole of area `>= r`. -/
def HoleQ (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (r : ℝ) : Finset (Rel n) :=
  (cross σ A).powerset.filter fun R => ¬ NoHole R A r

theorem cross_quarter (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : ((cross σ A).card : ℝ) ≤ 1 / 4 * (n : ℝ) ^ 2 := by
  have h1 := card_cross_le σ A; have h2 := card_side A
  nlinarith [sq_nonneg ((A.card : ℝ) - Aᶜ.card)]

theorem hole_count (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (r : ℝ) :
    ((HoleQ σ A r).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + (1 / 4 * (n : ℝ) ^ 2 - r)) := by
  have hsub : HoleQ σ A r ⊆ ((A.powerset ×ˢ Aᶜ.powerset).filter fun q => r ≤ (q.1.card : ℝ) * q.2.card).biUnion fun q =>
      (cross σ A).powerset.filter fun R => ∀ a ∈ q.1, ∀ b ∈ q.2, ¬ ((a, b) ∈ R ∨ (b, a) ∈ R) := by
    intro R hR
    obtain ⟨h1, h2⟩ := mem_filter.1 hR
    unfold NoHole at h2
    push Not at h2
    obtain ⟨A', hA, B', hB, h3, h4⟩ := h2
    refine mem_biUnion.2 ⟨(A', B'), mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 hA, mem_powerset.2 hB⟩, h3⟩,
      mem_filter.2 ⟨h1, fun a ha b hb => ?_⟩⟩
    rw [not_or]; exact h4 a ha b hb
  refine (card_mono_real hsub).trans ?_
  rw [Real.rpow_add two_pos]
  refine union_card _ _ ?_ (by positivity) fun q hq => ?_
  · refine (card_mono_real (filter_subset _ _)).trans (le_of_eq ?_)
    have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    rw [card_product, card_powerset, card_powerset, ← pow_add, h, Real.rpow_natCast]
    push_cast; rfl
  · obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    refine (hole_fixed (mem_powerset.1 h3) (mem_powerset.1 h4)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    linarith [cross_quarter σ A]

/-- **Lemma 3.** All but few diagrams have a side `A` (with `0.496 n <= |A|, |Aᶜ|`) without a hole of area `1e-5 n²`. -/
theorem hole_few : ∀ᶠ n : ℕ in atTop, (((diags n).filter fun H => ¬ ∃ A : Finset (Fin n), 62 / 125 * (n : ℝ) ≤ A.card ∧
    62 / 125 * (n : ℝ) ≤ Aᶜ.card ∧ NoHole H A (1 / 10 ^ 5 * (n : ℝ) ^ 2)).card : ℝ) ≤
      (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  filter_upwards [few_cost, ev_quad (1 / 10 ^ 8) 1 (by norm_num)] with n h hn
  refine (Nat.cast_le.2 (card_le_card fun H hH => ?_)).trans (h (fun σ A => HoleQ σ A (1 / 10 ^ 5 * (n : ℝ) ^ 2)) fun σ A _ _ =>
    (hole_count σ A _).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
  obtain ⟨h1, h2⟩ := mem_filter.1 hH
  refine mem_filter.2 ⟨h1, fun ⟨σ, A, _, h4, h5, h6⟩ => h2 ⟨A, h4, h5, ?_⟩⟩
  by_contra k
  exact h6 (mem_filter.2 ⟨mem_powerset.2 inter_subset_right, fun k' => k (k'.mono inter_subset_left)⟩)

end
end QGCD
#print axioms QGCD.tight_of_noHole
#print axioms QGCD.hole_few
