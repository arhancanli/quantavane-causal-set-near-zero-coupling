import QGCRFrame

/-! # Range |b| <= 3/25, Lemma "transfer"

Sets of any two sizes `x, y > 0.00165 n` with `(x - 0.00165 n)(y - 0.00165 n) >= 6.91e-4 n²` in opposite sides of a level map are joined. -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sides12 {N a1 a2 b1 b2 : ℝ} (hN : 0 < N) (p1 : 0 ≤ a1) (p2 : 0 ≤ a2) (p3 : 0 ≤ b1) (p4 : 0 ≤ b2)
    (h1 : 4296 / 10 ^ 4 * N ≤ a1 + a2) (h2 : 4296 / 10 ^ 4 * N ≤ b1 + b2) (h3 : a1 * b1 ≤ 691 / 10 ^ 6 * N ^ 2)
    (h4 : a2 * b2 ≤ 691 / 10 ^ 6 * N ^ 2) :
    (a2 ≤ 165 / 10 ^ 5 * N ∧ b1 ≤ 165 / 10 ^ 5 * N) ∨ (a1 ≤ 165 / 10 ^ 5 * N ∧ b2 ≤ 165 / 10 ^ 5 * N) := by
  have key : ∀ a1 a2 b1 b2 : ℝ, 0 ≤ a1 → 0 ≤ a2 → 0 ≤ b1 → 0 ≤ b2 → 4296 / 10 ^ 4 * N ≤ a1 + a2 → 4296 / 10 ^ 4 * N ≤ b1 + b2 →
      a1 * b1 ≤ 691 / 10 ^ 6 * N ^ 2 → a2 * b2 ≤ 691 / 10 ^ 6 * N ^ 2 → a2 ≤ a1 →
      a2 ≤ 165 / 10 ^ 5 * N ∧ b1 ≤ 165 / 10 ^ 5 * N := by
    intro a1 a2 b1 b2 p1 p2 p3 p4 h1 h2 h3 h4 h
    have g1 := div_aux (c := 2148 / 10 ^ 4) (by norm_num) hN p3 (by linarith) h3
    have g2 : 4263 / 10 ^ 4 * N ≤ b2 := by norm_num at g1; linarith
    have g3 := div_aux (c := 4263 / 10 ^ 4) (by norm_num) hN p2 g2 (by rw [mul_comm]; exact h4)
    have g4 : 4263 / 10 ^ 4 * N ≤ a1 := by norm_num at g3; linarith
    have g5 := div_aux (c := 4263 / 10 ^ 4) (by norm_num) hN p3 g4 h3
    norm_num at g3 g5 ⊢
    constructor <;> linarith
  rcases le_total a2 a1 with h | h
  · exact Or.inl (key a1 a2 b1 b2 p1 p2 p3 p4 h1 h2 h3 h4 h)
  · exact Or.inr (key a2 a1 b2 b1 p2 p1 p4 p3 (by linarith) (by linarith) h4 h3 h)

variable {H : Finset (V × V)} {A Th : Finset V} {s : V → ℤ} {N : ℝ}

/-- (T): an edge between sets of the two sides, any two sizes above `0.00165 N`. -/
theorem hit12 (hH : NoHole H A (691 / 10 ^ 6 * N ^ 2)) (ho : ((Pod s Th ∩ A).card : ℝ) ≤ 165 / 10 ^ 5 * N)
    (he : ((Pev s Th ∩ Aᶜ).card : ℝ) ≤ 165 / 10 ^ 5 * N) {X Y : Finset V} (hX : X ⊆ Pev s Th) (hY : Y ⊆ Pod s Th)
    (hXc : 165 / 10 ^ 5 * N < X.card) (hYc : 165 / 10 ^ 5 * N < Y.card)
    (hr : 691 / 10 ^ 6 * N ^ 2 ≤ ((X.card : ℝ) - 165 / 10 ^ 5 * N) * (Y.card - 165 / 10 ^ 5 * N)) :
    ∃ a ∈ X, ∃ b ∈ Y, (a, b) ∈ H ∨ (b, a) ∈ H := by
  have h1 := split_A X A
  have h2 := split_A Y A
  have h3 := card_mono_real (inter_subset_inter_right hX : X ∩ Aᶜ ⊆ Pev s Th ∩ Aᶜ)
  have h4 := card_mono_real (inter_subset_inter_right hY : Y ∩ A ⊆ Pod s Th ∩ A)
  obtain ⟨a, ha, b, hb, e⟩ := hH _ inter_subset_right _ inter_subset_right (hr.trans
    (mul_le_mul (by linarith : (X.card : ℝ) - 165 / 10 ^ 5 * N ≤ (X ∩ A).card) (by linarith : (Y.card : ℝ) - 165 / 10 ^ 5 * N ≤ (Y ∩ Aᶜ).card)
      (by linarith) (Nat.cast_nonneg _)))
  exact ⟨a, (mem_inter.1 ha).1, b, (mem_inter.1 hb).1, e⟩

/-- **Lemma "transfer"** for `|b| <= 3/25`. -/
theorem transfer12 (hN : 0 < N) (hA : 4736 / 10 ^ 4 * N ≤ A.card) (hA' : 4736 / 10 ^ 4 * N ≤ Aᶜ.card) (hT : (Thᶜ.card : ℝ) ≤ 44 / 1000 * N)
    (hstd : ∀ u v, (u, v) ∈ H → u ∈ Th → v ∈ Th → s v = s u + 1) (hH : NoHole H A (691 / 10 ^ 6 * N ^ 2)) :
    ∃ B, (B = A ∨ B = Aᶜ) ∧ ((Pod s Th ∩ B).card : ℝ) ≤ 165 / 10 ^ 5 * N ∧ ((Pev s Th ∩ Bᶜ).card : ℝ) ≤ 165 / 10 ^ 5 * N ∧
      47195 / 10 ^ 5 * N - Thᶜ.card ≤ (Pev s Th).card ∧ 47195 / 10 ^ 5 * N - Thᶜ.card ≤ (Pod s Th).card ∧
      ∀ X ⊆ Pev s Th, ∀ Y ⊆ Pod s Th, 165 / 10 ^ 5 * N < X.card → 165 / 10 ^ 5 * N < Y.card →
        691 / 10 ^ 6 * N ^ 2 ≤ ((X.card : ℝ) - 165 / 10 ^ 5 * N) * (Y.card - 165 / 10 ^ 5 * N) →
        ∃ a ∈ X, ∃ b ∈ Y, (a, b) ∈ H ∨ (b, a) ∈ H := by
  have cov : ∀ B : Finset V, (B.card : ℝ) ≤ (Pev s Th ∩ B).card + ((Pod s Th ∩ B).card + (Thᶜ).card) := fun B =>
    card_le_add3 fun v hv => by
      by_cases h1 : v ∈ Th
      · by_cases h2 : Even (s v)
        · exact mem_union_left _ (mem_inter.2 ⟨mem_filter.2 ⟨h1, h2⟩, hv⟩)
        · exact mem_union_right _ (mem_union_left _ (mem_inter.2 ⟨mem_filter.2 ⟨h1, h2⟩, hv⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_compl.2 h1))
  have ne : ∀ (P : Finset V), (∀ u ∈ P, u ∈ Th) → (∀ u ∈ P, ∀ v ∈ P, (Even (s u) ↔ Even (s v))) →
      ((P ∩ A).card : ℝ) * (P ∩ Aᶜ).card ≤ 691 / 10 ^ 6 * N ^ 2 := by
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
  have q1 : (0 : ℝ) ≤ ((Pev s Th ∩ Aᶜ).card : ℝ) := Nat.cast_nonneg _
  have q2 : (0 : ℝ) ≤ ((Pod s Th ∩ A).card : ℝ) := Nat.cast_nonneg _
  have q3 : (0 : ℝ) ≤ ((Pev s Th ∩ A).card : ℝ) := Nat.cast_nonneg _
  have q4 : (0 : ℝ) ≤ ((Pod s Th ∩ Aᶜ).card : ℝ) := Nat.cast_nonneg _
  rcases sides12 hN q3 q2 q1 q4 (by linarith) (by linarith) n1 n2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨A, Or.inl rfl, h1, h2, by linarith, by linarith, fun X hX Y hY h3 h4 h5 => hit12 hH h1 h2 hX hY h3 h4 h5⟩
  · have h1' : ((Pev s Th ∩ Aᶜᶜ).card : ℝ) ≤ 165 / 10 ^ 5 * N := by rw [compl_compl]; exact h1
    exact ⟨Aᶜ, Or.inr rfl, h2, h1', by linarith, by linarith, fun X hX Y hY h3 h4 h5 => hit12 hH.compl h2 h1' hX hY h3 h4 h5⟩

end
end QGCR
#print axioms QGCR.transfer12
