import QGCRAWrong

/-! # Lost pairs (paper, (lost)): every wrong neighbour kills `p₀ n` free pairs -/

namespace QGCR
open Finset Relation QGCW QGCD
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `c` lost pairs at each element of `W'`: at least `c |W'| / 2`, and at least `c |W'| - |W'|² / 4` altogether. -/
theorem lost_pairs {J : Finset (V × V)} {s : V → ℤ} {W W' : Finset V} (hW : W' ⊆ W) {c : ℝ}
    (h : ∀ w ∈ W', ∃ N : Finset V, c ≤ N.card ∧ ∀ v ∈ N, v ∈ W ∧ Odd (s v - s w) ∧ (v, w) ∉ Fr J s W ∧ (w, v) ∉ Fr J s W) :
    ∃ Λ : ℝ, ((Fr J s W).card : ℝ) + Λ ≤ (Pev s W).card * (Pod s W).card ∧ c * W'.card / 2 ≤ Λ ∧ c * W'.card - (W'.card : ℝ) ^ 2 / 4 ≤ Λ := by
  obtain ⟨P, hP⟩ : ∃ P, P = Pev s W ×ˢ Pod s W := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = P.filter fun e => ¬ (e ∈ Fr J s W ∨ (e.2, e.1) ∈ Fr J s W) := ⟨_, rfl⟩
  have pe : ∀ v, v ∈ Pev s W ↔ v ∈ W ∧ s v % 2 = 0 := fun v => by rw [Pev, mem_filter, Int.even_iff]
  have po : ∀ v, v ∈ Pod s W ↔ v ∈ W ∧ s v % 2 = 1 := fun v => by rw [Pod, mem_filter, Int.not_even_iff]
  have h1 : (Fr J s W).card ≤ (P.filter fun e => e ∈ Fr J s W ∨ (e.2, e.1) ∈ Fr J s W).card := by
    refine card_le_card_of_injOn (fun e => if s e.1 % 2 = 0 then e else (e.2, e.1)) (fun ⟨a, b⟩ he => ?_) (fun ⟨a, b⟩ he ⟨a', b'⟩ he' e => ?_)
    · have he := mem_coe.1 he
      obtain ⟨⟨k1, k2⟩, k3⟩ := mem_Es.1 (mem_Fr.1 he).1
      dsimp only
      split_ifs with k
      · exact mem_coe.2 (mem_filter.2 ⟨hP ▸ mem_product.2 ⟨(pe a).2 ⟨k1, k⟩, (po b).2 ⟨k2, by omega⟩⟩, Or.inl he⟩)
      · exact mem_coe.2 (mem_filter.2 ⟨hP ▸ mem_product.2 ⟨(pe b).2 ⟨k2, by omega⟩, (po a).2 ⟨k1, by omega⟩⟩, Or.inr he⟩)
    · have k3 := (mem_Es.1 (mem_Fr.1 (mem_coe.1 he)).1).2
      have k3' := (mem_Es.1 (mem_Fr.1 (mem_coe.1 he')).1).2
      dsimp only at e
      split_ifs at e with c1 c2 c2
      · exact e
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e; subst e1; subst e2; omega
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e; subst e1; subst e2; omega
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e; rw [e1, e2]
  have h2 : (P.filter fun e => e ∈ Fr J s W ∨ (e.2, e.1) ∈ Fr J s W).card + B.card = P.card := by
    rw [hB]; exact card_filter_add_card_filter_not _
  have h3 : P.card = (Pev s W).card * (Pod s W).card := by rw [hP, card_product]
  obtain ⟨E, hE⟩ : ∃ E, E = W'.filter fun w => s w % 2 = 0 := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, O = W'.filter fun w => ¬ s w % 2 = 0 := ⟨_, rfl⟩
  have hEO : E.card + O.card = W'.card := by rw [hE, hO]; exact card_filter_add_card_filter_not _
  have b1 : c * E.card ≤ ((B.filter fun e => e.1 ∈ E).card : ℝ) := by
    have k1 : ∀ e ∈ B.filter (fun e => e.1 ∈ E), e.1 ∈ E := fun e he => (mem_filter.1 he).2
    rw [card_eq_sum_card_fiberwise k1, mul_comm, ← nsmul_eq_mul]; push_cast
    refine card_nsmul_le_sum _ _ _ fun w hw => ?_
    obtain ⟨w1, w2⟩ := mem_filter.1 (hE ▸ hw)
    obtain ⟨N, n1, n2⟩ := h w w1
    refine n1.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun v => (w, v)) (fun v hv => ?_) fun _ _ _ _ e => (Prod.mk.inj e).2))
    obtain ⟨v1, v2, v3, v4⟩ := n2 v (mem_coe.1 hv)
    rw [Int.odd_iff] at v2
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨?_, hw⟩, rfl⟩)
    rw [hB, hP]
    exact mem_filter.2 ⟨mem_product.2 ⟨(pe w).2 ⟨hW w1, w2⟩, (po v).2 ⟨v1, by omega⟩⟩, fun k => k.elim v4 v3⟩
  have b2 : c * O.card ≤ ((B.filter fun e => e.2 ∈ O).card : ℝ) := by
    have k1 : ∀ e ∈ B.filter (fun e => e.2 ∈ O), e.2 ∈ O := fun e he => (mem_filter.1 he).2
    rw [card_eq_sum_card_fiberwise k1, mul_comm, ← nsmul_eq_mul]; push_cast
    refine card_nsmul_le_sum _ _ _ fun w hw => ?_
    obtain ⟨w1, w2⟩ := mem_filter.1 (hO ▸ hw)
    obtain ⟨N, n1, n2⟩ := h w w1
    refine n1.trans (Nat.cast_le.2 (card_le_card_of_injOn (fun v => (v, w)) (fun v hv => ?_) fun _ _ _ _ e => (Prod.mk.inj e).1))
    obtain ⟨v1, v2, v3, v4⟩ := n2 v (mem_coe.1 hv)
    rw [Int.odd_iff] at v2
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨?_, hw⟩, rfl⟩)
    rw [hB, hP]
    exact mem_filter.2 ⟨mem_product.2 ⟨(pe v).2 ⟨v1, by omega⟩, (po w).2 ⟨hW w1, by omega⟩⟩, fun k => k.elim v3 v4⟩
  have b3 : (B.filter fun e => e.1 ∈ E).card + (B.filter fun e => e.2 ∈ O).card ≤ B.card + E.card * O.card := by
    rw [← card_union_add_card_inter, ← card_product]
    refine add_le_add (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))) (card_le_card fun e he => ?_)
    obtain ⟨a, b⟩ := mem_inter.1 he
    exact mem_product.2 ⟨(mem_filter.1 a).2, (mem_filter.1 b).2⟩
  have b4 : ((B.filter fun e => e.1 ∈ E).card : ℝ) ≤ B.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have b5 : ((B.filter fun e => e.2 ∈ O).card : ℝ) ≤ B.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have b3' : ((B.filter fun e => e.1 ∈ E).card : ℝ) + (B.filter fun e => e.2 ∈ O).card ≤ B.card + (E.card : ℝ) * O.card := by exact_mod_cast b3
  have e1 : (W'.card : ℝ) = E.card + O.card := by exact_mod_cast hEO.symm
  refine ⟨B.card, ?_, ?_, ?_⟩
  · have : (Fr J s W).card + B.card ≤ (Pev s W).card * (Pod s W).card := by omega
    exact_mod_cast this
  · rw [e1]; linarith
  · rw [e1]; nlinarith [sq_nonneg ((E.card : ℝ) - O.card)]

/-- The lost pairs of a diagram: `W'` a set of wrong neighbours of elements `x ∉ W` with `≥ c` standard ones. -/
theorem lost_wrong {H : Finset (V × V)} {s : V → ℤ} {W W' : Finset V} (hL : Lay H s W) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) {c : ℝ} (c0 : 0 < c)
    (h : ∀ w ∈ W', ∃ x, x ∉ W ∧ ∃ i, w ∈ Ns H s W x i ∧ c ≤ (St H s W x i).card) :
    ∃ Λ : ℝ, ((Fr (touch H Wᶜ) s W).card : ℝ) + Λ ≤ (Pev s W).card * (Pod s W).card ∧ c * W'.card / 2 ≤ Λ ∧
      c * W'.card - (W'.card : ℝ) ^ 2 / 4 ≤ Λ := by
  refine lost_pairs (fun w hw => ?_) fun w hw => ?_
  · obtain ⟨x, -, i, h1, -⟩ := h w hw; exact (mem_Ns.1 h1).1
  · obtain ⟨x, hx, i, h1, h2⟩ := h w hw
    refine ⟨St H s W x i, h2, fun v hv => ?_⟩
    rw [← St_touch hx] at hv; rw [← Ns_touch hx] at h1
    obtain ⟨g1, g2, g3⟩ := wrong_side hL.conf hr hv h1
    obtain ⟨g4, g5⟩ := mem_St.1 hv
    refine ⟨g4, ?_, g3, g2⟩
    rw [Int.odd_iff]
    rcases g1 with ⟨-, k | k⟩ | ⟨-, k | k⟩ <;> rcases g5 with ⟨-, k'⟩ | ⟨-, k'⟩ <;> omega

end
end QGCR
#print axioms QGCR.lost_wrong
