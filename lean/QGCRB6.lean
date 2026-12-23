import QGCRB5

/-! # Range |b| <= 3/25: index of an element with enough neighbours in the base; conflicting elements

`Sd H s i v w`: the edge between `v` and `w` is standard if `v` gets level `i`. -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD Relation
open scoped Classical
noncomputable section
variable {n : ℕ} {H : Rel n} {s : Fin n → ℤ}

def Sd (H : Rel n) (s : Fin n → ℤ) (i : ℤ) (v w : Fin n) : Prop := ((v, w) ∈ H ∧ s w = i + 1) ∨ ((w, v) ∈ H ∧ s w = i - 1)

theorem Sd.aj {i : ℤ} {v w : Fin n} (h : Sd H s i v w) : Aj H v w := h.imp And.left And.left

/-- Two neighbours of `v` with a common neighbour `u` in the base have the same index (paper, step 1, the seven bypasses). -/
theorem idx_excl (hD : IsDiag H) {v u p p' : Fin n} {i j : ℤ} (a1 : (u, p) ∈ H → s p = s u + 1) (a1' : (p, u) ∈ H → s u = s p + 1)
    (a2 : (u, p') ∈ H → s p' = s u + 1) (a2' : (p', u) ∈ H → s u = s p' + 1)
    (h1 : Sd H s i v p) (h2 : Sd H s j v p') (e1 : Aj H u p) (e2 : Aj H u p') : i = j := by
  by_contra hne
  rcases h1 with ⟨f, g⟩ | ⟨f, g⟩ <;> rcases h2 with ⟨f', g'⟩ | ⟨f', g'⟩ <;> rcases e1 with e | e <;> rcases e2 with e' | e'
  · have := a1 e; have := a2 e'; omega
  · exact hD.2 _ _ f p' (.single f') (.head e' (.single e))
  · exact hD.2 _ _ f' p (.single f) (.head e (.single e'))
  · have := a1' e; have := a2' e'; omega
  · exact hD.2 _ _ e p' (.single e') (.head f' (.single f))
  · have := a1 e; have := a2' e'; omega
  · exact hD.1 v (.head f (.head e (.head e' (.single f'))))
  · exact hD.2 _ _ e' v (.single f') (.head f (.single e))
  · exact hD.2 _ _ e' p (.single e) (.head f (.single f'))
  · exact hD.1 v (.head f' (.head e' (.head e (.single f))))
  · have := a1' e; have := a2 e'; omega
  · exact hD.2 _ _ e v (.single f) (.head f' (.single e'))
  · have := a1 e; have := a2 e'; omega
  · exact hD.2 _ _ f' u (.single e') (.head e (.single f))
  · exact hD.2 _ _ f u (.single e) (.head e' (.single f'))
  · have := a1' e; have := a2' e'; omega

/-- One order of a conflict, levels `i`, `j` of `x`, `y`. -/
def Cf1 (H : Rel n) (x y : Fin n) (i j : ℤ) : Prop := (Rp H x y ∧ j ≤ i) ∨ (i + 2 ≤ j ∧ ∃ p q, (p, q) ∈ H ∧ Rs H p x ∧ Rs H y q)

/-- **Lemma "conf"** (a): conflicting elements have no common standard neighbour. -/
theorem cf_common (hD : IsDiag H) {x y w : Fin n} {i j : ℤ} (hc : Cf1 H x y i j) (h1 : Sd H s i x w) (h2 : Sd H s j y w) : False := by
  rcases hc with ⟨p, h⟩ | ⟨h, p, q, e, k1, k2⟩ <;> rcases h1 with ⟨f, g⟩ | ⟨f, g⟩ <;> rcases h2 with ⟨f', g'⟩ | ⟨f', g'⟩
  · exact hD.2 _ _ f y p (.single f')
  · omega
  · exact hD.1 w (.head f (p.tail f'))
  · exact hD.2 _ _ f' x (.single f) p
  · omega
  · exact hD.2 _ _ e w (TransGen.tail' k1 f) (TransGen.head' f' k2)
  · omega
  · omega

/-- **Lemma "conf"** (b), without parity and without sizes: no standard edge between standard neighbours of conflicting elements. -/
theorem cf_edge (hD : IsDiag H) {x y a b : Fin n} {i j : ℤ} (hc : Cf1 H x y i j) (h1 : Sd H s i x a) (h2 : Sd H s j y b)
    (t : (a, b) ∈ H → s b = s a + 1) (t' : (b, a) ∈ H → s a = s b + 1) (e : Aj H a b) : False := by
  rcases hc with ⟨p, h⟩ | ⟨h, p, q, e0, k1, k2⟩ <;> rcases h1 with ⟨f, g⟩ | ⟨f, g⟩ <;> rcases h2 with ⟨f', g'⟩ | ⟨f', g'⟩ <;>
    rcases e with e | e
  · have := t e; omega
  · exact hD.2 _ _ f y p (.head f' (.single e))
  · have := t e; omega
  · have := t' e; omega
  · exact hD.2 _ _ e x (.single f) (p.tail f')
  · exact hD.1 x (p.trans (.head f' (.head e (.single f))))
  · have := t e; omega
  · exact hD.2 _ _ f' a (.single e) (.head f p)
  · have := t e; omega
  · have := t' e; omega
  · exact hD.2 _ _ e0 a (TransGen.tail' k1 f) (.head e (TransGen.head' f' k2))
  · have := t' e; omega
  · have := t e; omega
  · have := t' e; omega
  · have := t e; omega
  · have := t' e; omega

/-- If no element of `M` has neighbours in both `G` and `G'`, and `G` is large, then `G'` is small. -/
theorem two_sets (hn : 0 < n) {A M G G' : Finset (Fin n)} (hH : NoHole H A (691 / 10 ^ 6 * (n : ℝ) ^ 2)) (hM : M ⊆ A) (hG : G ⊆ Aᶜ)
    (hG' : G' ⊆ Aᶜ) (hno : ∀ u ∈ M, ∀ p ∈ G, ∀ p' ∈ G', Aj H u p → Aj H u p' → False) {m c z : ℝ} (hc : 0 < c) (hz : 0 < z)
    (cG : c * (n : ℝ) ≤ G.card) (cM : m * (n : ℝ) ≤ M.card) (h : 691 / 10 ^ 6 ≤ z * (m - 691 / 10 ^ 6 / c)) : (G'.card : ℝ) ≤ z * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨X, hX⟩ : ∃ X, X = M.filter fun u => ∀ p ∈ G, ¬ Aj H u p := ⟨_, rfl⟩
  have mX : ∀ {u}, u ∈ X ↔ u ∈ M ∧ ∀ p ∈ G, ¬ Aj H u p := fun {u} => by rw [hX, mem_filter]
  have b1 : (X.card : ℝ) ≤ 691 / 10 ^ 6 / c * n := by
    refine div_aux hc hn0 (Nat.cast_nonneg _) cG ?_
    by_contra k
    obtain ⟨a, ha, b, hb, e⟩ := hH X (fun u hu => hM (mX.1 hu).1) G hG (by rw [mul_comm (X.card : ℝ)]; exact (not_le.1 k).le)
    exact (mX.1 ha).2 b hb e
  have b2 : (M.card : ℝ) ≤ X.card + (M \ X).card := card_le_add fun v hv => by by_cases k : v ∈ X <;> simp [k, hv]
  by_contra k
  have k := not_le.1 k
  have b3 : (m - 691 / 10 ^ 6 / c) * n ≤ ((M \ X).card : ℝ) := by linarith
  have b4 : 0 ≤ m - 691 / 10 ^ 6 / c := by
    by_contra k'; have := mul_neg_of_pos_of_neg hz (not_le.1 k'); norm_num at h; linarith
  obtain ⟨a, ha, b, hb, e⟩ := hH (M \ X) (sdiff_subset.trans hM) G' hG' (by
    have q := mul_le_mul b3 k.le (by positivity) (Nat.cast_nonneg _)
    have q' := mul_le_mul_of_nonneg_right h (sq_nonneg (n : ℝ))
    nlinarith)
  obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 ha
  have : ∃ p ∈ G, Aj H a p := by by_contra k'; push Not at k'; exact a2 (mX.2 ⟨a1, k'⟩)
  obtain ⟨p, hp, e'⟩ := this
  exact hno a a1 p hp b hb e' e

theorem attach_gen (hn : 0 < n) (hD : IsDiag H) {A Th M O : Finset (Fin n)} (hstd : ∀ u v, (u, v) ∈ H → u ∈ Th → v ∈ Th → s v = s u + 1)
    (hH : NoHole H A (691 / 10 ^ 6 * (n : ℝ) ^ 2)) (hM : M ⊆ A) (hO : O ⊆ Aᶜ) (tM : M ⊆ Th) (tO : O ⊆ Th) (I : Finset ℤ) (v : Fin n)
    (hI0 : I.Nonempty) (hI : ∀ w ∈ O, Aj H v w → ∃ i ∈ I, Sd H s i v w) {m c z : ℝ} (hc : 0 < c) (hz : 0 < z)
    (hd : (I.card : ℝ) * (c * n) ≤ (O.filter fun w => Aj H v w).card) (cM : m * (n : ℝ) ≤ M.card)
    (h : 691 / 10 ^ 6 ≤ z * (m - 691 / 10 ^ 6 / c)) :
    ∃ i ∈ I, ((O.filter fun w => Aj H v w ∧ ¬ Sd H s i v w).card : ℝ) ≤ z * n := by
  obtain ⟨i, hi, hc'⟩ : ∃ i ∈ I, c * (n : ℝ) ≤ (O.filter fun w => Sd H s i v w).card := by
    by_contra k
    push Not at k
    have q1 : ((O.filter fun w => Aj H v w).card : ℝ) ≤ ∑ i ∈ I, ((O.filter fun w => Sd H s i v w).card : ℝ) := by
      have : (O.filter fun w => Aj H v w).card ≤ ∑ i ∈ I, (O.filter fun w => Sd H s i v w).card := by
        refine (card_le_card fun w hw => ?_).trans card_biUnion_le
        obtain ⟨w1, w2⟩ := mem_filter.1 hw
        obtain ⟨i, hi, e⟩ := hI w w1 w2
        exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨w1, e⟩⟩
      exact_mod_cast this
    have q2 := sum_lt_sum_of_nonempty hI0 k
    rw [sum_const, nsmul_eq_mul] at q2
    linarith
  refine ⟨i, hi, two_sets hn hH hM ((filter_subset _ _).trans hO) ((filter_subset _ _).trans hO) ?_ hc hz hc' cM h⟩
  intro u hu p hp p' hp' e1 e2
  obtain ⟨p1, p2⟩ := mem_filter.1 hp
  obtain ⟨p3, p4, p5⟩ := mem_filter.1 hp'
  obtain ⟨j, -, hj⟩ := hI p' p3 p4
  have := idx_excl hD (fun e => hstd _ _ e (tM hu) (tO p1)) (fun e => hstd _ _ e (tO p1) (tM hu))
    (fun e => hstd _ _ e (tM hu) (tO p3)) (fun e => hstd _ _ e (tO p3) (tM hu)) p2 hj e1 e2
  exact p5 (this ▸ hj)

variable {A Th : Finset (Fin n)}

theorem Base12.odd (hB : Base12 H A Th s) {w : Fin n} (h : w ∈ Th ∩ Aᶜ) : s w = 1 ∨ s w = 3 := by
  obtain ⟨h1, h2⟩ := mem_inter.1 h
  have := hB.rng w; have := (hB.mid w h1).not.2 (mem_compl.1 h2); omega
theorem Base12.even (hB : Base12 H A Th s) {w : Fin n} (h : w ∈ Th ∩ A) : s w = 2 := by
  obtain ⟨h1, h2⟩ := mem_inter.1 h; exact (hB.mid w h1).2 h2
theorem Base12.cA (hB : Base12 H A Th s) : 275 / 1000 * (n : ℝ) ≤ (Th ∩ A).card :=
  hB.c2.trans (card_mono_real fun v hv => by
    obtain ⟨h1, h2⟩ := mem_Lv.1 hv; exact mem_inter.2 ⟨h1, (hB.mid v h1).1 h2⟩)
theorem Base12.cB (hB : Base12 H A Th s) : 292 / 1000 * (n : ℝ) ≤ (Th ∩ Aᶜ).card :=
  hB.c13.trans (card_mono_real fun v hv => by
    rcases mem_union.1 hv with hv | hv <;>
    · obtain ⟨h1, h2⟩ := mem_Lv.1 hv
      exact mem_inter.2 ⟨h1, mem_compl.2 fun k => by have := (hB.mid v h1).2 k; omega⟩)

/-- **First attachment** (paper, step 1): index in `{0, 2, 4}` from the neighbours in levels 1, 3; index in `{1, 3}` from those in level 2. -/
theorem attach12 (hn : 0 < n) (hD : IsDiag H) (hB : Base12 H A Th s) (v : Fin n) :
    (492 / 10 ^ 4 * (n : ℝ) ≤ ((Th ∩ Aᶜ).filter fun w => Aj H v w).card → ∃ i ∈ ({0, 2, 4} : Finset ℤ),
      (((Th ∩ Aᶜ).filter fun w => Aj H v w ∧ ¬ Sd H s i v w).card : ℝ) ≤ 36 / 10 ^ 4 * n) ∧
    (413 / 10 ^ 4 * (n : ℝ) ≤ ((Th ∩ A).filter fun w => Aj H v w).card → ∃ i ∈ ({1, 3} : Finset ℤ),
      (((Th ∩ A).filter fun w => Aj H v w ∧ ¬ Sd H s i v w).card : ℝ) ≤ 29 / 10 ^ 4 * n) := by
  constructor
  · intro hd
    refine attach_gen hn hD hB.std hB.nh (M := Th ∩ A) inter_subset_right inter_subset_right inter_subset_left inter_subset_left {0, 2, 4} v
      (by simp) (fun w hw e => ?_) (c := 164 / 10 ^ 4) (m := 275 / 1000) (by norm_num) (by norm_num) ?_ hB.cA (by norm_num)
    · rcases hB.odd hw with k | k <;> rcases e with e | e
      · exact ⟨0, by simp, Or.inl ⟨e, by omega⟩⟩
      · exact ⟨2, by simp, Or.inr ⟨e, by omega⟩⟩
      · exact ⟨2, by simp, Or.inl ⟨e, by omega⟩⟩
      · exact ⟨4, by simp, Or.inr ⟨e, by omega⟩⟩
    · rw [show (({0, 2, 4} : Finset ℤ).card : ℝ) = 3 by norm_num]; linarith
  · intro hd
    refine attach_gen hn hD hB.std hB.nh.compl (M := Th ∩ Aᶜ) inter_subset_right (by rw [compl_compl]; exact inter_subset_right)
      inter_subset_left inter_subset_left {1, 3} v
      (by simp) (fun w hw e => ?_) (c := 2065 / 10 ^ 5) (m := 292 / 1000) (by norm_num) (by norm_num) ?_ hB.cB (by norm_num)
    · have k := hB.even hw
      rcases e with e | e
      · exact ⟨1, by simp, Or.inl ⟨e, by omega⟩⟩
      · exact ⟨3, by simp, Or.inr ⟨e, by omega⟩⟩
    · rw [show (({1, 3} : Finset ℤ).card : ℝ) = 2 by norm_num]; linarith

end
end QGCR
#print axioms QGCR.attach12
#print axioms QGCR.cf_edge
#print axioms QGCR.cf_common
