import QGCRB3
import QGCDBase

/-! # Range |b| <= 3/25: tools for the rough base

`match_upto`: a matching of at most `m` edges, maximal if it has fewer. `no_four12`: the bypass X1 -> X2 -> X3 -> X4. `cuts12`: the four cuts. -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem match_upto (E : Fin n → Fin n → Prop) (m : ℕ) : ∃ (Z : Finset (Fin n)) (g : Fin n → Fin n), Z.card ≤ m ∧
    (∀ u ∈ Z, E u (g u) ∧ g u ∉ Z) ∧ (∀ u ∈ Z, ∀ v ∈ Z, g u = g v → u = v) ∧
    (Z.card < m → ∀ u v, E u v → u ≠ v → (u ∈ Z ∨ ∃ z ∈ Z, g z = u) ∨ (v ∈ Z ∨ ∃ z ∈ Z, g z = v)) := by
  induction m with
  | zero => exact ⟨∅, id, by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨Z, g, h1, h2, h3, h4⟩ := ih
    by_cases hc : ∀ u v, E u v → u ≠ v → (u ∈ Z ∨ ∃ z ∈ Z, g z = u) ∨ (v ∈ Z ∨ ∃ z ∈ Z, g z = v)
    · exact ⟨Z, g, by omega, h2, h3, fun _ => hc⟩
    · push Not at hc
      obtain ⟨u, v, e, hne, ⟨u1, u2⟩, v1, v2⟩ := hc
      have hm : Z.card = m := by
        by_contra k
        rcases h4 (by omega) u v e hne with (a | ⟨z, a, b⟩) | (a | ⟨z, a, b⟩)
        · exact u1 a
        · exact u2 z a b
        · exact v1 a
        · exact v2 z a b
      have gz : ∀ z ∈ Z, Function.update g u v z = g z := fun z hz => Function.update_of_ne (fun k : z = u => u1 (by rw [← k]; exact hz)) _ _
      have gu : Function.update g u v u = v := Function.update_self _ _ _
      refine ⟨insert u Z, Function.update g u v, (card_insert_le _ _).trans (by omega), ?_, ?_, fun k => ?_⟩
      · intro z hz
        by_cases hzu : z = u
        · rw [hzu, gu]; exact ⟨e, fun k => (mem_insert.1 k).elim (fun k => hne k.symm) v1⟩
        · have hz := (mem_insert.1 hz).resolve_left hzu
          rw [gz z hz]; exact ⟨(h2 z hz).1, fun k => (mem_insert.1 k).elim (fun k => u2 z hz k) (h2 z hz).2⟩
      · intro a ha b hb k
        by_cases hau : a = u <;> by_cases hbu : b = u
        · rw [hau, hbu]
        · have hb := (mem_insert.1 hb).resolve_left hbu
          rw [hau, gu, gz b hb] at k; exact absurd k.symm (v2 b hb)
        · have ha := (mem_insert.1 ha).resolve_left hau
          rw [hbu, gu, gz a ha] at k; exact absurd k (v2 a ha)
        · have ha := (mem_insert.1 ha).resolve_left hau
          have hb := (mem_insert.1 hb).resolve_left hbu
          rw [gz a ha, gz b hb] at k; exact h3 a ha b hb k
      · rw [card_insert_of_notMem u1] at k; omega

/-- The numbers of `no_four12`: `(0.039 - l1)(0.036 - l4) >= 6.91e-4` if `0.0359 l1 + 0.0504 l4 <= 6.909e-4`. -/
theorem four_num {N a b x y : ℝ} (hN : 0 < N) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 359 / 10 ^ 4 * a + 504 / 10 ^ 4 * b ≤ 6909 / 10 ^ 7 * N)
    (hx : 39 / 1000 * N - a ≤ x) (hy : 36 / 1000 * N - b ≤ y) : 691 / 10 ^ 6 * N ^ 2 ≤ x * y := by
  have a1 : a ≤ 1925 / 10 ^ 5 * N := by linarith
  have a2 : 2229 / 10 ^ 5 * N + 712 / 1000 * a ≤ 36 / 1000 * N - b := by linarith
  have a3 : 0 ≤ 39 / 1000 * N - a := by linarith
  have a4 : 0 ≤ 2229 / 10 ^ 5 * N + 712 / 1000 * a := by positivity
  have a5 := mul_le_mul hx (a2.trans hy) a4 (a3.trans hx)
  have a6 : 0 ≤ a * (1925 / 10 ^ 5 * N - a) := mul_nonneg ha (by linarith)
  have a7 : 0 ≤ N * (1925 / 10 ^ 5 * N - a) := mul_nonneg hN.le (by linarith)
  nlinarith

theorem edge_up {σ : Equiv.Perm (Fin n)} {H : Rel n} (hup : UpS σ H) {a b : Fin n} (h : σ a < σ b) (e : Aj H a b) : (a, b) ∈ H :=
  e.resolve_right fun k => absurd (hup _ _ k) (not_lt.2 h.le)

/-- **The bypass**: no four sets of `0.039, 0.1144, 0.1728, 0.036` times `n` elements, alternating between the parts, in increasing position. -/
theorem no_four12 {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} {H : Rel n} (hD : IsDiag H) (hup : UpS σ H)
    (hH : NoHole H S (691 / 10 ^ 6 * (n : ℝ) ^ 2)) (hG : CG H S (6909 / 10 ^ 7 * (n : ℝ) ^ 2)) (hn : 100000 ≤ n)
    {X1 X2 X3 X4 : Finset (Fin n)} (h1 : X1 ⊆ S) (h2 : X2 ⊆ Sᶜ) (h3 : X3 ⊆ S) (h4 : X4 ⊆ Sᶜ)
    (o12 : ∀ a ∈ X1, ∀ b ∈ X2, σ a < σ b) (o23 : ∀ a ∈ X2, ∀ b ∈ X3, σ a < σ b) (o34 : ∀ a ∈ X3, ∀ b ∈ X4, σ a < σ b)
    (o14 : ∀ a ∈ X1, ∀ b ∈ X4, σ a < σ b) (c1 : 39 / 1000 * (n : ℝ) ≤ X1.card) (c2 : 1144 / 10 ^ 4 * (n : ℝ) ≤ X2.card)
    (c3 : 1728 / 10 ^ 4 * (n : ℝ) ≤ X3.card) (c4 : 36 / 1000 * (n : ℝ) ≤ X4.card) : False := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ne : ∀ {X : Finset (Fin n)} {c : ℝ}, 0 < c → c * (n : ℝ) ≤ X.card → X.Nonempty := fun hc h => by
    rw [← Finset.card_pos]; exact_mod_cast (mul_pos hc hn0).trans_le h
  obtain ⟨x2, hx2⟩ := ne (by norm_num) c2
  obtain ⟨x3, hx3⟩ := ne (by norm_num) c3
  have d13 : ∀ t ∈ X3, t ∉ X1 := fun t k l => absurd ((o12 t l x2 hx2).trans (o23 x2 hx2 t k)) (lt_irrefl _)
  have d24 : ∀ t ∈ X2, t ∉ X4 := fun t k l => absurd ((o23 t k x3 hx3).trans (o34 x3 hx3 t l)) (lt_irrefl _)
  have nS : ∀ {t}, t ∈ Sᶜ → t ∉ S := fun h => mem_compl.1 h
  have fl : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ⌊c * (n : ℝ)⌋₊ < n + 1 := fun {c} h0 h => by
    refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_); nlinarith
  obtain ⟨D2, hD2⟩ : ∃ D : Fin (n + 1), D.val = ⌊208 / 10 ^ 4 * (n : ℝ)⌋₊ := ⟨⟨_, fl (by norm_num) (by norm_num)⟩, rfl⟩
  obtain ⟨D3, hD3⟩ : ∃ D : Fin (n + 1), D.val = ⌊3323 / 10 ^ 5 * (n : ℝ)⌋₊ := ⟨⟨_, fl (by norm_num) (by norm_num)⟩, rfl⟩
  have f2 : (D2.val : ℝ) ≤ 208 / 10 ^ 4 * n := by rw [hD2]; exact Nat.floor_le (by positivity)
  have f3 : (D3.val : ℝ) ≤ 3323 / 10 ^ 5 * n := by rw [hD3]; exact Nat.floor_le (by positivity)
  have f2' : 208 / 10 ^ 4 * (n : ℝ) < D2.val + 1 := by rw [hD2]; exact Nat.lt_floor_add_one _
  have f3' : 3323 / 10 ^ 5 * (n : ℝ) < D3.val + 1 := by rw [hD3]; exact Nat.lt_floor_add_one _
  obtain ⟨Y1, hY1⟩ : ∃ Y, Y = X1.filter fun u => (X2.filter fun t => Aj H u t).card ≤ D2.val := ⟨_, rfl⟩
  obtain ⟨Y4, hY4⟩ : ∃ Y, Y = X4.filter fun u => (X3.filter fun t => Aj H u t).card ≤ D3.val := ⟨_, rfl⟩
  have m1 : ∀ {u}, u ∈ Y1 ↔ u ∈ X1 ∧ (X2.filter fun t => Aj H u t).card ≤ D2.val := fun {u} => by rw [hY1, mem_filter]
  have m4 : ∀ {u}, u ∈ Y4 ↔ u ∈ X4 ∧ (X3.filter fun t => Aj H u t).card ≤ D3.val := fun {u} => by rw [hY4, mem_filter]
  have s1 : ∀ {u}, u ∈ Y1 → u ∈ S := fun h => h1 (m1.1 h).1
  have s4 : ∀ {u}, u ∈ Y4 → u ∉ S := fun h => nS (h4 (m4.1 h).1)
  -- the cost of the rows
  have hcost := hG (Y1 ∪ Y4) ∅ id (fun u => if u ∈ S then 0 else 1) (fun j => if j = 0 then X2 else X3) (fun j => if j = 0 then D2 else D3)
    ⟨fun _ _ => notMem_empty _, by simp, by simp, fun u hu t ht => by
        rcases mem_union.1 (hu.resolve_right (notMem_empty _)) with hu | hu
        · simp only [if_pos (s1 hu), if_true] at ht
          exact fun k => nS (h2 ht) (k.1 (s1 hu))
        · simp only [if_neg (s4 hu), one_ne_zero, if_false] at ht
          exact fun k => s4 hu (k.2 (h3 ht)),
      fun u hu t ht => by
        rcases mem_union.1 (hu.resolve_right (notMem_empty _)) with hu | hu
        · simp only [if_pos (s1 hu), if_true] at ht
          exact ⟨fun k => (mem_union.1 k).elim (fun k => nS (h2 ht) (s1 k)) fun k => d24 t ht (m4.1 k).1, notMem_empty _, by simp⟩
        · simp only [if_neg (s4 hu), one_ne_zero, if_false] at ht
          exact ⟨fun k => (mem_union.1 k).elim (fun k => d13 t ht (m1.1 k).1) fun k => s4 k (h3 ht), notMem_empty _, by simp⟩⟩
    (fun u hu => by
        rcases mem_union.1 hu with hu | hu
        · simp only [if_pos (s1 hu), if_true]; exact (m1.1 hu).2
        · simp only [if_neg (s4 hu), one_ne_zero, if_false]; exact (m4.1 hu).2)
    (by simp)
  unfold tot at hcost
  rw [sum_empty, add_zero, sum_union (disjoint_left.2 fun u k l => s4 l (s1 k))] at hcost
  have t2 := cst_ge c5 (by norm_num) f2 c2
  have t3 := cst_ge c6 (by norm_num) f3 c3
  have r2 : 359 / 10 ^ 4 * (n : ℝ) * Y1.card ≤ ∑ u ∈ Y1, cst (if (if u ∈ S then (0 : Fin 5) else 1) = 0 then X2 else X3).card
      (if (if u ∈ S then (0 : Fin 5) else 1) = 0 then D2 else D3).val := by
    have := card_nsmul_le_sum Y1 (fun u => cst (if (if u ∈ S then (0 : Fin 5) else 1) = 0 then X2 else X3).card
      (if (if u ∈ S then (0 : Fin 5) else 1) = 0 then D2 else D3).val) (359 / 10 ^ 4 * (n : ℝ)) fun u hu => by
        simp only [if_pos (s1 hu), if_true]; linarith
    rwa [nsmul_eq_mul, mul_comm] at this
  have r3 : 504 / 10 ^ 4 * (n : ℝ) * Y4.card ≤ ∑ u ∈ Y4, cst (if (if u ∈ S then (0 : Fin 5) else 1) = 0 then X2 else X3).card
      (if (if u ∈ S then (0 : Fin 5) else 1) = 0 then D2 else D3).val := by
    have := card_nsmul_le_sum Y4 (fun u => cst (if (if u ∈ S then (0 : Fin 5) else 1) = 0 then X2 else X3).card
      (if (if u ∈ S then (0 : Fin 5) else 1) = 0 then D2 else D3).val) (504 / 10 ^ 4 * (n : ℝ)) fun u hu => by
        simp only [if_neg (s4 hu), one_ne_zero, if_false]; linarith
    rwa [nsmul_eq_mul, mul_comm] at this
  have hl : 359 / 10 ^ 4 * (Y1.card : ℝ) + 504 / 10 ^ 4 * Y4.card ≤ 6909 / 10 ^ 7 * n := by
    have := (add_le_add r2 r3).trans hcost.le
    refine le_of_mul_le_mul_left ?_ hn0
    linarith
  -- the others
  have p1 : (X1.card : ℝ) - Y1.card ≤ (X1 \ Y1).card := by
    have := card_le_add (show X1 ⊆ Y1 ∪ (X1 \ Y1) by intro v hv; by_cases k : v ∈ Y1 <;> simp [k, hv])
    linarith
  have p4 : (X4.card : ℝ) - Y4.card ≤ (X4 \ Y4).card := by
    have := card_le_add (show X4 ⊆ Y4 ∪ (X4 \ Y4) by intro v hv; by_cases k : v ∈ Y4 <;> simp [k, hv])
    linarith
  obtain ⟨x, hx, y, hy, e⟩ := hH (X1 \ Y1) (sdiff_subset.trans h1) (X4 \ Y4) (sdiff_subset.trans h4)
    (four_num hn0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl (by linarith) (by linarith))
  obtain ⟨x1, x2'⟩ := Finset.mem_sdiff.1 hx
  obtain ⟨y1, y2'⟩ := Finset.mem_sdiff.1 hy
  have x3' : 208 / 10 ^ 4 * (n : ℝ) ≤ (X2.filter fun t => Aj H x t).card := by
    have : D2.val + 1 ≤ (X2.filter fun t => Aj H x t).card := by
      by_contra k; exact x2' (m1.2 ⟨x1, by omega⟩)
    have : (D2.val : ℝ) + 1 ≤ (X2.filter fun t => Aj H x t).card := by exact_mod_cast this
    linarith
  have y3' : 3323 / 10 ^ 5 * (n : ℝ) ≤ (X3.filter fun t => Aj H y t).card := by
    have : D3.val + 1 ≤ (X3.filter fun t => Aj H y t).card := by
      by_contra k; exact y2' (m4.2 ⟨y1, by omega⟩)
    have : (D3.val : ℝ) + 1 ≤ (X3.filter fun t => Aj H y t).card := by exact_mod_cast this
    linarith
  obtain ⟨y', hy', x', hx', e'⟩ := hH (X3.filter fun t => Aj H y t) ((filter_subset _ _).trans h3)
    (X2.filter fun t => Aj H x t) ((filter_subset _ _).trans h2) (by
      have := mul_le_mul y3' x3' (by positivity) (Nat.cast_nonneg _)
      nlinarith [sq_nonneg (n : ℝ)])
  obtain ⟨a1, a2⟩ := mem_filter.1 hx'
  obtain ⟨a3, a4⟩ := mem_filter.1 hy'
  exact hD.2 _ _ (edge_up hup (o14 x x1 y y1) e) x' (.single (edge_up hup (o12 x x1 x' a1) a2))
    (.head (edge_up hup (o23 x' a1 y' a3) e'.symm) (.single (edge_up hup (o34 y' a3 y y1) a4.symm)))

/-- The cuts along `σ` with four sizes. -/
theorem cuts12 {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} {q1 q2 q3 q4 i1 : ℕ} (hq2 : 1 ≤ q2) (hq3 : 1 ≤ q3)
    (h1 : cnt σ S i1 = q1) (h2 : cnt σ Sᶜ i1 ≤ q1) (hS : q1 + q2 ≤ Sᶜ.card)
    (hno : ∀ X1 X2 X3 X4 : Finset (Fin n), X1 ⊆ S → X2 ⊆ Sᶜ → X3 ⊆ S → X4 ⊆ Sᶜ → (∀ a ∈ X1, ∀ b ∈ X2, σ a < σ b) →
      (∀ a ∈ X2, ∀ b ∈ X3, σ a < σ b) → (∀ a ∈ X3, ∀ b ∈ X4, σ a < σ b) → (∀ a ∈ X1, ∀ b ∈ X4, σ a < σ b) →
      q1 ≤ X1.card → q2 ≤ X2.card → q3 ≤ X3.card → q4 ≤ X4.card → False) :
    ∃ L1 M L3 : Finset (Fin n), L1 ⊆ S ∧ M ⊆ Sᶜ ∧ L3 ⊆ S ∧ (∀ a ∈ L1, ∀ b ∈ M, σ a < σ b) ∧ (∀ a ∈ M, ∀ b ∈ L3, σ a < σ b) ∧
      (Sᶜ \ M).card ≤ q1 + q2 + q4 ∧ (S \ (L1 ∪ L3)).card ≤ q3 := by
  have k2 : cnt σ Sᶜ i1 + q2 ≤ cnt σ Sᶜ n := by rw [cnt_top]; omega
  obtain ⟨i2, hi2, e2⟩ := cnt_ivt σ Sᶜ _ n k2
  have h12 : i1 ≤ i2 := by
    by_contra h
    have := cnt_mono σ Sᶜ (by omega : i2 ≤ i1); omega
  have sub : ∀ (Q : Finset (Fin n)) (i j : ℕ), slab σ Q i j ⊆ Q := fun Q i j => filter_subset _ _
  obtain ⟨i3, hi3, h23, f1, f2⟩ : ∃ i3 ≤ n, i2 ≤ i3 ∧ (slab σ S i2 i3).card ≤ q3 ∧ (slab σ Sᶜ i3 n).card ≤ q4 := by
    by_cases hcase : cnt σ S i2 + q3 ≤ cnt σ S n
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
  refine ⟨slab σ S 0 i2, slab σ Sᶜ i2 i3, slab σ S i3 n, sub _ _ _, sub _ _ _, sub _ _ _, slab_lt le_rfl, slab_lt le_rfl, ?_, ?_⟩
  · have hr : Sᶜ \ slab σ Sᶜ i2 i3 ⊆ (Sᶜ.filter fun v => (σ v).val < i2) ∪ slab σ Sᶜ i3 n := by
      intro v hv
      have hvn := (σ v).isLt
      simp only [slab, mem_union, mem_filter, Finset.mem_sdiff, not_and] at hv ⊢
      by_cases k1 : (σ v).val < i2
      · exact Or.inl ⟨hv.1, k1⟩
      · exact Or.inr ⟨hv.1, not_lt.1 fun k => hv.2 hv.1 (not_lt.1 k1) k, hvn⟩
    have h3 := (card_le_card hr).trans (card_union_le _ _)
    have h4 : (Sᶜ.filter fun v => (σ v).val < i2).card = cnt σ Sᶜ i2 := rfl
    omega
  · refine (card_le_card fun v hv => ?_).trans f1
    have hvn := (σ v).isLt
    simp only [slab, mem_union, mem_filter, Finset.mem_sdiff, not_or, not_and] at hv ⊢
    exact ⟨hv.1, not_lt.1 fun k => hv.2.1 hv.1 (Nat.zero_le _) k, not_le.1 fun k => hv.2.2 hv.1 k hvn⟩

end
end QGCR
#print axioms QGCR.no_four12
#print axioms QGCR.cuts12
#print axioms QGCR.match_upto
