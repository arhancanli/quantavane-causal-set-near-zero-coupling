import QGCRB6

/-! # Range |b| <= 3/25: the cost of the elements outside the core

`exc_cost`: rows with few edges and pairs of conflicting elements cost at least `0.0905 n` per element, so there are at most `77 n / 10^4` of them. -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ} {H : Rel n} {s : Fin n → ℤ} {A Th : Finset (Fin n)}

/-- The four reasons to remove one element: few neighbours in the base (two parts), index at the far end, low degree. -/
def Row (H : Rel n) (A Th : Finset (Fin n)) (s : Fin n → ℤ) (l : ℤ) (v : Fin n) : Prop :=
  (v ∈ A ∧ (((Th ∩ Aᶜ).filter fun w => Aj H v w).card : ℝ) ≤ 492 / 10 ^ 4 * n) ∨
  (v ∉ A ∧ (((Th ∩ A).filter fun w => Aj H v w).card : ℝ) ≤ 413 / 10 ^ 4 * n) ∨
  (v ∈ A ∧ (((Lv s Th l).filter fun w => Aj H v w).card : ℝ) ≤ 36 / 10 ^ 4 * n) ∨ ((nb H v).card : ℝ) ≤ 114 / 1000 * n

theorem fin5 {P : Fin 5 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) : ∀ j, P j := fun j => by fin_cases j <;> assumption

theorem exc_cost (hn : 100000 ≤ n) (hB : Base12 H A Th s) {l : ℤ} (hl : l = 1 ∨ l = 3) (hl' : 146 / 1000 * (n : ℝ) ≤ (Lv s Th l).card)
    {R Z : Finset (Fin n)} {g : Fin n → Fin n} (hR : ∀ v ∈ R, Row H A Th s l v) (uz : ∀ u ∈ R, u ∉ Z)
    (gi : ∀ u ∈ Z, ∀ v ∈ Z, g u = g v → u = v) (gu : ∀ u ∈ Z, g u ∉ R ∧ g u ∉ Z ∧ (g u ∈ A ↔ u ∈ A))
    (hZ : ∀ u ∈ Z, ∀ t, ¬ (u ∈ A ↔ t ∈ A) → t ∉ R → t ∉ Z → (∀ z ∈ Z, g z ≠ t) → ¬ (Aj H u t ∧ Aj H (g u) t))
    (hsz : R.card + 2 * Z.card ≤ 77 * n / 10 ^ 4 + 2) : R.card + 2 * Z.card ≤ 77 * n / 10 ^ 4 := by
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  by_contra hbig
  have big : 77 / 10 ^ 4 * (n : ℝ) ≤ R.card + 2 * Z.card := by
    have : 77 * n ≤ 10 ^ 4 * (R.card + 2 * Z.card) := by omega
    have : (77 : ℝ) * n ≤ 10 ^ 4 * (R.card + 2 * Z.card) := by exact_mod_cast this
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = R ∪ (Z ∪ Z.image g) := ⟨_, rfl⟩
  have mX : ∀ {v}, v ∉ X → v ∉ R ∧ v ∉ Z ∧ ∀ z ∈ Z, g z ≠ v := fun {v} h => by
    rw [hX] at h; simp only [mem_union, mem_image, not_or, not_exists, not_and] at h; exact h
  have cX : (X.card : ℝ) ≤ 772 / 10 ^ 5 * n := by
    have h1 : X.card ≤ 77 * n / 10 ^ 4 + 2 := by
      rw [hX]
      refine ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)).trans ?_
      omega
    have h2 : 10 ^ 4 * X.card ≤ 77 * n + 20000 := by omega
    have : (10 : ℝ) ^ 4 * X.card ≤ 77 * n + 20000 := by exact_mod_cast h2
    linarith
  have sp : ∀ Q : Finset (Fin n), (Q.card : ℝ) - 772 / 10 ^ 5 * n ≤ (Q \ X).card := fun Q => by
    have := card_le_add (show Q ⊆ X ∪ (Q \ X) from fun v hv => by by_cases k : v ∈ X <;> simp [k, hv])
    linarith
  have fl : ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ∃ D : Fin (n + 1), D.val = ⌊c * (n : ℝ)⌋₊ := fun {c} h0 h =>
    ⟨⟨_, Nat.lt_succ_of_le (Nat.floor_le_of_le (by nlinarith))⟩, rfl⟩
  obtain ⟨E0, w0⟩ := fl (c := 492 / 10 ^ 4) (by norm_num) (by norm_num)
  obtain ⟨E1, w1⟩ := fl (c := 413 / 10 ^ 4) (by norm_num) (by norm_num)
  obtain ⟨E2, w2⟩ := fl (c := 36 / 10 ^ 4) (by norm_num) (by norm_num)
  obtain ⟨E3, w3⟩ := fl (c := 114 / 1000) (by norm_num) (by norm_num)
  have flo : ∀ {c : ℝ}, 0 ≤ c → ((⌊c * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ c * n := fun h => Nat.floor_le (by positivity)
  obtain ⟨O, o0, o1, o2, o3, o4⟩ : ∃ O : Fin 5 → Finset (Fin n), O 0 = (Th ∩ Aᶜ) \ X ∧ O 1 = (Th ∩ A) \ X ∧ O 2 = Lv s Th l \ X ∧
      O 3 = Aᶜ \ X ∧ O 4 = A \ X := ⟨![_, _, _, _, _], rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨D, d0, d1, d2, d3, d4⟩ : ∃ D : Fin 5 → Fin (n + 1), D 0 = E0 ∧ D 1 = E1 ∧ D 2 = E2 ∧ D 3 = E3 ∧ D 4 = E3 :=
    ⟨![_, _, _, _, _], rfl, rfl, rfl, rfl, rfl⟩
  have oX : ∀ j, ∀ t ∈ O j, t ∉ X := fin5 (by rw [o0]; exact fun t ht => (Finset.mem_sdiff.1 ht).2)
    (by rw [o1]; exact fun t ht => (Finset.mem_sdiff.1 ht).2) (by rw [o2]; exact fun t ht => (Finset.mem_sdiff.1 ht).2)
    (by rw [o3]; exact fun t ht => (Finset.mem_sdiff.1 ht).2) (by rw [o4]; exact fun t ht => (Finset.mem_sdiff.1 ht).2)
  have cost : ∀ j, 905 / 10 ^ 4 * (n : ℝ) ≤ cst (O j).card (D j).val := by
    refine fin5 ?_ ?_ ?_ ?_ ?_
    · have := cst_ge c13_1 (by norm_num) (d := (D 0).val) (m := (O 0).card) (e := 492 / 10 ^ 4 * (n : ℝ)) (t := ((Th ∩ Aᶜ).card : ℝ) - 772 / 10 ^ 5 * n) (by rw [d0, w0]; exact flo (by norm_num)) (by rw [o0]; exact sp _)
      linarith [hB.cB]
    · have := cst_ge c13_2 (by norm_num) (d := (D 1).val) (m := (O 1).card) (e := 413 / 10 ^ 4 * (n : ℝ)) (t := ((Th ∩ A).card : ℝ) - 772 / 10 ^ 5 * n) (by rw [d1, w1]; exact flo (by norm_num)) (by rw [o1]; exact sp _)
      linarith [hB.cA]
    · have := cst_ge c13_3 (by norm_num) (d := (D 2).val) (m := (O 2).card) (e := 36 / 10 ^ 4 * (n : ℝ)) (t := ((Lv s Th l).card : ℝ) - 772 / 10 ^ 5 * n) (by rw [d2, w2]; exact flo (by norm_num)) (by rw [o2]; exact sp _)
      linarith
    · have := cst_ge c13_5 (by norm_num) (d := (D 3).val) (m := (O 3).card) (e := 114 / 1000 * (n : ℝ)) (t := ((Aᶜ).card : ℝ) - 772 / 10 ^ 5 * n) (by rw [d3, w3]; exact flo (by norm_num)) (by rw [o3]; exact sp _)
      linarith [hB.cb]
    · have := cst_ge c13_5 (by norm_num) (d := (D 4).val) (m := (O 4).card) (e := 114 / 1000 * (n : ℝ)) (t := ((A).card : ℝ) - 772 / 10 ^ 5 * n) (by rw [d4, w3]; exact flo (by norm_num)) (by rw [o4]; exact sp _)
      linarith [hB.ca]
  have sub : ∀ {Q : Finset (Fin n)} {v : Fin n} {c : ℝ} {m : ℕ}, m = ⌊c * (n : ℝ)⌋₊ → ((Q.filter fun w => Aj H v w).card : ℝ) ≤ c * n →
      ((Q \ X).filter fun w => Aj H v w).card ≤ m := fun hm h => by
    rw [hm]; exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (Nat.le_floor h)
  have nbs : ∀ {Q : Finset (Fin n)} {v : Fin n}, ((nb H v).card : ℝ) ≤ 114 / 1000 * n → ((Q.filter fun w => Aj H v w).card : ℝ) ≤ 114 / 1000 * n :=
    fun {Q v} h => (card_mono_real fun w hw => by
      have h2 : Aj H v w := (mem_filter.1 hw).2
      exact mem_nb.2 h2).trans h
  have lA : ∀ t ∈ Lv s Th l, t ∉ A := fun t ht k => by
    obtain ⟨h1, h2⟩ := mem_Lv.1 ht
    have := (hB.mid t h1).2 k; omega
  -- the class of an element
  have cls : ∀ v, ∃ j : Fin 5, (∀ t ∈ O j, ¬ (v ∈ A ↔ t ∈ A)) ∧ (v ∈ R → ((O j).filter fun w => Aj H v w).card ≤ (D j).val) ∧
      (v ∈ Z → 181 / 1000 * (n : ℝ) ≤ 83 / 200 * ((O j).card : ℝ)) := by
    intro v
    have last : (v ∈ R → ((nb H v).card : ℝ) ≤ 114 / 1000 * n) → ∃ j : Fin 5, (∀ t ∈ O j, ¬ (v ∈ A ↔ t ∈ A)) ∧
        (v ∈ R → ((O j).filter fun w => Aj H v w).card ≤ (D j).val) ∧ (v ∈ Z → 181 / 1000 * (n : ℝ) ≤ 83 / 200 * ((O j).card : ℝ)) := by
      intro h
      by_cases hv : v ∈ A
      · refine ⟨3, fun t ht k => ?_, fun hr => ?_, fun _ => ?_⟩
        · rw [o3] at ht; exact mem_compl.1 (Finset.mem_sdiff.1 ht).1 (k.1 hv)
        · rw [o3, d3]; exact sub w3 (nbs (h hr))
        · rw [o3]; linarith [sp Aᶜ, hB.cb]
      · refine ⟨4, fun t ht k => ?_, fun hr => ?_, fun _ => ?_⟩
        · rw [o4] at ht; exact hv (k.2 (Finset.mem_sdiff.1 ht).1)
        · rw [o4, d4]; exact sub w3 (nbs (h hr))
        · rw [o4]; linarith [sp A, hB.ca]
    by_cases hv : v ∈ R
    · rcases hR v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h2
      · refine ⟨0, fun t ht k => ?_, fun _ => ?_, fun k => absurd k (uz v hv)⟩
        · rw [o0] at ht; exact mem_compl.1 (mem_inter.1 (Finset.mem_sdiff.1 ht).1).2 (k.1 h1)
        · rw [o0, d0]; exact sub w0 h2
      · refine ⟨1, fun t ht k => ?_, fun _ => ?_, fun k => absurd k (uz v hv)⟩
        · rw [o1] at ht; exact h1 (k.2 (mem_inter.1 (Finset.mem_sdiff.1 ht).1).2)
        · rw [o1, d1]; exact sub w1 h2
      · refine ⟨2, fun t ht k => ?_, fun _ => ?_, fun k => absurd k (uz v hv)⟩
        · rw [o2] at ht; exact lA t (Finset.mem_sdiff.1 ht).1 (k.1 h1)
        · rw [o2, d2]; exact sub w2 h2
      · exact last fun _ => h2
    · exact last fun h => absurd h hv
  choose k k1 k2 k3 using cls
  have hc := hB.cg R Z g k O D ⟨uz, gi, gu, fun u _ t ht => k1 u t ht, fun u _ t ht => mX (oX _ t ht)⟩ (fun u hu => k2 u hu)
    (fun u hu t ht => by obtain ⟨a, b, c⟩ := mX (oX _ t ht); exact hZ u hu t (k1 u t ht) a b c)
  unfold tot at hc
  have c1 := card_nsmul_le_sum R (fun u => cst (O (k u)).card (D (k u)).val) (905 / 10 ^ 4 * (n : ℝ)) fun u _ => cost _
  have c2 := card_nsmul_le_sum Z (fun u => 83 / 200 * ((O (k u)).card : ℝ)) (181 / 1000 * (n : ℝ)) fun u hu => k3 u hu
  rw [nsmul_eq_mul] at c1 c2
  have c3 := mul_le_mul_of_nonneg_right big (by positivity : (0 : ℝ) ≤ 905 / 10 ^ 4 * n)
  nlinarith [sq_nonneg (n : ℝ)]

end
end QGCR
#print axioms QGCR.exc_cost
