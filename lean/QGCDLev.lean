import QGCDBase
import QGCDAtt

/-! # Range |b| <= 1/100, step 6a: levels for almost all elements (first half of Lemma C)

Every element with many neighbours in the other side of the rough base has one index (Lemma 4); after deleting at most `0.000357 n` elements
the indices are a level map, and elements in conflict are in the same part and have few common neighbours (Lemma 6). -/

namespace QGCD
open Finset Filter QGCF QGCW Relation
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Data of the base: tight, large sides, one bound `M` for the non-standard neighbours. -/
theorem base_data {H : Rel n} {S Th : Finset (Fin n)} {s : Fin n → ℤ} (hn : 1000000 ≤ n) (hD : IsDiag H) (hB : Base H S Th s) :
    443 / 1000 * (n : ℝ) ≤ (S ∩ Th).card ∧ 443 / 1000 * (n : ℝ) ≤ (Sᶜ ∩ Th).card ∧ QR H s Th (n / 20) ∧ Bal s Th (n / 20) ∧
    ∃ M : ℕ, (M : ℝ) ≤ 207 / 10 ^ 5 * n ∧ ∀ v, 11 / 100 * (n : ℝ) ≤ (nb H v ∩ Th).card →
      ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ (Ns H s Th v i).card ≤ M := by
  have hnR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hT : Tight H s Th (15 / 10 ^ 6 * (n : ℝ) ^ 2) (n / 10) := by
    refine tight_aux (A := Sᶜ) hn0 hB.std hB.gf.hole.compl ?_ ?_
    · rw [show Pod s Th ∩ Sᶜ = ∅ from ?_, card_empty, Nat.cast_zero]
      · positivity
      · rw [eq_empty_iff_forall_notMem]; intro v hv
        obtain ⟨h1, h2⟩ := mem_inter.1 hv
        obtain ⟨h3, h4⟩ := mem_filter.1 h1
        exact h4 (by rw [(hB.mid v h3).2 (mem_compl.1 h2)]; decide)
    · rw [show Pev s Th ∩ Sᶜᶜ = ∅ from ?_, card_empty, Nat.cast_zero]
      · positivity
      · rw [eq_empty_iff_forall_notMem, compl_compl]; intro v hv
        obtain ⟨h1, h2⟩ := mem_inter.1 hv
        obtain ⟨h3, h4⟩ := mem_filter.1 h1
        have h5 := hB.rng v
        have h6 := (hB.mid v h3).not_left.2 h2
        rw [Int.even_iff] at h4; omega
  have side : ∀ X : Finset (Fin n), (X.card : ℝ) ≤ (X ∩ Th).card + (Thᶜ).card := fun X => card_le_add fun v hv => by
    by_cases h : v ∈ Th
    · exact mem_union_left _ (mem_inter.2 ⟨hv, h⟩)
    · exact mem_union_right _ (mem_compl.2 h)
  have o1 : 443 / 1000 * (n : ℝ) ≤ (S ∩ Th).card := by linarith [side S, hB.c1, hB.rest]
  have o2 : 443 / 1000 * (n : ℝ) ≤ (Sᶜ ∩ Th).card := by linarith [side Sᶜ, hB.c2, hB.rest]
  have e2 : (Sᶜ ∩ Th).card ≤ (Lv s Th 2).card := card_le_card fun v hv => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hv
    exact mem_Lv.2 ⟨h2, (hB.mid v h2).2 (mem_compl.1 h1)⟩
  have e1 : (S ∩ Th).card ≤ (Lv s Th 1).card + (Lv s Th 3).card := by
    refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
    obtain ⟨h1, h2⟩ := mem_inter.1 hv
    have h5 := hB.rng v
    have h6 := (hB.mid v h2).not_left.2 h1
    rw [mem_union, mem_Lv, mem_Lv]
    have : s v = 1 ∨ s v = 3 := by omega
    exact this.imp (fun k => ⟨h2, k⟩) fun k => ⟨h2, k⟩
  have e1' : ((S ∩ Th).card : ℝ) ≤ (Lv s Th 1).card + (Lv s Th 3).card := by exact_mod_cast e1
  have e2' : ((Sᶜ ∩ Th).card : ℝ) ≤ (Lv s Th 2).card := by exact_mod_cast e2
  have rng : ∀ v ∈ Th, 0 ≤ s v ∧ s v ≤ 3 := fun v _ => by have := hB.rng v; omega
  have sq : ∀ a b : ℕ, 0 < a → 0 < b → (a : ℝ) ≤ n / 10 → (b : ℝ) ≤ n / 10 → 15 / 10 ^ 6 * (n : ℝ) ^ 2 ≤ (a : ℝ) * b → Sq H s Th a b := by
    intro a b pa pb ha hb hab
    refine hT.sq rng pa pb ha hb hab ?_ ?_
    · have : ((2 * (a + b) : ℕ) : ℝ) ≤ ((Lv s Th 0).card + (Lv s Th 2).card : ℕ) := by
        push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Lv s Th 0).card : ℝ))]
      exact_mod_cast this
    · have : ((2 * (a + b) : ℕ) : ℝ) ≤ ((Lv s Th 1).card + (Lv s Th 3).card : ℕ) := by push_cast; linarith
      exact_mod_cast this
  have m1 : ((n / 20 : ℕ) : ℝ) ≤ n / 20 := Nat.cast_div_le
  have m2 : (n : ℝ) / 20 - 1 ≤ ((n / 20 : ℕ) : ℝ) := by
    have : n ≤ 20 * (n / 20) + 20 := by omega
    have : (n : ℝ) ≤ 20 * ((n / 20 : ℕ) : ℝ) + 20 := by exact_mod_cast this
    linarith
  have m3 : 11 * (15 / 10 ^ 6 * (n : ℝ) ^ 2) ≤ ((n / 20 : ℕ) : ℝ) * ((n / 20 : ℕ) : ℝ) := by
    have := prod_ge (c := 4 / 100) (d := 165 / 10 ^ 6) hn0.le (by norm_num) (by norm_num)
      (show 4 / 100 * (n : ℝ) ≤ ((n / 20 : ℕ) : ℝ) by linarith) (show 4 / 100 * (n : ℝ) ≤ ((n / 20 : ℕ) : ℝ) by linarith)
    linarith
  have hS := sq (n / 20) (n / 20) (by omega) (by omega) (by linarith) (by linarith) (by nlinarith [sq_nonneg (n : ℝ)])
  have hQB := hT.bal hS (q := n / 10) (K := 11) Nat.cast_div_le (by omega)
    ((card_le_univ Th).trans (by rw [Fintype.card_fin]; omega)) (by push_cast; exact m3) (by norm_num) (by positivity)
  refine ⟨o1, o2, hQB.1, hQB.2, 7 * ⌈294 / 10 ^ 6 * (n : ℝ)⌉₊, ?_, fun v hv => ?_⟩
  · have := Nat.ceil_lt_add_one (show 0 ≤ 294 / 10 ^ 6 * (n : ℝ) by positivity)
    push_cast; linarith
  · have a1 := Nat.floor_le (show 0 ≤ 1375 / 10 ^ 5 * (n : ℝ) by positivity)
    have a2 := Nat.lt_floor_add_one (1375 / 10 ^ 5 * (n : ℝ))
    have b1 := Nat.le_ceil (11 / 10 ^ 4 * (n : ℝ))
    have b2 := Nat.ceil_lt_add_one (show 0 ≤ 11 / 10 ^ 4 * (n : ℝ) by positivity)
    have c1 := Nat.floor_le (show 0 ≤ 511 / 10 ^ 4 * (n : ℝ) by positivity)
    have c2 := Nat.lt_floor_add_one (511 / 10 ^ 4 * (n : ℝ))
    have d1 := Nat.le_ceil (294 / 10 ^ 6 * (n : ℝ))
    have d2 := Nat.ceil_lt_add_one (show 0 ≤ 294 / 10 ^ 6 * (n : ℝ) by positivity)
    generalize ⌊1375 / 10 ^ 5 * (n : ℝ)⌋₊ = a at *
    generalize ⌈11 / 10 ^ 4 * (n : ℝ)⌉₊ = b at *
    generalize ⌊511 / 10 ^ 4 * (n : ℝ)⌋₊ = a' at *
    generalize ⌈294 / 10 ^ 6 * (n : ℝ)⌉₊ = b' at *
    have pos : ∀ x : ℕ, (0 : ℝ) < x → 0 < x := fun x h => by exact_mod_cast h
    have s1 : Sq H s Th a b := sq a b (pos a (by linarith)) (pos b (by linarith)) (by linarith) (by linarith) (by
      have g1 : (1375 / 10 ^ 5 * (n : ℝ) - 1) * (11 / 10 ^ 4 * (n : ℝ)) ≤ (a : ℝ) * b :=
        mul_le_mul (by linarith) b1 (by positivity) (by positivity)
      nlinarith)
    have s2 : Sq H s Th a' b' := sq a' b' (pos a' (by linarith)) (pos b' (by linarith)) (by linarith) (by linarith) (by
      have g1 : (511 / 10 ^ 4 * (n : ℝ) - 1) * (294 / 10 ^ 6 * (n : ℝ)) ≤ (a' : ℝ) * b' :=
        mul_le_mul (by linarith) d1 (by positivity) (by positivity)
      nlinarith)
    refine attach_deg (D := (nb H v ∩ Th).card) hD s1 s2 ?_ ?_ le_rfl
    · have : ((8 * a : ℕ) : ℝ) ≤ (nb H v ∩ Th).card := by push_cast; linarith
      exact_mod_cast this
    · have : ((2 * a' + 7 * b : ℕ) : ℝ) ≤ (nb H v ∩ Th).card := by push_cast; linarith
      exact_mod_cast this

/-- The other side of the base. -/
def oth (S Th : Finset (Fin n)) (v : Fin n) : Finset (Fin n) := if v ∈ S then Sᶜ ∩ Th else S ∩ Th
theorem oth_in {S Th : Finset (Fin n)} {v : Fin n} (h : v ∈ S) : oth S Th v = Sᶜ ∩ Th := if_pos h
theorem oth_out {S Th : Finset (Fin n)} {v : Fin n} (h : v ∉ S) : oth S Th v = S ∩ Th := if_neg h
theorem oth_sub (S Th : Finset (Fin n)) (v : Fin n) : oth S Th v ⊆ Th := by
  unfold oth; split_ifs <;> exact inter_subset_right

/-- An index for all but few elements, with the parity of the part. -/
theorem index_data {H : Rel n} {S Th : Finset (Fin n)} {s : Fin n → ℤ} (hn : 1000000 ≤ n) (hB : Base H S Th s)
    (oS : 443 / 1000 * (n : ℝ) ≤ (S ∩ Th).card) (oT : 443 / 1000 * (n : ℝ) ≤ (Sᶜ ∩ Th).card) {M : ℕ}
    (hM : (M : ℝ) ≤ 207 / 10 ^ 5 * n) (hidx : ∀ v, 11 / 100 * (n : ℝ) ≤ (nb H v ∩ Th).card →
      ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ (Ns H s Th v i).card ≤ M) :
    ∃ (T1 : Finset (Fin n)) (i : Fin n → ℤ), (T1.card : ℝ) ≤ 244 / 10 ^ 6 * n ∧
      (∀ v, v ∉ T1 → 11 / 100 * (n : ℝ) ≤ dg H v (oth S Th v)) ∧ (∀ v, v ∈ Th → i v = s v) ∧
      (∀ v, v ∉ T1 → -1 ≤ i v ∧ i v ≤ 4 ∧ (Ns H s Th v (i v)).card ≤ M) ∧
      ∀ v, v ∉ T1 → (v ∈ S → i v = 1 ∨ i v = 3) ∧ (v ∉ S → i v = 0 ∨ i v = 2 ∨ i v = 4) := by
  have hnR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- step 1: few elements with a small degree into the other side of the base
  obtain ⟨T1, hT1⟩ : ∃ T1 : Finset (Fin n), T1 = univ.filter fun v => (dg H v (oth S Th v) : ℝ) < 11 / 100 * n := ⟨_, rfl⟩
  have mT1 : ∀ {v}, v ∈ T1 ↔ (dg H v (oth S Th v) : ℝ) < 11 / 100 * n := fun {v} => by rw [hT1]; simp
  have nT1 : ∀ {v}, v ∉ T1 → 11 / 100 * (n : ℝ) ≤ dg H v (oth S Th v) := fun h => not_lt.1 fun k => h (mT1.2 k)
  have t1 : ((T1 ∩ S).card : ℝ) ≤ 122 / 10 ^ 6 * n := by
    have k := hB.gf.quarter.low (Y := T1 ∩ S) (O := Sᶜ ∩ Th) inter_subset_right inter_subset_left fun u hu => by
      have h1 := mT1.1 (mem_inter.1 hu).1
      rw [oth_in (mem_inter.1 hu).2] at h1; linarith
    have := div_aux (c := 443 / 1000) (by norm_num) hn0 (Nat.cast_nonneg _) oT (by rw [mul_comm]; exact k.le)
    norm_num at this; linarith
  have t2 : ((T1 ∩ Sᶜ).card : ℝ) ≤ 122 / 10 ^ 6 * n := by
    have k := hB.gf.quarter.compl.low (Y := T1 ∩ Sᶜ) (O := S ∩ Th) inter_subset_right
      (by rw [compl_compl]; exact inter_subset_left) fun u hu => by
      have h1 := mT1.1 (mem_inter.1 hu).1
      rw [oth_out (mem_compl.1 (mem_inter.1 hu).2)] at h1; linarith
    have := div_aux (c := 443 / 1000) (by norm_num) hn0 (Nat.cast_nonneg _) oS (by rw [mul_comm]; exact k.le)
    norm_num at this; linarith
  -- indices
  have hex : ∀ v, ∃ i : ℤ, (v ∈ Th → i = s v) ∧ (v ∉ T1 → -1 ≤ i ∧ i ≤ 4 ∧ (Ns H s Th v i).card ≤ M) := by
    intro v
    by_cases hv : v ∈ Th
    · refine ⟨s v, fun _ => rfl, fun _ => ⟨by have := hB.rng v; omega, by have := hB.rng v; omega, ?_⟩⟩
      rw [show Ns H s Th v (s v) = ∅ from ?_]
      · simp
      · rw [eq_empty_iff_forall_notMem]; intro w hw
        obtain ⟨h1, h2⟩ := mem_filter.1 hw
        rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact h3 (hB.std v w h2 hv h1)
        · have := hB.std w v h2 h1 hv; omega
    · by_cases hv1 : v ∈ T1
      · exact ⟨0, fun h => absurd h hv, fun h => absurd hv1 h⟩
      · obtain ⟨i, h1, h2, h3⟩ := hidx v ((nT1 hv1).trans (Nat.cast_le.2 (card_le_card fun w hw => by
          obtain ⟨k1, k2⟩ := mem_filter.1 hw
          exact mem_inter.2 ⟨mem_nb.2 k2, oth_sub S Th v k1⟩)))
        exact ⟨i, fun h => absurd h hv, fun _ => ⟨h1, h2, h3⟩⟩
  choose i hi1 hi2 using hex
  have par : ∀ v, v ∉ T1 → (v ∈ S → i v = 1 ∨ i v = 3) ∧ (v ∉ S → i v = 0 ∨ i v = 2 ∨ i v = 4) := by
    intro v hv
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ (oth S Th v).filter (fun w => Aj H v w), w ∉ Ns H s Th v (i v) := by
      by_contra hc
      push Not at hc
      have k1 : (dg H v (oth S Th v) : ℝ) ≤ M := Nat.cast_le.2 ((card_le_card hc).trans (hi2 v hv).2.2)
      have := nT1 hv; linarith
    obtain ⟨w1, w2⟩ := mem_filter.1 hw
    have wT := oth_sub S Th v w1
    have k : ¬ (((v, w) ∈ H ∧ s w ≠ i v + 1) ∨ ((w, v) ∈ H ∧ s w ≠ i v - 1)) := fun e => hw' (mem_filter.2 ⟨wT, e⟩)
    push Not at k
    have r := hB.rng w
    constructor
    · intro hS
      rw [oth_in hS] at w1
      have := (hB.mid w wT).2 (mem_compl.1 (mem_inter.1 w1).1)
      rcases w2 with e | e
      · have := k.1 e; omega
      · have := k.2 e; omega
    · intro hS
      rw [oth_out hS] at w1
      have := (hB.mid w wT).not_left.2 (mem_inter.1 w1).1
      rcases w2 with e | e
      · have := k.1 e; omega
      · have := k.2 e; omega
  refine ⟨T1, i, ?_, fun v h => nT1 h, hi1, hi2, par⟩
  have := card_le_add (fun v hv => by
    by_cases h : v ∈ S
    · exact mem_union_left _ (mem_inter.2 ⟨hv, h⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hv, mem_compl.2 h⟩) : T1 ⊆ T1 ∩ S ∪ T1 ∩ Sᶜ)
  linarith

/-- The levels 0 and 4 do not both occur after few deletions. -/
theorem range_data {H : Rel n} {S Th : Finset (Fin n)} {s : Fin n → ℤ} (hn : 1000000 ≤ n) (hB : Base H S Th s) {M : ℕ}
    (hM : (M : ℝ) ≤ 207 / 10 ^ 5 * n) {T1 : Finset (Fin n)} {i : Fin n → ℤ}
    (nT1 : ∀ {v}, v ∉ T1 → 11 / 100 * (n : ℝ) ≤ dg H v (oth S Th v))
    (hi2 : ∀ v, v ∉ T1 → -1 ≤ i v ∧ i v ≤ 4 ∧ (Ns H s Th v (i v)).card ≤ M)
    (par : ∀ v, v ∉ T1 → (v ∈ S → i v = 1 ∨ i v = 3) ∧ (v ∉ S → i v = 0 ∨ i v = 2 ∨ i v = 4)) :
    ∃ (c : ℤ) (D0 : Finset (Fin n)), (c = 0 ∨ c = 1) ∧ (D0.card : ℝ) ≤ 113 / 10 ^ 6 * n ∧
      ∀ v, v ∉ T1 → v ∉ D0 → c ≤ i v ∧ i v ≤ c + 3 := by
  have hnR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  by_cases h4 : ∃ u, u ∉ T1 ∧ i u = 4
  · obtain ⟨u, hu, hu4⟩ := h4
    have uS : u ∉ S := fun h => by have := (par u hu).1 h; omega
    obtain ⟨O3, hO3⟩ : ∃ O3 : Finset (Fin n), O3 = (S ∩ Th).filter fun w => s w = 3 := ⟨_, rfl⟩
    have k1 : (dg H u (oth S Th u) : ℝ) ≤ O3.card + (Ns H s Th u (i u)).card := card_le_add fun w hw => by
      obtain ⟨w1, w2⟩ := mem_filter.1 hw
      rw [oth_out uS] at w1
      by_cases k : s w = 3
      · exact mem_union_left _ (by rw [hO3]; exact mem_filter.2 ⟨w1, k⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨(mem_inter.1 w1).2, ?_⟩)
        have r := hB.rng w
        exact w2.imp (fun e => ⟨e, by omega⟩) fun e => ⟨e, by omega⟩
    have k2 : ((Ns H s Th u (i u)).card : ℝ) ≤ M := Nat.cast_le.2 (hi2 u hu).2.2
    have k3 : 107 / 1000 * (n : ℝ) ≤ O3.card := by have := nT1 hu; linarith
    refine ⟨1, univ.filter fun v => v ∉ T1 ∧ i v = 0, Or.inr rfl, ?_, fun v hv hv0 => ?_⟩
    · have k := hB.gf.fiftieth.compl.low (Y := univ.filter fun v => v ∉ T1 ∧ i v = 0) (O := O3) (fun v hv => by
          obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
          exact mem_compl.2 fun h => by have := (par v h1).1 h; omega)
        (by rw [compl_compl, hO3]; exact (filter_subset _ _).trans inter_subset_left) fun v hv => by
          obtain ⟨-, h1, h2⟩ := mem_filter.1 hv
          have g1 : (dg H v O3 : ℝ) ≤ M := by
            refine Nat.cast_le.2 ((card_le_card fun w hw => ?_).trans (hi2 v h1).2.2)
            obtain ⟨w1, w2⟩ := mem_filter.1 hw
            rw [hO3] at w1
            obtain ⟨w3, w4⟩ := mem_filter.1 w1
            exact mem_filter.2 ⟨(mem_inter.1 w3).2, w2.imp (fun e => ⟨e, by omega⟩) fun e => ⟨e, by omega⟩⟩
          have := nT1 hu
          linarith
      have := div_aux (c := 107 / 1000) (by norm_num) hn0 (Nat.cast_nonneg _) k3 (by rw [mul_comm]; exact k.le)
      norm_num at this ⊢; linarith
    · have g1 := hi2 v hv
      have g2 : i v ≠ 0 := fun h => hv0 (mem_filter.2 ⟨mem_univ _, hv, h⟩)
      by_cases hS : v ∈ S
      · have := (par v hv).1 hS; omega
      · have := (par v hv).2 hS; omega
  · push Not at h4
    refine ⟨0, ∅, Or.inl rfl, by rw [card_empty, Nat.cast_zero]; positivity, fun v hv _ => ?_⟩
    have g1 := hi2 v hv; have g2 := h4 v hv
    by_cases hS : v ∈ S
    · have := (par v hv).1 hS; omega
    · have := (par v hv).2 hS; omega
/-- Levels for all but `0.000357 n` elements; conflicts stay in one part and have few common neighbours. -/
theorem level_data {H : Rel n} {S Th : Finset (Fin n)} {s : Fin n → ℤ} (hn : 1000000 ≤ n) (hD : IsDiag H) (hB : Base H S Th s) :
    443 / 1000 * (n : ℝ) ≤ (S ∩ Th).card ∧ 443 / 1000 * (n : ℝ) ≤ (Sᶜ ∩ Th).card ∧
    ∃ (E0 : Finset (Fin n)) (s' : Fin n → ℤ), (E0.card : ℝ) ≤ 357 / 10 ^ 6 * n ∧ (∀ v, v ∉ E0 → 0 ≤ s' v ∧ s' v ≤ 3) ∧
      ∀ x y, x ∉ E0 → y ∉ E0 → Confl H s' x y → (x ∈ S ↔ y ∈ S) ∧ ∀ O ⊆ Th, 443 / 1000 * (n : ℝ) ≤ O.card →
        ((O.filter fun w => Aj H x w ∧ Aj H y w).card : ℝ) ≤ 1 / 100 * O.card := by
  have hnR : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨oS, oT, hQ, hBal, M, hM, hidx⟩ := base_data hn hD hB
  obtain ⟨T1, i, t1, nT1', hi1, hi2, par⟩ := index_data hn hB oS oT hM hidx
  have nT1 : ∀ {v}, v ∉ T1 → 11 / 100 * (n : ℝ) ≤ dg H v (oth S Th v) := fun h => nT1' _ h
  obtain ⟨c, D0, hc, hD0, hrng⟩ := range_data hn hB hM nT1 hi2 par
  -- step 2: conflicts
  obtain ⟨s', hs'⟩ : ∃ s' : Fin n → ℤ, s' = fun v => i v - c := ⟨_, rfl⟩
  have es' : ∀ v, s' v = i v - c := fun v => by rw [hs']
  have eTh : ∀ v ∈ Th, s' v = s v + -c := fun v hv => by rw [es', hi1 v hv]; ring
  have hQ' := hQ.shift eTh
  have hBal' := hBal.shift eTh fun v hv => by
    have := hB.rng v; rw [eTh v hv]; omega
  have cov : ∀ v, ∀ w ∈ Th, Aj H v w → w ∈ SN H s' Th v ∨ w ∈ Ns H s Th v (i v) := by
    intro v w hw e
    by_contra hc
    rw [not_or] at hc
    have k : ¬ (((v, w) ∈ H ∧ s w ≠ i v + 1) ∨ ((w, v) ∈ H ∧ s w ≠ i v - 1)) := fun e => hc.2 (mem_filter.2 ⟨hw, e⟩)
    push Not at k
    refine hc.1 (mem_union.2 (e.imp (fun e => mem_Nu.2 ⟨⟨hw, ?_⟩, e⟩) fun e => mem_Nd.2 ⟨⟨hw, ?_⟩, e⟩))
    · rw [eTh w hw, es', k.1 e]; ring
    · rw [eTh w hw, es', k.2 e]; ring
  have big : ∀ v, v ∉ T1 → 2 * (n / 20) ≤ (SN H s' Th v).card := by
    intro v hv
    have k1 : (dg H v (oth S Th v) : ℝ) ≤ (SN H s' Th v).card + (Ns H s Th v (i v)).card := card_le_add fun w hw => by
      obtain ⟨w1, w2⟩ := mem_filter.1 hw
      exact mem_union.2 (cov v w (oth_sub S Th v w1) w2)
    have k2 : ((Ns H s Th v (i v)).card : ℝ) ≤ M := Nat.cast_le.2 (hi2 v hv).2.2
    have k3 : ((n / 20 : ℕ) : ℝ) ≤ n / 20 := Nat.cast_div_le
    have k4 := nT1 hv
    have : ((2 * (n / 20) : ℕ) : ℝ) ≤ (SN H s' Th v).card := by push_cast; linarith
    exact_mod_cast this
  have conf : ∀ x y, x ∉ T1 → x ∉ D0 → y ∉ T1 → y ∉ D0 → Confl H s' x y →
      (x ∈ S ↔ y ∈ S) ∧ ∀ O ⊆ Th, 443 / 1000 * (n : ℝ) ≤ O.card →
        ((O.filter fun w => Aj H x w ∧ Aj H y w).card : ℝ) ≤ 1 / 100 * O.card := by
    intro x y x1 x2 y1 y2 hcf
    have rx := hrng x x1 x2; have ry := hrng y y1 y2
    obtain ⟨p1, p2⟩ := conflict6 hD hQ' hBal' (by rw [es']; omega) (by rw [es']; omega) (big x x1) (big y y1) hcf
    constructor
    · rw [es', es', Int.even_iff] at p1
      have px := par x x1; have py := par y y1
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · exact iff_of_true hx hy
      · have := px.1 hx; have := py.2 hy; omega
      · have := px.2 hx; have := py.1 hy; omega
      · exact iff_of_false hx hy
    · intro O hO hOc
      have k1 : ((O.filter fun w => Aj H x w ∧ Aj H y w).card : ℝ) ≤ (Ns H s Th x (i x)).card + (Ns H s Th y (i y)).card :=
        card_le_add fun w hw => by
          obtain ⟨w1, w2, w3⟩ := mem_filter.1 hw
          rcases cov x w (hO w1) w2 with h | h
          · rcases cov y w (hO w1) w3 with h' | h'
            · exact absurd h' (disjoint_left.1 p2 h)
            · exact mem_union_right _ h'
          · exact mem_union_left _ h
      have k2 : ((Ns H s Th x (i x)).card : ℝ) ≤ M := Nat.cast_le.2 (hi2 x x1).2.2
      have k3 : ((Ns H s Th y (i y)).card : ℝ) ≤ M := Nat.cast_le.2 (hi2 y y1).2.2
      linarith
  refine ⟨oS, oT, T1 ∪ D0, s', ?_, fun v hv => ?_, fun x y hx hy => ?_⟩
  · have := card_le_add (subset_refl (T1 ∪ D0)); linarith
  · rw [mem_union, not_or] at hv
    have := hrng v hv.1 hv.2
    rw [es']; omega
  · rw [mem_union, not_or] at hx hy
    exact conf x y hx.1 hx.2 hy.1 hy.2

end
end QGCD
#print axioms QGCD.level_data
