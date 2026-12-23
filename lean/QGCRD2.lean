import QGCRARow
import QGCRALost
import QGCREnt
import QGCDFamX
import QGCDAdm

/-! # Range |b| <= 3/25: families of main rows (K = 1) and the lost pairs with the two outer levels

Types: 0 base, 1 partner outside `X`, 2 at most `s` neighbours (low elements, class 1), 3 row in a given set `𝓡` (class 4), 4 class 2 (partner known for an
independent third). In the types 1, 2, 4 only the standard part of the row is counted; the wrong neighbours are paid by lost pairs (`lost12`). -/

namespace QGCR
open Finset QGCW QGCD
open scoped Classical
noncomputable section
section rows
variable {V : Type*} [Fintype V] [DecidableEq V]

structure Fam12 (t : V → ℤ) (Th : Finset V) (s β : ℕ) (𝓡 : Finset (Finset V × Finset V)) (τ : V → Fin 5) (i : V → ℤ) (y : V → V)
    (r : V → Finset V × Finset V) : Prop where
  f0 : ∀ v, τ v = 0 → r v = (∅, ∅)
  f1 : ∀ v, τ v = 1 → r v ∈ rowD t Th (i v) 0 Th.card ∅
  f2 : ∀ v, τ v = 2 → r v ∈ rowD t Th (i v) 0 s ∅
  f3 : ∀ v, τ v = 3 → r v ∈ 𝓡
  f4 : ∀ v, τ v = 4 → r v ∈ rowD t Th (i v) 0 Th.card ∅
  f5 : ∀ v, τ v = 4 → ¬ BigL t Th β (i v) → y v ≠ v ∧ β ≤ (Kn (r (y v))).card ∧ Kn (r (y v)) ⊆ side t Th (i v) ∧
    ∀ w ∈ Kn (r (y v)), ¬ StdR t (i v) (r v) w

theorem p0r (Th : Finset V) : ((prs Th 0).card : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) := by
  rw [Real.rpow_zero]; exact_mod_cast prs_zero Th

/-- Low rows, gain `0.099 N` ((C28)). -/
theorem rowD_low {t : V → ℤ} {Th : Finset V} {i : ℤ} {s : ℕ} {μ N : ℝ} (hμ : ((side t Th i).card : ℝ) ≤ μ) (hN : 0 ≤ N)
    (hs : (s : ℝ) ≤ 115 / 1000 * N) (h1 : 481 / 1000 * N ≤ μ) : ((rowD t Th i 0 s ∅).card : ℝ) ≤ (2 : ℝ) ^ (μ - 99 / 1000 * N) := by
  have a1 := rowD_count t Th i 0 s ∅
  have a2 := side_gain (t := t) (Th := Th) (i := i) (empty_subset _) le_rfl
  rw [card_empty, add_zero] at a2
  have a3 : ((((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ ∅).card : ℕ) : ℝ) ≤ μ := le_trans (by exact_mod_cast a2) hμ
  refine (Nat.cast_le.2 a1).trans ?_
  push_cast
  refine (mm (small_lin c28 _ hs) (p0r Th) (Nat.cast_nonneg _)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  linarith

set_option maxHeartbeats 1000000 in
/-- **Number of families.** Gain `G` for every element of the types 2, 3, 4 if `3 G ≤ β`. -/
theorem fam12_count {t : V → ℤ} {Th : Finset V} {s β : ℕ} {𝓡 : Finset (Finset V × Finset V)} {τ : V → Fin 5} {i : V → ℤ} {y : V → V} {μ G : ℝ}
    (hG : 0 ≤ G) (hμ : ∀ i, ((side t Th i).card : ℝ) ≤ μ) (h2 : ∀ i, ((rowD t Th i 0 s ∅).card : ℝ) ≤ (2 : ℝ) ^ (μ - G))
    (h3 : (𝓡.card : ℝ) ≤ (2 : ℝ) ^ (μ - G)) (hβ : 3 * G ≤ β) :
    ((univ.filter (Fam12 t Th s β 𝓡 τ i y)).card : ℝ) ≤
      (2 : ℝ) ^ (μ * (univ.filter fun v => τ v ≠ 0).card - G * (univ.filter fun v => τ v ≠ 0 ∧ τ v ≠ 1).card) := by
  obtain ⟨Bg, hBg⟩ : ∃ Bg : Finset V, Bg = univ.filter fun v => τ v = 4 ∧ BigL t Th β (i v) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset V, A = univ.filter fun v => τ v = 4 ∧ ¬ BigL t Th β (i v) ∧ y v ≠ v := ⟨_, rfl⟩
  obtain ⟨I, hIA, hI3, hI⟩ := indep y A.card A le_rfl fun x hx => by rw [hA] at hx; exact (mem_filter.1 hx).2.2.2
  have mI : ∀ {v}, v ∈ I → τ v = 4 ∧ ¬ BigL t Th β (i v) ∧ y v ≠ v := fun hv => by
    have := hIA hv; rw [hA] at this; exact (mem_filter.1 this).2
  by_cases hne : ∃ r, Fam12 t Th s β 𝓡 τ i y r
  swap
  · rw [filter_eq_empty_iff.2 fun r _ h => hne ⟨r, h⟩, card_empty, Nat.cast_zero]; positivity
  obtain ⟨r0, hr0⟩ := hne
  have cov : (univ.filter fun v => τ v = 4).card ≤ Bg.card + 3 * I.card := by
    have h1 : (univ.filter fun v => τ v = 4) ⊆ Bg ∪ A := fun v hv => by
      have h5 := (mem_filter.1 hv).2
      by_cases hb : BigL t Th β (i v)
      · exact mem_union_left _ (by rw [hBg]; exact mem_filter.2 ⟨mem_univ _, h5, hb⟩)
      · exact mem_union_right _ (by rw [hA]; exact mem_filter.2 ⟨mem_univ _, h5, hb, (hr0.f5 v h5 hb).1⟩)
    have := (card_le_card h1).trans (card_union_le _ _); omega
  have dBI : Disjoint Bg I := disjoint_left.2 fun v h1 h2 => (mI h2).2.1 (by rw [hBg] at h1; exact (mem_filter.1 h1).2.2)
  obtain ⟨φ, hφ⟩ : ∃ φ : V → ℝ, φ = fun v => (if τ v ≠ 0 then μ else 0) - (if τ v = 2 ∨ τ v = 3 then G else 0) -
      if v ∈ Bg ∪ I then (β : ℝ) else 0 := ⟨_, rfl⟩
  have nB : ∀ v, τ v ≠ 4 → v ∉ Bg ∪ I := fun v h5 k => (mem_union.1 k).elim
    (fun k => h5 (by rw [hBg] at k; exact (mem_filter.1 k).2.1)) fun k => h5 (mI k).1
  have φ0 : ∀ v, τ v = 0 → φ v = 0 := fun v h => by
    have h5 := nB v (by rw [h]; decide)
    rw [hφ]; simp [h, h5]
  have φ1 : ∀ v, τ v = 1 → φ v = μ := fun v h => by
    have h5 := nB v (by rw [h]; decide)
    rw [hφ]; simp [h, h5]
  have φ2 : ∀ v, τ v = 2 ∨ τ v = 3 → φ v = μ - G := fun v h => by
    have h5 := nB v (by rcases h with h | h <;> rw [h] <;> decide)
    have h0 : τ v ≠ 0 := by rcases h with h | h <;> rw [h] <;> decide
    rw [hφ]; dsimp only; rw [if_pos h0, if_pos h, if_neg h5]; ring
  have φ4 : ∀ v, τ v = 4 → φ v = μ - if v ∈ Bg ∪ I then (β : ℝ) else 0 := fun v h => by
    have h0 : τ v ≠ 0 := by rw [h]; decide
    have h1 : ¬ (τ v = 2 ∨ τ v = 3) := by rw [h]; decide
    rw [hφ]; dsimp only; rw [if_pos h0, if_neg h1]; ring
  obtain ⟨𝓑, h𝓑⟩ : ∃ 𝓑 : V → Finset (Finset V × Finset V), 𝓑 = fun v => if τ v = 0 then {(∅, ∅)} else
      if τ v = 2 then rowD t Th (i v) 0 s ∅ else if τ v = 3 then 𝓡 else rowD t Th (i v) 0 Th.card ∅ := ⟨_, rfl⟩
  obtain ⟨𝓒, h𝓒⟩ : ∃ 𝓒 : (V → Finset V × Finset V) → V → Finset (Finset V × Finset V), 𝓒 = fun r v =>
      if y v ∉ I ∧ β ≤ (Kn (r (y v))).card ∧ Kn (r (y v)) ⊆ side t Th (i v) then rowD t Th (i v) 0 Th.card (Kn (r (y v))) else ∅ :=
    ⟨_, rfl⟩
  have last : ∀ {v}, τ v ≠ 0 → τ v ≠ 2 → τ v ≠ 3 → τ v = 1 ∨ τ v = 4 := fun {v} h0 h2 h3 => by
    generalize τ v = a at *; revert a; decide
  have full : ∀ v, ((rowD t Th (i v) 0 Th.card ∅).card : ℝ) ≤ (2 : ℝ) ^ μ := fun v =>
    (rowD_side (empty_subset _) 0 _ (hμ _)).trans ((mm le_rfl (p0r Th) (Nat.cast_nonneg _)).trans (le_of_eq (by simp)))
  have hseq := seq_count (univ.filter (Fam12 t Th s β 𝓡 τ i y)) I 𝓑 𝓒 (fun r r' h => by
      rw [h𝓒]; funext v; dsimp only
      by_cases hy : y v ∈ I
      · rw [if_neg fun k => k.1 hy, if_neg fun k => k.1 hy]
      · rw [h _ hy])
    (fun r hr v _ => by
      have hr := (mem_filter.1 hr).2
      rw [h𝓑]; dsimp only
      split_ifs with h0 h2 h3
      · rw [hr.f0 v h0]; exact mem_singleton_self _
      · exact hr.f2 v h2
      · exact hr.f3 v h3
      · exact (last h0 h2 h3).elim (hr.f1 v) (hr.f4 v))
    (fun r hr v hv => by
      have hr := (mem_filter.1 hr).2
      obtain ⟨g1, g2, g3⟩ := mI hv
      obtain ⟨k1, k2, k3, k4⟩ := hr.f5 v g1 g2
      rw [h𝓒]; dsimp only
      rw [if_pos ⟨hI v hv, k2, k3⟩]
      obtain ⟨a1, a2, a3, a4, -⟩ := mem_filter.1 (hr.f4 v g1)
      exact mem_filter.2 ⟨a1, a2, a3, a4, k4⟩)
    (fun v => (2 : ℝ) ^ φ v) (fun v => (2 : ℝ) ^ φ v) (fun v _ => by positivity)
    (fun v hv => by
      rw [h𝓑]; dsimp only
      by_cases h0 : τ v = 0
      · rw [φ0 v h0, if_pos h0, card_singleton, Nat.cast_one, Real.rpow_zero]
      by_cases h2' : τ v = 2
      · rw [φ2 v (Or.inl h2'), if_neg h0, if_pos h2']; exact h2 _
      by_cases h3' : τ v = 3
      · rw [φ2 v (Or.inr h3'), if_neg h0, if_neg h2', if_pos h3']; exact h3
      rw [if_neg h0, if_neg h2', if_neg h3']
      rcases last h0 h2' h3' with h1 | h4
      · rw [φ1 v h1]; exact full v
      rw [φ4 v h4]
      by_cases hb : BigL t Th β (i v)
      · rw [if_pos (mem_union_left _ (by rw [hBg]; exact mem_filter.2 ⟨mem_univ _, h4, hb⟩))]
        exact (rowD_big hb 0 _ (hμ _)).trans ((mm le_rfl (p0r Th) (Nat.cast_nonneg _)).trans (le_of_eq (by simp)))
      · rw [if_neg fun k => (mem_union.1 k).elim (fun k => hb (by rw [hBg] at k; exact (mem_filter.1 k).2.2)) hv, sub_zero]
        exact full v)
    (fun r v hv => by
      obtain ⟨g1, g2, g3⟩ := mI hv
      rw [φ4 v g1, if_pos (mem_union_right _ hv), h𝓒]; dsimp only
      split_ifs with h
      · refine (rowD_side h.2.2 0 Th.card (hμ _)).trans ((mm le_rfl (p0r Th) (Nat.cast_nonneg _)).trans
          (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
        have : (β : ℝ) ≤ (Kn (r (y v))).card := Nat.cast_le.2 h.2.1
        linarith
      · rw [card_empty, Nat.cast_zero]; positivity)
  refine hseq.trans ?_
  simp only [ite_self]
  rw [← Real.rpow_sum_of_pos two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [hφ]
  simp only [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have e1 : (univ.filter fun v => v ∈ Bg ∪ I).card = Bg.card + I.card := by
    rw [filter_mem_eq_inter, univ_inter, card_union_of_disjoint dBI]
  have e2 : ((univ.filter fun v => τ v = 4).card : ℝ) ≤ Bg.card + 3 * I.card := by exact_mod_cast cov
  have e3 : ((univ.filter fun v => τ v ≠ 0 ∧ τ v ≠ 1).card : ℝ) ≤ (univ.filter fun v => τ v = 2 ∨ τ v = 3).card + (univ.filter fun v => τ v = 4).card := by
    have : (univ.filter fun v => τ v ≠ 0 ∧ τ v ≠ 1).card ≤ (univ.filter fun v => τ v = 2 ∨ τ v = 3).card + (univ.filter fun v => τ v = 4).card := by
      refine (card_le_card fun v hv => ?_).trans (card_union_le _ _)
      have := (mem_filter.1 hv).2
      rw [mem_union, mem_filter, mem_filter]
      simp only [mem_univ, true_and]
      generalize τ v = a at *; revert a; decide
    exact_mod_cast this
  rw [e1]; push_cast
  generalize ((univ.filter fun v => τ v = 4).card : ℝ) = c4 at *
  generalize ((univ.filter fun v => τ v = 2 ∨ τ v = 3).card : ℝ) = c23 at *
  generalize ((univ.filter fun v => τ v ≠ 0 ∧ τ v ≠ 1).card : ℝ) = l at *
  have b1 : 3 * G * ((Bg.card : ℝ) + I.card) ≤ β * ((Bg.card : ℝ) + I.card) := mul_le_mul_of_nonneg_right hβ (by positivity)
  have b2 := mul_le_mul_of_nonneg_left e2 hG
  have b3 := mul_le_mul_of_nonneg_left e3 hG
  have b4 : 0 ≤ G * (Bg.card : ℝ) := mul_nonneg hG (Nat.cast_nonneg _)
  linarith

/-! ## Main rows -/

/-- The standard part of a row. -/
def stdp (t : V → ℤ) (i : ℤ) (r : Finset V × Finset V) : Finset V × Finset V := (r.1.filter fun w => t w = i + 1, r.2.filter fun w => t w = i - 1)

/-- The main rows: full in type 3, standard part otherwise. -/
def mrow (t : V → ℤ) (τ : V → Fin 5) (i : V → ℤ) (r : V → Finset V × Finset V) (v : V) : Finset V × Finset V :=
  if τ v = 3 then r v else stdp t (i v) (r v)

theorem stdp_R {t : V → ℤ} {i : ℤ} {r : Finset V × Finset V} {w : V} : StdR t i (stdp t i r) w ↔ StdR t i r w := by
  unfold StdR stdp; simp only [mem_filter]; tauto

theorem stdp_mem {t : V → ℤ} {Th : Finset V} {i : ℤ} {r : Finset V × Finset V} {s : ℕ} (h : r ∈ Th.powerset ×ˢ Th.powerset) (hd : Disjoint r.1 r.2)
    (hs : (StS t Th i r).card ≤ s) : stdp t i r ∈ rowD t Th i 0 s ∅ := by
  obtain ⟨h1, h2⟩ := mem_product.1 h
  refine mem_rowD.2 ⟨mem_product.2 ⟨mem_powerset.2 ((filter_subset _ _).trans (mem_powerset.1 h1)), mem_powerset.2 ((filter_subset _ _).trans (mem_powerset.1 h2))⟩,
    hd.mono (filter_subset _ _) (filter_subset _ _), ?_, ?_, fun w hw => absurd hw (notMem_empty _)⟩
  · rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    rcases (mem_filter.1 hw).2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact b (mem_filter.1 a).2
    · exact b (mem_filter.1 a).2
  · refine le_trans (le_of_eq (congrArg card (filter_congr fun w _ => stdp_R))) hs

theorem stdp_eq {t : V → ℤ} {Th : Finset V} {i : ℤ} {r : Finset V × Finset V} (h : r ∈ Th.powerset ×ˢ Th.powerset) (h0 : NsS t Th i r = ∅) :
    stdp t i r = r := by
  obtain ⟨h1, h2⟩ := mem_product.1 h
  have h1 := mem_powerset.1 h1; have h2 := mem_powerset.1 h2
  have key : ∀ w, w ∉ NsS t Th i r := fun w => by rw [h0]; exact notMem_empty w
  refine Prod.ext (filter_true_of_mem fun w hw => ?_) (filter_true_of_mem fun w hw => ?_)
  · by_contra k; exact key w (mem_filter.2 ⟨h1 hw, Or.inl ⟨hw, k⟩⟩)
  · by_contra k; exact key w (mem_filter.2 ⟨h2 hw, Or.inr ⟨hw, k⟩⟩)

end rows
variable {n : ℕ}

/-! ## Lost pairs -/

theorem Pev_side (t : Fin n → ℤ) (Th : Finset (Fin n)) : Pev t Th = side t Th 1 := by
  ext v; simp only [Pev, side, mem_filter, Int.even_iff, Int.odd_iff]
  exact and_congr_right fun _ => by omega
theorem Pod_side0 (t : Fin n → ℤ) (Th : Finset (Fin n)) : Pod t Th = side t Th 0 := by
  ext v; simp only [Pod, side, mem_filter, Int.even_iff, Int.odd_iff]
  exact and_congr_right fun _ => by omega

/-- **Lost pairs, all together**: outer levels with weight `1/50`, wrong neighbours of the elements of `X1` with the rest. -/
theorem lost12 {H : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {X Th X1 : Finset (Fin n)} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (hTh : Th ⊆ Xᶜ)
    (hC : NoConf (touch H X) t Xᶜ) (hX1 : X1 ⊆ X) (i : Fin n → ℤ) {c : ℝ} (h : ∀ x ∈ X1, c ≤ (St H t Th x (i x)).card) :
    ((Fr (touch H X) t Th).card : ℝ) + 1 / 50 * ((Lv t Th 0).card * (Lv t Th 3).card) +
      49 / 100 * c * (X1.biUnion fun x => Ns H t Th x (i x)).card ≤ (side t Th 0).card * (side t Th 1).card := by
  have hC' : NoConf (touch H X) t Th := ⟨fun x hx y hy => hC.1 x (hTh hx) y (hTh hy), fun x hx y hy => hC.2 x (hTh hx) y (hTh hy)⟩
  obtain ⟨Λ, l1, l2, -⟩ := lost_pairs (J := touch H X) (s := t) (W := Th) (W' := X1.biUnion fun x => Ns H t Th x (i x)) (c := c)
    (fun w hw => by obtain ⟨x, -, h2⟩ := mem_biUnion.1 hw; exact (mem_Ns.1 h2).1) (fun w hw => by
      obtain ⟨x, h1, h2⟩ := mem_biUnion.1 hw
      have hx := hX1 h1
      refine ⟨St H t Th x (i x), h x h1, fun v hv => ?_⟩
      have e1 : St (touch H X) t Th x (i x) = St H t Th x (i x) := by
        ext w; rw [mem_St, mem_St, mem_touch, mem_touch]; tauto
      have e2 : Ns (touch H X) t Th x (i x) = Ns H t Th x (i x) := QGCD.Ns_touch hx _
      obtain ⟨a1, a2, a3⟩ := wrong_side hC' (fun v _ => hr v) (v := v) (t := w) (i := i x) (by rw [e1]; exact hv) (by rw [e2]; exact h2)
      refine ⟨(mem_St.1 hv).1, ?_, a3, a2⟩
      have b1 : t v = i x + 1 ∨ t v = i x - 1 := (mem_St.1 hv).2.imp And.right And.right
      have b2 : t w = i x ∨ t w = i x + 2 ∨ t w = i x - 2 := by
        rcases a1 with ⟨-, k | k⟩ | ⟨-, k | k⟩ <;> tauto
      rw [Int.odd_iff]; omega)
  have m1 : ((Fr (touch H X) t Th).card : ℝ) + (Lv t Th 0).card * (Lv t Th 3).card ≤ (Pev t Th).card * (Pod t Th).card := by
    have a1 : (Fr (touch H X) t Th).card ≤ (Es t Th).card := card_le_card fun ⟨_, _⟩ e => (mem_Fr.1 e).1
    have a2 := card_Es_levels (t := t) (Th := Th) fun v _ => hr v
    have a3 : (Lv t Th 0).card + (Lv t Th 2).card ≤ (Pev t Th).card := by
      rw [← card_union_of_disjoint (disjoint_left.2 fun v g1 g2 => by have := (mem_Lv.1 g1).2; have := (mem_Lv.1 g2).2; omega)]
      refine card_le_card fun v hv => ?_
      rcases mem_union.1 hv with k | k <;> obtain ⟨k1, k2⟩ := mem_Lv.1 k <;> exact mem_filter.2 ⟨k1, by rw [k2]; decide⟩
    have a4 : (Lv t Th 1).card + (Lv t Th 3).card ≤ (Pod t Th).card := by
      rw [← card_union_of_disjoint (disjoint_left.2 fun v g1 g2 => by have := (mem_Lv.1 g1).2; have := (mem_Lv.1 g2).2; omega)]
      refine card_le_card fun v hv => ?_
      rcases mem_union.1 hv with k | k <;> obtain ⟨k1, k2⟩ := mem_Lv.1 k <;> exact mem_filter.2 ⟨k1, by rw [k2]; decide⟩
    have a5 := Nat.mul_le_mul a3 a4
    exact_mod_cast (show (Fr (touch H X) t Th).card + (Lv t Th 0).card * (Lv t Th 3).card ≤ (Pev t Th).card * (Pod t Th).card by omega)
  rw [← Pod_side0, ← Pev_side, mul_comm ((Pod t Th).card : ℝ)]
  linarith

end
end QGCR
#print axioms QGCR.fam12_count
#print axioms QGCR.lost12
