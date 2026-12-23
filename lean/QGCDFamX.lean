import QGCDFam

/-! # Range |b| <= 1/100, step 8a: families of rows for (A1)

Base `Th = W \ Xs`, `W` the elements of a core. `V0 = Wᶜ`: rows with an index. `L`: standard rows with at most `s` elements.
`A`: standard rows with at most `k0` elements in the known neighbourhood of a partner. -/

namespace QGCD
open Finset QGCW
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Standard rows with at most `k0` elements in `B`. -/
def rowX (t : V → ℤ) (Th : Finset V) (i : ℤ) (k0 : ℕ) (B : Finset V) : Finset (Finset V × Finset V) :=
  (Th.powerset ×ˢ Th.powerset).filter fun r => Disjoint r.1 r.2 ∧ ((∀ w ∈ r.1, t w = i + 1) ∧ ∀ w ∈ r.2, t w = i - 1) ∧
    ((r.1 ∪ r.2) ∩ B).card ≤ k0

theorem rowX_sub {t : V → ℤ} {Th B : Finset V} {i : ℤ} {k0 : ℕ} : rowX t Th i k0 B ⊆ rowD t Th i 0 Th.card ∅ := fun r hr => by
  obtain ⟨h1, h2, ⟨h3, h4⟩, -⟩ := mem_filter.1 hr
  refine mem_filter.2 ⟨h1, h2, ?_, card_le_card (filter_subset _ _), fun w hw => absurd hw (notMem_empty _)⟩
  rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw
  rcases (mem_filter.1 hw).2 with ⟨a, b⟩ | ⟨a, b⟩
  exacts [b (h3 w a), b (h4 w a)]

theorem rowX_count {t : V → ℤ} {Th B : Finset V} {i : ℤ} {k0 : ℕ} (hB : B ⊆ side t Th i) {μ N : ℝ} (hμ : ((side t Th i).card : ℝ) ≤ μ)
    (hN : 0 ≤ N) (hT : (Th.card : ℝ) ≤ N) (hk : (k0 : ℝ) ≤ 2 / 1000 * N) :
    ((rowX t Th i k0 B).card : ℝ) ≤ (2 : ℝ) ^ (μ + 229 / 10000 * N - B.card) := by
  obtain ⟨t', ht'⟩ : ∃ t' : V → ℤ, t' = fun w => if w ∈ B then i + 5 else t w := ⟨_, rfl⟩
  have tB : ∀ {w}, w ∈ B → t' w = i + 5 := fun hw => by rw [ht']; exact if_pos hw
  have tN : ∀ {w}, w ∉ B → t' w = t w := fun hw => by rw [ht']; exact if_neg hw
  have h1 : rowX t Th i k0 B ⊆ rowD t' Th i k0 Th.card ∅ := fun r hr => by
    obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := mem_filter.1 hr
    refine mem_filter.2 ⟨h1, h2, (card_le_card fun w hw => ?_).trans h5, card_le_card (filter_subset _ _), fun w hw => absurd hw (notMem_empty _)⟩
    obtain ⟨-, g⟩ := mem_filter.1 hw
    have hwB : w ∈ B := by
      by_contra hno
      rw [tN hno] at g
      rcases g with ⟨a, b⟩ | ⟨a, b⟩
      exacts [b (h3 w a), b (h4 w a)]
    exact mem_inter.2 ⟨mem_union.2 (g.imp And.left And.left), hwB⟩
  have h2 := (card_le_card h1).trans (rowD_count t' Th i k0 Th.card ∅)
  have h3 : (Lv t' Th (i + 1) ∪ Lv t' Th (i - 1)) \ ∅ ⊆ (Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B := fun w hw => by
    have hw := (mem_sdiff.1 hw).1
    have hwB : w ∉ B := fun k => by
      rcases mem_union.1 hw with g | g <;> have := (mem_Lv.1 g).2 <;> rw [tB k] at this <;> omega
    refine mem_sdiff.2 ⟨?_, hwB⟩
    rw [mem_union, mem_Lv, mem_Lv, tN hwB] at hw
    rw [mem_union, mem_Lv, mem_Lv]; exact hw
  have h4 := side_gain hB le_rfl
  have h5 : ((rowX t Th i k0 B).card : ℝ) ≤ 2 ^ ((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B).card * (prs Th k0).card := by
    refine (Nat.cast_le.2 h2).trans ?_
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine (Nat.cast_le.2 ((card_le_card (filter_subset _ _)).trans (card_le_card (powerset_mono.2 h3)))).trans (le_of_eq ?_)
    rw [card_powerset]; push_cast; rfl
  have h6 : ((((Lv t Th (i + 1) ∪ Lv t Th (i - 1)) \ B).card : ℕ) : ℝ) + B.card ≤ (side t Th i).card := by exact_mod_cast h4
  refine h5.trans ((mul_le_mul_of_nonneg_left (prs_high hT hk hN) (by positivity)).trans ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- Rows of an element outside the core: one of three types. -/
def rowA (t : V → ℤ) (Th : Finset V) (s K M1 M2 : ℕ) (i : ℤ) : Finset (Finset V × Finset V) :=
  rowD t Th i M2 Th.card ∅ ∪ (rowD t Th i M1 s ∅ ∪ prs Th K)

theorem rowA_count {t : V → ℤ} {Th : Finset V} {s K M1 M2 : ℕ} {i : ℤ} {N μ : ℝ} (hN : 0 ≤ N)
    (hT : (Th.card : ℝ) ≤ N) (hμ : ((side t Th i).card : ℝ) ≤ μ) (hμ1 : 48 / 100 * N ≤ μ) (hs : (s : ℝ) ≤ 3 / 25 * N)
    (hK : (K : ℝ) ≤ 6 / 100 * N) (hM1 : (M1 : ℝ) ≤ 47 / 10000 * N) (hM2 : (M2 : ℝ) ≤ 2 / 1000 * N) :
    ((rowA t Th s K M1 M2 i).card : ℝ) ≤ (2 : ℝ) ^ (μ + 229 / 10000 * N + 2) := by
  have mulr : ∀ {a b c : ℝ} {P : ℝ}, P ≤ (2 : ℝ) ^ b → a + b ≤ c → (2 : ℝ) ^ a * P ≤ (2 : ℝ) ^ c := fun {a b c P} h1 h2 =>
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by
      rw [← Real.rpow_add two_pos]; exact Real.rpow_le_rpow_of_exponent_le one_le_two h2)
  have c1 : ((rowD t Th i M2 Th.card ∅).card : ℝ) ≤ (2 : ℝ) ^ (μ + 229 / 10000 * N) :=
    (rowD_side (empty_subset _) M2 _ hμ).trans (mulr (prs_high hT hM2 hN) (by rw [card_empty, Nat.cast_zero]; linarith))
  have c2 : ((rowD t Th i M1 s ∅).card : ℝ) ≤ (2 : ℝ) ^ (μ + 229 / 10000 * N) :=
    (rowD_few M1 s hμ).trans (mulr (prs_mid hT hM1 hN) (by linarith))
  have c3 : ((prs Th K).card : ℝ) ≤ (2 : ℝ) ^ (μ + 229 / 10000 * N) :=
    (prs_low hT hK hN).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have h : (rowA t Th s K M1 M2 i).card ≤ (rowD t Th i M2 Th.card ∅).card + ((rowD t Th i M1 s ∅).card + (prs Th K).card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  have h' : ((rowA t Th s K M1 M2 i).card : ℝ) ≤ (rowD t Th i M2 Th.card ∅).card + ((rowD t Th i M1 s ∅).card + (prs Th K).card) := by
    exact_mod_cast h
  have e : (2 : ℝ) ^ (μ + 229 / 10000 * N + 2) = 4 * (2 : ℝ) ^ (μ + 229 / 10000 * N) := by
    rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; ring
  rw [e]
  have : (0 : ℝ) ≤ (2 : ℝ) ^ (μ + 229 / 10000 * N) := by positivity
  linarith

/-- The known neighbours of `y` on the side opposite to level `i`: from the base `S` or from the row of `y`. -/
def KB (S : Finset (V × V)) (t : V → ℤ) (Th : Finset V) (ry : Finset V × Finset V) (y : V) (i : ℤ) : Finset V :=
  ((nb S y ∩ Th) ∪ Kn ry) ∩ side t Th i

structure FamX (t : V → ℤ) (Th V0 L A : Finset V) (S : Finset (V × V)) (s K M1 M2 k0 β : ℕ) (i : V → ℤ) (y : V → V)
    (r : V → Finset V × Finset V) : Prop where
  f0 : ∀ v ∈ Th, r v = (∅, ∅)
  f1 : ∀ v ∈ V0, r v ∈ rowA t Th s K M1 M2 (i v)
  f2 : ∀ v ∈ L, r v ∈ rowD t Th (t v) 0 s ∅
  f3 : ∀ v ∈ A, y v ≠ v ∧ β ≤ (KB S t Th (r (y v)) (y v) (t v)).card ∧ r v ∈ rowX t Th (t v) k0 (KB S t Th (r (y v)) (y v) (t v))

set_option maxHeartbeats 1000000 in
theorem famX_count {t : V → ℤ} {Th V0 L A : Finset V} {S : Finset (V × V)} {s K M1 M2 k0 β : ℕ} {i : V → ℤ} {y : V → V} {N μ : ℝ}
    (hTh : Thᶜ = V0 ∪ (L ∪ A)) (d1 : Disjoint V0 (L ∪ A)) (d2 : Disjoint L A) (hN : 0 ≤ N)
    (hT : (Th.card : ℝ) ≤ N) (hμ : ∀ i, ((side t Th i).card : ℝ) ≤ μ) (hμ1 : 48 / 100 * N ≤ μ) (hs : (s : ℝ) ≤ 3 / 25 * N)
    (hK : (K : ℝ) ≤ 6 / 100 * N) (hM1 : (M1 : ℝ) ≤ 47 / 10000 * N) (hM2 : (M2 : ℝ) ≤ 2 / 1000 * N) (hk0 : (k0 : ℝ) ≤ 2 / 1000 * N)
    (hβ : 113 / 1000 * N ≤ β) : ((univ.filter (FamX t Th V0 L A S s K M1 M2 k0 β i y)).card : ℝ) ≤
      (2 : ℝ) ^ (μ * Thᶜ.card + (229 / 10000 * N + 2) * V0.card - 3 / 100 * N * (L ∪ A).card) := by
  by_cases hne : ∃ r, FamX t Th V0 L A S s K M1 M2 k0 β i y r
  swap
  · rw [filter_eq_empty_iff.2 fun r _ h => hne ⟨r, h⟩, card_empty, Nat.cast_zero]; positivity
  obtain ⟨r0, hr0⟩ := hne
  obtain ⟨I, hIA, hI3, hI⟩ := indep y A.card A le_rfl fun x hx => (hr0.f3 x hx).1
  have o0 : ∀ {v}, v ∈ V0 → v ∉ Th ∧ v ∉ L ∧ v ∉ A := fun {v} hv => by
    refine ⟨mem_compl.1 (hTh ▸ mem_union_left _ hv), fun k => ?_, fun k => ?_⟩
    · exact disjoint_left.1 d1 hv (mem_union_left _ k)
    · exact disjoint_left.1 d1 hv (mem_union_right _ k)
  have oL : ∀ {v}, v ∈ L → v ∉ Th ∧ v ∉ A := fun {v} hv =>
    ⟨mem_compl.1 (hTh ▸ mem_union_right _ (mem_union_left _ hv)), disjoint_left.1 d2 hv⟩
  have oA : ∀ {v}, v ∈ A → v ∉ Th := fun {v} hv => mem_compl.1 (hTh ▸ mem_union_right _ (mem_union_right _ hv))
  have last : ∀ {v}, v ∉ Th → v ∉ V0 → v ∉ L → v ∈ A := fun {v} h1 h2 h3 => by
    have : v ∈ V0 ∪ (L ∪ A) := hTh ▸ mem_compl.2 h1
    simp only [mem_union] at this; tauto
  obtain ⟨φ, hφ⟩ : ∃ φ : V → ℝ, φ = fun v => (if v ∈ Thᶜ then μ else 0) + (if v ∈ V0 then 229 / 10000 * N + 2 else 0) -
      (if v ∈ L then 4 / 100 * N else 0) - if v ∈ I then (β - 229 / 10000 * N : ℝ) else 0 := ⟨_, rfl⟩
  have φT : ∀ v, v ∈ Th → φ v = 0 := fun v h => by
    have h1 : v ∉ V0 := fun k => (o0 k).1 h
    have h2 : v ∉ L := fun k => (oL k).1 h
    have h3 : v ∉ I := fun k => oA (hIA k) h
    rw [hφ]; simp [h, h1, h2, h3]
  have φ0 : ∀ v, v ∈ V0 → φ v = μ + 229 / 10000 * N + 2 := fun v h => by
    obtain ⟨h1, h2, h3⟩ := o0 h
    have h4 : v ∉ I := fun k => h3 (hIA k)
    rw [hφ]; simp only [mem_compl, h, h1, h2, h4, not_false_eq_true, if_true, if_false]; ring
  have φL : ∀ v, v ∈ L → φ v = μ - 4 / 100 * N := fun v h => by
    obtain ⟨h1, h2⟩ := oL h
    have h3 : v ∉ V0 := fun k => (o0 k).2.1 h
    have h4 : v ∉ I := fun k => h2 (hIA k)
    rw [hφ]; simp only [mem_compl, h, h1, h3, h4, not_false_eq_true, if_true, if_false]; ring
  have φA : ∀ v, v ∈ A → φ v = μ - if v ∈ I then (β - 229 / 10000 * N : ℝ) else 0 := fun v h => by
    have h1 := oA h
    have h2 : v ∉ V0 := fun k => (o0 k).2.2 h
    have h3 : v ∉ L := fun k => (oL k).2 h
    rw [hφ]; simp only [mem_compl, h1, h2, h3, not_false_eq_true, if_true, if_false]; ring
  obtain ⟨𝓑, h𝓑⟩ : ∃ 𝓑 : V → Finset (Finset V × Finset V), 𝓑 = fun v => if v ∈ Th then {(∅, ∅)} else
      if v ∈ V0 then rowA t Th s K M1 M2 (i v) else if v ∈ L then rowD t Th (t v) 0 s ∅ else rowD t Th (t v) 0 Th.card ∅ := ⟨_, rfl⟩
  obtain ⟨𝓒, h𝓒⟩ : ∃ 𝓒 : (V → Finset V × Finset V) → V → Finset (Finset V × Finset V), 𝓒 = fun r v =>
      if y v ∉ I ∧ β ≤ (KB S t Th (r (y v)) (y v) (t v)).card then rowX t Th (t v) k0 (KB S t Th (r (y v)) (y v) (t v)) else ∅ :=
    ⟨_, rfl⟩
  have p0 : ((prs Th 0).card : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]; exact_mod_cast prs_zero Th
  have mulr : ∀ {a c : ℝ} {P : ℝ}, P ≤ (2 : ℝ) ^ (0 : ℝ) → a ≤ c → (2 : ℝ) ^ a * P ≤ (2 : ℝ) ^ c := fun {a c P} h1 h2 =>
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by
      rw [Real.rpow_zero, mul_one]; exact Real.rpow_le_rpow_of_exponent_le one_le_two h2)
  have hseq := seq_count (univ.filter (FamX t Th V0 L A S s K M1 M2 k0 β i y)) I 𝓑 𝓒 (fun r r' h => by
      rw [h𝓒]; funext v; dsimp only
      by_cases hy : y v ∈ I
      · rw [if_neg fun k => k.1 hy, if_neg fun k => k.1 hy]
      · rw [h _ hy])
    (fun r hr v _ => by
      have hr := (mem_filter.1 hr).2
      rw [h𝓑]; dsimp only
      split_ifs with h0 h1 h2
      · rw [hr.f0 v h0]; exact mem_singleton_self _
      · exact hr.f1 v h1
      · exact hr.f2 v h2
      · exact rowX_sub (hr.f3 v (last h0 h1 h2)).2.2)
    (fun r hr v hv => by
      have hr := (mem_filter.1 hr).2
      obtain ⟨-, k2, k3⟩ := hr.f3 v (hIA hv)
      rw [h𝓒]; dsimp only
      rw [if_pos ⟨hI v hv, k2⟩]; exact k3)
    (fun v => (2 : ℝ) ^ φ v) (fun v => (2 : ℝ) ^ φ v) (fun v _ => by positivity)
    (fun v hv => by
      rw [h𝓑]; dsimp only
      split_ifs with h0 h1 h2
      · rw [φT v h0, card_singleton, Nat.cast_one, Real.rpow_zero]
      · rw [φ0 v h1]; exact rowA_count hN hT (hμ _) hμ1 hs hK hM1 hM2
      · rw [φL v h2]; exact (rowD_few 0 s (hμ _)).trans (mulr p0 (by linarith))
      · rw [φA v (last h0 h1 h2), if_neg hv]
        exact (rowD_side (empty_subset _) 0 _ (hμ _)).trans (mulr p0 (by rw [card_empty, Nat.cast_zero])))
    (fun r v hv => by
      rw [φA v (hIA hv), if_pos hv, h𝓒]; dsimp only
      split_ifs with h
      · refine (rowX_count (B := KB S t Th (r (y v)) (y v) (t v)) inter_subset_right (hμ _) hN hT hk0).trans
          (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        have : (β : ℝ) ≤ (KB S t Th (r (y v)) (y v) (t v)).card := Nat.cast_le.2 h.2
        linarith
      · rw [card_empty, Nat.cast_zero]; positivity)
  refine hseq.trans ?_
  simp only [ite_self]
  rw [← Real.rpow_sum_of_pos two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  rw [hφ]
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have e1 : ((L ∪ A).card : ℝ) = L.card + A.card := by exact_mod_cast card_union_of_disjoint d2
  have e2 : (A.card : ℝ) ≤ 3 * I.card := by exact_mod_cast hI3
  have b1 : (113 / 1000 * N - 229 / 10000 * N) * (I.card : ℝ) ≤ (β - 229 / 10000 * N) * (I.card : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have b2 : N * (A.card : ℝ) ≤ N * (3 * I.card) := mul_le_mul_of_nonneg_left e2 hN
  have b3 : 0 ≤ N * (L.card : ℝ) := mul_nonneg hN (Nat.cast_nonneg _)
  have b4 : 0 ≤ N * (I.card : ℝ) := mul_nonneg hN (Nat.cast_nonneg _)
  rw [e1]
  linarith

end
end QGCD
#print axioms QGCD.famX_count
