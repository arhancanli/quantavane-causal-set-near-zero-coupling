import QGCRB4

/-! # Range |b| <= 3/25, Lemma "base": levels 1, 2, 3 on more than half of the elements -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The rough base: level 2 in `A`, levels 1 and 3 outside, in a good frame. -/
structure Base12 (H : Rel n) (A Th : Finset (Fin n)) (s : Fin n → ℤ) : Prop where
  nh : NoHole H A (691 / 10 ^ 6 * (n : ℝ) ^ 2)
  cg : CG H A (6909 / 10 ^ 7 * (n : ℝ) ^ 2)
  ca : 4736 / 10 ^ 4 * (n : ℝ) ≤ A.card
  cb : 4736 / 10 ^ 4 * (n : ℝ) ≤ Aᶜ.card
  rng : ∀ v, 1 ≤ s v ∧ s v ≤ 3
  mid : ∀ v ∈ Th, (s v = 2 ↔ v ∈ A)
  std : ∀ u v, (u, v) ∈ H → u ∈ Th → v ∈ Th → s v = s u + 1
  c2 : 275 / 1000 * (n : ℝ) ≤ (Lv s Th 2).card
  c13 : 292 / 1000 * (n : ℝ) ≤ (Lv s Th 1 ∪ Lv s Th 3).card

/-- Edges inside the parts: all meet a set of `0.0078 n + 2` elements. -/
theorem inner12 {H : Rel n} {S : Finset (Fin n)} (hn : 100000 ≤ n) (hD : IsDiag H) (hG : CG H S (6909 / 10 ^ 7 * (n : ℝ) ^ 2))
    (hS : 4736 / 10 ^ 4 * (n : ℝ) ≤ S.card) (hS' : 4736 / 10 ^ 4 * (n : ℝ) ≤ Sᶜ.card) :
    ∃ C : Finset (Fin n), (C.card : ℝ) ≤ 78 / 10 ^ 4 * n + 2 ∧ ∀ u v, (u, v) ∈ H → (u ∈ S ↔ v ∈ S) → u ∈ C ∨ v ∈ C := by
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈39 / 10 ^ 4 * (n : ℝ)⌉₊ := ⟨_, rfl⟩
  have l1 : 39 / 10 ^ 4 * (n : ℝ) ≤ L := by rw [hL]; exact Nat.le_ceil _
  have l2 : (L : ℝ) < 39 / 10 ^ 4 * n + 1 := by rw [hL]; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨Z, g, h1, h2, h3, h4⟩ := match_upto (fun u v => Aj H u v ∧ (u ∈ S ↔ v ∈ S)) L
  obtain ⟨C, hC⟩ : ∃ C, C = Z ∪ Z.image g := ⟨_, rfl⟩
  have mC : ∀ {v}, v ∈ C ↔ v ∈ Z ∨ ∃ z ∈ Z, g z = v := fun {v} => by rw [hC, mem_union, mem_image]
  have cC : (C.card : ℝ) ≤ 2 * L := by
    have : C.card ≤ 2 * L := by
      rw [hC]; exact (card_union_le _ _).trans (by have := card_image_le (s := Z) (f := g); omega)
    exact_mod_cast this
  have cC' : (C.card : ℝ) ≤ 78 / 10 ^ 4 * n + 2 := by linarith
  by_cases hZ : Z.card < L
  · refine ⟨C, cC', fun u v e hs => ?_⟩
    have hne : u ≠ v := fun k => hD.1 u (.single (by rw [← k] at e; exact e))
    exact (h4 hZ u v ⟨Or.inl e, hs⟩ hne).imp mC.2 mC.2
  · exfalso
    have hZL : Z.card = L := by omega
    obtain ⟨O, hO⟩ : ∃ O : Fin 5 → Finset (Fin n), O = fun j => if j = 0 then Sᶜ \ C else S \ C := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin n → Fin 5, k = fun u => if u ∈ S then 0 else 1 := ⟨_, rfl⟩
    have a1 : ∀ u ∈ S, O (k u) = Sᶜ \ C := fun u hu => by rw [hO, hk]; simp [hu]
    have a2 : ∀ u, u ∉ S → O (k u) = S \ C := fun u hu => by rw [hO, hk]; simp [hu]
    have a3 : ∀ u, ∀ t ∈ O (k u), ¬ (u ∈ S ↔ t ∈ S) ∧ t ∉ C := by
      intro u t ht
      by_cases hu : u ∈ S
      · rw [a1 u hu, Finset.mem_sdiff, mem_compl] at ht; exact ⟨fun k => ht.1 (k.1 hu), ht.2⟩
      · rw [a2 u hu, Finset.mem_sdiff] at ht; exact ⟨fun k => hu (k.2 ht.1), ht.2⟩
    have a4 : ∀ u, 4656 / 10 ^ 4 * (n : ℝ) ≤ (O (k u)).card := by
      intro u
      have sp : ∀ Q : Finset (Fin n), (Q.card : ℝ) ≤ C.card + (Q \ C).card := fun Q =>
        card_le_add fun v hv => by by_cases k : v ∈ C <;> simp [k, hv]
      by_cases hu : u ∈ S
      · rw [a1 u hu]; linarith [sp Sᶜ]
      · rw [a2 u hu]; linarith [sp S]
    have hc := hG ∅ Z g k O (fun _ => 0) ⟨by simp, h3, fun u hu => ⟨notMem_empty _, (h2 u hu).2, (h2 u hu).1.2.symm⟩,
      fun u _ t ht => (a3 u t ht).1, fun u _ t ht => ⟨notMem_empty _, fun k => (a3 u t ht).2 (mC.2 (Or.inl k)),
        fun z hz k => (a3 u t ht).2 (mC.2 (Or.inr ⟨z, hz, k⟩))⟩⟩ (by simp)
      (fun u hu t _ e => no_tri hD (h2 u hu).1.1 e.1 e.2)
    unfold tot at hc
    rw [sum_empty, zero_add] at hc
    have b := card_nsmul_le_sum Z (fun u => 83 / 200 * ((O (k u)).card : ℝ)) (83 / 200 * (4656 / 10 ^ 4 * (n : ℝ))) fun u _ =>
      mul_le_mul_of_nonneg_left (a4 u) (by norm_num)
    rw [nsmul_eq_mul, hZL] at b
    have b2 := mul_le_mul_of_nonneg_right l1 (by positivity : 0 ≤ 83 / 200 * (4656 / 10 ^ 4 * (n : ℝ)))
    nlinarith [sq_nonneg (n : ℝ)]

/-- **Lemma "base"**, for one diagram in a good frame. -/
theorem base_of12 (hn : 100000 ≤ n) {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {H : Rel n} (hD : IsDiag H) (hup : UpS σ H)
    (hA : 4736 / 10 ^ 4 * (n : ℝ) ≤ A.card) (hA' : 4736 / 10 ^ 4 * (n : ℝ) ≤ Aᶜ.card) (hH : NoHole H A (691 / 10 ^ 6 * (n : ℝ) ^ 2))
    (hG : CG H A (6909 / 10 ^ 7 * (n : ℝ) ^ 2)) : ∃ B Th s, (B = A ∨ B = Aᶜ) ∧ Base12 H B Th s := by
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ce : ∀ c : ℝ, 0 < c → ∃ q : ℕ, c * (n : ℝ) ≤ q ∧ (q : ℝ) < c * n + 1 := fun c hc =>
    ⟨⌈c * (n : ℝ)⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  obtain ⟨q1, a1, b1⟩ := ce (39 / 1000) (by norm_num)
  obtain ⟨q2, a2, b2⟩ := ce (1144 / 10 ^ 4) (by norm_num)
  obtain ⟨q3, a3, b3⟩ := ce (1728 / 10 ^ 4) (by norm_num)
  obtain ⟨q4, a4, b4⟩ := ce (36 / 1000) (by norm_num)
  have pos : ∀ {q : ℕ} {c : ℝ}, 0 < c → c * (n : ℝ) ≤ q → 1 ≤ q := fun {q c} hc h => by
    have : (0 : ℝ) < q := (mul_pos hc hn0).trans_le h
    exact_mod_cast this
  have two : ∀ {S : Finset (Fin n)}, 4736 / 10 ^ 4 * (n : ℝ) ≤ S.card → q1 + q2 ≤ S.card := fun {S} h => by
    have : ((q1 + q2 : ℕ) : ℝ) ≤ S.card := by push_cast; linarith
    exact_mod_cast this
  -- `S` = the part that is first to have `q1` elements
  obtain ⟨S, i1, hSA, hS, hS', hHS, hGS, e1, e2⟩ : ∃ (S : Finset (Fin n)) (i1 : ℕ), (Sᶜ = A ∨ Sᶜ = Aᶜ) ∧ 4736 / 10 ^ 4 * (n : ℝ) ≤ S.card ∧
      4736 / 10 ^ 4 * (n : ℝ) ≤ Sᶜ.card ∧ NoHole H S (691 / 10 ^ 6 * (n : ℝ) ^ 2) ∧ CG H S (6909 / 10 ^ 7 * (n : ℝ) ^ 2) ∧
      cnt σ S i1 = q1 ∧ cnt σ Sᶜ i1 ≤ q1 := by
    obtain ⟨i, -, hi⟩ := cnt_ivt σ A q1 n (by rw [cnt_top]; have := two hA; omega)
    obtain ⟨j, -, hj⟩ := cnt_ivt σ Aᶜ q1 n (by rw [cnt_top]; have := two hA'; omega)
    rcases le_total i j with h | h
    · exact ⟨A, i, Or.inr rfl, hA, hA', hH, hG, hi, (cnt_mono σ Aᶜ h).trans hj.le⟩
    · refine ⟨Aᶜ, j, Or.inl (compl_compl A), hA', by rw [compl_compl]; exact hA, hH.compl, hG.compl, hj, ?_⟩
      rw [compl_compl]; exact (cnt_mono σ A h).trans hi.le
  obtain ⟨L1, M, L3, s1, s2, s3, o1, o2, r1, r2⟩ := cuts12 (q4 := q4) (pos (by norm_num) a2) (pos (by norm_num) a3) e1 e2 (two hS')
    fun X1 X2 X3 X4 h1 h2 h3 h4 o12 o23 o34 o14 c1 c2 c3 c4 =>
      no_four12 hD hup hHS hGS hn h1 h2 h3 h4 o12 o23 o34 o14 (a1.trans (Nat.cast_le.2 c1)) (a2.trans (Nat.cast_le.2 c2))
        (a3.trans (Nat.cast_le.2 c3)) (a4.trans (Nat.cast_le.2 c4))
  obtain ⟨C, cC, dC⟩ := inner12 hn hD hGS hS hS'
  have r1' : ((Sᶜ \ M).card : ℝ) ≤ q1 + q2 + q4 := by exact_mod_cast r1
  have r2' : ((S \ (L1 ∪ L3)).card : ℝ) ≤ q3 := by exact_mod_cast r2
  obtain ⟨Th, hTh⟩ : ∃ Th : Finset (Fin n), Th = (L1 ∪ M ∪ L3) \ C := ⟨_, rfl⟩
  have mTh : ∀ {v}, v ∈ Th ↔ (v ∈ L1 ∨ v ∈ M ∨ v ∈ L3) ∧ v ∉ C := fun {v} => by
    rw [hTh]; simp only [Finset.mem_sdiff, mem_union]; tauto
  have notS : ∀ {v}, v ∈ M → v ∉ S := fun h => mem_compl.1 (s2 h)
  obtain ⟨s, hs⟩ : ∃ s : Fin n → ℤ, s = fun v => if v ∈ M then 2 else if v ∈ L1 then 1 else 3 := ⟨_, rfl⟩
  have sM : ∀ {v}, v ∈ M → s v = 2 := fun h => by rw [hs]; simp only [if_pos h]
  have s13 : ∀ {v}, v ∉ M → (s v = 1 ∨ s v = 3) := fun {v} h => by
    rw [hs]; by_cases k : v ∈ L1
    · left; simp only [if_neg h, if_pos k]
    · right; simp only [if_neg h, if_neg k]
  refine ⟨Sᶜ, Th, s, hSA, hHS.compl, hGS.compl, hS', by rw [compl_compl]; exact hS, fun v => ?_, fun v hv => ?_, fun u v e hu hv => ?_, ?_, ?_⟩
  · by_cases k : v ∈ M
    · rw [sM k]; norm_num
    · rcases s13 k with h | h <;> rw [h] <;> norm_num
  · obtain ⟨h1, -⟩ := mTh.1 hv
    rw [mem_compl]
    by_cases hM : v ∈ M
    · exact iff_of_true (sM hM) (notS hM)
    · have : v ∈ S := h1.elim (fun h => s1 h) fun h => h.elim (fun h => absurd h hM) fun h => s3 h
      exact iff_of_false (by rcases s13 hM with h | h <;> rw [h] <;> norm_num) (not_not.2 this)
  · obtain ⟨u1, u2⟩ := mTh.1 hu
    obtain ⟨v1, v2⟩ := mTh.1 hv
    have hlt := hup _ _ e
    have inn : ¬ (u ∈ S ↔ v ∈ S) := fun k => (dC u v e k).elim u2 v2
    by_cases uM : u ∈ M
    · have vS : v ∈ S := by by_contra k; exact inn (iff_of_false (notS uM) k)
      have vM : v ∉ M := fun k => notS k vS
      have vL : v ∉ L1 := fun k => absurd hlt (not_lt.2 (o1 v k u uM).le)
      rw [sM uM, hs]; simp only [if_neg vM, if_neg vL]; norm_num
    · have uS : u ∈ S := u1.elim (fun h => s1 h) fun h => h.elim (fun h => absurd h uM) fun h => s3 h
      have vS : v ∉ S := fun k => inn (iff_of_true uS k)
      have vM : v ∈ M := v1.elim (fun h => absurd (s1 h) vS) fun h => h.elim id fun h => absurd (s3 h) vS
      have uL : u ∈ L1 := by
        rcases u1 with h | h | h
        · exact h
        · exact absurd h uM
        · exact absurd hlt (not_lt.2 (o2 v vM u h).le)
      rw [sM vM, hs]; simp only [if_neg uM, if_pos uL]; norm_num
  · have := card_le_add3 (show Sᶜ ⊆ Lv s Th 2 ∪ (Sᶜ \ M ∪ C) by
      intro v hv
      by_cases k1 : v ∈ C
      · simp [k1]
      · by_cases k2 : v ∈ M
        · exact mem_union_left _ (mem_Lv.2 ⟨mTh.2 ⟨Or.inr (Or.inl k2), k1⟩, sM k2⟩)
        · exact mem_union_right _ (mem_union_left _ (Finset.mem_sdiff.2 ⟨hv, k2⟩)))
    linarith
  · have := card_le_add3 (show S ⊆ (Lv s Th 1 ∪ Lv s Th 3) ∪ (S \ (L1 ∪ L3) ∪ C) by
      intro v hv
      by_cases k1 : v ∈ C
      · simp [k1]
      · by_cases k2 : v ∈ L1 ∪ L3
        · have t : v ∈ Th := mTh.2 ⟨(mem_union.1 k2).imp id Or.inr, k1⟩
          refine mem_union_left _ (mem_union.2 ((s13 fun k => notS k hv).imp (fun k => mem_Lv.2 ⟨t, k⟩) fun k => mem_Lv.2 ⟨t, k⟩))
        · exact mem_union_right _ (mem_union_left _ (Finset.mem_sdiff.2 ⟨hv, k2⟩)))
    linarith

/-- **Lemma "base"**: all but few diagrams have a rough base in a good frame. -/
theorem base12 : ∀ᶠ n : ℕ in atTop, (((diags n).filter fun H => ¬ ∃ (A Th : Finset (Fin n)) (s : Fin n → ℤ), Base12 H A Th s).card : ℝ) ≤
    (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [good_frame12, eventually_ge_atTop 100000] with n h hn
  refine (Nat.cast_le.2 (card_le_card fun H hH => ?_)).trans h
  obtain ⟨a1, a2⟩ := mem_filter.1 hH
  refine mem_filter.2 ⟨a1, ?_⟩
  rintro ⟨σ, A, h1, h2, h3, h4, h5⟩
  obtain ⟨B, Th, s, -, hB⟩ := base_of12 hn (mem_diags.1 a1) h1 h2 h3 h4 h5
  exact a2 ⟨B, Th, s, hB⟩

end
end QGCR
#print axioms QGCR.base12
