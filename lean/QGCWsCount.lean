import QGCWsNum

/-! # Counting with few edges in a known set (used in S3 and S4)

`split_count`: the part of `H` outside `E1` is chosen first; it determines a set `F ⊆ E1` with at least `G` elements, of
which `H` has at most `M`. `Eo s W`: pairs of `W` with level difference 1 or 3; at most `|W|²/4`. No sides are needed. -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section

theorem few_in {α : Type*} [DecidableEq α] {E1 F : Finset α} (hF : F ⊆ E1) (M : ℕ) :
    ((E1.powerset.filter fun A => (A ∩ F).card ≤ M).card : ℝ) ≤ 2 ^ E1.card * (16 ^ M * (17 / 32) ^ F.card) := by
  have h1 : (E1.powerset.filter fun A => (A ∩ F).card ≤ M).card ≤
      ((E1 \ F).powerset ×ˢ (F.powerset.filter fun A => A.card ≤ M)).card := by
    refine card_le_card_of_injOn (fun A => (A \ F, A ∩ F)) (fun A hA => ?_) (fun A _ A' _ e => ?_)
    · obtain ⟨g1, g2⟩ := mem_filter.1 (mem_coe.1 hA)
      exact mem_coe.2 (mem_product.2 ⟨mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 g1) subset_rfl),
        mem_filter.2 ⟨mem_powerset.2 inter_subset_right, g2⟩⟩)
    · have e1 : A \ F = A' \ F := congrArg Prod.fst e
      have e2 : A ∩ F = A' ∩ F := congrArg Prod.snd e
      rw [← sdiff_union_inter A F, ← sdiff_union_inter A' F, e1, e2]
  rw [card_product, card_powerset] at h1
  have h2 := small_sets F M (show (0 : ℝ) < 1 / 16 by norm_num) (by norm_num)
  have h3 := card_sdiff_add_card_eq_card hF
  have h4 : ((E1.powerset.filter fun A => (A ∩ F).card ≤ M).card : ℝ) ≤
      2 ^ (E1 \ F).card * ((F.powerset.filter fun A => A.card ≤ M).card : ℝ) := by exact_mod_cast h1
  refine h4.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  rw [← h3, pow_add, show (1 + 1 / 16 : ℝ) = 2 * (17 / 32) by norm_num, mul_pow, show (1 / 16 : ℝ)⁻¹ = 16 by norm_num]
  ring

theorem split_count {α : Type*} [DecidableEq α] (K0 E1 : Finset α) (F : Finset α → Finset α) (M G : ℕ)
    (𝓗 : Finset (Finset α)) (h : ∀ H ∈ 𝓗, H \ E1 ⊆ K0 ∧ F (H \ E1) ⊆ E1 ∧ (H ∩ F (H \ E1)).card ≤ M ∧ G ≤ (F (H \ E1)).card) :
    (𝓗.card : ℝ) ≤ 2 ^ (K0.card + E1.card) * (16 ^ M * (17 / 32) ^ G) := by
  have h1 : (𝓗.card : ℝ) = ∑ K ∈ K0.powerset, ((𝓗.filter fun H => H \ E1 = K).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := fun H => H \ E1) fun H hH => mem_coe.2 (mem_powerset.2 (h H hH).1)
  have h2 : ∀ K ∈ K0.powerset, ((𝓗.filter fun H => H \ E1 = K).card : ℝ) ≤ 2 ^ E1.card * (16 ^ M * (17 / 32) ^ G) := by
    intro K _
    rcases (𝓗.filter fun H => H \ E1 = K).eq_empty_or_nonempty with h0 | ⟨H0, hH0⟩
    · rw [h0, card_empty]; push_cast; positivity
    obtain ⟨g1, g2⟩ := mem_filter.1 hH0
    obtain ⟨-, a2, -, a4⟩ := h H0 g1
    rw [g2] at a2 a4
    have h3 : (𝓗.filter fun H => H \ E1 = K).card ≤ (E1.powerset.filter fun A => (A ∩ F K).card ≤ M).card := by
      refine card_le_card_of_injOn (fun H => H ∩ E1) (fun H hH => ?_) (fun H hH H' hH' e => ?_)
      · obtain ⟨b1, b2⟩ := mem_filter.1 (mem_coe.1 hH)
        obtain ⟨-, -, c3, -⟩ := h H b1
        rw [b2] at c3
        exact mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 inter_subset_right,
          (card_le_card (inter_subset_inter_right inter_subset_left)).trans c3⟩)
      · have b := (mem_filter.1 (mem_coe.1 hH)).2; have b' := (mem_filter.1 (mem_coe.1 hH')).2
        have e : H ∩ E1 = H' ∩ E1 := e
        rw [← sdiff_union_inter H E1, ← sdiff_union_inter H' E1, b, b', e]
    refine (Nat.cast_le.2 h3).trans ((few_in a2 M).trans ?_)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) a4
  rw [h1]
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul, pow_add]; push_cast; ring

section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pairs of `W` with level difference 1 or 3. -/
def Eo (s : V → ℤ) (W : Finset V) : Finset (V × V) := (W ×ˢ W).filter fun e => s e.2 = s e.1 + 1 ∨ s e.2 = s e.1 + 3

theorem mem_Eo {s : V → ℤ} {W : Finset V} {a b : V} :
    (a, b) ∈ Eo s W ↔ (a ∈ W ∧ b ∈ W) ∧ (s b = s a + 1 ∨ s b = s a + 3) := by simp [Eo]

theorem Es_sub_Eo (s : V → ℤ) (W : Finset V) : Es s W ⊆ Eo s W := fun ⟨a, b⟩ h => by
  rw [mem_Es] at h; exact mem_Eo.2 ⟨h.1, Or.inl h.2⟩

theorem card_Eo (s : V → ℤ) (W : Finset V) : (Eo s W).card ≤ W.card ^ 2 / 4 := by
  obtain ⟨P, hP⟩ : ∃ P, P = W.filter fun v => s v % 2 = 0 := ⟨_, rfl⟩
  have hPW : P ⊆ W := hP ▸ filter_subset _ _
  have h1 : (Eo s W).card ≤ (P ×ˢ (W \ P)).card := by
    refine card_le_card_of_injOn (fun e => if s e.1 % 2 = 0 then e else (e.2, e.1)) (fun e he => ?_) (fun e he e' he' h => ?_)
    · obtain ⟨a, b⟩ := e
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_Eo.1 (mem_coe.1 he)
      rw [mem_coe]
      by_cases h4 : s a % 2 = 0
      · simp only [h4, if_true]
        exact mem_product.2 ⟨by rw [hP]; exact mem_filter.2 ⟨h1, h4⟩, mem_sdiff.2 ⟨h2, fun h5 => by
          rw [hP] at h5; have h6 : s b % 2 = 0 := (mem_filter.1 h5).2; omega⟩⟩
      · simp only [h4, if_false]
        exact mem_product.2 ⟨by rw [hP]; exact mem_filter.2 ⟨h2, show s b % 2 = 0 by omega⟩, mem_sdiff.2 ⟨h1, fun h5 => by
          rw [hP] at h5; exact h4 (mem_filter.1 h5).2⟩⟩
    · obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := e'
      obtain ⟨-, h3⟩ := mem_Eo.1 (mem_coe.1 he); obtain ⟨-, h3'⟩ := mem_Eo.1 (mem_coe.1 he')
      by_cases h4 : s a % 2 = 0 <;> by_cases h4' : s a' % 2 = 0 <;>
        simp only [h4, h4', if_true, if_false, Prod.mk.injEq] at h ⊢
      · exact h
      · obtain ⟨rfl, rfl⟩ := h; omega
      · obtain ⟨rfl, rfl⟩ := h; omega
      · exact h.symm
  rw [card_product] at h1
  refine h1.trans (mul_le_N ?_)
  have := card_sdiff_add_card_eq_card hPW; omega

theorem touch_card_le (H : Finset (V × V)) (D : Finset V) : (touch H D).card ≤ ∑ u ∈ D, 2 * (nb H u).card := by
  have h : touch H D ⊆ D.biUnion fun u => (nb H u).image (fun w => (u, w)) ∪ (nb H u).image fun w => (w, u) := by
    rintro ⟨a, b⟩ e
    obtain ⟨e1, e2⟩ := mem_touch.1 e
    rcases e2 with e2 | e2
    · exact mem_biUnion.2 ⟨a, e2, mem_union_left _ (mem_image.2 ⟨b, mem_nb.2 (Or.inl e1), rfl⟩)⟩
    · exact mem_biUnion.2 ⟨b, e2, mem_union_right _ (mem_image.2 ⟨a, mem_nb.2 (Or.inr e1), rfl⟩)⟩
  refine (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun u _ => ?_))
  have h1 := card_union_le ((nb H u).image fun w => (u, w)) ((nb H u).image fun w => (w, u))
  have h2 := card_image_le (s := nb H u) (f := fun w => (u, w))
  have h3 := card_image_le (s := nb H u) (f := fun w => (w, u))
  omega

/-- `H` without the pairs `touch E I` lies in the edges touching `Wᶜ` and the rest of `E`. -/
theorem sdiff_sub {H E : Finset (V × V)} {W I : Finset V} (h : inn H W ⊆ E) :
    H \ touch E I ⊆ touch univ Wᶜ ∪ (E \ touch E I) := fun ⟨a, b⟩ e => by
  obtain ⟨e1, e2⟩ := mem_sdiff.1 e
  by_cases hab : a ∈ W ∧ b ∈ W
  · exact mem_union_right _ (mem_sdiff.2 ⟨h (mem_inn.2 ⟨e1, hab⟩), e2⟩)
  · refine mem_union_left _ (mem_touch.2 ⟨mem_univ _, ?_⟩)
    rw [mem_compl, mem_compl]; tauto

theorem K0_card (E : Finset (V × V)) (W I : Finset V) {k0 : ℕ} (hk : Wᶜ.card ≤ k0) :
    (touch univ Wᶜ ∪ (E \ touch E I)).card + (touch E I).card ≤ 2 * k0 * Fintype.card V + E.card := by
  have h1 := card_union_le (touch univ Wᶜ) (E \ touch E I)
  have h2 := card_touch_le univ Wᶜ
  have h3 := card_sdiff_add_card_eq_card (touch_sub E I)
  have h4 : 2 * Wᶜ.card * Fintype.card V ≤ 2 * k0 * Fintype.card V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
  omega

/-- **Low elements.** Diagrams whose edges inside `W` are odd pairs and in which `D ⊆ W` is touched by at most `M` of them. -/
theorem few_low {s : V → ℤ} {W D : Finset V} (hD : D ⊆ W) {k0 M : ℕ} (hk : Wᶜ.card ≤ k0) (𝓗 : Finset (Finset (V × V)))
    (h : ∀ H ∈ 𝓗, inn H W ⊆ Eo s W ∧ (touch H D).card ≤ M) :
    (𝓗.card : ℝ) ≤ (2 : ℝ) ^ (2 * (k0 : ℝ) * Fintype.card V + (Fintype.card V : ℝ) ^ 2 / 4 -
      9 / 40 * (Fintype.card V : ℝ) * D.card + 4 * M) := by
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e, e = (touch (Eo s W) D).card := ⟨_, rfl⟩
  have h1 := split_count (touch univ Wᶜ ∪ (Eo s W \ touch (Eo s W) D)) (touch (Eo s W) D) (fun _ => touch (Eo s W) D) M e2 𝓗
    fun H hH => ⟨sdiff_sub (h H hH).1, subset_rfl, (card_le_card fun ⟨a, b⟩ e => by
      obtain ⟨g1, g2⟩ := mem_inter.1 e
      exact mem_touch.2 ⟨g1, (mem_touch.1 g2).2⟩).trans (h H hH).2, he2.le⟩
  have h2 := K0_card (Eo s W) W D hk
  have h3 : (Eo s W \ touch (Eo s W) D).card ≤ (W \ D).card ^ 2 / 4 := by
    refine (card_le_card fun ⟨a, b⟩ e => ?_).trans (card_Eo s (W \ D))
    obtain ⟨g1, g2⟩ := mem_sdiff.1 e
    obtain ⟨⟨g3, g4⟩, g5⟩ := mem_Eo.1 g1
    exact mem_Eo.2 ⟨⟨mem_sdiff.2 ⟨g3, fun g => g2 (mem_touch.2 ⟨g1, Or.inl g⟩)⟩,
      mem_sdiff.2 ⟨g4, fun g => g2 (mem_touch.2 ⟨g1, Or.inr g⟩)⟩⟩, g5⟩
  have h4 := card_sdiff_add_card_eq_card (touch_sub (Eo s W) D)
  have h5 := card_Eo s W
  have h6 := card_sdiff_add_card_eq_card hD
  have h7 : W.card ≤ n := hn ▸ card_le_univ W
  rw [← hn] at h2 ⊢
  rw [← he2] at h2 h4
  obtain ⟨e1, he1⟩ : ∃ e, e = (Eo s W \ touch (Eo s W) D).card := ⟨_, rfl⟩
  rw [← he1] at h3 h4
  have r1 : (e1 : ℝ) ≤ ((n : ℝ) - D.card) ^ 2 / 4 := by
    have a1 : 4 * e1 ≤ (W \ D).card ^ 2 := by omega
    have a2 : 4 * (e1 : ℝ) ≤ ((W \ D).card : ℝ) ^ 2 := by exact_mod_cast a1
    have a3 : ((W \ D).card : ℝ) ≤ n - D.card := by
      have : (W \ D).card + D.card ≤ n := by omega
      have : ((W \ D).card : ℝ) + D.card ≤ n := by exact_mod_cast this
      linarith
    have a4 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (W \ D).card) a3 2
    linarith
  have r2 : (e1 : ℝ) + e2 ≤ (n : ℝ) ^ 2 / 4 := by
    have a1 : 4 * (e1 + e2) ≤ n ^ 2 := by have := Nat.pow_le_pow_left h7 2; omega
    have a2 : 4 * ((e1 : ℝ) + e2) ≤ (n : ℝ) ^ 2 := by exact_mod_cast a1
    linarith
  have r3 : (((touch univ Wᶜ ∪ (Eo s W \ touch (Eo s W) D)).card + e2 : ℕ) : ℝ) ≤ 2 * k0 * n + (e1 + e2) := by
    rw [← h4] at h2; exact_mod_cast h2
  have r4 : (D.card : ℝ) ≤ n := by exact_mod_cast (card_le_card hD).trans h7
  have r5 : (0 : ℝ) ≤ D.card := by positivity
  have h32 : (17 / 32 : ℝ) ≤ (2 : ℝ) ^ (-(9 / 10) : ℝ) := by
    have := mm seventeen half_neg.le (by norm_num)
    refine le_trans (by norm_num) (this.trans (le_of_eq (by norm_num)))
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by
    rw [show (2 : ℝ) ^ (4 : ℝ) = 2 ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast 2 4]; norm_num
  rw [← he2] at h1
  refine h1.trans ((mm (pw (E := 2 * (k0 : ℝ) * n + (e1 + e2)) (by norm_num) two_one.le (by rw [one_mul]; exact r3))
    (mm (pw (E := 4 * (M : ℝ)) (by norm_num) h16 le_rfl) (pw (E := -(9 / 10) * (e2 : ℝ)) (by norm_num) h32 le_rfl) (by positivity))
    (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
  nlinarith [mul_nonneg r5 (sub_nonneg.2 r4)]

end gen

/-- **S3. Many low elements.** -/
theorem low_many : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ (k0 : ℕ) (X : Finset (Fin n)), ∀ t ∈ Lev Xᶜ, ∀ D ⊆ Xᶜ,
    (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n → 1 / (2 * 10 ^ 15) * (n : ℝ) < D.card → ∀ Y : Finset (Fin n),
    ((univ.filter fun H => Adm (n / 100) k0 X D Y t H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2) := by
  refine ⟨1 / 10 ^ 17, by norm_num, Filter.Eventually.of_forall fun n k0 X t _ D hD hX hDc Y => ?_⟩
  have h1 := few_low (s := t) hD (k0 := X.card) (M := 2 * (n / 100) * D.card) (by rw [compl_compl])
    (univ.filter fun H => Adm (n / 100) k0 X D Y t H) fun H hH => by
      have hA := (mem_filter.1 hH).2
      refine ⟨fun ⟨a, b⟩ e => ?_, (touch_card_le H D).trans ?_⟩
      · obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
        exact mem_Eo.2 ⟨⟨e2, e3⟩, Or.inl (hA.std a b e1 (mem_compl.1 e2) (mem_compl.1 e3))⟩
      · refine (sum_le_card_nsmul D _ (2 * (n / 100)) fun u hu => Nat.mul_le_mul_left 2 (hA.low u hu).le).trans ?_
        rw [smul_eq_mul, mul_comm]
  refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [Fintype.card_fin]; push_cast
  have hd := (d_real n).2
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have a1 := mul_le_mul_of_nonneg_right hX hn0
  have a2 := mul_le_mul_of_nonneg_right hDc.le hn0
  have a3 := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) D.card)
  have a4 : (0 : ℝ) ≤ n * n := by positivity
  nlinarith

end
end QGCW
#print axioms QGCW.split_count
#print axioms QGCW.few_low
#print axioms QGCW.low_many
