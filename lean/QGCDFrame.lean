import QGCWCubes
import QGCFStructU

/-! # Range |b| <= 1/100, step 1: frames and the cost rule

A *frame* is a triple `(σ, A, I)`: `σ` a linear order, `A` a side, `I` a small set of pairs inside the sides.
Every diagram `H` outside a small set goes up along `σ` and is contained in `cross σ A ∪ I`. In place of the pairs of
`A × Aᶜ` that are missing in the container (text, section 3) the whole `cross σ A` is used; the loss is the same. -/

namespace QGCD
open Finset Filter QGCF QGCW
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- `H` goes up along `σ`. -/
def UpS (σ : Equiv.Perm (Fin n)) (H : Rel n) : Prop := ∀ a b, (a, b) ∈ H → σ a < σ b

/-- Size of a union. -/
theorem union_card {ι β : Type*} [DecidableEq β] {K M : ℝ} (I : Finset ι) (F : ι → Finset β) (hI : (I.card : ℝ) ≤ K)
    (hM : 0 ≤ M) (hF : ∀ i ∈ I, ((F i).card : ℝ) ≤ M) : ((I.biUnion F).card : ℝ) ≤ K * M := by
  calc ((I.biUnion F).card : ℝ) ≤ ((∑ q ∈ I, (F q).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ = ∑ q ∈ I, ((F q).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _q ∈ I, M := sum_le_sum hF
    _ = I.card * M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ K * M := mul_le_mul_of_nonneg_right hI hM

theorem frames {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    ∃ (𝒮 : Finset (Equiv.Perm (Fin n) × Finset (Fin n) × Rel n)) (𝒳 : Finset (Rel n)),
      (𝒮.card : ℝ) ≤ (2 : ℝ) ^ (e * (n : ℝ) ^ 2) ∧
      (𝒳.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - x + e) * (n : ℝ) ^ 2) ∧
      (∀ q ∈ 𝒮, (q.2.2.card : ℝ) ≤ (x + e) * (n : ℝ) ^ 2 ∧
        (((q.2.1ᶜ).card : ℝ) - q.2.1.card) ^ 2 ≤ (8 * x + 8 * e) * (n : ℝ) ^ 2) ∧
      ∀ H ∈ diags n, H ∉ 𝒳 → ∃ q ∈ 𝒮, UpS q.1 H ∧ H ⊆ cross q.1 q.2.1 ∪ q.2.2 := by
  obtain ⟨n1, hcont⟩ := weak_container (e / 1000) (by positivity)
  filter_upwards [asymp 0 (e / 40) le_rfl (by positivity), eventually_ge_atTop 1,
    eventually_ge_atTop n1] with n hA hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hen : 0 ≤ e * (n : ℝ) ^ 2 := by positivity
  have hxn : 0 ≤ x * (n : ℝ) ^ 2 := by positivity
  obtain ⟨𝒢, h𝒢c, h𝒢t, h𝒢⟩ := hcont n hn1
  choose A hAst using fun G : SimpleGraph (Fin n) => stability hn G
  have hidx : ∀ I ⊆ (univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢,
      (I.card : ℝ) ≤ (2 : ℝ) ^ (e / 20 * (n : ℝ) ^ 2) := by
    intro I hI
    have h1 := card_mono_real hI
    rw [card_product, card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    push_cast at h1
    have h2 : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * (n : ℝ) + 10) := Real.one_le_rpow one_le_two (by linarith)
    rw [zero_mul, Real.rpow_zero, mul_one] at hA
    calc (I.card : ℝ) ≤ (n.factorial : ℝ) * 𝒢.card := h1
      _ ≤ (n : ℝ) ^ n * (2 : ℝ) ^ (e / 1000 * (n : ℝ) ^ 2) :=
          mul_le_mul h2 h𝒢c (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ (e / 40 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (e / 1000 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (by positivity) h3).trans hA) (by positivity)
      _ = (2 : ℝ) ^ (e / 40 * (n : ℝ) ^ 2 + e / 1000 * (n : ℝ) ^ 2) := (Real.rpow_add two_pos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hinner : ∀ (σ : Equiv.Perm (Fin n)), ∀ G ∈ 𝒢,
      2 * (((dirE σ G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)).card : ℝ) ≤
        (n : ℝ) ^ 2 / 2 - (adjP G).card + 54 / 1000 * (e * (n : ℝ) ^ 2) := by
    intro σ G hG
    have h1 := hAst G
    have h2 : (2 : ℝ) * (((dirE σ G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)).card : ℝ) =
        ((adjP G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)).card := by
      exact_mod_cast (card_dirE σ G (A G)).2
    have h3 : 54 * ((G.cliqueSet 3).ncard : ℝ) / n ≤ 54 / 1000 * (e * (n : ℝ) ^ 2) := by
      rw [div_le_iff₀ hn0]
      have := (h𝒢t G hG).le
      nlinarith
    linarith
  refine ⟨((univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢.filter fun G =>
      (1 / 2 - 2 * x) * (n : ℝ) ^ 2 ≤ (adjP G).card).image fun q =>
        (q.1, A q.2, (dirE q.1 q.2).filter fun p => (p.1 ∈ A q.2 ↔ p.2 ∈ A q.2)),
    ((univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢.filter fun G =>
      ¬(1 / 2 - 2 * x) * (n : ℝ) ^ 2 ≤ (adjP G).card).biUnion fun q => (dirE q.1 q.2).powerset, ?_, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.2 card_image_le).trans ((hidx _ (product_subset_product le_rfl (filter_subset _ _))).trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · refine (union_card (K := (2 : ℝ) ^ (e / 20 * (n : ℝ) ^ 2)) (M := (2 : ℝ) ^ ((1 / 4 - x) * (n : ℝ) ^ 2)) _ _
      (hidx _ (product_subset_product le_rfl (filter_subset _ _))) (by positivity) fun q hq => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_product.1 hq).2
      rw [card_powerset]
      push_cast
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h4 : (2 : ℝ) * ((dirE q.1 q.2).card : ℝ) = (adjP q.2).card := by
        exact_mod_cast (card_dirE q.1 q.2 ∅).1
      have h5 := not_le.1 h2
      linarith
    · rw [← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · intro q hq
    obtain ⟨⟨σ, G⟩, h1, rfl⟩ := mem_image.1 hq
    obtain ⟨hG, hbig⟩ := mem_filter.1 (mem_product.1 h1).2
    have h3 := hinner σ G hG
    have h4 : (2 : ℝ) * ((dirE σ G).card : ℝ) = (adjP G).card := by
      exact_mod_cast (card_dirE σ G ∅).1
    have h5 : (dirE σ G) ⊆ ((dirE σ G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)) ∪ cross σ (A G) := by
      rintro ⟨a, b⟩ hp
      by_cases hs : (a ∈ A G ↔ b ∈ A G)
      · exact mem_union_left _ (mem_filter.2 ⟨hp, hs⟩)
      · exact mem_union_right _ (mem_cross.2 ⟨(mem_dirE.1 hp).2, hs⟩)
    have h6 := card_le_add h5
    have h7 := card_cross_le σ (A G)
    have h8 := card_side (A G)
    dsimp only at hbig ⊢
    refine ⟨by linarith, ?_⟩
    have e1 : (((A G)ᶜ.card : ℝ) - (A G).card) ^ 2 = (n : ℝ) ^ 2 - 4 * (((A G).card : ℝ) * (A G)ᶜ.card) := by
      rw [← h8]; ring
    rw [e1]
    linarith
  · intro H hH hX
    have hd := mem_diags.1 hH
    have ho := isOrd_cl hd
    obtain ⟨σ, hσ⟩ := exists_linExt ho
    obtain ⟨G, hG, hle⟩ := h𝒢 (linkGraph (cl H)) (linkGraph_free ho)
    have hs := links_sub_dirE ho hσ hle
    rw [links_cl hd] at hs
    have hbig : (1 / 2 - 2 * x) * (n : ℝ) ^ 2 ≤ (adjP G).card := by
      by_contra k
      exact hX (mem_biUnion.2 ⟨(σ, G), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨hG, k⟩⟩, mem_powerset.2 hs⟩)
    refine ⟨_, mem_image.2 ⟨(σ, G), mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨hG, hbig⟩⟩, rfl⟩,
      fun a b h => (mem_dirE.1 (hs h)).2, ?_⟩
    rintro ⟨a, b⟩ h
    have hp := hs h
    by_cases h1 : (a ∈ A G ↔ b ∈ A G)
    · exact mem_union_right _ (mem_filter.2 ⟨hp, h1⟩)
    · exact mem_union_left _ (mem_cross.2 ⟨(mem_dirE.1 hp).2, h1⟩)

/-- **Cost rule.** If for every frame the forbidden sets `Q σ A` of crossing pairs number at most `2^((1/4 - c) n²)`, then all
but few diagrams have a frame whose crossing part is not forbidden. -/
theorem cost_rule {x e c s : ℝ} (hx : 0 ≤ x) (he : 0 < e) (hs : s ≤ 1 / 2) (hs2 : 8 * x + 8 * e ≤ (1 - 2 * s) ^ 2) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Equiv.Perm (Fin n) → Finset (Fin n) → Finset (Rel n),
      (∀ σ A, s * n ≤ A.card → s * n ≤ Aᶜ.card → ((Q σ A).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2)) →
      (((diags n).filter fun H => ¬ ∃ σ A, UpS σ H ∧ s * n ≤ A.card ∧ s * n ≤ Aᶜ.card ∧ H ∩ cross σ A ∉ Q σ A).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 4 - x + e) * (n : ℝ) ^ 2) + (2 : ℝ) ^ ((1 / 4 + x + 2 * e - c) * (n : ℝ) ^ 2) := by
  filter_upwards [frames hx he] with n ⟨𝒮, 𝒳, h1, h2, h3, h4⟩ Q hQ
  have hsz : ∀ q ∈ 𝒮, s * n ≤ q.2.1.card ∧ s * n ≤ (q.2.1ᶜ).card := by
    intro q hq
    have a1 := (h3 q hq).2
    have a2 := card_side q.2.1
    have a3 : (((q.2.1ᶜ).card : ℝ) - q.2.1.card) ^ 2 ≤ ((1 - 2 * s) * n) ^ 2 := by
      rw [mul_pow]; exact a1.trans (mul_le_mul_of_nonneg_right hs2 (by positivity))
    have a4 := abs_le.1 (abs_le_of_sq_le_sq a3 (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
    constructor <;> linarith [a4.1, a4.2]
  have hsub : ((diags n).filter fun H => ¬ ∃ σ A, UpS σ H ∧ s * n ≤ A.card ∧ s * n ≤ Aᶜ.card ∧ H ∩ cross σ A ∉ Q σ A) ⊆
      𝒳 ∪ 𝒮.biUnion fun q => (Q q.1 q.2.1 ×ˢ q.2.2.powerset).image fun p => p.1 ∪ p.2 := by
    intro H hH
    obtain ⟨a1, a2⟩ := mem_filter.1 hH
    by_cases hX : H ∈ 𝒳
    · exact mem_union_left _ hX
    · obtain ⟨q, hq, a3, a4⟩ := h4 H a1 hX
      have a5 : H ∩ cross q.1 q.2.1 ∈ Q q.1 q.2.1 := by
        by_contra k
        exact a2 ⟨q.1, q.2.1, a3, (hsz q hq).1, (hsz q hq).2, k⟩
      refine mem_union_right _ (mem_biUnion.2 ⟨q, hq, mem_image.2 ⟨(H ∩ cross q.1 q.2.1, H \ cross q.1 q.2.1),
        mem_product.2 ⟨a5, mem_powerset.2 fun p hp => ?_⟩, ?_⟩⟩)
      · obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hp
        exact (mem_union.1 (a4 b1)).resolve_left b2
      · ext p; simp only [mem_union, mem_inter, Finset.mem_sdiff]; tauto
  refine (card_le_add hsub).trans (add_le_add h2 ?_)
  refine (union_card (K := (2 : ℝ) ^ (e * (n : ℝ) ^ 2))
    (M := (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2) * (2 : ℝ) ^ ((x + e) * (n : ℝ) ^ 2)) _ _ h1 (by positivity) fun q hq => ?_).trans ?_
  · refine (Nat.cast_le.2 card_image_le).trans ?_
    rw [card_product, card_powerset]
    push_cast
    refine mul_le_mul (hQ _ _ (hsz q hq).1 (hsz q hq).2) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (h3 q hq).1
  · rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_of_eq (by ring))

/-- The cost rule with the numbers used for `|b| <= 1/100`: a cost of `0.999e-5 n²` is enough, "few" is `2^((1/4 - 4.65e-6) n²)`. -/
theorem few_cost : ∀ᶠ n : ℕ in atTop, ∀ Q : Equiv.Perm (Fin n) → Finset (Fin n) → Finset (Rel n),
    (∀ σ A, 62 / 125 * (n : ℝ) ≤ A.card → 62 / 125 * (n : ℝ) ≤ Aᶜ.card →
      ((Q σ A).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 999 / 10 ^ 8) * (n : ℝ) ^ 2)) →
    (((diags n).filter fun H => ¬ ∃ σ A, UpS σ H ∧ 62 / 125 * (n : ℝ) ≤ A.card ∧ 62 / 125 * (n : ℝ) ≤ Aᶜ.card ∧
      H ∩ cross σ A ∉ Q σ A).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  filter_upwards [cost_rule (x := 47 / 10 ^ 7) (e := 1 / 10 ^ 8) (c := 999 / 10 ^ 8) (s := 62 / 125) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), ev_quad (1 / 10 ^ 8) 1 (by norm_num)] with n h hn Q hQ
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  refine (h Q hQ).trans ?_
  have e1 : (2 : ℝ) ^ ((1 / 4 + 47 / 10 ^ 7 + 2 * (1 / 10 ^ 8) - 999 / 10 ^ 8) * (n : ℝ) ^ 2) ≤
      (2 : ℝ) ^ ((1 / 4 - 47 / 10 ^ 7 + 1 / 10 ^ 8) * (n : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (by norm_num) h2)
  calc _ ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 / 4 - 47 / 10 ^ 7 + 1 / 10 ^ 8) * (n : ℝ) ^ 2) := by
        rw [Real.rpow_one]; linarith
    _ = (2 : ℝ) ^ (1 + (1 / 4 - 47 / 10 ^ 7 + 1 / 10 ^ 8) * (n : ℝ) ^ 2) := (Real.rpow_add two_pos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

end
end QGCD
#print axioms QGCD.few_cost
