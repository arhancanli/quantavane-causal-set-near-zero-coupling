import QGCRInside
import QGCDHole

/-! # Range |b| <= 3/25: frames with a minimal partition, cost rule without the factor 2, Lemma F0

`InsP x ι s e0`: Lemma "inside" with loss `x`, at most `ι n²` edges inside, parts `>= s n`. The missing pairs of the text are not needed:
`H ⊆ cross σ A ∪ I` with `|I| <= ι n²`, and the cost is counted in the whole `cross σ A` (`|cross| <= n²/4`). -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

def InsP (x ι s e0 : ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n), 54 * ((G.cliqueSet 3).ncard : ℝ) ≤ e0 * (n : ℝ) ^ 3 →
  (1 / 2 - 2 * x) * (n : ℝ) ^ 2 ≤ (adjP G).card → ∃ A : Finset (Fin n),
    (((adjP G).filter fun p => (p.1 ∈ A ↔ p.2 ∈ A)).card : ℝ) ≤ 2 * ι * (n : ℝ) ^ 2 ∧ s * (n : ℝ) ≤ A.card ∧ s * (n : ℝ) ≤ Aᶜ.card

theorem insP : InsP (653 / 10 ^ 6) (4 / 10 ^ 5) (4736 / 10 ^ 4) (1 / 10 ^ 16) := fun _ hn G h1 h2 => inside hn G h1 h2
theorem insP_small : InsP (97 / 10 ^ 7) (7 / 10 ^ 8) (62 / 125) (1 / 10 ^ 20) := fun _ hn G h1 h2 => inside_small hn G h1 h2

theorem frames_min {x ι s e0 e : ℝ} (hI : InsP x ι s e0) (he0 : 0 < e0) (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    ∃ (𝒮 : Finset (Equiv.Perm (Fin n) × Finset (Fin n) × Rel n)) (𝒳 : Finset (Rel n)),
      (𝒮.card : ℝ) ≤ (2 : ℝ) ^ (e * (n : ℝ) ^ 2) ∧
      (𝒳.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - x + e) * (n : ℝ) ^ 2) ∧
      (∀ q ∈ 𝒮, (q.2.2.card : ℝ) ≤ ι * (n : ℝ) ^ 2 ∧ s * (n : ℝ) ≤ q.2.1.card ∧ s * (n : ℝ) ≤ q.2.1ᶜ.card) ∧
      ∀ H ∈ diags n, H ∉ 𝒳 → ∃ q ∈ 𝒮, UpS q.1 H ∧ H ⊆ cross q.1 q.2.1 ∪ q.2.2 := by
  obtain ⟨e', he'⟩ : ∃ e', e' = min (e / 1000) (e0 / 54) := ⟨_, rfl⟩
  have e'0 : 0 < e' := by rw [he']; positivity
  have e'1 : e' ≤ e / 1000 := by rw [he']; exact min_le_left _ _
  have e'2 : 54 * e' ≤ e0 := by have : e' ≤ e0 / 54 := by { rw [he']; exact min_le_right _ _ }
                                linarith
  obtain ⟨n1, hcont⟩ := weak_container e' e'0
  filter_upwards [asymp 0 (e / 40) le_rfl (by positivity), eventually_ge_atTop 1,
    eventually_ge_atTop n1] with n hA hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hen : 0 ≤ e * (n : ℝ) ^ 2 := by positivity
  obtain ⟨𝒢, h𝒢c, h𝒢t, h𝒢⟩ := hcont n hn1
  choose! A hAst using hI n hn
  have hidx : ∀ I ⊆ (univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢, (I.card : ℝ) ≤ (2 : ℝ) ^ (e / 20 * (n : ℝ) ^ 2) := by
    intro I hI
    have h1 := card_mono_real hI
    rw [card_product, card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    push_cast at h1
    have h2 : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * (n : ℝ) + 10) := Real.one_le_rpow one_le_two (by linarith)
    rw [zero_mul, Real.rpow_zero, mul_one] at hA
    calc (I.card : ℝ) ≤ (n.factorial : ℝ) * 𝒢.card := h1
      _ ≤ (n : ℝ) ^ n * (2 : ℝ) ^ (e' * (n : ℝ) ^ 2) := mul_le_mul h2 h𝒢c (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ (e / 40 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (e' * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (by positivity) h3).trans hA) (by positivity)
      _ = (2 : ℝ) ^ (e / 40 * (n : ℝ) ^ 2 + e' * (n : ℝ) ^ 2) := (Real.rpow_add two_pos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [sq_nonneg (n : ℝ)])
  have htr : ∀ G ∈ 𝒢, 54 * ((G.cliqueSet 3).ncard : ℝ) ≤ e0 * (n : ℝ) ^ 3 := fun G hG => by
    have h1 := (h𝒢t G hG).le
    have h2 : 54 * e' * (n : ℝ) ^ 3 ≤ e0 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right e'2 (by positivity)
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
      have h4 : (2 : ℝ) * ((dirE q.1 q.2).card : ℝ) = (adjP q.2).card := by exact_mod_cast (card_dirE q.1 q.2 ∅).1
      have h5 := not_le.1 h2
      linarith
    · rw [← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · intro q hq
    obtain ⟨⟨σ, G⟩, h1, rfl⟩ := mem_image.1 hq
    obtain ⟨hG, hbig⟩ := mem_filter.1 (mem_product.1 h1).2
    obtain ⟨a1, a2, a3⟩ := hAst G (htr G hG) hbig
    have h2 : (2 : ℝ) * (((dirE σ G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)).card : ℝ) =
        ((adjP G).filter fun p => (p.1 ∈ A G ↔ p.2 ∈ A G)).card := by exact_mod_cast (card_dirE σ G (A G)).2
    exact ⟨by dsimp only; linarith, a2, a3⟩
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

/-- **Cost rule** (paper, Lemma "cost"): the loss is `ι` instead of `x + e`. -/
theorem cost_min {x ι s e0 e c : ℝ} (hI : InsP x ι s e0) (he0 : 0 < e0) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Equiv.Perm (Fin n) → Finset (Fin n) → Finset (Rel n),
      (∀ σ A, s * n ≤ A.card → s * n ≤ Aᶜ.card → ((Q σ A).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2)) →
      (((diags n).filter fun H => ¬ ∃ σ A, UpS σ H ∧ s * n ≤ A.card ∧ s * n ≤ Aᶜ.card ∧ H ∩ cross σ A ∉ Q σ A).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 4 - x + e) * (n : ℝ) ^ 2) + (2 : ℝ) ^ ((1 / 4 + ι + e - c) * (n : ℝ) ^ 2) := by
  filter_upwards [frames_min hI he0 he] with n ⟨𝒮, 𝒳, h1, h2, h3, h4⟩ Q hQ
  have hsub : ((diags n).filter fun H => ¬ ∃ σ A, UpS σ H ∧ s * n ≤ A.card ∧ s * n ≤ Aᶜ.card ∧ H ∩ cross σ A ∉ Q σ A) ⊆
      𝒳 ∪ 𝒮.biUnion fun q => (Q q.1 q.2.1 ×ˢ q.2.2.powerset).image fun p => p.1 ∪ p.2 := by
    intro H hH
    obtain ⟨a1, a2⟩ := mem_filter.1 hH
    by_cases hX : H ∈ 𝒳
    · exact mem_union_left _ hX
    · obtain ⟨q, hq, a3, a4⟩ := h4 H a1 hX
      have a5 : H ∩ cross q.1 q.2.1 ∈ Q q.1 q.2.1 := by
        by_contra k
        exact a2 ⟨q.1, q.2.1, a3, (h3 q hq).2.1, (h3 q hq).2.2, k⟩
      refine mem_union_right _ (mem_biUnion.2 ⟨q, hq, mem_image.2 ⟨(H ∩ cross q.1 q.2.1, H \ cross q.1 q.2.1),
        mem_product.2 ⟨a5, mem_powerset.2 fun p hp => ?_⟩, ?_⟩⟩)
      · obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hp
        exact (mem_union.1 (a4 b1)).resolve_left b2
      · ext p; simp only [mem_union, mem_inter, Finset.mem_sdiff]; tauto
  refine (card_le_add hsub).trans (add_le_add h2 ?_)
  refine (union_card (K := (2 : ℝ) ^ (e * (n : ℝ) ^ 2))
    (M := (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2) * (2 : ℝ) ^ (ι * (n : ℝ) ^ 2)) _ _ h1 (by positivity) fun q hq => ?_).trans ?_
  · refine (Nat.cast_le.2 card_image_le).trans ?_
    rw [card_product, card_powerset]
    push_cast
    refine mul_le_mul (hQ _ _ (h3 q hq).2.1 (h3 q hq).2.2) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (h3 q hq).1
  · rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (le_of_eq (by ring))

/-- The cost rule with one number `f` for "few". -/
theorem cost_few {x ι s e0 e c f : ℝ} (hI : InsP x ι s e0) (he0 : 0 < e0) (he : 0 < e) (h1 : f + 2 * e ≤ x) (h2 : f + ι + 2 * e ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Equiv.Perm (Fin n) → Finset (Fin n) → Finset (Rel n),
      (∀ σ A, s * n ≤ A.card → s * n ≤ Aᶜ.card → ((Q σ A).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2)) →
      (((diags n).filter fun H => ¬ ∃ σ A, UpS σ H ∧ s * n ≤ A.card ∧ s * n ≤ Aᶜ.card ∧ H ∩ cross σ A ∉ Q σ A).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 4 - f) * (n : ℝ) ^ 2) := by
  filter_upwards [cost_min (c := c) hI he0 he, ev_quad e 1 he] with n h hn Q hQ
  have h3 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  refine (h Q hQ).trans ?_
  have g : ∀ a : ℝ, a ≤ 1 / 4 - f - e → (2 : ℝ) ^ (a * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - f - e) * (n : ℝ) ^ 2) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right ha h3)
  have g1 := g (1 / 4 - x + e) (by linarith)
  have g2 := g (1 / 4 + ι + e - c) (by linarith)
  calc _ ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 / 4 - f - e) * (n : ℝ) ^ 2) := by rw [Real.rpow_one]; linarith
    _ = (2 : ℝ) ^ (1 + (1 / 4 - f - e) * (n : ℝ) ^ 2) := (Real.rpow_add two_pos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- Numbers for `|b| <= 3/25`: a cost of `6.905e-4 n²` is enough, "few" is `2^((1/4 - 6.5e-4) n²)`; `L/4 <= 6.4961e-4`. -/
theorem few_cost12 : ∀ᶠ n : ℕ in atTop, ∀ Q : Equiv.Perm (Fin n) → Finset (Fin n) → Finset (Rel n),
    (∀ σ A, 4736 / 10 ^ 4 * (n : ℝ) ≤ A.card → 4736 / 10 ^ 4 * (n : ℝ) ≤ Aᶜ.card →
      ((Q σ A).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 6905 / 10 ^ 7) * (n : ℝ) ^ 2)) →
    (((diags n).filter fun H => ¬ ∃ σ A, UpS σ H ∧ 4736 / 10 ^ 4 * (n : ℝ) ≤ A.card ∧ 4736 / 10 ^ 4 * (n : ℝ) ≤ Aᶜ.card ∧
      H ∩ cross σ A ∉ Q σ A).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) :=
  cost_few (e := 1 / 10 ^ 7) insP (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Numbers for the range `|b| <= 7/500`: the cost `0.999e-5` of `QGCD.few_cost`, but "few" is `2^((1/4 - 9.6e-6) n²)` instead of `4.65e-6`. -/
theorem few_cost_small : ∀ᶠ n : ℕ in atTop, ∀ Q : Equiv.Perm (Fin n) → Finset (Fin n) → Finset (Rel n),
    (∀ σ A, 62 / 125 * (n : ℝ) ≤ A.card → 62 / 125 * (n : ℝ) ≤ Aᶜ.card →
      ((Q σ A).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 999 / 10 ^ 8) * (n : ℝ) ^ 2)) →
    (((diags n).filter fun H => ¬ ∃ σ A, UpS σ H ∧ 62 / 125 * (n : ℝ) ≤ A.card ∧ 62 / 125 * (n : ℝ) ≤ Aᶜ.card ∧
      H ∩ cross σ A ∉ Q σ A).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 960 / 10 ^ 8) * (n : ℝ) ^ 2) :=
  cost_few (e := 1 / 10 ^ 8) insP_small (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Lemma F0** for `|b| <= 3/25`: all but few diagrams have parts of at least `0.4736 n` elements without a hole of area `6.91e-4 n²`. -/
theorem hole_few12 : ∀ᶠ n : ℕ in atTop, (((diags n).filter fun H => ¬ ∃ A : Finset (Fin n), 4736 / 10 ^ 4 * (n : ℝ) ≤ A.card ∧
    4736 / 10 ^ 4 * (n : ℝ) ≤ Aᶜ.card ∧ NoHole H A (691 / 10 ^ 6 * (n : ℝ) ^ 2)).card : ℝ) ≤
      (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [few_cost12, ev_quad (5 / 10 ^ 7) 1 (by norm_num)] with n h hn
  refine (Nat.cast_le.2 (card_le_card fun H hH => ?_)).trans (h (fun σ A => HoleQ σ A (691 / 10 ^ 6 * (n : ℝ) ^ 2)) fun σ A _ _ =>
    (hole_count σ A _).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
  obtain ⟨h1, h2⟩ := mem_filter.1 hH
  refine mem_filter.2 ⟨h1, fun ⟨σ, A, _, h4, h5, h6⟩ => h2 ⟨A, h4, h5, ?_⟩⟩
  by_contra k
  exact h6 (mem_filter.2 ⟨mem_powerset.2 inter_subset_right, fun k' => k (k'.mono inter_subset_left)⟩)

end
end QGCR
#print axioms QGCR.few_cost_small
#print axioms QGCR.hole_few12
