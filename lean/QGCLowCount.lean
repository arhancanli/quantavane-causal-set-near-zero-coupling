import QGCFStructU
import QGCLowMain

/-! # The number of partial orders is `2 ^ (n²/4 + o(n²))` (Kleitman--Rothschild, upper bound)

From the weak containers for triangle-free graphs of part 1: an order is determined by its links, the link graph is
triangle-free, and a graph with few triangles has at most `n²/4 + o(n²)` edges. -/

namespace QGCLow
open Finset QGCF Filter
open scoped Classical Topology
noncomputable section

variable {n : ℕ}

theorem two_dirE_le (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    2 * (dirE σ G).card ≤ (adjP G).card := by
  have h1 : Disjoint (dirE σ G) ((dirE σ G).image Prod.swap) := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h h'
    obtain ⟨⟨u, v⟩, h2, e⟩ := mem_image.1 h'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have h3 := (mem_dirE.1 h).2
    have h4 := (mem_dirE.1 h2).2
    simp only at e1 e2
    rw [e1, e2] at h4
    exact lt_asymm h3 h4
  have h2 : dirE σ G ∪ (dirE σ G).image Prod.swap ⊆ adjP G := by
    refine union_subset (filter_subset _ _) ?_
    intro p hp
    obtain ⟨⟨u, v⟩, h2, rfl⟩ := mem_image.1 hp
    exact mem_filter.2 ⟨mem_univ _, (mem_dirE.1 h2).1.symm⟩
  have h3 := card_le_card h2
  rw [card_union_of_disjoint h1, card_image_of_injective _ Prod.swap_injective] at h3
  omega

theorem dirE_le (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    ((dirE σ G).card : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 27 * ((G.cliqueSet 3).ncard : ℝ) / n := by
  obtain ⟨A, hA⟩ := stability hn G
  have h1 : (0 : ℝ) ≤ (((adjP G).filter fun p => (p.1 ∈ A ↔ p.2 ∈ A)).card : ℝ) := Nat.cast_nonneg _
  have h2 : (2 : ℝ) * ((dirE σ G).card : ℝ) ≤ ((adjP G).card : ℝ) := by
    exact_mod_cast two_dirE_le σ G
  have h3 : 54 * ((G.cliqueSet 3).ncard : ℝ) / n = 2 * (27 * ((G.cliqueSet 3).ncard : ℝ) / n) := by ring
  linarith

theorem links_sub {r : Rel n} {σ : Equiv.Perm (Fin n)} (hr : IsOrd r) (hσ : LinExt σ r)
    {G : SimpleGraph (Fin n)} (hG : linkGraph r ≤ G) : links r ⊆ dirE σ G := by
  rintro ⟨a, b⟩ hab
  have h1 := (mem_links.1 hab).1
  refine mem_dirE.2 ⟨hG ?_, hσ a b h1⟩
  rw [linkGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl hab⟩
  rw [h] at h1; exact hr.1 _ h1

/-- `|Ω_n| ≤ 2 ^ ((1/4 + ε) n²)` for large `n`. -/
theorem card_orders_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((orders n).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 + ε) * (n : ℝ) ^ 2) := by
  obtain ⟨n1, hcont⟩ := weak_container (ε / 40) (by positivity)
  filter_upwards [asymp 0 (ε / 40) le_rfl (by positivity), eventually_ge_atTop 1,
    eventually_ge_atTop n1] with n hA hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨𝒢, h𝒢c, h𝒢t, h𝒢⟩ := hcont n hn1
  -- every order has its links in one of the sets `dirE σ G`
  have hsub : orders n ⊆ ((univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢).biUnion fun q =>
      (orders n).filter fun r => links r ⊆ dirE q.1 q.2 := by
    intro r hr
    have hr' := mem_orders.1 hr
    obtain ⟨σ, hσ⟩ := exists_linExt hr'
    obtain ⟨G, hG, hle⟩ := h𝒢 _ (linkGraph_free hr')
    exact mem_biUnion.2 ⟨(σ, G), mem_product.2 ⟨mem_univ _, hG⟩,
      mem_filter.2 ⟨hr, links_sub hr' hσ hle⟩⟩
  have hone : ∀ q ∈ (univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢,
      (((orders n).filter fun r => links r ⊆ dirE q.1 q.2).card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 4 + 27 * (ε / 40)) * (n : ℝ) ^ 2) := by
    intro q hq
    have hG := (mem_product.1 hq).2
    have h1 : ((orders n).filter fun r => links r ⊆ dirE q.1 q.2).card ≤
        (dirE q.1 q.2).powerset.card := by
      refine card_le_card_of_injOn links (fun r hr => ?_) fun r hr r' hr' e => ?_
      · exact mem_coe.2 (mem_powerset.2 (mem_filter.1 (mem_coe.1 hr)).2)
      · exact links_inj (mem_orders.1 (mem_filter.1 (mem_coe.1 hr)).1)
          (mem_orders.1 (mem_filter.1 (mem_coe.1 hr')).1) e
    rw [card_powerset] at h1
    have h2 := dirE_le hn q.1 q.2
    have h3 : 27 * ((q.2.cliqueSet 3).ncard : ℝ) / n ≤ 27 * (ε / 40) * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hn0]
      have := (h𝒢t _ hG).le
      calc 27 * ((q.2.cliqueSet 3).ncard : ℝ) ≤ 27 * (ε / 40 * (n : ℝ) ^ 3) := by linarith
        _ = _ := by ring
    calc (((orders n).filter fun r => links r ⊆ dirE q.1 q.2).card : ℝ)
        ≤ ((2 ^ (dirE q.1 q.2).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2 : ℝ) ^ ((dirE q.1 q.2).card : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h2 : ((n.factorial : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * (n : ℝ) + 10) := Real.one_le_rpow one_le_two (by linarith)
  rw [zero_mul, Real.rpow_zero, mul_one] at hA
  have h4 : ((n.factorial : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ε / 40 * (n : ℝ) ^ 2) :=
    h2.trans ((le_mul_of_one_le_left (by positivity) h3).trans hA)
  calc ((orders n).card : ℝ)
      ≤ ((∑ q ∈ (univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢,
          ((orders n).filter fun r => links r ⊆ dirE q.1 q.2).card : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = ∑ q ∈ (univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢,
          (((orders n).filter fun r => links r ⊆ dirE q.1 q.2).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _q ∈ (univ : Finset (Equiv.Perm (Fin n))) ×ˢ 𝒢,
          (2 : ℝ) ^ ((1 / 4 + 27 * (ε / 40)) * (n : ℝ) ^ 2) := sum_le_sum hone
    _ = ((n.factorial : ℕ) : ℝ) * (𝒢.card : ℝ) *
          (2 : ℝ) ^ ((1 / 4 + 27 * (ε / 40)) * (n : ℝ) ^ 2) := by
        rw [sum_const, nsmul_eq_mul, card_product, card_univ, Fintype.card_perm, Fintype.card_fin]
        push_cast; ring
    _ ≤ (2 : ℝ) ^ (ε / 40 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (ε / 40 * (n : ℝ) ^ 2) *
          (2 : ℝ) ^ ((1 / 4 + 27 * (ε / 40)) * (n : ℝ) ^ 2) := by gcongr
    _ = (2 : ℝ) ^ ((1 / 4 + 29 * (ε / 40)) * (n : ℝ) ^ 2) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
        linarith

theorem inv_sq_lim : Tendsto (fun n : ℕ => 1 / (4 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop four_pos
  refine h.inv_tendsto_atTop.congr fun n => ?_
  show (4 * (n : ℝ) ^ 2)⁻¹ = 1 / (4 * (n : ℝ) ^ 2)
  rw [one_div]

/-- Families `Ω n` of labelled orders for which the theorems below hold; `W n` is the factor of `Dom`. The three
cases of the text are `good_orders`, `good_nats` and (file `QGCLowIso`) `good_iso`. -/
structure Good (Ω : ∀ n, Finset (Rel n)) (W : ℕ → ℝ) : Prop where
  ne : ∀ n, (Ω n).Nonempty
  sub : ∀ n, Ω n ⊆ orders n
  pos : ∀ n, 0 < W n
  dom : ∀ n, Dom (W n) (Ω n)
  lim : Tendsto (fun n => Real.logb 2 (W n) / (n : ℝ) ^ 2) atTop (𝓝 0)

theorem good_of_bip {Ω : ∀ n, Finset (Rel n)} (h1 : ∀ n, bip n ⊆ Ω n) (h2 : ∀ n, Ω n ⊆ orders n) :
    Good Ω fun _ => 1 where
  ne n := ⟨∅, h1 n (empty_bip n)⟩
  sub := h2
  pos _ := one_pos
  dom n := dom_one (h1 n)
  lim := by simp

/-- All labelled partial orders. -/
theorem good_orders : Good orders fun _ => 1 := good_of_bip bip_orders fun _ => Subset.refl _
/-- The naturally labelled ones. -/
theorem good_nats : Good nats fun _ => 1 := good_of_bip bip_nats fun _ => filter_subset _ _

/-- `κ'_n + log₂ W_n / n² → 0`. -/
theorem kap'_lim {Ω : ∀ n, Finset (Rel n)} {W : ℕ → ℝ} (hG : Good Ω W) :
    Tendsto (fun n => kap' (Ω n) + Real.logb 2 (W n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := kap_ge hn (hG.ne n) (hG.pos n) (hG.dom n)
    unfold kap'; linarith
  · intro a ha
    have ha3 : 0 < a / 3 := by positivity
    filter_upwards [card_orders_le ha3, inv_sq_lim.eventually_lt_const ha3,
      hG.lim.eventually_lt_const ha3, eventually_ge_atTop 1] with n h3 h4 h9 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h5 : (1 : ℝ) ≤ ((Ω n).card : ℝ) := by exact_mod_cast card_pos.2 (hG.ne n)
    have h6 : ((Ω n).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 + a / 3) * (n : ℝ) ^ 2) :=
      (by exact_mod_cast card_le_card (hG.sub n) : ((Ω n).card : ℝ) ≤ (orders n).card).trans h3
    have h7 := (Real.logb_le_iff_le_rpow one_lt_two (by linarith : (0 : ℝ) < ((Ω n).card : ℝ))).2 h6
    have h8 : kap (Ω n) ≤ 1 / 4 + a / 3 := by
      unfold kap; rw [div_le_iff₀ (by positivity)]; exact h7
    unfold kap'; linarith

/-- `κ_n → 1/4`. -/
theorem kap_lim {Ω : ∀ n, Finset (Rel n)} {W : ℕ → ℝ} (hG : Good Ω W) :
    Tendsto (fun n => kap (Ω n)) atTop (𝓝 (1 / 4)) := by
  have h := (((kap'_lim hG).sub hG.lim).add_const (1 / 4)).sub inv_sq_lim
  rw [sub_zero, sub_zero, zero_add] at h
  refine h.congr fun n => ?_
  unfold kap'; ring

/-- The Kleitman--Rothschild count to leading order: `log₂ |Ω_n| / n² → 1/4`. -/
theorem kap_orders_lim : Tendsto (fun n => kap (orders n)) atTop (𝓝 (1 / 4)) := kap_lim good_orders

/-- Mantel for the links: `N_0 ≤ ⌊n²/4⌋`. -/
theorem links_card_le {r : Rel n} (hr : IsOrd r) : (links r).card ≤ n ^ 2 / 4 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : links r = ∅ := eq_empty_of_isEmpty _
    rw [this]; simp
  · obtain ⟨σ, hσ⟩ := exists_linExt hr
    have h1 := dirE_le hn σ (linkGraph r)
    have h2 : (linkGraph r).cliqueSet 3 = ∅ := by
      ext s; simp only [SimpleGraph.mem_cliqueSet_iff, Set.mem_empty_iff_false, iff_false]
      exact linkGraph_free hr s
    rw [h2, Set.ncard_empty, Nat.cast_zero, mul_zero, zero_div, add_zero] at h1
    have h3 : ((links r).card : ℝ) ≤ ((dirE σ (linkGraph r)).card : ℝ) := by
      exact_mod_cast card_le_card (links_sub hr hσ le_rfl)
    have h4 : (4 : ℝ) * ((links r).card : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
    have h5 : 4 * (links r).card ≤ n ^ 2 := by exact_mod_cast h4
    omega

end

end QGCLow
#print axioms QGCLow.card_orders_le
#print axioms QGCLow.kap_orders_lim
#print axioms QGCLow.links_card_le
