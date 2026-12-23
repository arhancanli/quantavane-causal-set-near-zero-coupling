import QGCWsCount

/-! # Step S4, first part: the reason why an element of `X` is exceptional, for cores of `H` itself -/

namespace QGCW
open Finset Relation
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem core_J {d k0 : ℕ} {H : Finset (V × V)} {s : V → ℤ} {W : Finset V} : Core d k0 H s W ↔ JCore d k0 univ H s W :=
  ⟨fun h => ⟨h.size, h.lev, fun u hu _ => h.deg u hu, h.lay⟩, fun h => ⟨h.size, h.lev, fun u hu => h.deg u hu (mem_univ _), h.lay⟩⟩

set_option maxHeartbeats 1000000 in
/-- `s, W`: any core of `H`. Every `x ∈ X ∩ W` has few neighbours, or it is not joined to at least `d - 2 k0` elements `w` of
`W` with odd level difference which are neighbours of one other element `y`. -/
theorem reason_core {d k0 m : ℕ} {X W : Finset V} {t s : V → ℤ} {H : Finset (V × V)} (hD : IsDiag H) (hG : Good d k0 H)
    (hψ : psi d k0 X t H ≠ 0) (hc : Core d k0 H s W) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3)
    (hB : ∀ Th ⊆ W, (W \ Th).card ≤ k0 → Bal s Th m) (hQ : QR H s W m) (hd : 2 * k0 + 2 * m ≤ d) {x : V} (hx : x ∈ X)
    (hxW : x ∈ W) : (nb H x).card < d ∨ ∃ y, y ≠ x ∧ ∃ R : Finset V, R.card ≤ k0 ∧
      d ≤ (nb H y ∩ (W \ R)).card + 2 * k0 ∧ ∀ w ∈ nb H y ∩ (W \ R), Odd (s w - s x) ∧ (x, w) ∉ H ∧ (w, x) ∉ H := by
  by_cases hlow : (nb H x).card < d
  · exact Or.inl hlow
  right
  rw [not_lt] at hlow
  obtain ⟨s', W', hc', hxW', -, -, hmax⟩ := psi_reason hψ hx
  obtain ⟨c0, he⟩ := hG.2 s W s' W' hc hc'
  obtain ⟨s1, hs1⟩ : ∃ s1 : V → ℤ, ∀ v, s1 v = s' v + c0 := ⟨fun v => s' v + c0, fun _ => rfl⟩
  have hc1 : JCore d k0 univ H s1 W' := (core_J.1 hc').shift c0 fun v _ => hs1 v
  have hmax1 : ∀ i, ¬ JCore d k0 univ H (Function.update s1 x i) (insert x W') := fun i hi => by
    refine hmax (i - c0) (core_J.2 (hi.shift (-c0) fun v _ => ?_))
    by_cases h : v = x
    · subst h; rw [Function.update_self, Function.update_self]; ring
    · rw [Function.update_of_ne h, Function.update_of_ne h, hs1]; ring
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = W \ W'ᶜ := ⟨_, rfl⟩
  have hTW : Th ⊆ W := hTh ▸ sdiff_subset
  have hTW' : Th ⊆ W' := fun v hv => by
    rw [hTh] at hv; by_contra h; exact (mem_sdiff.1 hv).2 (mem_compl.2 h)
  have hsT : ∀ v ∈ Th, s v = s1 v := fun v hv => by rw [hs1]; exact he v (mem_inter.2 ⟨hTW hv, hTW' hv⟩)
  have hTc : Thᶜ.card ≤ 2 * k0 := by
    refine (card_le_card (t := Wᶜ ∪ W'ᶜ) fun v hv => ?_).trans ((card_union_le _ _).trans ?_)
    · rw [hTh, mem_compl, mem_sdiff] at hv
      rw [mem_union, mem_compl (s := W)]; tauto
    · have := hc.size; have := hc'.size; omega
  have hdeg : ∀ y, d ≤ (nb H y).card → d ≤ (nb H y ∩ Th).card + 2 * k0 := fun y h1 => by
    have h2 := card_sdiff_add_card_inter (nb H y) Th
    have h3 : (nb H y \ Th).card ≤ Thᶜ.card := card_le_card fun a ha => mem_compl.2 (mem_sdiff.1 ha).2
    omega
  have hB1 : Bal s Th m := hB Th hTW ((card_le_card fun v hv => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    rw [hTh, mem_sdiff] at h2; tauto).trans hc'.size)
  have hQ1 := hQ.mono hTW
  have hm := hB1.pos
  have hyx : ∀ y ∈ W', y ≠ x := fun y hy h => hxW' (h ▸ hy)
  have hstd := hc.lay.std
  have hstd1 := hc1.lay.std
  by_cases hwin : ∃ c, (∀ v ∈ W', c ≤ s1 v ∧ s1 v ≤ c + 3) ∧ c ≤ s x ∧ s x ≤ c + 3
  · obtain ⟨c, hw, hc2, hc3⟩ := hwin
    have hW : Wit d k0 univ s H x (s1, W') := ⟨hc1, hxW', subset_univ _, fun v hv => absurd (mem_univ v) hv, hmax1⟩
    obtain ⟨y, hyW, hcf⟩ := partner hD hW hlow hw ⟨hc2, hc3⟩
    simp only at hyW hcf
    have yx := hyx y hyW
    obtain ⟨r, hrd⟩ : ∃ r : V → ℤ, r = fun v => if v = x then s x - c else s1 v - c := ⟨_, rfl⟩
    have r1 : r x = s x - c := by rw [hrd]; simp
    have r2 : ∀ v, v ≠ x → r v = s1 v - c := fun v hv => by rw [hrd]; simp [hv]
    have r3 : ∀ v ∈ Th, r v = s v + -c := fun v hv => by rw [r2 v (hyx v (hTW' hv)), hsT v hv]; ring
    have r4 : ∀ v ∈ Th, 0 ≤ r v ∧ r v ≤ 3 := fun v hv => by
      have := hw v (hTW' hv); rw [r3 v hv, hsT v hv]; omega
    have hB' := hB1.shift r3 r4
    have hQ' := hQ1.shift r3
    have hrx : 0 ≤ r x ∧ r x ≤ 3 := by omega
    have hry : 0 ≤ r y ∧ r y ≤ 3 := by have := hw y hyW; rw [r2 y yx]; omega
    have hSx : ∀ w, w ∈ SN H r Th x ↔ w ∈ nb H x ∩ Th := fun w => by
      simp only [SN, mem_union, mem_Nu, mem_Nd, mem_inter, mem_nb]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        exacts [⟨Or.inl h3, h1⟩, ⟨Or.inr h3, h1⟩]
      · rintro ⟨h3 | h3, h1⟩
        · refine Or.inl ⟨⟨h1, ?_⟩, h3⟩
          have := hstd x w h3 hxW (hTW h1); rw [r3 w h1, r1]; omega
        · refine Or.inr ⟨⟨h1, ?_⟩, h3⟩
          have := hstd w x h3 (hTW h1) hxW; rw [r3 w h1, r1]; omega
    have hSy : ∀ w, w ∈ SN H r Th y ↔ w ∈ nb H y ∩ Th := fun w => by
      simp only [SN, mem_union, mem_Nu, mem_Nd, mem_inter, mem_nb]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        exacts [⟨Or.inl h3, h1⟩, ⟨Or.inr h3, h1⟩]
      · rintro ⟨h3 | h3, h1⟩
        · refine Or.inl ⟨⟨h1, ?_⟩, h3⟩
          have := hstd1 y w h3 hyW (hTW' h1); rw [r3 w h1, r2 y yx, hsT w h1]; omega
        · refine Or.inr ⟨⟨h1, ?_⟩, h3⟩
          have := hstd1 w y h3 (hTW' h1) hyW; rw [r3 w h1, r2 y yx, hsT w h1]; omega
    have hdy := hdeg y (hc1.deg y hyW (mem_univ y))
    have cx : 2 * m ≤ (SN H r Th x).card := by rw [ext hSx]; have := hdeg x hlow; omega
    have cy : 2 * m ≤ (SN H r Th y).card := by rw [ext hSy]; omega
    have u1 : Function.update s1 x (s x) x = s x := Function.update_self ..
    have u2 : Function.update s1 x (s x) y = s1 y := Function.update_of_ne yx ..
    have ry := r2 y yx
    have hfin : Even (r x - r y) ∧ Disjoint (SN H r Th x) (SN H r Th y) := by
      rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, p, q, e, h3, h4⟩ | ⟨h2, p, q, e, h3, h4⟩ <;> rw [u1, u2] at h2
      · exact conflict_I hD hB' hQ' hrx hry cx cy h1 (by omega)
      · obtain ⟨g1, g2⟩ := conflict_I hD hB' hQ' hry hrx cy cx h1 (by omega)
        exact ⟨by have := g1.neg; rwa [neg_sub] at this, g2.symm⟩
      · exact conflict_II hD hB' hQ' hrx hry cx cy (by omega) e h3 h4
      · obtain ⟨g1, g2⟩ := conflict_II hD hB' hQ' hry hrx cy cx (by omega) e h3 h4
        exact ⟨by have := g1.neg; rwa [neg_sub] at this, g2.symm⟩
    refine ⟨y, yx, W'ᶜ, hc'.size, by rw [← hTh]; exact hdy, fun w hw' => ?_⟩
    rw [← hTh] at hw'
    have hwT := (mem_inter.1 hw').2
    have hno : w ∉ nb H x := fun h => disjoint_left.1 hfin.2 ((hSx w).2 (mem_inter.2 ⟨h, hwT⟩)) ((hSy w).2 hw')
    refine ⟨?_, fun e => hno (mem_nb.2 (Or.inl e)), fun e => hno (mem_nb.2 (Or.inr e))⟩
    obtain ⟨g, hg⟩ := hfin.1
    rw [r1, ry] at hg
    rcases mem_nb.1 (mem_inter.1 hw').1 with e | e
    · have := hstd1 y w e hyW (hTW' hwT); rw [← hsT w hwT] at this; exact ⟨-g, by omega⟩
    · have := hstd1 w y e (hTW' hwT) hyW; rw [← hsT w hwT] at this; exact ⟨-g - 1, by omega⟩
  · have hWne : W'.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      exact hwin ⟨s x, by rw [h]; simp, le_rfl, by omega⟩
    obtain ⟨u, hu, humin⟩ := exists_min_image W' s1 hWne
    obtain ⟨u', hu', humax⟩ := exists_max_image W' s1 hWne
    obtain ⟨c, hc0⟩ := hc1.lev
    have g1 := hc0 u hu; have g2 := hc0 u' hu'
    have hcase : s1 u + 4 ≤ s x ∨ s x + 4 ≤ s1 u' := by
      by_contra h
      rw [not_or, not_le, not_le] at h
      refine hwin ⟨min (s1 u) (s x), fun v hv => ⟨(min_le_left _ _).trans (humin v hv), ?_⟩, min_le_right _ _, ?_⟩
      · have := humax v hv; have := hc0 v hv; rcases min_cases (s1 u) (s x) with h1 | h1 <;> omega
      · rcases min_cases (s1 u) (s x) with h1 | h1 <;> omega
    have a2 := hr x hxW
    rcases hcase with h | h
    · refine ⟨u, hyx u hu, W'ᶜ, hc'.size, by rw [← hTh]; exact hdeg u (hc1.deg u hu (mem_univ u)), fun w hw' => ?_⟩
      rw [← hTh] at hw'
      obtain ⟨h1, h2⟩ := mem_inter.1 hw'
      have a1 := hr w (hTW h2)
      have a3 := humin w (hTW' h2)
      rw [← hsT w h2] at a3
      have a4 : s w = 0 ∧ s x = 3 := by
        rcases mem_nb.1 h1 with e | e
        · have := hstd1 u w e hu (hTW' h2); rw [← hsT w h2] at this; omega
        · have := hstd1 w u e (hTW' h2) hu; rw [← hsT w h2] at this; omega
      exact ⟨⟨-2, by omega⟩, fun e => by have := hstd x w e hxW (hTW h2); omega,
        fun e => by have := hstd w x e (hTW h2) hxW; omega⟩
    · refine ⟨u', hyx u' hu', W'ᶜ, hc'.size, by rw [← hTh]; exact hdeg u' (hc1.deg u' hu' (mem_univ u')), fun w hw' => ?_⟩
      rw [← hTh] at hw'
      obtain ⟨h1, h2⟩ := mem_inter.1 hw'
      have a1 := hr w (hTW h2)
      have a3 := humax w (hTW' h2)
      rw [← hsT w h2] at a3
      have a4 : s w = 3 ∧ s x = 0 := by
        rcases mem_nb.1 h1 with e | e
        · have := hstd1 u' w e hu' (hTW' h2); rw [← hsT w h2] at this; omega
        · have := hstd1 w u' e (hTW' h2) hu'; rw [← hsT w h2] at this; omega
      exact ⟨⟨1, by omega⟩, fun e => by have := hstd x w e hxW (hTW h2); omega,
        fun e => by have := hstd w x e (hTW h2) hxW; omega⟩

/-- **Paired elements.** The rows of `I` avoid the known neighbourhoods of partners outside `I`. -/
theorem few_part {s : V → ℤ} {W I : Finset V} (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) (hI : I ⊆ W) {y : V → V}
    (hy : ∀ x ∈ I, y x ∉ I) {k0 d : ℕ} (hk : Wᶜ.card ≤ k0) (hd : 2 * k0 + I.card ≤ d) (𝓗 : Finset (Finset (V × V)))
    (h : ∀ H ∈ 𝓗, inn H W ⊆ Eo s W ∧ ∀ x ∈ I, ∃ R : Finset V, R.card ≤ k0 ∧ d ≤ (nb H (y x) ∩ (W \ R)).card + 2 * k0 ∧
      ∀ w ∈ nb H (y x) ∩ (W \ R), Odd (s w - s x) ∧ (x, w) ∉ H ∧ (w, x) ∉ H) :
    (𝓗.card : ℝ) ≤ (2 : ℝ) ^ (2 * (k0 : ℝ) * Fintype.card V + (Fintype.card V : ℝ) ^ 2 / 4 + 8 * k0 * I.card -
      9 / 10 * (I.card : ℝ) * (d - 2 * k0 - I.card)) := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (V × V) → Finset (V × V), F = fun K => (Eo s W).filter fun e =>
    (e.1 ∈ I ∧ e.2 ∉ I ∧ e.2 ∈ nb K (y e.1)) ∨ (e.2 ∈ I ∧ e.1 ∉ I ∧ e.1 ∈ nb K (y e.2)) := ⟨_, rfl⟩
  have memF : ∀ {K a b}, (a, b) ∈ F K ↔ (a, b) ∈ Eo s W ∧ ((a ∈ I ∧ b ∉ I ∧ b ∈ nb K (y a)) ∨ (b ∈ I ∧ a ∉ I ∧ a ∈ nb K (y b))) := by
    intro K a b; rw [hF]; exact mem_filter
  have h1 := split_count (touch univ Wᶜ ∪ (Eo s W \ touch (Eo s W) I)) (touch (Eo s W) I) F (I.card * (2 * k0))
    (I.card * (d - 2 * k0 - I.card)) 𝓗 fun H hH => by
      obtain ⟨hstd, hR⟩ := h H hH
      choose! R hR1 hR2 hR3 using hR
      have nbK : ∀ x ∈ I, ∀ w, w ∉ I → (w ∈ nb (H \ touch (Eo s W) I) (y x) ↔ w ∈ nb H (y x)) := fun x hx w hw => by
        have := hy x hx
        simp only [mem_nb, mem_sdiff, mem_touch]; tauto
      refine ⟨sdiff_sub hstd, fun ⟨a, b⟩ e => ?_, ?_, ?_⟩
      · obtain ⟨e1, e2⟩ := memF.1 e
        exact mem_touch.2 ⟨e1, by tauto⟩
      · have hsub : H ∩ F (H \ touch (Eo s W) I) ⊆ I.biUnion fun x => (R x).image (fun w => (x, w)) ∪ (R x).image fun w => (w, x) := by
          rintro ⟨a, b⟩ e
          obtain ⟨e1, e2⟩ := mem_inter.1 e
          obtain ⟨e3, e4⟩ := memF.1 e2
          obtain ⟨⟨e5, e6⟩, -⟩ := mem_Eo.1 e3
          rcases e4 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
          · have a4 := (nbK a a1 b a2).1 a3
            have a5 : b ∈ R a := by
              by_contra hc; exact (hR3 a a1 b (mem_inter.2 ⟨a4, mem_sdiff.2 ⟨e6, hc⟩⟩)).2.1 e1
            exact mem_biUnion.2 ⟨a, a1, mem_union_left _ (mem_image.2 ⟨b, a5, rfl⟩)⟩
          · have a4 := (nbK b a1 a a2).1 a3
            have a5 : a ∈ R b := by
              by_contra hc; exact (hR3 b a1 a (mem_inter.2 ⟨a4, mem_sdiff.2 ⟨e5, hc⟩⟩)).2.2 e1
            exact mem_biUnion.2 ⟨b, a1, mem_union_right _ (mem_image.2 ⟨a, a5, rfl⟩)⟩
        refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun x hx => (card_union_le _ _).trans ?_)
        have b1 := card_image_le (s := R x) (f := fun w => (x, w))
        have b2 := card_image_le (s := R x) (f := fun w => (w, x))
        have b3 := hR1 x hx
        omega
      · obtain ⟨B, hB⟩ : ∃ B : V → Finset V, B = fun x => (nb H (y x) ∩ (W \ R x)) \ I := ⟨_, rfl⟩
        have c1 : I.card * (d - 2 * k0 - I.card) ≤ (I.sigma B).card := by
          rw [card_sigma, ← smul_eq_mul]
          refine card_nsmul_le_sum _ _ _ fun x hx => ?_
          have b1 := hR2 x hx
          have b2 : (nb H (y x) ∩ (W \ R x)).card ≤ (B x).card + I.card := by rw [hB]; exact card_le_card_sdiff_add_card
          omega
        refine c1.trans (card_le_card_of_injOn (fun p => if s p.1 < s p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_)
        · rintro ⟨x, w⟩ hp
          obtain ⟨p1, p2⟩ := mem_sigma.1 (mem_coe.1 hp)
          simp only at p1 p2
          rw [hB] at p2
          obtain ⟨p3, p4⟩ := mem_sdiff.1 p2
          obtain ⟨p5, p6⟩ := mem_inter.1 p3
          have o1 := (hR3 x p1 w p3).1
          rw [Int.odd_iff] at o1
          have o2 := hr x (hI p1); have o3 := hr w (mem_sdiff.1 p6).1
          have p7 := (nbK x p1 w p4).2 p5
          simp only [mem_coe]
          by_cases hs : s x < s w
          · rw [if_pos hs]; exact memF.2 ⟨mem_Eo.2 ⟨⟨hI p1, (mem_sdiff.1 p6).1⟩, by omega⟩, Or.inl ⟨p1, p4, p7⟩⟩
          · rw [if_neg hs]; exact memF.2 ⟨mem_Eo.2 ⟨⟨(mem_sdiff.1 p6).1, hI p1⟩, by omega⟩, Or.inr ⟨p1, p4, p7⟩⟩
        · rintro ⟨x, w⟩ hp ⟨x', w'⟩ hp' e
          obtain ⟨p1, p2⟩ := mem_sigma.1 (mem_coe.1 hp)
          obtain ⟨p1', p2'⟩ := mem_sigma.1 (mem_coe.1 hp')
          simp only at p1 p2 p1' p2'
          rw [hB] at p2 p2'
          have q1 := (mem_sdiff.1 p2).2; have q2 := (mem_sdiff.1 p2').2
          simp only at e
          by_cases hs : s x < s w <;> by_cases hs' : s x' < s w' <;>
            simp only [hs, hs', if_true, if_false, Prod.mk.injEq] at e
          · obtain ⟨rfl, rfl⟩ := e; rfl
          · obtain ⟨rfl, rfl⟩ := e; exact absurd p1 q2
          · obtain ⟨rfl, rfl⟩ := e; exact absurd p1' q1
          · obtain ⟨rfl, rfl⟩ := e; rfl
  have h2 := K0_card (Eo s W) W I hk
  have h5 := card_Eo s W
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  have h7 : W.card ≤ n := hn ▸ card_le_univ W
  rw [← hn] at h2 ⊢
  have r1 : (((touch univ Wᶜ ∪ (Eo s W \ touch (Eo s W) I)).card + (touch (Eo s W) I).card : ℕ) : ℝ) ≤ 2 * k0 * n + (n : ℝ) ^ 2 / 4 := by
    have a1 : 4 * (Eo s W).card ≤ n ^ 2 := by have := Nat.pow_le_pow_left h7 2; omega
    have a2 : 4 * ((Eo s W).card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast a1
    have a3 : (((touch univ Wᶜ ∪ (Eo s W \ touch (Eo s W) I)).card + (touch (Eo s W) I).card : ℕ) : ℝ) ≤ 2 * k0 * n + (Eo s W).card := by
      exact_mod_cast h2
    linarith
  have r2 : ((I.card * (d - 2 * k0 - I.card) : ℕ) : ℝ) = I.card * ((d : ℝ) - 2 * k0 - I.card) := by
    rw [Nat.sub_sub, Nat.cast_mul, Nat.cast_sub hd]; push_cast; ring
  have h32 : (17 / 32 : ℝ) ≤ (2 : ℝ) ^ (-(9 / 10) : ℝ) := by
    have := mm seventeen half_neg.le (by norm_num)
    refine le_trans (by norm_num) (this.trans (le_of_eq (by norm_num)))
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by
    rw [show (2 : ℝ) ^ (4 : ℝ) = 2 ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast 2 4]; norm_num
  refine h1.trans ((mm (pw (E := 2 * (k0 : ℝ) * n + (n : ℝ) ^ 2 / 4) (by norm_num) two_one.le (by rw [one_mul]; exact r1))
    (mm (pw (E := 8 * (k0 : ℝ) * I.card) (by norm_num) h16 (le_of_eq (by push_cast; ring)))
      (pw (E := -(9 / 10) * ((I.card : ℝ) * ((d : ℝ) - 2 * k0 - I.card))) (by norm_num) h32 (le_of_eq (by rw [r2]))) (by positivity))
    (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_eq (by ring))))

end
end QGCW
#print axioms QGCW.reason_core
#print axioms QGCW.few_part
