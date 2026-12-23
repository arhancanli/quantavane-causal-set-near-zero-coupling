import QGCWsReason
import QGCRAWrong

/-! # The partner of an element of `X` lies outside the core (paper, proof of Lemma "stage1", "We have y_x in V_*"); scale of the core

`reason12` is `QGCW.reason_core` (copied) with `y ∉ W`; `TT_bal`: property (T) gives the quasi-randomness that the conflict lemmas need. -/

namespace QGCR
open Finset Relation QGCW QGCD
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Inside a core there is no conflict with respect to the whole diagram (paper, Lemma "levels"). -/
theorem no_confl {H : Finset (V × V)} {s : V → ℤ} {W : Finset V} (hL : Lay H s W) {x y : V} (hx : x ∈ W) (hy : y ∈ W) : ¬ Confl H s x y := by
  have aux : ∀ {x y p q : V}, x ∈ W → y ∈ W → (p, q) ∈ H → Rs H p x → Rs H y q → s y < s x + 2 := by
    intro x y p q hx hy e h1 h2
    by_cases k : p ∈ W ∧ q ∈ W
    · have g1 : s p ≤ s x := by
        rcases Rs_cases h1 with c | c
        · first | exact (congrArg s c).le | exact (congrArg s c).ge
        · exact ((walk hL k.1 c).1 hx).le
      have g2 : s y ≤ s q := by
        rcases Rs_cases h2 with c | c
        · first | exact (congrArg s c).le | exact (congrArg s c).ge
        · exact ((walk hL hy c).1 k.2).le
      have := hL.std p q e k.1 k.2; omega
    · obtain ⟨x', hx', a1, a2⟩ := first hL hx h1
      obtain ⟨y', hy', b1, b2⟩ := last hL hy h2
      have h3 := hL.conf.2 x' hx' y' hy' p q (mem_touch.2 ⟨e, by rw [mem_compl, mem_compl]; tauto⟩) a1 b1
      have a3 : s x' ≤ s x := a2.elim (fun c => by rw [c]) le_of_lt
      have b3 : s y ≤ s y' := b2.elim (fun c => by rw [c]) le_of_lt
      omega
  rintro (⟨p, h⟩ | ⟨p, h⟩ | ⟨h, p, q, e, h1, h2⟩ | ⟨h, p, q, e, h1, h2⟩)
  · have := (walk hL hx p).1 hy; omega
  · have := (walk hL hy p).1 hx; omega
  · have := aux hx hy e h1 h2; omega
  · have := aux hy hx e h1 h2; omega

set_option maxHeartbeats 1000000 in
/-- `reason_core` with one more conclusion: the partner `y` is outside the core `W`, because `W` has no conflict with respect to `H`.
`s, W`: any core of `H`. Every `x ∈ X ∩ W` has few neighbours, or it is not joined to at least `d - 2 k0` elements `w` of
`W` with odd level difference which are neighbours of one other element `y`. -/
theorem reason12 {d k0 m : ℕ} {X W : Finset V} {t s : V → ℤ} {H : Finset (V × V)} (hD : IsDiag H) (hG : Good d k0 H)
    (hψ : psi d k0 X t H ≠ 0) (hc : Core d k0 H s W) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3)
    (hB : ∀ Th ⊆ W, (W \ Th).card ≤ k0 → Bal s Th m) (hQ : QR H s W m) (hd : 2 * k0 + 2 * m ≤ d) {x : V} (hx : x ∈ X)
    (hxW : x ∈ W) : (nb H x).card < d ∨ ∃ y, y ≠ x ∧ y ∉ W ∧ ∃ R : Finset V, R.card ≤ k0 ∧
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
    have hyNW : y ∉ W := fun hyW0 => by
      have g0 : s y = s1 y := hsT y (hTh ▸ Finset.mem_sdiff.2 ⟨hyW0, fun k => mem_compl.1 k hyW⟩)
      refine no_confl hc.lay hxW hyW0 ?_
      rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h2, p, q, e, h3, h4⟩ | ⟨h2, p, q, e, h3, h4⟩ <;> rw [u1, u2] at h2
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, p, q, e, h3, h4⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, p, q, e, h3, h4⟩))
    refine ⟨y, yx, hyNW, W'ᶜ, hc'.size, by rw [← hTh]; exact hdy, fun w hw' => ?_⟩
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
    · refine ⟨u, hyx u hu, fun k => by have k1 := hsT u (hTh ▸ Finset.mem_sdiff.2 ⟨k, fun k' => mem_compl.1 k' hu⟩); have k2 := hr u k; omega, W'ᶜ, hc'.size, by rw [← hTh]; exact hdeg u (hc1.deg u hu (mem_univ u)), fun w hw' => ?_⟩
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
    · refine ⟨u', hyx u' hu', fun k => by have k1 := hsT u' (hTh ▸ Finset.mem_sdiff.2 ⟨k, fun k' => mem_compl.1 k' hu'⟩); have k2 := hr u' k; omega, W'ᶜ, hc'.size, by rw [← hTh]; exact hdeg u' (hc1.deg u' hu' (mem_univ u')), fun w hw' => ?_⟩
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


variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- (T) for a core of nearly all elements gives the scale `m = 0.049 n` of the conflict lemmas. -/
theorem TT_bal {H : Finset (Fin n × Fin n)} {s : Fin n → ℤ} {W : Finset (Fin n)} (hn : 10 ^ 6 ≤ n) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3)
    (hstd : ∀ u v, (u, v) ∈ H → u ∈ W → v ∈ W → s v = s u + 1) (hT : TT H s W) (h1 : 46 / 100 * (n : ℝ) ≤ (Pev s W).card)
    (h2 : 46 / 100 * (n : ℝ) ≤ (Pod s W).card) : QR H s W (49 * n / 1000) ∧
      ∀ Th ⊆ W, (W \ Th).card ≤ 77 * n / 10 ^ 4 → Bal s Th (49 * n / 1000) := by
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = 49 * n / 1000 := ⟨_, rfl⟩
  have m1 : 49 / 1000 * (n : ℝ) - 1 ≤ m := by
    have : 49 * n ≤ 1000 * m + 1000 := by omega
    have : 49 * (n : ℝ) ≤ 1000 * m + 1000 := by exact_mod_cast this
    linarith
  have m2 : (m : ℝ) ≤ 49 / 1000 * n := by
    have : 1000 * m ≤ 49 * n := by omega
    have : 1000 * (m : ℝ) ≤ 49 * n := by exact_mod_cast this
    linarith
  rw [← hm]
  constructor
  · intro l A hA B hB a1 b1
    have a1' : (m : ℝ) ≤ A.card := by exact_mod_cast a1
    have b1' : (m : ℝ) ≤ B.card := by exact_mod_cast b1
    have g1 : 48 / 1000 * (n : ℝ) ≤ (A.card : ℝ) - 165 / 10 ^ 5 * n + 165 / 10 ^ 5 * n := by linarith
    have g3 : 691 / 10 ^ 6 * (n : ℝ) ^ 2 ≤ ((A.card : ℝ) - 165 / 10 ^ 5 * n) * (B.card - 165 / 10 ^ 5 * n) := by
      have : 46 / 1000 * (n : ℝ) * (46 / 1000 * n) ≤ ((A.card : ℝ) - 165 / 10 ^ 5 * n) * (B.card - 165 / 10 ^ 5 * n) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      linarith [sq_nonneg (n : ℝ)]
    have la : ∀ a ∈ A, a ∈ W ∧ s a = l := fun a ha => mem_Lv.1 (hA ha)
    have lb : ∀ b ∈ B, b ∈ W ∧ s b = l + 1 := fun b hb => mem_Lv.1 (hB hb)
    rcases Int.even_or_odd l with hl | hl
    · rw [Int.even_iff] at hl
      obtain ⟨a, ha, b, hb, e | e⟩ := hT A (fun a ha => mem_filter.2 ⟨(la a ha).1, by have := (la a ha).2; rw [Int.even_iff]; omega⟩)
        B (fun b hb => mem_filter.2 ⟨(lb b hb).1, by have := (lb b hb).2; rw [Int.even_iff]; omega⟩) (by linarith) (by linarith) g3
      · exact ⟨a, ha, b, hb, e⟩
      · have := hstd b a e (lb b hb).1 (la a ha).1; have := (la a ha).2; have := (lb b hb).2; omega
    · rw [Int.odd_iff] at hl
      obtain ⟨b, hb, a, ha, e | e⟩ := hT B (fun b hb => mem_filter.2 ⟨(lb b hb).1, by have := (lb b hb).2; rw [Int.even_iff]; omega⟩)
        A (fun a ha => mem_filter.2 ⟨(la a ha).1, by have := (la a ha).2; rw [Int.even_iff]; omega⟩) (by linarith) (by linarith) (g3.trans (le_of_eq (mul_comm _ _)))
      · have := hstd b a e (lb b hb).1 (la a ha).1; have := (la a ha).2; have := (lb b hb).2; omega
      · exact ⟨a, ha, b, hb, e⟩
  · intro Th hTh hk
    have hr' : ∀ v ∈ Th, 0 ≤ s v ∧ s v ≤ 3 := fun v hv => hr v (hTh hv)
    obtain ⟨p1, p2⟩ := Pev_card hr'
    have hk' : 10 ^ 4 * (W \ Th).card ≤ 77 * n := by omega
    have hk2 : ((W \ Th).card : ℝ) ≤ 77 / 10 ^ 4 * n := by
      have : (10 : ℝ) ^ 4 * (W \ Th).card ≤ 77 * n := by exact_mod_cast hk'
      linarith
    have cut : ∀ A B : Finset (Fin n), A ⊆ W → (∀ v ∈ A, v ∈ Th → v ∈ B) → (A.card : ℝ) ≤ B.card + (W \ Th).card := fun A B h h' => by
      have : A.card ≤ B.card + (W \ Th).card := (card_le_card fun v hv => by
        by_cases k : v ∈ Th
        · exact mem_union_left _ (h' v hv k)
        · exact mem_union_right _ (Finset.mem_sdiff.2 ⟨h hv, k⟩)).trans (card_union_le _ _)
      exact_mod_cast this
    have q1 := cut (Pev s W) (Pev s Th) (filter_subset _ _) fun v hv k => mem_filter.2 ⟨k, (mem_filter.1 hv).2⟩
    have q2 := cut (Pod s W) (Pod s Th) (filter_subset _ _) fun v hv k => mem_filter.2 ⟨k, (mem_filter.1 hv).2⟩
    have p1' : ((Pev s Th).card : ℝ) ≤ (Lv s Th 0).card + (Lv s Th 2).card := by exact_mod_cast p1
    have p2' : ((Pod s Th).card : ℝ) ≤ (Lv s Th 1).card + (Lv s Th 3).card := by exact_mod_cast p2
    refine ⟨hr', ?_, ?_, ?_⟩
    · have : ((4 * m : ℕ) : ℝ) ≤ ((Lv s Th 0).card + (Lv s Th 2).card : ℕ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((4 * m : ℕ) : ℝ) ≤ ((Lv s Th 1).card + (Lv s Th 3).card : ℕ) := by push_cast; linarith
      exact_mod_cast this
    · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (Lv s Th 0).card := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (Lv s Th 3).card := ⟨_, rfl⟩
      have x0 : 0 ≤ x := by rw [hx]; positivity
      have y0 : 0 ≤ y := by rw [hy]; positivity
      have xy : x + y ≤ n := by
        have : (Lv s Th 0).card + (Lv s Th 3).card ≤ n := by
          rw [← card_union_of_disjoint (disjoint_left.2 fun v a b => by have := (mem_Lv.1 a).2; have := (mem_Lv.1 b).2; omega)]
          exact (card_le_univ _).trans (by rw [Fintype.card_fin])
        rw [hx, hy]; exact_mod_cast this
      have key : x * y ≤ 2341 / 10 ^ 6 * (n : ℝ) ^ 2 := by
        rcases le_or_gt x (165 / 10 ^ 5 * n) with k1 | k1
        · have := mul_le_mul k1 (show y ≤ n by linarith) y0 (by positivity); linarith [sq_nonneg (n : ℝ)]
        rcases le_or_gt y (165 / 10 ^ 5 * n) with k2 | k2
        · have := mul_le_mul (show x ≤ n by linarith) k2 y0 n0.le; linarith [sq_nonneg (n : ℝ)]
        have k3 : (x - 165 / 10 ^ 5 * n) * (y - 165 / 10 ^ 5 * n) < 691 / 10 ^ 6 * (n : ℝ) ^ 2 := by
          by_contra hc
          rw [not_lt, hx, hy] at hc
          obtain ⟨a, ha, b, hb, e⟩ := hT (Lv s Th 0) (fun v hv => mem_filter.2 ⟨hTh (mem_Lv.1 hv).1, by rw [(mem_Lv.1 hv).2]; decide⟩)
            (Lv s Th 3) (fun v hv => mem_filter.2 ⟨hTh (mem_Lv.1 hv).1, by rw [(mem_Lv.1 hv).2]; decide⟩) (hx ▸ k1) (hy ▸ k2) hc
          obtain ⟨a1, a2⟩ := mem_Lv.1 ha; obtain ⟨b1, b2⟩ := mem_Lv.1 hb
          rcases e with e | e
          · have := hstd a b e (hTh a1) (hTh b1); omega
          · have := hstd b a e (hTh b1) (hTh a1); omega
        have k4 := mul_le_mul_of_nonneg_left xy n0.le
        linarith [sq_nonneg (n : ℝ)]
      have k5 : 2341 / 10 ^ 6 * (n : ℝ) ^ 2 < (m : ℝ) * m := by
        have : (49 / 1000 * (n : ℝ) - 1) * (49 / 1000 * n - 1) ≤ (m : ℝ) * m := mul_le_mul m1 m1 (by linarith) (by linarith)
        have q1 := mul_le_mul_of_nonneg_right hnR n0.le
        linarith
      have k6 : ((Lv s Th 0).card : ℝ) * (Lv s Th 3).card < (m : ℝ) * m := by rw [← hx, ← hy]; exact key.trans_lt k5
      exact_mod_cast k6

end
end QGCR
#print axioms QGCR.reason12
#print axioms QGCR.TT_bal
