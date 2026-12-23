import QGCWCubes

/-! # The exact signed expansion over exceptional sets (Lemma 6 and formula (5.1), link action)

One change against the text, which removes the set `D` of low elements of `[n] \ X`: the degree condition (K3) is
"`u ∈ W` has at least `d` neighbours in the whole diagram" (not: in `W`). -/

namespace QGCW
open Finset Relation
open scoped Classical
noncomputable section
section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Inclusion-exclusion -/

/-- `∑_{U ⊆ X} (-1)^{|X \ U|} 1[P U]`. -/
def alt (P : Finset V → Prop) (X : Finset V) : ℤ :=
  ∑ U ∈ X.powerset, (-1) ^ (X \ U).card * (if P U then 1 else 0)

theorem alt_abs (P : Finset V → Prop) (X : Finset V) : |alt P X| ≤ 2 ^ X.card := by
  unfold alt
  calc |∑ U ∈ X.powerset, (-1 : ℤ) ^ (X \ U).card * (if P U then 1 else 0)|
      ≤ ∑ U ∈ X.powerset, |(-1 : ℤ) ^ (X \ U).card * (if P U then 1 else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ X.powerset, (1 : ℤ) := sum_le_sum fun U _ => by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; split_ifs <;> simp
    _ = 2 ^ X.card := by simp [card_powerset]

theorem alt_congr {P Q : Finset V → Prop} {X : Finset V} (h : ∀ U ⊆ X, (P U ↔ Q U)) : alt P X = alt Q X := by
  unfold alt
  refine sum_congr rfl fun U hU => ?_
  have := h U (mem_powerset.1 hU)
  by_cases h1 : P U
  · rw [if_pos h1, if_pos (this.1 h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (this.2 h2)]

theorem alt_false {P : Finset V → Prop} {X : Finset V} (h : ∀ U ⊆ X, ¬ P U) : alt P X = 0 := by
  unfold alt
  exact sum_eq_zero fun U hU => by rw [if_neg (h U (mem_powerset.1 hU)), mul_zero]

theorem alt_total (P : Finset V → Prop) : ∑ X : Finset V, alt P X = if P univ then 1 else 0 := by
  have inner : ∀ U : Finset V, ∑ X ∈ univ.filter (fun X => U ⊆ X), (-1 : ℤ) ^ (X \ U).card
      = if U = univ then 1 else 0 := by
    intro U
    have h1 : ∑ X ∈ univ.filter (fun X => U ⊆ X), (-1 : ℤ) ^ (X \ U).card
        = ∑ Y ∈ (Uᶜ).powerset, (-1 : ℤ) ^ Y.card := by
      refine sum_nbij' (fun X => X \ U) (fun Y => U ∪ Y) ?_ ?_ ?_ ?_ ?_
      · intro X hX; exact mem_powerset.2 fun a ha => mem_compl.2 (mem_sdiff.1 ha).2
      · intro Y hY; exact mem_filter.2 ⟨mem_univ _, subset_union_left⟩
      · intro X hX; exact union_sdiff_of_subset (mem_filter.1 hX).2
      · intro Y hY; ext a
        have h5 : a ∈ Y → a ∉ U := fun h => mem_compl.1 (mem_powerset.1 hY h)
        simp only [mem_sdiff, mem_union]; tauto
      · intro X hX; rfl
    rw [h1, Finset.sum_powerset_neg_one_pow_card]
    by_cases h : U = univ <;> simp [h]
  unfold alt
  rw [sum_comm' (s' := fun U => univ.filter (fun X => U ⊆ X)) (t' := univ) (by intro X U; simp)]
  calc ∑ U : Finset V, ∑ X ∈ univ.filter (fun X => U ⊆ X), (-1 : ℤ) ^ (X \ U).card * (if P U then 1 else 0)
      = ∑ U : Finset V, (if U = univ then 1 else 0) * (if P U then 1 else 0) :=
        sum_congr rfl fun U _ => by rw [← sum_mul, inner]
    _ = _ := by simp only [ite_mul, one_mul, zero_mul]; rw [sum_ite_eq', if_pos (mem_univ _)]

theorem alt_ne {P : Finset V → Prop} {X : Finset V} (hm : ∀ U U', U ⊆ U' → P U → P U') (h : alt P X ≠ 0)
    {x : V} (hx : x ∈ X) : ∃ U ⊆ X.erase x, P (insert x U) ∧ ¬ P U := by
  by_contra hc
  push Not at hc
  apply h
  obtain ⟨Y, hXY, hxY⟩ : ∃ Y, X = insert x Y ∧ x ∉ Y := ⟨X.erase x, (insert_erase hx).symm, notMem_erase _ _⟩
  have hc' : ∀ U ⊆ Y, P (insert x U) → P U := by
    rw [hXY, erase_insert hxY] at hc; exact hc
  unfold alt
  rw [hXY, sum_powerset_insert hxY, ← sum_add_distrib]
  refine sum_eq_zero fun U hU => ?_
  have hU' := mem_powerset.1 hU
  have hxU : x ∉ U := fun h => hxY (hU' h)
  have e1 : insert x Y \ U = insert x (Y \ U) := insert_sdiff_of_notMem _ hxU
  have e2 : insert x Y \ insert x U = Y \ U := by
    ext a
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩ <;> tauto
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, fun h3 => h3.elim (fun h4 => hxY (h4 ▸ h1)) h2⟩
  have e3 : (if P (insert x U) then (1 : ℤ) else 0) = if P U then 1 else 0 := by
    by_cases h1 : P U
    · rw [if_pos h1, if_pos (hm _ _ (subset_insert _ _) h1)]
    · rw [if_neg h1, if_neg fun h2 => h1 (hc' U hU' h2)]
  have h4 : x ∉ Y \ U := fun h => hxY (mem_sdiff.1 h).1
  rw [e1, e2, e3, card_insert_of_notMem h4, pow_succ]; ring

/-! ## Level maps modulo constants -/

/-- Equal up to a constant on `O`. -/
def Eqv (O : Finset V) (s t : V → ℤ) : Prop := ∃ c, ∀ v ∈ O, s v = t v + c

theorem Eqv.symm {O : Finset V} {s t : V → ℤ} (h : Eqv O s t) : Eqv O t s := by
  obtain ⟨c, h⟩ := h; exact ⟨-c, fun v hv => by rw [h v hv]; ring⟩
theorem Eqv.trans {O : Finset V} {s t r : V → ℤ} (h : Eqv O s t) (h' : Eqv O t r) : Eqv O s r := by
  obtain ⟨c, h⟩ := h; obtain ⟨c', h'⟩ := h'; exact ⟨c' + c, fun v hv => by rw [h v hv, h' v hv]; ring⟩
theorem Eqv.mono {O O' : Finset V} {s t : V → ℤ} (h : Eqv O s t) (hs : O' ⊆ O) : Eqv O' s t := by
  obtain ⟨c, h⟩ := h; exact ⟨c, fun v hv => h v (hs hv)⟩

/-- Normalised level maps on `O`: values `0..3`, lowest level `0`, value `0` outside `O`. -/
def Lev (O : Finset V) : Finset (V → ℤ) := (Fintype.piFinset fun _ => Icc (0 : ℤ) 3).filter fun t =>
  (∀ v, v ∉ O → t v = 0) ∧ (O.Nonempty → ∃ v ∈ O, t v = 0)

theorem mem_Lev {O : Finset V} {t : V → ℤ} : t ∈ Lev O ↔
    (∀ v, 0 ≤ t v ∧ t v ≤ 3) ∧ (∀ v, v ∉ O → t v = 0) ∧ (O.Nonempty → ∃ v ∈ O, t v = 0) := by
  simp [Lev, Fintype.mem_piFinset, mem_Icc]

theorem exists_lev {O : Finset V} {s : V → ℤ} (h : ∃ m, ∀ v ∈ O, m ≤ s v ∧ s v ≤ m + 3) :
    ∃ t ∈ Lev O, Eqv O s t := by
  obtain ⟨m, hm⟩ := h
  rcases O.eq_empty_or_nonempty with rfl | hO
  · exact ⟨fun _ => 0, mem_Lev.2 ⟨fun _ => by simp, fun _ _ => rfl, fun h => absurd h (by simp)⟩, 0, by simp⟩
  · obtain ⟨v0, hv0, hmin⟩ := exists_min_image O s hO
    refine ⟨fun v => if v ∈ O then s v - s v0 else 0, mem_Lev.2 ⟨fun v => ?_, fun v hv => if_neg hv,
      fun _ => ⟨v0, hv0, by simp⟩⟩, s v0, fun v hv => by simp [hv]⟩
    by_cases hv : v ∈ O
    · simp only [hv, if_true]
      have h1 := hmin v hv; have h2 := hm v hv; have h3 := hm v0 hv0; omega
    · simp [hv]

theorem lev_inj {O : Finset V} {t t' : V → ℤ} (ht : t ∈ Lev O) (ht' : t' ∈ Lev O) (h : Eqv O t t') : t = t' := by
  obtain ⟨h1, h2, h3⟩ := mem_Lev.1 ht
  obtain ⟨h1', h2', h3'⟩ := mem_Lev.1 ht'
  obtain ⟨c, hc⟩ := h
  funext v
  by_cases hv : v ∈ O
  · obtain ⟨a, ha, ha0⟩ := h3 ⟨v, hv⟩
    obtain ⟨b, hb, hb0⟩ := h3' ⟨v, hv⟩
    have e1 := hc a ha; have e2 := hc b hb; have e3 := hc v hv
    have := h1' a; have := h1 b; omega
  · rw [h2 v hv, h2' v hv]

/-! ## Cores -/

/-- Neighbours. -/
def nb (H : Finset (V × V)) (u : V) : Finset V := univ.filter fun w => (u, w) ∈ H ∨ (w, u) ∈ H

theorem mem_nb {H : Finset (V × V)} {u w : V} : w ∈ nb H u ↔ (u, w) ∈ H ∨ (w, u) ∈ H := by simp [nb]

/-- A core of `H`: (K1)–(K4) with thresholds `k0` (for `η₀ n`) and `d` (for `a n`). -/
structure Core (d k0 : ℕ) (H : Finset (V × V)) (s : V → ℤ) (W : Finset V) : Prop where
  size : Wᶜ.card ≤ k0
  lev : ∃ m, ∀ v ∈ W, m ≤ s v ∧ s v ≤ m + 3
  deg : ∀ u ∈ W, d ≤ (nb H u).card
  lay : Lay H s W

/-- `H` is not exceptional: it has a core, and any two cores agree up to a constant. -/
def Good (d k0 : ℕ) (H : Finset (V × V)) : Prop := (∃ s W, Core d k0 H s W) ∧
  ∀ s W s' W', Core d k0 H s W → Core d k0 H s' W' → Eqv (W ∩ W') s s'

def phi (d k0 : ℕ) (H : Finset (V × V)) (O : Finset V) (t : V → ℤ) (U : Finset V) : Prop :=
  ∃ s W, Core d k0 H s W ∧ Wᶜ ⊆ U ∧ Eqv O s t

def psi (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (H : Finset (V × V)) : ℤ := alt (phi d k0 H Xᶜ t) X

theorem sub_of_compl {W X : Finset V} (h : Wᶜ ⊆ X) : Xᶜ ⊆ W := fun v hv => by
  by_contra hc; exact mem_compl.1 hv (h (mem_compl.2 hc))

/-- **Lemma 6 (a).** -/
theorem psi_total {d k0 : ℕ} {H : Finset (V × V)} (hG : Good d k0 H) :
    ∑ X : Finset V, ∑ t ∈ Lev Xᶜ, psi d k0 X t H = 1 := by
  have h1 : ∀ X : Finset V, ∑ t ∈ Lev Xᶜ, psi d k0 X t H = alt (fun U => ∃ s W, Core d k0 H s W ∧ Wᶜ ⊆ U) X := by
    intro X
    unfold psi alt
    rw [sum_comm]
    refine sum_congr rfl fun U hU => ?_
    have hUX := mem_powerset.1 hU
    rw [← mul_sum]
    congr 1
    by_cases hP : ∃ s W, Core d k0 H s W ∧ Wᶜ ⊆ U
    · rw [if_pos hP]
      obtain ⟨s, W, hc, hW⟩ := hP
      have hOW := sub_of_compl (hW.trans hUX)
      obtain ⟨m, hm⟩ := hc.lev
      obtain ⟨t0, ht0, he0⟩ := exists_lev (O := Xᶜ) ⟨m, fun v hv => hm v (hOW hv)⟩
      rw [sum_eq_single t0]
      · exact if_pos ⟨s, W, hc, hW, he0⟩
      · intro t ht hne
        refine if_neg fun ⟨s', W', hc', hW', he'⟩ => hne (lev_inj ht ht0 ?_)
        have hOW' := sub_of_compl (hW'.trans hUX)
        exact he'.symm.trans (((hG.2 s' W' s W hc' hc).mono (subset_inter hOW' hOW)).trans he0)
      · exact fun h => absurd ht0 h
    · rw [if_neg hP]
      exact sum_eq_zero fun t _ => if_neg fun ⟨s, W, hc, hW, _⟩ => hP ⟨s, W, hc, hW⟩
  rw [sum_congr rfl fun X _ => h1 X, alt_total, if_pos]
  obtain ⟨s, W, hc⟩ := hG.1
  exact ⟨s, W, hc, subset_univ _⟩

theorem psi_abs (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (H : Finset (V × V)) : |psi d k0 X t H| ≤ 2 ^ X.card :=
  alt_abs _ _

/-- **Lemma 6 (b).** Every `x ∈ X` is outside some core which cannot be enlarged by `x`. -/
theorem psi_reason {d k0 : ℕ} {X : Finset V} {t : V → ℤ} {H : Finset (V × V)} (h : psi d k0 X t H ≠ 0)
    {x : V} (hx : x ∈ X) : ∃ s W, Core d k0 H s W ∧ x ∉ W ∧ Wᶜ ⊆ X ∧ Eqv Xᶜ s t ∧
      ∀ i, ¬ Core d k0 H (Function.update s x i) (insert x W) := by
  obtain ⟨U, hU, ⟨s, W, hc, hW, he⟩, hn⟩ := alt_ne
    (fun U U' hs ⟨s, W, hc, hW, he⟩ => ⟨s, W, hc, hW.trans hs, he⟩) h hx
  refine ⟨s, W, hc, fun hxW => hn ⟨s, W, hc, fun a ha => ?_, he⟩, hW.trans ?_, he, fun i hi =>
    hn ⟨_, _, hi, fun a ha => ?_, ?_⟩⟩
  · rcases mem_insert.1 (hW ha) with h1 | h1
    · exact absurd (h1 ▸ hxW) (mem_compl.1 ha)
    · exact h1
  · exact insert_subset hx (hU.trans (erase_subset _ _))
  · have h1 := mem_compl.1 ha
    rw [mem_insert, not_or] at h1
    exact (mem_insert.1 (hW (mem_compl.2 h1.2))).resolve_left h1.1
  · obtain ⟨c, hc⟩ := he
    refine ⟨c, fun v hv => ?_⟩
    rw [Function.update_of_ne (fun h1 => mem_compl.1 hv (by rw [h1]; exact hx))]
    exact hc v hv

/-! ## The coefficient depends only on the edges touching `X` -/

/-- The conditions of a core that can be read off from the edges touching `X`. -/
structure JCore (d k0 : ℕ) (X : Finset V) (J : Finset (V × V)) (s : V → ℤ) (W : Finset V) : Prop where
  size : Wᶜ.card ≤ k0
  lev : ∃ m, ∀ v ∈ W, m ≤ s v ∧ s v ≤ m + 3
  deg : ∀ u ∈ W, u ∈ X → d ≤ (nb J u).card
  lay : Lay J s W

def psiJ (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) : ℤ :=
  alt (fun U => ∃ s W, JCore d k0 X J s W ∧ Wᶜ ⊆ U ∧ Eqv Xᶜ s t) X

/-- The conditions on the edges outside `X`: standard, and no element of low degree. -/
def Reg (d : ℕ) (X : Finset V) (t : V → ℤ) (H : Finset (V × V)) : Prop :=
  (∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) ∧ ∀ u, u ∉ X → d ≤ (nb H u).card

theorem nb_touch {H : Finset (V × V)} {X : Finset V} {u : V} (hu : u ∈ X) : nb (touch H X) u = nb H u := by
  ext w; rw [mem_nb, mem_nb, mem_touch, mem_touch]; tauto

theorem touch_touch {H : Finset (V × V)} {X Y : Finset V} (h : Y ⊆ X) : touch (touch H X) Y = touch H Y := by
  ext ⟨a, b⟩; rw [mem_touch, mem_touch, mem_touch]
  have h1 := @h a; have h2 := @h b; tauto

theorem core_iff {d k0 : ℕ} {X : Finset V} {t s : V → ℤ} {H : Finset (V × V)} {W : Finset V} (hW : Wᶜ ⊆ X)
    (he : Eqv Xᶜ s t) : Core d k0 H s W ↔ Reg d X t H ∧ JCore d k0 X (touch H X) s W := by
  have hO := sub_of_compl hW
  obtain ⟨c, hc⟩ := he
  constructor
  · intro h
    refine ⟨⟨fun u v e hu hv => ?_, fun u hu => h.deg u (hO (mem_compl.2 hu))⟩, h.size, h.lev,
      fun u hu hx => by rw [nb_touch hx]; exact h.deg u hu,
      fun u v e hu hv => h.lay.std u v (touch_sub _ _ e) hu hv, by rw [touch_touch hW]; exact h.lay.conf⟩
    have h1 := h.lay.std u v e (hO (mem_compl.2 hu)) (hO (mem_compl.2 hv))
    have h2 := hc u (mem_compl.2 hu); have h3 := hc v (mem_compl.2 hv); omega
  · rintro ⟨hR, h⟩
    refine ⟨h.size, h.lev, fun u hu => ?_, fun u v e hu hv => ?_, by
      have := h.lay.conf; rwa [touch_touch hW] at this⟩
    · by_cases hx : u ∈ X
      · have := h.deg u hu hx; rwa [nb_touch hx] at this
      · exact hR.2 u hx
    · by_cases hx : u ∈ X ∨ v ∈ X
      · exact h.lay.std u v (mem_touch.2 ⟨e, hx⟩) hu hv
      · rw [not_or] at hx
        have h1 := hR.1 u v e hx.1 hx.2
        have h2 := hc u (mem_compl.2 hx.1); have h3 := hc v (mem_compl.2 hx.2); omega

theorem psi_dep (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (H : Finset (V × V)) :
    psi d k0 X t H = if Reg d X t H then psiJ d k0 X t (touch H X) else 0 := by
  by_cases hR : Reg d X t H
  · rw [if_pos hR]
    refine alt_congr fun U hU => ⟨?_, ?_⟩
    · rintro ⟨s, W, hc, hW, he⟩; exact ⟨s, W, ((core_iff (hW.trans hU) he).1 hc).2, hW, he⟩
    · rintro ⟨s, W, hc, hW, he⟩; exact ⟨s, W, (core_iff (hW.trans hU) he).2 ⟨hR, hc⟩, hW, he⟩
  · rw [if_neg hR]
    exact alt_false fun U hU ⟨s, W, hc, hW, he⟩ => hR ((core_iff (hW.trans hU) he).1 hc).1

theorem noConf_eqv {J : Finset (V × V)} {s t : V → ℤ} {O : Finset V} (he : Eqv O s t) (h : NoConf J s O) :
    NoConf J t O := by
  obtain ⟨c, hc⟩ := he
  refine ⟨fun x hx y hy p => ?_, fun x hx y hy p q e h1 h2 => ?_⟩
  · have := h.1 x hx y hy p; rw [hc x hx, hc y hy] at this; omega
  · have := h.2 x hx y hy p q e h1 h2; rw [hc x hx, hc y hy] at this; omega

/-- If the coefficient is not zero, `J` has no conflict on `[n] \ X` (Lemma 1 for the diagram `J`). -/
theorem psiJ_noConf {d k0 : ℕ} {X : Finset V} {t : V → ℤ} {J : Finset (V × V)} (hJ : touch J X = J)
    (h : psiJ d k0 X t J ≠ 0) : NoConf J t Xᶜ := by
  by_contra hc
  refine h (alt_false fun U hU ⟨s, W, h1, hW, he⟩ => hc (noConf_eqv he ?_))
  have := (h1.lay.sub (sub_of_compl (hW.trans hU))).conf
  rwa [compl_compl, hJ] at this

/-- **Formula (5.1).** For fixed `X` and level map `t` on `[n] \ X`. -/
theorem sum_psi (d k0 : ℕ) (X : Finset V) (t : V → ℤ) (z : ℂ) :
    ∑ H ∈ univ.filter (fun H : Finset (V × V) => IsDiag H), (psi d k0 X t H : ℂ) * z ^ H.card =
    ∑ J ∈ univ.filter (fun J : Finset (V × V) => IsDiag J ∧ touch J X = J), (psiJ d k0 X t J : ℂ) * z ^ J.card *
      ∑ S ∈ (Fr J t Xᶜ).powerset.filter (fun S => ∀ u, u ∉ X → d ≤ (nb (J ∪ S) u).card), z ^ S.card := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun J : Finset (V × V) => IsDiag J ∧ touch J X = J)
    (g := fun H => touch H X) (fun H hH => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hH).2.sub (touch_sub _ _),
      touch_touch subset_rfl⟩)]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨hJD, hJX⟩ := (mem_filter.1 hJ).2
  by_cases h0 : psiJ d k0 X t J = 0
  · rw [h0]; simp only [Int.cast_zero, zero_mul]
    refine sum_eq_zero fun H hH => ?_
    rw [psi_dep, (mem_filter.1 hH).2, h0]; simp
  have hN := psiJ_noConf hJX h0
  have hT : ∀ u v, (u, v) ∈ J → u ∈ Xᶜ → v ∉ Xᶜ := fun u v e hu hv => by
    rw [← hJX, mem_touch] at e; rw [mem_compl] at hu hv; tauto
  have h1 : ∀ H ∈ (univ.filter fun H : Finset (V × V) => IsDiag H).filter (fun H => touch H X = J),
      (psi d k0 X t H : ℂ) * z ^ H.card = if Reg d X t H then (psiJ d k0 X t J : ℂ) * z ^ H.card else 0 := by
    intro H hH
    rw [psi_dep, (mem_filter.1 hH).2]
    by_cases hR : Reg d X t H <;> simp [hR]
  rw [sum_congr rfl h1, ← sum_filter, mul_sum]
  have hdisj : ∀ S ⊆ Es t Xᶜ, Disjoint J S := fun S hS => disjoint_left.2 fun ⟨a, b⟩ h2 h3 => by
    have := (mem_Es.1 (hS h3)).1; exact hT a b h2 this.1 this.2
  have hFE : Fr J t Xᶜ ⊆ Es t Xᶜ := filter_subset _ _
  have hback : ∀ H, touch H X = J → J ∪ (H \ J) = H := fun H h =>
    union_sdiff_of_subset (h ▸ touch_sub _ _)
  refine sum_nbij' (fun H => H \ J) (fun S => J ∪ S) ?_ ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨hH1, hR⟩ := mem_filter.1 hH
    obtain ⟨hH2, hH3⟩ := mem_filter.1 hH1
    have hH4 := (mem_filter.1 hH2).2
    have hS : H \ J ⊆ Es t Xᶜ := by
      rintro ⟨a, b⟩ hab
      obtain ⟨e, ne⟩ := mem_sdiff.1 hab
      rw [← hH3, mem_touch] at ne
      have ha : a ∉ X := fun h => ne ⟨e, Or.inl h⟩
      have hb : b ∉ X := fun h => ne ⟨e, Or.inr h⟩
      exact mem_Es.2 ⟨⟨mem_compl.2 ha, mem_compl.2 hb⟩, hR.1 a b e ha hb⟩
    refine mem_filter.2 ⟨mem_powerset.2 ((cube hJD hT hN hS).1 (by rwa [hback H hH3])), ?_⟩
    rw [hback H hH3]; exact hR.2
  · intro S hS
    obtain ⟨hS1, hS2⟩ := mem_filter.1 hS
    have hS3 := mem_powerset.1 hS1
    have hS4 := hS3.trans hFE
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (cube hJD hT hN hS4).2 hS3⟩, ?_⟩, ?_, hS2⟩
    · have := touch_union hT hS4; rwa [compl_compl] at this
    · intro u v e hu hv
      rcases mem_union.1 e with e | e
      · exact absurd (mem_compl.2 hv) (hT u v e (mem_compl.2 hu))
      · exact (mem_Es.1 (hS4 e)).2
  · intro H hH; exact hback H (mem_filter.1 (mem_filter.1 hH).1).2
  · intro S hS
    exact union_sdiff_cancel_left (hdisj S ((mem_powerset.1 (mem_filter.1 hS).1).trans hFE))
  · intro H hH
    have h2 := hback H (mem_filter.1 (mem_filter.1 hH).1).2
    have h3 : H.card = J.card + (H \ J).card := by
      conv_lhs => rw [← h2]
      exact card_union_of_disjoint disjoint_sdiff
    rw [h3, pow_add, mul_assoc]

end gen

variable {n : ℕ}

/-- **The exact expansion.** `Z` is the signed sum over `(X, t)`, up to the exceptional diagrams. -/
theorem Z_expand (d k0 n : ℕ) (z : ℂ) : Z n z =
    ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * z ^ H.card +
    ∑ H ∈ (diags n).filter (fun H => ¬ Good d k0 H),
      (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k0 X t H : ℂ)) * z ^ H.card := by
  have h1 : ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * z ^ H.card =
      ∑ H ∈ diags n, (∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k0 X t H : ℂ)) * z ^ H.card := by
    rw [sum_congr rfl fun X _ => sum_comm, sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun X _ => by rw [sum_mul]
  rw [h1, Z_eq, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun H _ => ?_
  by_cases hG : Good d k0 H
  · have h2 : ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k0 X t H : ℂ) = 1 := by
      exact_mod_cast psi_total hG
    rw [h2]; simp [hG]
  · simp only [hG, not_false_eq_true, if_true]; ring

end
end QGCW
#print axioms QGCW.psi_total
#print axioms QGCW.psi_reason
#print axioms QGCW.sum_psi
#print axioms QGCW.Z_expand
