import QGCRDSum

/-! # Range |b| <= 3/25: Lemma "gain" for K = 1

`gain_keys`: the weighted sum of the good sets by `wcount`. `Good1`: the good sets `J'` (edges with an end outside `Θ` of an admissible diagram outside F0). -/

namespace QGCR
open Finset Filter QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

def Good1 (d k0 : ℕ) (X D Y Th : Finset (Fin n)) (t : Fin n → ℤ) : Finset (Finset (Fin n × Fin n)) :=
  (univ.filter fun H => AdmD d k0 X D Y t H ∧ NoH12 H).image fun H => touch H Thᶜ

/-- Wrong neighbours of the classes 1 and 2. -/
def Wg (t : Fin n → ℤ) (Th X : Finset (Fin n)) (τ : Fin n → Fin 5) (i : Fin n → ℤ) (J : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  (X.filter fun x => τ x ≠ 3).biUnion fun x => Ns J t Th x (i x)

/-- The exponent `|P||Q| - |Θ0||Θ3| / 50`. -/
def EE (t : Fin n → ℤ) (Th : Finset (Fin n)) : ℕ :=
  ⌊((side t Th 0).card : ℝ) * (side t Th 1).card - 1 / 50 * ((Lv t Th 0).card * (Lv t Th 3).card)⌋₊
def cc (n : ℕ) : ℕ := ⌈465 / 10 ^ 4 * (n : ℝ)⌉₊

structure DatK (d : ℕ) (X D Y Th : Finset (Fin n)) (t : Fin n → ℤ) (J : Finset (Fin n × Fin n)) (τ : Fin n → Fin 5) (i : Fin n → ℤ) (y : Fin n → Fin n) :
    Prop where
  lab : (∀ v, τ v = 0 ↔ v ∈ Th) ∧ (∀ v, (τ v ≠ 0 ∧ τ v ≠ 1) ↔ v ∈ X ∪ D) ∧ (∀ v, i v ∈ Icc (-1 : ℤ) 4) ∧ ∀ v ∈ Th, i v = 0 ∧ y v = v
  dg : IsDiag J
  tc : touch J Thᶜ = J
  ns : ∀ v, v ∉ Th → v ∉ X → Ns J t Th v (i v) = ∅
  fam : Fam12 t Th d (d - Thᶜ.card) (RW t Th n) τ i y (mrow t τ i (rowf J Th))
  lost : (FreeX X D Y t J).card + cc n * (Wg t Th X τ i J).card ≤ EE t Th

theorem dat_ex (hn : 10 ^ 6 ≤ n) {d k0 : ℕ} {X Y D Th : Finset (Fin n)} {t : Fin n → ℤ} (hTh : Thᶜ = X ∪ (Y ∪ D)) (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (hd : 114 / 1000 * (n : ℝ) ≤ d) (hk : (Thᶜ.card : ℝ) ≤ 376 / 10 ^ 4 * n) {J : Finset (Fin n × Fin n)}
    (hJ : J ∈ Good1 d k0 X D Y Th t) : ∃ τ i y, DatK d X D Y Th t J τ i y := by
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨H, hH, rfl⟩ := mem_image.1 hJ
  obtain ⟨-, h, hF⟩ := mem_filter.1 hH
  have hXT : X ⊆ Thᶜ := hTh ▸ subset_union_left
  have hThX : Th ⊆ Xᶜ := fun v hv => mem_compl.2 fun hx => mem_compl.1 (hXT hx) hv
  obtain ⟨τ, i, y, lab, ns, st, fam⟩ := adm_data12 hn h hF hTh hDX hDY hr hd hk
  have e1 : ∀ v, v ∉ Th → Ns (touch H Thᶜ) t Th v (i v) = Ns H t Th v (i v) := fun v hv => QGCD.Ns_touch (mem_compl.2 hv) _
  have e2 : rowf (touch H Thᶜ) Th = rowf H Th := by
    funext v
    by_cases hv : v ∈ Th
    · unfold rowf; rw [if_pos hv, if_pos hv]
    · rw [rowf_out hv, rowf_out hv]
      have hv' := mem_compl.2 hv
      exact Prod.ext (filter_congr fun w _ => by rw [mem_touch]; tauto) (filter_congr fun w _ => by rw [mem_touch]; tauto)
  refine ⟨τ, i, y, lab, h.diag.sub (touch_sub _ _), touch_two subset_rfl, fun v hv hvX => by rw [e1 v hv]; exact ns v hv hvX, by rw [e2]; exact fam, ?_⟩
  have e3 : Wg t Th X τ i (touch H Thᶜ) = (X.filter fun x => τ x ≠ 3).biUnion fun x => Ns H t Th x (i x) :=
    biUnion_congr rfl fun x hx => e1 x (mem_compl.1 (hXT (mem_filter.1 hx).1))
  have hL := lay_adm h
  have hC := hL.conf
  rw [compl_compl] at hC
  have l := lost12 hr hThX hC (filter_subset (fun x => τ x ≠ 3) X) i (c := 95 / 1000 * n) fun x hx => st x (mem_filter.1 hx).1 (mem_filter.1 hx).2
  have f1 : (FreeX X D Y t (touch H Thᶜ)).card ≤ (Fr (touch H X) t Th).card := by
    unfold FreeX Fm
    rw [touch_two hXT]
    refine card_le_card fun ⟨a, b⟩ e => ?_
    obtain ⟨g1, g2⟩ := mem_sdiff.1 e
    have g3 : ¬ (a ∈ Y ∪ D ∨ b ∈ Y ∪ D) := fun k => g2 (mem_touch.2 ⟨g1, k⟩)
    obtain ⟨g4, g5⟩ := mem_Fr.1 g1
    obtain ⟨⟨g6, g7⟩, g8⟩ := mem_Es.1 g4
    have inT : ∀ v, v ∈ Xᶜ → v ∉ Y ∪ D → v ∈ Th := fun v h1 h2 => by
      by_contra k
      have := mem_compl.2 k; rw [hTh] at this
      exact (mem_union.1 this).elim (mem_compl.1 h1) h2
    exact mem_Fr.2 ⟨mem_Es.2 ⟨⟨inT a g6 fun k => g3 (Or.inl k), inT b g7 fun k => g3 (Or.inr k)⟩, g8⟩, g5⟩
  rw [e3]
  unfold EE
  refine Nat.le_floor ?_
  have f1' : ((FreeX X D Y t (touch H Thᶜ)).card : ℝ) ≤ (Fr (touch H X) t Th).card := by exact_mod_cast f1
  have f2 : (cc n : ℝ) ≤ 49 / 100 * (95 / 1000 * n) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 465 / 10 ^ 4 * (n : ℝ) by positivity)
    unfold cc; linarith
  have f3 := mul_le_mul_of_nonneg_right f2 (show (0 : ℝ) ≤ ((X.filter fun x => τ x ≠ 3).biUnion fun x => Ns H t Th x (i x)).card from Nat.cast_nonneg _)
  push_cast
  linarith

/-- The edges between wrong neighbours and `X`. -/
def wrf (W X : Finset (Fin n)) (J : Finset (Fin n × Fin n)) (p : Fin n × Fin n) : Fin 3 :=
  if p ∈ W ×ˢ X then (if (p.2, p.1) ∈ J then 1 else if (p.1, p.2) ∈ J then 2 else 0) else 0

theorem wrf_ne {W X : Finset (Fin n)} {J : Finset (Fin n × Fin n)} {w x : Fin n} (h : wrf W X J (w, x) ≠ 0) : w ∈ W ∧ x ∈ X := by
  by_contra k
  exact h (if_neg fun e => k (mem_product.1 e))

/-- A wrong neighbour has an edge to `X`: the set `Wg` is known from the table. -/
theorem Wg_iff {t : Fin n → ℤ} {Th X : Finset (Fin n)} {τ : Fin n → Fin 5} {i : Fin n → ℤ} {J : Finset (Fin n × Fin n)} {w : Fin n} :
    w ∈ Wg t Th X τ i J ↔ (fun x => wrf (Wg t Th X τ i J) X J (w, x)) ≠ 0 := by
  constructor
  · intro hw k
    obtain ⟨x, hx, h⟩ := mem_biUnion.1 hw
    have hX := (mem_filter.1 hx).1
    have k1 : wrf (Wg t Th X τ i J) X J (w, x) = 0 := congrFun k x
    unfold wrf at k1
    rw [if_pos (mem_product.2 ⟨hw, hX⟩)] at k1
    dsimp only at k1
    split_ifs at k1 with a b
    · exact absurd k1 (by decide)
    · exact absurd k1 (by decide)
    · exact (mem_Ns.1 h).2.elim (fun e => a e.1) fun e => b e.1
  · intro h
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    exact (wrf_ne hx).1

theorem dat_inj {d : ℕ} {X D Y Th : Finset (Fin n)} {t : Fin n → ℤ} {J1 J2 : Finset (Fin n × Fin n)} {τ : Fin n → Fin 5} {i : Fin n → ℤ} {y : Fin n → Fin n}
    (h1 : DatK d X D Y Th t J1 τ i y) (h2 : DatK d X D Y Th t J2 τ i y) (e1 : QGCW.inn J1 Thᶜ = QGCW.inn J2 Thᶜ)
    (e2 : mrow t τ i (rowf J1 Th) = mrow t τ i (rowf J2 Th)) (e3 : Wg t Th X τ i J1 = Wg t Th X τ i J2)
    (e4 : wrf (Wg t Th X τ i J1) X J1 = wrf (Wg t Th X τ i J2) X J2) : J1 = J2 := by
  have em : ∀ {J : Finset (Fin n × Fin n)}, touch J Thᶜ = J → QGCW.inn J Th = ∅ := fun {J} hJ => by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ e
    obtain ⟨g1, g2, g3⟩ := QGCW.mem_inn.1 e
    rw [← hJ, mem_touch, mem_compl, mem_compl] at g1; tauto
  refine rowf_inj ((em h1.tc).trans (em h2.tc).symm) e1 ?_
  funext v
  by_cases hv : v ∈ Th
  · unfold rowf; rw [if_pos hv, if_pos hv]
  by_cases k3 : τ v = 3
  · have := congrFun e2 v
    unfold mrow at this; rwa [if_pos k3, if_pos k3] at this
  obtain ⟨W, hW⟩ : ∃ W, W = Wg t Th X τ i J1 := ⟨_, rfl⟩
  have A : ∀ {J}, DatK d X D Y Th t J τ i y → Wg t Th X τ i J = W → ∀ w ∈ Th, ¬ (v ∈ X ∧ w ∈ W) →
      ((v, w) ∈ J ↔ w ∈ (mrow t τ i (rowf J Th) v).1) ∧ ((w, v) ∈ J ↔ w ∈ (mrow t τ i (rowf J Th) v).2) := by
    intro J hJ hWJ w hw hno
    have nw : w ∉ Ns J t Th v (i v) := fun k => by
      by_cases hX : v ∈ X
      · exact hno ⟨hX, hWJ ▸ mem_biUnion.2 ⟨v, mem_filter.2 ⟨hX, k3⟩, k⟩⟩
      · rw [hJ.ns v hv hX] at k; exact notMem_empty _ k
    unfold mrow stdp
    rw [if_neg k3, rowf_out hv]
    simp only [mem_filter, hw, true_and]
    constructor
    · exact ⟨fun e => ⟨e, by by_contra k; exact nw (mem_Ns.2 ⟨hw, Or.inl ⟨e, k⟩⟩)⟩, And.left⟩
    · exact ⟨fun e => ⟨e, by by_contra k; exact nw (mem_Ns.2 ⟨hw, Or.inr ⟨e, k⟩⟩)⟩, And.left⟩
  have B : ∀ {J}, DatK d X D Y Th t J τ i y → ∀ w ∈ W, v ∈ X → ((v, w) ∈ J ↔ wrf W X J (w, v) = 1) ∧ ((w, v) ∈ J ↔ wrf W X J (w, v) = 2) := by
    intro J hJ w hw hX
    unfold wrf
    rw [if_pos (mem_product.2 ⟨hw, hX⟩)]
    dsimp only
    have hb : (v, w) ∈ J → (w, v) ∈ J → False := fun a b => hJ.dg.1 v (.head a (.single b))
    by_cases a : (v, w) ∈ J
    · have b : (w, v) ∉ J := fun b => hb a b
      simp [a, b]
    · by_cases b : (w, v) ∈ J <;> simp [a, b]
  have key : ∀ w ∈ Th, ((v, w) ∈ J1 ↔ (v, w) ∈ J2) ∧ ((w, v) ∈ J1 ↔ (w, v) ∈ J2) := by
    intro w hw
    by_cases hc : v ∈ X ∧ w ∈ W
    · obtain ⟨a1, a2⟩ := B h1 w hc.2 hc.1
      obtain ⟨b1, b2⟩ := B h2 w hc.2 hc.1
      have e : wrf W X J1 (w, v) = wrf W X J2 (w, v) := by
        have := congrFun e4 (w, v); rwa [← e3, ← hW] at this
      rw [a1, a2, b1, b2, e]; exact ⟨Iff.rfl, Iff.rfl⟩
    · obtain ⟨a1, a2⟩ := A h1 hW.symm w hw hc
      obtain ⟨b1, b2⟩ := A h2 (e3.symm.trans hW.symm) w hw hc
      rw [a1, a2, b1, b2, e2]; exact ⟨Iff.rfl, Iff.rfl⟩
  rw [rowf_out hv, rowf_out hv]
  exact Prod.ext (filter_congr fun w hw => (key w hw).1) (filter_congr fun w hw => (key w hw).2)

/-- Number of label triples. -/
def Lb (n : ℕ) (V : Finset (Fin n)) : Finset ((Fin n → Fin 5) × ((Fin n → ℤ) × (Fin n → Fin n))) :=
  (Fintype.piFinset fun v => if v ∈ V then univ else {0}) ×ˢ ((Fintype.piFinset fun v => if v ∈ V then Icc (-1 : ℤ) 4 else {0}) ×ˢ
    (Fintype.piFinset fun v => if v ∈ V then univ else {v}))

theorem Lb_card (V : Finset (Fin n)) : ((Lb n V).card : ℝ) = (30 * (n : ℝ)) ^ V.card := by
  have c1 : (Fintype.piFinset fun v : Fin n => if v ∈ V then (univ : Finset (Fin 5)) else {0}).card = 5 ^ V.card := by
    rw [Fintype.card_piFinset]
    have : ∀ v, (if v ∈ V then (univ : Finset (Fin 5)) else {0}).card = if v ∈ V then 5 else 1 := fun v => by split_ifs <;> simp
    simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]
  have c2 : (Fintype.piFinset fun v : Fin n => if v ∈ V then Icc (-1 : ℤ) 4 else {0}).card = 6 ^ V.card := by
    rw [Fintype.card_piFinset]
    have : ∀ v, (if v ∈ V then Icc (-1 : ℤ) 4 else {0}).card = if v ∈ V then 6 else 1 := fun v => by split_ifs <;> simp
    simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]
  have c3 : (Fintype.piFinset fun v : Fin n => if v ∈ V then (univ : Finset (Fin n)) else {v}).card = n ^ V.card := by
    rw [Fintype.card_piFinset]
    have : ∀ v, (if v ∈ V then (univ : Finset (Fin n)) else {v}).card = if v ∈ V then n else 1 := fun v => by split_ifs <;> simp
    simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]
  unfold Lb
  rw [card_product, card_product, c1, c2, c3]
  push_cast
  rw [show (30 * (n : ℝ)) = 5 * (6 * n) by ring, mul_pow, mul_pow]

set_option maxHeartbeats 1000000 in
/-- **The weighted sum of the good sets**, with explicit factors. -/
theorem gain_keys : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ^ 6 ≤ n → ∀ (d k0 : ℕ) (X D Y Th : Finset (Fin n)) (t : Fin n → ℤ) (q : ℝ),
    114 / 1000 * (n : ℝ) ≤ d → (d : ℝ) ≤ 115 / 1000 * n → Thᶜ = X ∪ (Y ∪ D) → Disjoint D X → Disjoint D Y → (∀ v, 0 ≤ t v ∧ t v ≤ 3) →
    (X.card : ℝ) ≤ 188 / 10 ^ 4 * n → (Thᶜ.card : ℝ) ≤ 376 / 10 ^ 4 * n → 2 * (9982 / 10000) ≤ q →
    ∑ J ∈ Good1 d k0 X D Y Th t, q ^ (FreeX X D Y t J).card ≤ 3 * (C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) * (30 * (n : ℝ)) ^ Thᶜ.card *
      (2 : ℝ) ^ (((max (side t Th 0).card (side t Th 1).card : ℕ) : ℝ) * Thᶜ.card - 254 / 10 ^ 4 * n * (X ∪ D).card)) * q ^ EE t Th := by
  obtain ⟨C, hC, hsm⟩ := small_diag
  refine ⟨C, hC, fun n hn d k0 X D Y Th t q hd hd' hTh hDX hDY hr hX hk hq => ?_⟩
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
  rw [← hm]
  have hμ : ∀ i, ((side t Th i).card : ℝ) ≤ (m : ℝ) := fun i => by rw [hm]; exact_mod_cast side_max t Th i
  have hTc : (Th.card : ℝ) + Thᶜ.card = n := by have := card_add_card_compl Th; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hμ1 : 481 / 1000 * (n : ℝ) ≤ m := by
    have h1 : ((side t Th 0).card : ℝ) + (side t Th 1).card = Th.card := by exact_mod_cast side_split t Th
    linarith [hμ 0, hμ 1]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ ((m : ℝ) * Thᶜ.card - 254 / 10 ^ 4 * n * (X ∪ D).card) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  rw [← hR]
  have ex : ∀ J, ∃ τ i y, J ∈ Good1 d k0 X D Y Th t → DatK d X D Y Th t J τ i y := fun J => by
    by_cases h : J ∈ Good1 d k0 X D Y Th t
    · obtain ⟨τ, i, y, h1⟩ := dat_ex hn hTh hDX hDY hr hd hk h; exact ⟨τ, i, y, fun _ => h1⟩
    · exact ⟨fun _ => 0, fun _ => 0, id, fun k => absurd k h⟩
  choose τ i y dat using ex
  obtain ⟨key, hkey⟩ : ∃ key : Finset (Fin n × Fin n) → ((Fin n → Fin 5) × ((Fin n → ℤ) × (Fin n → Fin n))) ×
      (Finset (Fin n × Fin n) × (Fin n → Finset (Fin n) × Finset (Fin n))),
      ∀ J, key J = ((τ J, (i J, y J)), (QGCW.inn J Thᶜ, mrow t (τ J) (i J) (rowf J Th))) := ⟨_, fun _ => rfl⟩
  obtain ⟨Js, hJs⟩ : ∃ Js : Finset (Finset (Fin n × Fin n)), Js = univ.filter fun J => IsDiag J ∧ ∀ e ∈ J, e.1 ∈ Thᶜ ∧ e.2 ∈ Thᶜ := ⟨_, rfl⟩
  obtain ⟨Fa, hFa⟩ : ∃ Fa : (Fin n → Fin 5) × ((Fin n → ℤ) × (Fin n → Fin n)) → Finset (Fin n → Finset (Fin n) × Finset (Fin n)),
      Fa = fun l => if (∀ v, l.1 v = 0 ↔ v ∈ Th) ∧ (∀ v, (l.1 v ≠ 0 ∧ l.1 v ≠ 1) ↔ v ∈ X ∪ D) then
        univ.filter (Fam12 t Th d (d - Thᶜ.card) (RW t Th n) l.1 l.2.1 l.2.2) else ∅ := ⟨_, rfl⟩
  have cFa : ∀ l, ((Fa l).card : ℝ) ≤ R := fun l => by
    rw [hFa]; dsimp only
    split_ifs with hl
    swap
    · rw [card_empty, Nat.cast_zero]; exact hR0
    have k1 := fam12_count (t := t) (Th := Th) (s := d) (β := d - Thᶜ.card) (𝓡 := RW t Th n) (τ := l.1) (i := l.2.1) (y := l.2.2) (μ := (m : ℝ))
      (G := 254 / 10 ^ 4 * n) (by positivity) hμ
      (fun j => (rowD_low (hμ j) n0.le hd' hμ1).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
      ((row12 n0.le hμ (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
      (by
        have h1 : Thᶜ.card ≤ d := by
          have : (Thᶜ.card : ℝ) ≤ d := by linarith
          exact_mod_cast this
        rw [Nat.cast_sub h1]; linarith)
    have e1 : (univ.filter fun v => l.1 v ≠ 0).card = Thᶜ.card := congrArg card (by ext v; simp [hl.1 v])
    have e2 : (univ.filter fun v => l.1 v ≠ 0 ∧ l.1 v ≠ 1).card = (X ∪ D).card := congrArg card (by
      ext v; rw [mem_filter, hl.2 v]; simp only [mem_univ, true_and])
    rw [e1, e2, ← hR] at k1
    exact k1
  have hims : (Good1 d k0 X D Y Th t).image key ⊆ (Lb n Thᶜ).biUnion fun l => {l} ×ˢ (Js ×ˢ Fa l) := fun p hp => by
    obtain ⟨J, hJ, rfl⟩ := mem_image.1 hp
    have h := dat J hJ
    obtain ⟨l0, l1, l2, l3⟩ := h.lab
    rw [hkey]
    refine mem_biUnion.2 ⟨(τ J, (i J, y J)), ?_, mem_product.2 ⟨mem_singleton_self _, mem_product.2 ⟨?_, ?_⟩⟩⟩
    · refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun v => ?_, mem_product.2 ⟨Fintype.mem_piFinset.2 fun v => ?_, Fintype.mem_piFinset.2 fun v => ?_⟩⟩
      · by_cases hv : v ∈ Th
        · simp [hv, (l0 v).2 hv]
        · simp [hv]
      · by_cases hv : v ∈ Th
        · simp [hv, (l3 v hv).1]
        · simp only [mem_compl, hv, not_false_eq_true, if_true]; exact l2 v
      · by_cases hv : v ∈ Th
        · simp [hv, (l3 v hv).2]
        · simp [hv]
    · rw [hJs]
      exact mem_filter.2 ⟨mem_univ _, h.dg.sub (filter_subset _ _), fun e he => (mem_filter.1 he).2⟩
    · rw [hFa]; dsimp only
      rw [if_pos ⟨l0, l1⟩]; exact mem_filter.2 ⟨mem_univ _, h.fam⟩
  have cJ : (Js.card : ℝ) ≤ C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) := by rw [hJs]; exact hsm n Thᶜ
  have hcard : (((Good1 d k0 X D Y Th t).image key).card : ℝ) ≤
      C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) * (30 * (n : ℝ)) ^ Thᶜ.card * R := by
    have h1 : (((Good1 d k0 X D Y Th t).image key).card : ℝ) ≤ ∑ l ∈ Lb n Thᶜ, (Js.card : ℝ) * (Fa l).card := by
      refine (Nat.cast_le.2 ((card_le_card hims).trans card_biUnion_le)).trans (le_of_eq ?_)
      push_cast
      exact sum_congr rfl fun l _ => by rw [card_product, card_product, card_singleton]; push_cast; ring
    refine h1.trans ((sum_le_card_nsmul _ _ (Js.card * R) fun l _ => mul_le_mul_of_nonneg_left (cFa l) (Nat.cast_nonneg _)).trans ?_)
    rw [nsmul_eq_mul, Lb_card]
    have h2 := mul_le_mul_of_nonneg_right cJ (show 0 ≤ (30 * (n : ℝ)) ^ Thᶜ.card * R by positivity)
    linarith
  refine wcount (Good1 d k0 X D Y Th t) (fun J => (FreeX X D Y t J).card) key (fun J w x => wrf (Wg t Th X (τ J) (i J) J) X J (w, x)) X
    (c := cc n) (by linarith) (fun J _ w x hx => ?_) (fun J hJ => ?_) (fun J1 h1 J2 h2 e1 e2 => ?_) (by convert hcard) ?_
  · by_contra k; exact hx (wrf_ne k).2
  · refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card fun w hw => ?_)) _) (dat J hJ).lost
    exact Wg_iff.2 (mem_filter.1 hw).2
  · have e4 : ∀ w x, wrf (Wg t Th X (τ J1) (i J1) J1) X J1 (w, x) = wrf (Wg t Th X (τ J2) (i J2) J2) X J2 (w, x) := fun w x => congrFun (congrFun e2 w) x
    have e3 : Wg t Th X (τ J1) (i J1) J1 = Wg t Th X (τ J2) (i J2) J2 := by
      ext w; rw [Wg_iff, Wg_iff]
      rw [show (fun x => wrf (Wg t Th X (τ J1) (i J1) J1) X J1 (w, x)) = fun x => wrf (Wg t Th X (τ J2) (i J2) J2) X J2 (w, x) from funext (e4 w)]
    rw [hkey, hkey] at e1
    simp only [Prod.mk.injEq] at e1
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := e1
    have d2 := dat J2 h2
    rw [← a1, ← a2, ← a3] at d2
    rw [← a1, ← a2] at a5 e3 e4
    exact dat_inj (dat J1 h1) d2 a4 a5 e3 (funext fun ⟨w, x⟩ => e4 w x)
  · exact table_small hq hn hX (Nat.le_ceil _)

end
end QGCR
#print axioms QGCR.dat_ex
#print axioms QGCR.dat_inj
#print axioms QGCR.gain_keys
