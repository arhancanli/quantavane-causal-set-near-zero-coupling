import QGCKBlk
import QGCWLow

/-! # Short intervals (Lemma 7 of the paper): the weight of the pairs with 1 to `K - 1` elements between

`Fac w H (u, v)`: factor of an ordered pair. `J`: edges touching the complement of `W`, `S`: free standard edges inside `W`.
`lo u`: lowest level in `W` reached from `u` in `J`; `hi v`: highest level in `W` from which `v` is reached. `dst (u, v) = hi v - lo u`. -/

namespace QGCW
open Finset Relation
open scoped Classical
noncomputable section
section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The elements between `u` and `v`. -/
def Btw (H : Finset (V × V)) (u v : V) : Finset V := univ.filter fun m => Rp H u m ∧ Rp H m v
theorem mem_Btw {H : Finset (V × V)} {u v m : V} : m ∈ Btw H u v ↔ Rp H u m ∧ Rp H m v := by simp [Btw]

def Fac (w : ℕ → ℂ) (H : Finset (V × V)) (p : V × V) : ℂ := if Rp H p.1 p.2 then w (Btw H p.1 p.2).card else 1
/-- The weight `∏_j w_j ^ N_j` of a diagram, as a product over all pairs. -/
def om (w : ℕ → ℂ) (H : Finset (V × V)) : ℂ := ∏ p : V × V, Fac w H p

structure Wt (K : ℕ) (δ : ℝ) (w : ℕ → ℂ) : Prop where
  zero : w 0 = 1
  big : ∀ j, K ≤ j → w j = 1
  one : ∀ j, ‖w j‖ = 1
  near : ∀ j, ‖w j - 1‖ ≤ δ

variable {K : ℕ} {δ : ℝ} {w : ℕ → ℂ}

theorem Fac_ne (hw : Wt K δ w) {H : Finset (V × V)} {p : V × V} (h : Fac w H p ≠ 1) :
    Rp H p.1 p.2 ∧ (Btw H p.1 p.2).card < K := by
  unfold Fac at h
  by_cases g : Rp H p.1 p.2
  · rw [if_pos g] at h; exact ⟨g, not_le.1 fun k => h (hw.big _ k)⟩
  · rw [if_neg g] at h; exact absurd rfl h

theorem Fac_norm (hw : Wt K δ w) (H : Finset (V × V)) (p : V × V) : ‖Fac w H p‖ = 1 := by
  unfold Fac; split_ifs
  · exact hw.one _
  · exact norm_one

theorem Fac_near (h0 : 0 ≤ δ) (hw : Wt K δ w) (H : Finset (V × V)) (p : V × V) : ‖Fac w H p - 1‖ ≤ δ := by
  unfold Fac; split_ifs
  · exact hw.near _
  · rw [sub_self, norm_zero]; exact h0

theorem om_norm (hw : Wt K δ w) (H : Finset (V × V)) : ‖om w H‖ = 1 := by
  unfold om; rw [norm_prod]; exact prod_eq_one fun p _ => Fac_norm hw H p

/-! ## Locality: only the edges on paths from `u` to `v` matter -/

theorem loc_up {H H' : Finset (V × V)} {u v : V} (h : ∀ a b, (a, b) ∈ H → Rs H u a → Rs H b v → (a, b) ∈ H') {m : V}
    (p : Rp H u m) : Rs H m v → Rp H' u m := by
  induction p with
  | single e => exact fun hm => .single (h _ _ e .refl hm)
  | tail p e ih => exact fun hm => (ih (hm.head e)).tail (h _ _ e p.to_reflTransGen hm)

theorem loc_dn {H H' : Finset (V × V)} {u v : V} (h : ∀ a b, (a, b) ∈ H → Rs H u a → Rs H b v → (a, b) ∈ H') {m : V}
    (p : Rp H m v) : Rs H u m → Rp H' m v := by
  refine TransGen.head_induction_on p (fun e => ?_) (fun e q ih => ?_)
  · exact fun hm => .single (h _ _ e hm .refl)
  · exact fun hm => TransGen.head (h _ _ e hm q.to_reflTransGen) (ih (hm.tail e))

theorem Fac_loc (w : ℕ → ℂ) {H H' : Finset (V × V)} (hs : H' ⊆ H) {p : V × V}
    (h : ∀ a b, (a, b) ∈ H → Rs H p.1 a → Rs H b p.2 → (a, b) ∈ H') : Fac w H p = Fac w H' p := by
  have h2 : Btw H p.1 p.2 = Btw H' p.1 p.2 := by
    ext m; rw [mem_Btw, mem_Btw]
    exact ⟨fun q => ⟨loc_up h q.1 q.2.to_reflTransGen, loc_dn h q.2 q.1.to_reflTransGen⟩,
      fun q => ⟨Rp_mono hs q.1, Rp_mono hs q.2⟩⟩
  unfold Fac
  by_cases g : Rp H p.1 p.2
  · rw [if_pos g, if_pos (loc_up h g .refl), h2]
  · rw [if_neg g, if_neg fun k => g (Rp_mono hs k)]

/-! ## Levels -/

def lo (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (u : V) : ℤ :=
  (insert (4 : ℤ) ((W.filter fun x => Rs J u x).image t)).min' (insert_nonempty _ _)
def hi (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (v : V) : ℤ :=
  (insert (-1 : ℤ) ((W.filter fun x => Rs J x v).image t)).max' (insert_nonempty _ _)
def Au (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (u : V) : Finset V := W.filter fun x => Rs J u x ∧ t x = lo J t W u
def Ad (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (v : V) : Finset V := W.filter fun x => Rs J x v ∧ t x = hi J t W v

theorem mem_Au {J : Finset (V × V)} {t : V → ℤ} {W : Finset V} {u x : V} : x ∈ Au J t W u ↔ x ∈ W ∧ Rs J u x ∧ t x = lo J t W u := by
  simp [Au]
theorem mem_Ad {J : Finset (V × V)} {t : V → ℤ} {W : Finset V} {v x : V} : x ∈ Ad J t W v ↔ x ∈ W ∧ Rs J x v ∧ t x = hi J t W v := by
  simp [Ad]

theorem lo_le {J : Finset (V × V)} {t : V → ℤ} {W : Finset V} {u x : V} (hx : x ∈ W) (h : Rs J u x) : lo J t W u ≤ t x :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem t (mem_filter.2 ⟨hx, h⟩)))
theorem le_hi {J : Finset (V × V)} {t : V → ℤ} {W : Finset V} {v x : V} (hx : x ∈ W) (h : Rs J x v) : t x ≤ hi J t W v :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem t (mem_filter.2 ⟨hx, h⟩)))

theorem lo_spec (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (u : V) : lo J t W u = 4 ∨ (Au J t W u).Nonempty := by
  have h : lo J t W u ∈ insert (4 : ℤ) ((W.filter fun x => Rs J u x).image t) := min'_mem _ _
  rcases mem_insert.1 h with h | h
  · exact Or.inl h
  · obtain ⟨x, hx, e⟩ := mem_image.1 h
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact Or.inr ⟨x, mem_Au.2 ⟨h1, h2, e⟩⟩
theorem hi_spec (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (v : V) : hi J t W v = -1 ∨ (Ad J t W v).Nonempty := by
  have h : hi J t W v ∈ insert (-1 : ℤ) ((W.filter fun x => Rs J x v).image t) := max'_mem _ _
  rcases mem_insert.1 h with h | h
  · exact Or.inl h
  · obtain ⟨x, hx, e⟩ := mem_image.1 h
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact Or.inr ⟨x, mem_Ad.2 ⟨h1, h2, e⟩⟩

/-- `J`: diagram whose edges all have an end outside `W`, no conflict in `W`; `S`: free edges. -/
structure Cub (J S : Finset (V × V)) (t : V → ℤ) (W : Finset V) : Prop where
  dJ : IsDiag J
  tr : ∀ u v, (u, v) ∈ J → u ∈ W → v ∉ W
  nc : NoConf J t W
  rg : ∀ v, 0 ≤ t v ∧ t v ≤ 3
  sb : S ⊆ Fr J t W

variable {J S : Finset (V × V)} {t : V → ℤ} {W : Finset V}

theorem Cub.of (h : Cub J S t W) {S' : Finset (V × V)} (hs : S' ⊆ Fr J t W) : Cub J S' t W := ⟨h.dJ, h.tr, h.nc, h.rg, hs⟩
theorem Cub.es (h : Cub J S t W) : S ⊆ Es t W := h.sb.trans (filter_subset _ _)
theorem Cub.lay (h : Cub J S t W) : Lay (J ∪ S) t W := lay_union h.tr h.nc h.es
theorem Cub.tch (h : Cub J S t W) : touch (J ∪ S) Wᶜ = J := touch_union h.tr h.es
theorem Cub.diag (h : Cub J S t W) : IsDiag (J ∪ S) := (cube h.dJ h.tr h.nc h.es).2 h.sb
theorem Cub.std (h : Cub J S t W) {a b : V} (e : (a, b) ∈ S) : (a ∈ W ∧ b ∈ W) ∧ t b = t a + 1 := mem_Es.1 (h.es e)

theorem Cub.lo_rg (h : Cub J S t W) (u : V) : 0 ≤ lo J t W u := by
  rcases lo_spec J t W u with g | ⟨x, hx⟩
  · omega
  · have := (mem_Au.1 hx).2.2; have := h.rg x; omega
theorem Cub.hi_rg (h : Cub J S t W) (v : V) : hi J t W v ≤ 3 := by
  rcases hi_spec J t W v with g | ⟨x, hx⟩
  · omega
  · have := (mem_Ad.1 hx).2.2; have := h.rg x; omega

theorem Cub.up_lo (h : Cub J S t W) {u a : V} (ha : a ∈ W) (h1 : Rs (J ∪ S) u a) :
    lo J t W u ≤ t a ∧ (t a = lo J t W u → a ∈ Au J t W u) := by
  obtain ⟨x, hx, h2, h3⟩ := first h.lay ha h1
  rw [h.tch] at h2
  have h4 := lo_le (t := t) hx h2
  rcases h3 with h3 | h3
  · subst h3; exact ⟨h4, fun e => mem_Au.2 ⟨ha, h2, e⟩⟩
  · exact ⟨by omega, fun e => by exfalso; omega⟩
theorem Cub.dn_hi (h : Cub J S t W) {v b : V} (hb : b ∈ W) (h1 : Rs (J ∪ S) b v) :
    t b ≤ hi J t W v ∧ (t b = hi J t W v → b ∈ Ad J t W v) := by
  obtain ⟨x, hx, h2, h3⟩ := last h.lay hb h1
  rw [h.tch] at h2
  have h4 := le_hi (t := t) hx h2
  rcases h3 with h3 | h3
  · subst h3; exact ⟨h4, fun e => mem_Ad.2 ⟨hb, h2, e⟩⟩
  · exact ⟨by omega, fun e => by exfalso; omega⟩

/-- An edge of `S` on a path from `u` to `v`. -/
theorem Cub.step (h : Cub J S t W) {u v a b : V} (e : (a, b) ∈ S) (h1 : Rs (J ∪ S) u a) (h2 : Rs (J ∪ S) b v) :
    lo J t W u ≤ t a ∧ t b = t a + 1 ∧ t b ≤ hi J t W v ∧ (t a = lo J t W u → a ∈ Au J t W u) ∧
      (t b = hi J t W v → b ∈ Ad J t W v) := by
  obtain ⟨⟨ha, hb⟩, hs⟩ := h.std e
  exact ⟨(h.up_lo ha h1).1, hs, (h.dn_hi hb h2).1, (h.up_lo ha h1).2, (h.dn_hi hb h2).2⟩

theorem Cub.lo_self (h : Cub J S t W) {u : V} (hu : u ∈ W) : lo J t W u = t u := by
  refine le_antisymm (lo_le hu .refl) ?_
  rcases lo_spec J t W u with g | ⟨x, hx⟩
  · have := h.rg u; omega
  · obtain ⟨h1, h2, h3⟩ := mem_Au.1 hx
    rcases Rs_cases h2 with h4 | h4
    · rw [← h3, h4]
    · have := h.nc.1 u hu x h1 h4; omega
theorem Cub.hi_self (h : Cub J S t W) {v : V} (hv : v ∈ W) : hi J t W v = t v := by
  refine le_antisymm ?_ (le_hi hv .refl)
  rcases hi_spec J t W v with g | ⟨x, hx⟩
  · have := h.rg v; omega
  · obtain ⟨h1, h2, h3⟩ := mem_Ad.1 hx
    rcases Rs_cases h2 with h4 | h4
    · rw [← h3, h4]
    · have := h.nc.1 x h1 v hv h4; omega

/-! ## The four classes of pairs -/

def dst (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (p : V × V) : ℤ := hi J t W p.2 - lo J t W p.1
def P0 (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) : Finset (V × V) :=
  univ.filter fun p => dst J t W p ≤ 0 ∨ (dst J t W p = 1 ∧ p.1 ∈ W ∧ p.2 ∈ W)
def P1 (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) : Finset (V × V) :=
  univ.filter fun p => dst J t W p = 1 ∧ ¬ (p.1 ∈ W ∧ p.2 ∈ W)
def P2 (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) : Finset (V × V) := univ.filter fun p => dst J t W p = 2
def P3 (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) : Finset (V × V) := univ.filter fun p => 3 ≤ dst J t W p

theorem om_split (w : ℕ → ℂ) (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (H : Finset (V × V)) :
    om w H = (∏ p ∈ P0 J t W, Fac w H p) * ((∏ p ∈ P1 J t W, Fac w H p) * ∏ p ∈ P2 J t W, Fac w H p) * ∏ p ∈ P3 J t W, Fac w H p := by
  unfold om P0 P1 P2 P3
  rw [prod_filter, prod_filter, prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  obtain ⟨d, hd⟩ : ∃ d, d = dst J t W p := ⟨_, rfl⟩
  rw [← hd]
  rcases (show d ≤ 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with g | g | g | g
  · rw [if_pos (Or.inl g), if_neg (fun k => by have := k.1; omega), if_neg (by omega), if_neg (by omega)]; ring
  · by_cases k : p.1 ∈ W ∧ p.2 ∈ W
    · rw [if_pos (Or.inr ⟨g, k⟩), if_neg (fun q => q.2 k), if_neg (by omega), if_neg (by omega)]; ring
    · rw [if_neg (fun q => q.elim (fun q => by omega) fun q => k q.2), if_pos ⟨g, k⟩, if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg (fun q => q.elim (fun q => by omega) fun q => by have := q.1; omega), if_neg (fun k => by have := k.1; omega),
      if_pos g, if_neg (by omega)]; ring
  · rw [if_neg (fun q => q.elim (fun q => by omega) fun q => by have := q.1; omega), if_neg (fun k => by have := k.1; omega),
      if_neg (by omega), if_pos g]; ring

/-- Class 0: the factor is that of `J`. -/
theorem P0_fac (h : Cub J S t W) (hw0 : w 0 = 1) {p : V × V} (hp : p ∈ P0 J t W) : Fac w (J ∪ S) p = Fac w J p := by
  have hd := (mem_filter.1 hp).2
  unfold dst at hd
  by_cases hin : (p.1, p.2) ∈ S
  · rcases hd with hd | ⟨hd, hu, hv⟩
    · have := h.step (u := p.1) (v := p.2) hin .refl .refl; exfalso; omega
    · have hF := (mem_Fr.1 (h.sb hin)).2.1
      have h1 : Rp (J ∪ S) p.1 p.2 := .single (mem_union_right _ hin)
      have h2 : Btw (J ∪ S) p.1 p.2 = ∅ :=
        filter_eq_empty_iff.2 fun m _ hm => h.diag.2 _ _ (mem_union_right _ hin) m hm.1 hm.2
      unfold Fac; rw [if_pos h1, if_neg hF, h2, card_empty, hw0]
  · refine Fac_loc w subset_union_left fun a b e h1 h2 => ?_
    rcases mem_union.1 e with e | e
    · exact e
    · exfalso
      obtain ⟨g1, g2, g3, g4, g5⟩ := h.step e h1 h2
      rcases hd with hd | ⟨hd, hu, hv⟩
      · omega
      · have b1 := (mem_Au.1 (g4 (by omega))).2.1
        have b2 := (mem_Ad.1 (g5 (by omega))).2.1
        have a1 := h.lo_self hu
        have a2 := h.hi_self hv
        obtain ⟨⟨haW, hbW⟩, -⟩ := h.std e
        have c1 : p.1 = a := (Rs_cases b1).resolve_right fun q => by have := h.nc.1 _ hu _ haW q; omega
        have c2 : b = p.2 := (Rs_cases b2).resolve_right fun q => by have := h.nc.1 _ hbW _ hv q; omega
        exact hin (by rw [c1, ← c2]; exact e)

/-- Class 1: a block. -/
theorem P1_blk (hδ : 0 ≤ δ) (hw : Wt K δ w) (h0 : Cub J S t W) {p : V × V} (hp : p ∈ P1 J t W) :
    Blk (Fr J t W) (K * K) δ (fun S => Fac w (J ∪ S) p) := by
  have hd := (mem_filter.1 hp).2.1
  unfold dst at hd
  refine ⟨Au J t W p.1 ×ˢ Ad J t W p.2, fun S hS => ?_, fun S hS hn => ?_⟩
  · have h := h0.of hS
    show Fac w (J ∪ S) p = Fac w (J ∪ (S ∩ (Au J t W p.1 ×ˢ Ad J t W p.2))) p
    refine Fac_loc w (union_subset_union subset_rfl inter_subset_left) fun a b e h1 h2 => ?_
    rcases mem_union.1 e with e | e
    · exact mem_union_left _ e
    · obtain ⟨g1, g2, g3, g4, g5⟩ := h.step e h1 h2
      exact mem_union_right _ (mem_inter.2 ⟨e, mem_product.2 ⟨g4 (by omega), g5 (by omega)⟩⟩)
  · obtain ⟨g1, g2⟩ := Fac_ne hw (H := J ∪ S) (p := p) hn
    refine ⟨?_, Fac_near hδ hw _ _⟩
    have hsub : S ∩ (Au J t W p.1 ×ˢ Ad J t W p.2) ⊆ insert p.1 (Btw (J ∪ S) p.1 p.2) ×ˢ insert p.2 (Btw (J ∪ S) p.1 p.2) := by
      rintro ⟨a, b⟩ e
      obtain ⟨e1, e2⟩ := mem_inter.1 e
      obtain ⟨e3, e4⟩ := mem_product.1 e2
      have a1 : Rs (J ∪ S) p.1 a := Rs_mono subset_union_left (mem_Au.1 e3).2.1
      have b1 : Rs (J ∪ S) b p.2 := Rs_mono subset_union_left (mem_Ad.1 e4).2.1
      have ab : E (J ∪ S) a b := mem_union_right _ e1
      refine mem_product.2 ⟨?_, ?_⟩
      · rcases Rs_cases a1 with q | q
        · exact mem_insert.2 (Or.inl q.symm)
        · exact mem_insert_of_mem (mem_Btw.2 ⟨q, TransGen.head' ab b1⟩)
      · rcases Rs_cases b1 with q | q
        · exact mem_insert.2 (Or.inl q)
        · exact mem_insert_of_mem (mem_Btw.2 ⟨TransGen.tail' a1 ab, q⟩)
    refine (card_le_card hsub).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul ((card_insert_le _ _).trans g2) ((card_insert_le _ _).trans g2)

/-- The levels at which a pair of class 2 is exposed. -/
def Dp (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (p : V × V) : Finset V := Au J t W p.1 ∪ Ad J t W p.2

theorem touch_two (S : Finset (V × V)) {A B : Finset V} (h : A ⊆ B) : touch (touch S B) A = touch S A := touch_touch h

theorem P2_loc0 (w : ℕ → ℂ) (h : Cub J S t W) {p : V × V} (hp : p ∈ P2 J t W) :
    Fac w (J ∪ S) p = Fac w (J ∪ touch S (Dp J t W p)) p := by
  have hd := (mem_filter.1 hp).2
  unfold dst at hd
  refine Fac_loc w (union_subset_union subset_rfl (touch_sub _ _)) fun a b e h1 h2 => ?_
  rcases mem_union.1 e with e | e
  · exact mem_union_left _ e
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h.step e h1 h2
    refine mem_union_right _ (mem_touch.2 ⟨e, ?_⟩)
    rcases (show t a = lo J t W p.1 ∨ t b = hi J t W p.2 by omega) with q | q
    · exact Or.inl (mem_union_left _ (g4 q))
    · exact Or.inr (mem_union_right _ (g5 q))

theorem P2_loc (w : ℕ → ℂ) (h : Cub J S t W) {p : V × V} (hp : p ∈ P2 J t W) {B : Finset V} (hB : Dp J t W p ⊆ B) :
    Fac w (J ∪ S) p = Fac w (J ∪ touch S B) p := by
  rw [P2_loc0 w h hp, P2_loc0 w (h.of ((touch_sub S B).trans h.sb)) hp, touch_two S hB]

theorem P2_poor (hw : Wt K δ w) (h : Cub J S t W) {p : V × V} (hp : p ∈ P2 J t W) (hne : Fac w (J ∪ S) p ≠ 1) {a b : V}
    (ha : a ∈ Au J t W p.1) (hb : b ∈ Ad J t W p.2) : t b = t a + 2 ∧ (nb S a ∩ nb S b).card < K := by
  have hd := (mem_filter.1 hp).2
  unfold dst at hd
  obtain ⟨a1, a2, a3⟩ := mem_Au.1 ha
  obtain ⟨b1, b2, b3⟩ := mem_Ad.1 hb
  have e : t b = t a + 2 := by omega
  refine ⟨e, (card_le_card fun x hx => ?_).trans_lt (Fac_ne hw hne).2⟩
  obtain ⟨x1, x2⟩ := mem_inter.1 hx
  rcases mem_nb.1 x1 with x1 | x1 <;> rcases mem_nb.1 x2 with x2 | x2 <;> have y1 := (h.std x1).2 <;> have y2 := (h.std x2).2
  · exfalso; omega
  · have p1 : Rp (J ∪ S) p.1 x := TransGen.tail' (Rs_mono subset_union_left a2) (mem_union_right _ x1)
    have p2 : Rp (J ∪ S) x p.2 := TransGen.head' (mem_union_right _ x2) (Rs_mono subset_union_left b2)
    exact mem_Btw.2 ⟨p1, p2⟩
  · exfalso; omega
  · exfalso; omega

theorem P2_ne (h : Cub J S t W) {p : V × V} (hp : p ∈ P2 J t W) : (Au J t W p.1).Nonempty ∧ (Ad J t W p.2).Nonempty := by
  have hd := (mem_filter.1 hp).2
  unfold dst at hd
  have h1 := h.lo_rg p.1
  have h2 := h.hi_rg p.2
  exact ⟨(lo_spec J t W p.1).resolve_left fun k => by omega, (hi_spec J t W p.2).resolve_left fun k => by omega⟩

/-! ## The expansion over the pairs of class 2 -/

/-- Coefficient of the exposed set `Δ`. -/
def hD (w : ℕ → ℂ) (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (Δ : Finset V) (S : Finset (V × V)) : ℂ :=
  ∑ R ∈ (P2 J t W).powerset.filter (fun R => R.biUnion (Dp J t W) = Δ), ∏ p ∈ R, (Fac w (J ∪ S) p - 1)

theorem P2_expand (w : ℕ → ℂ) (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (S : Finset (V × V)) :
    ∏ p ∈ P2 J t W, Fac w (J ∪ S) p = ∑ Δ : Finset V, hD w J t W Δ S := by
  unfold hD
  rw [sum_fiberwise]
  have h := prod_add (fun p => Fac w (J ∪ S) p - 1) (fun _ => (1 : ℂ)) (P2 J t W)
  simp only [sub_add_cancel, prod_const_one, mul_one] at h
  exact h

theorem hD_loc (w : ℕ → ℂ) (h : Cub J S t W) {Δ B : Finset V} (hB : Δ ⊆ B) :
    hD w J t W Δ S = hD w J t W Δ (touch S B) := by
  refine sum_congr rfl fun R hR => prod_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hR
  rw [P2_loc w h (mem_powerset.1 h1 hp) (B := B) ((subset_biUnion_of_mem (Dp J t W) hp).trans (h2 ▸ hB))]

theorem hD_poor (hw : Wt K δ w) (h : Cub J S t W) {Δ : Finset V} (hne : hD w J t W Δ S ≠ 0) : Poor K S t Δ ∧ Δ ⊆ W := by
  obtain ⟨R, hR, hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨h1, h2⟩ := mem_filter.1 hR
  have hf : ∀ p ∈ R, Fac w (J ∪ S) p ≠ 1 := fun p hp k => hn (prod_eq_zero hp (by rw [k, sub_self]))
  have hin : ∀ p ∈ R, Dp J t W p ⊆ Δ := fun p hp => h2 ▸ subset_biUnion_of_mem (Dp J t W) hp
  constructor
  · intro x hx
    rw [← h2] at hx
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 hx
    have hp2 := mem_powerset.1 h1 hp
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := P2_ne h hp2
    rcases mem_union.1 hxp with k | k
    · obtain ⟨q1, q2⟩ := P2_poor hw h hp2 (hf p hp) k hb
      exact ⟨b, hin p hp (mem_union_right _ hb), fun e => by rw [e] at q1; omega, ⟨1, by omega⟩, q2⟩
    · obtain ⟨q1, q2⟩ := P2_poor hw h hp2 (hf p hp) ha k
      exact ⟨a, hin p hp (mem_union_left _ ha), fun e => by rw [e] at q1; omega, ⟨-1, by omega⟩, by rwa [inter_comm]⟩
  · rw [← h2]
    refine biUnion_subset.2 fun p _ => union_subset (filter_subset _ _) (filter_subset _ _)

theorem hD_empty (w : ℕ → ℂ) (h : Cub J S t W) : hD w J t W ∅ S = 1 := by
  have h1 : (P2 J t W).powerset.filter (fun R => R.biUnion (Dp J t W) = ∅) = {∅} := by
    ext R
    rw [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨k1, k2⟩
      by_contra hne
      obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨a, ha⟩ := (P2_ne h (k1 hp)).1
      have : a ∈ R.biUnion (Dp J t W) := mem_biUnion.2 ⟨p, hp, mem_union_left _ ha⟩
      rw [k2] at this; exact notMem_empty _ this
    · rintro rfl; exact ⟨empty_subset _, by simp⟩
  unfold hD; rw [h1, sum_singleton, prod_empty]

theorem hD_norm (hδ : 0 ≤ δ) (hw : Wt K δ w) (h : Cub J S t W) (Δ : Finset V) :
    ‖hD w J t W Δ S‖ ≤ (1 + δ) ^ ((Wᶜ ∪ Δ).card * (Wᶜ ∪ Δ).card) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (P2 J t W).filter fun p => Dp J t W p ⊆ Δ := ⟨_, rfl⟩
  have hQs : Q ⊆ (Wᶜ ∪ Δ) ×ˢ (Wᶜ ∪ Δ) := fun p hp => by
    rw [hQ] at hp
    obtain ⟨-, h2⟩ := mem_filter.1 hp
    refine mem_product.2 ⟨?_, ?_⟩
    · by_cases k : p.1 ∈ W
      · exact mem_union_right _ (h2 (mem_union_left _ (mem_Au.2 ⟨k, .refl, (h.lo_self k).symm⟩)))
      · exact mem_union_left _ (mem_compl.2 k)
    · by_cases k : p.2 ∈ W
      · exact mem_union_right _ (h2 (mem_union_right _ (mem_Ad.2 ⟨k, .refl, (h.hi_self k).symm⟩)))
      · exact mem_union_left _ (mem_compl.2 k)
  have h1 : ‖hD w J t W Δ S‖ ≤ ∑ R ∈ Q.powerset, δ ^ R.card := by
    unfold hD
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun R => δ ^ R.card) fun R _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (fun R hR => ?_) fun _ _ _ => by positivity))
    · rw [norm_prod, ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => Fac_near hδ hw _ _
    · obtain ⟨k1, k2⟩ := mem_filter.1 hR
      refine mem_powerset.2 fun p hp => ?_
      rw [hQ]; exact mem_filter.2 ⟨mem_powerset.1 k1 hp, k2 ▸ subset_biUnion_of_mem (Dp J t W) hp⟩
  rw [sum_pow_card] at h1
  refine h1.trans (pow_le_pow_right₀ (by linarith) ?_)
  have := card_le_card hQs
  rwa [card_product] at this

/-- Class 3: factor 1 if `S` is quasi-random and no element is low. -/
theorem P3_one (hw : Wt K δ w) (h : Cub J S t W) {d m : ℕ} (hd : Wᶜ.card + K + m ≤ d) (hdeg : ∀ u ∈ W, d ≤ (nb (J ∪ S) u).card)
    (hQ : QR S t W m) {p : V × V} (hp : p ∈ P3 J t W) : Fac w (J ∪ S) p = 1 := by
  by_contra hne
  obtain ⟨hR, hb⟩ := Fac_ne hw hne
  have hd3 := (mem_filter.1 hp).2
  unfold dst at hd3
  have r1 := h.lo_rg p.1
  have r2 := h.hi_rg p.2
  obtain ⟨a, ha⟩ := (lo_spec J t W p.1).resolve_left fun k => by omega
  obtain ⟨b, hb'⟩ := (hi_spec J t W p.2).resolve_left fun k => by omega
  obtain ⟨a1, a2, a3⟩ := mem_Au.1 ha
  obtain ⟨b1, b2, b3⟩ := mem_Ad.1 hb'
  have hL := h.lay
  have sN : ∀ u, d ≤ (nb (J ∪ S) u).card → d ≤ (nb (J ∪ S) u ∩ W).card + Wᶜ.card := fun u hu =>
    hu.trans ((card_le_card fun x hx => by rw [mem_union, mem_inter, mem_compl]; tauto).trans (card_union_le _ _))
  have c1 := sN a (hdeg a a1)
  have c2 := sN b (hdeg b b1)
  have c3 := card_le_card_sdiff_add_card (s := nb (J ∪ S) a ∩ W) (t := Btw (J ∪ S) p.1 p.2)
  obtain ⟨x, hx, y, hy, e⟩ := hQ 1 ((nb (J ∪ S) a ∩ W) \ Btw (J ∪ S) p.1 p.2) (fun x hx => by
      obtain ⟨x1, x2⟩ := mem_inter.1 (mem_sdiff.1 hx).1
      refine mem_Lv.2 ⟨x2, ?_⟩
      have := h.rg x
      rcases mem_nb.1 x1 with k | k
      · have := hL.std _ _ k a1 x2; omega
      · have := hL.std _ _ k x2 a1; omega) (nb (J ∪ S) b ∩ W) (fun x hx => by
      obtain ⟨x1, x2⟩ := mem_inter.1 hx
      refine mem_Lv.2 ⟨x2, ?_⟩
      have := h.rg x
      rcases mem_nb.1 x1 with k | k
      · have := hL.std _ _ k b1 x2; omega
      · have := hL.std _ _ k x2 b1; omega) (by omega) (by omega)
  obtain ⟨x0, x3⟩ := mem_sdiff.1 hx
  obtain ⟨x1, x2⟩ := mem_inter.1 x0
  obtain ⟨y1, y2⟩ := mem_inter.1 hy
  have q1 : E (J ∪ S) a x := by
    rcases mem_nb.1 x1 with k | k
    · exact k
    · have := hL.std _ _ k x2 a1; have := h.rg x; exfalso; omega
  have q2 : E (J ∪ S) y b := by
    rcases mem_nb.1 y1 with k | k
    · have := hL.std _ _ k b1 y2; have := h.rg y; exfalso; omega
    · exact k
  have q3 : E (J ∪ S) x y := mem_union_right _ e
  exact x3 (mem_Btw.2 ⟨TransGen.tail' (Rs_mono subset_union_left a2) q1,
    TransGen.head' q3 (ReflTransGen.head q2 (Rs_mono subset_union_left b2))⟩)

/-! ## The reduced weight -/

def omR (w : ℕ → ℂ) (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (H : Finset (V × V)) : ℂ :=
  (∏ p ∈ P0 J t W, Fac w J p) * ((∏ p ∈ P1 J t W, Fac w H p) * ∏ p ∈ P2 J t W, Fac w H p)

theorem omR_norm (hw : Wt K δ w) (J : Finset (V × V)) (t : V → ℤ) (W : Finset V) (H : Finset (V × V)) : ‖omR w J t W H‖ = 1 := by
  unfold omR
  rw [norm_mul, norm_mul, norm_prod, norm_prod, norm_prod, prod_eq_one fun p _ => Fac_norm hw _ p,
    prod_eq_one fun p _ => Fac_norm hw _ p, prod_eq_one fun p _ => Fac_norm hw _ p]; norm_num

/-- **Lemma 7.** The weight equals the reduced weight for typical quasi-random `S`. -/
theorem om_eq (hw : Wt K δ w) (h : Cub J S t W) {d m : ℕ} (hd : Wᶜ.card + K + m ≤ d) (hdeg : ∀ u ∈ W, d ≤ (nb (J ∪ S) u).card)
    (hQ : QR S t W m) : om w (J ∪ S) = omR w J t W (J ∪ S) := by
  rw [om_split w J t W, prod_congr rfl fun p hp => P0_fac h hw.zero hp, prod_eq_one fun p hp => P3_one hw h hd hdeg hQ hp, mul_one]
  rfl

theorem omR_expand (hw : Wt K δ w) (h : Cub J S t W) : omR w J t W (J ∪ S) = (∏ p ∈ P0 J t W, Fac w J p) *
    ∑ Δ ∈ W.powerset, (∏ p ∈ P1 J t W, Fac w (J ∪ S) p) * hD w J t W Δ S := by
  unfold omR
  rw [P2_expand, ← mul_sum]
  congr 2
  exact (sum_subset (subset_univ _) fun Δ _ hn => by_contra fun k => hn (mem_powerset.2 (hD_poor hw h k).2)).symm

end gen
end
end QGCW
#print axioms QGCW.P1_blk
#print axioms QGCW.hD_poor
#print axioms QGCW.hD_norm
#print axioms QGCW.om_eq
#print axioms QGCW.omR_expand
