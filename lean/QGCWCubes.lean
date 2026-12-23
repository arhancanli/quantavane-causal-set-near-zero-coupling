import QGCFLinks

/-! # Diagrams, conflicts, free links (Lemmas 1 and 2 of the paper, version 1.0, link action)

`Finset (V × V)` is a digraph. `Rp H a b`: directed path of length at least 1; `Rs H a b`: length at least 0.
`IsDiag H`: acyclic and without a bypass (a path `p ⇝ m ⇝ q` next to an edge `(p, q)`).
The structural lemmas hold for every finite `V` and every level function `s : V → ℤ`. -/

namespace QGCW
open Finset Relation
open scoped Classical
noncomputable section

section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev E (H : Finset (V × V)) (a b : V) : Prop := (a, b) ∈ H
abbrev Rp (H : Finset (V × V)) (a b : V) : Prop := TransGen (E H) a b
abbrev Rs (H : Finset (V × V)) (a b : V) : Prop := ReflTransGen (E H) a b

/-- Hasse diagram: no closed path, no bypass of an edge. -/
def IsDiag (H : Finset (V × V)) : Prop :=
  (∀ a, ¬ Rp H a a) ∧ ∀ p q, (p, q) ∈ H → ∀ m, Rp H p m → ¬ Rp H m q

/-- Edges touching `X`. -/
def touch (H : Finset (V × V)) (X : Finset V) : Finset (V × V) := H.filter fun e => e.1 ∈ X ∨ e.2 ∈ X

/-- No conflict (C2), (C3) in `W` with respect to `J`. -/
def NoConf (J : Finset (V × V)) (s : V → ℤ) (W : Finset V) : Prop :=
  (∀ x ∈ W, ∀ y ∈ W, Rp J x y → s x < s y) ∧
  ∀ x ∈ W, ∀ y ∈ W, ∀ p q, (p, q) ∈ J → Rs J p x → Rs J y q → s y < s x + 2

/-- (K2) and (K4): the edges inside `W` are standard, no conflict through the complement. -/
structure Lay (H : Finset (V × V)) (s : V → ℤ) (W : Finset V) : Prop where
  std : ∀ u v, (u, v) ∈ H → u ∈ W → v ∈ W → s v = s u + 1
  conf : NoConf (touch H Wᶜ) s W

/-- Standard pairs inside `W`. -/
def Es (s : V → ℤ) (W : Finset V) : Finset (V × V) := (W ×ˢ W).filter fun e => s e.2 = s e.1 + 1

/-- Free pairs. -/
def Fr (J : Finset (V × V)) (s : V → ℤ) (W : Finset V) : Finset (V × V) :=
  (Es s W).filter fun e => ¬ Rp J e.1 e.2 ∧ ∀ p q, (p, q) ∈ J → ¬ (Rs J p e.1 ∧ Rs J e.2 q)

theorem mem_touch {H : Finset (V × V)} {X : Finset V} {a b : V} :
    (a, b) ∈ touch H X ↔ (a, b) ∈ H ∧ (a ∈ X ∨ b ∈ X) := by simp [touch]

theorem mem_Es {s : V → ℤ} {W : Finset V} {a b : V} :
    (a, b) ∈ Es s W ↔ (a ∈ W ∧ b ∈ W) ∧ s b = s a + 1 := by simp [Es]

theorem mem_Fr {J : Finset (V × V)} {s : V → ℤ} {W : Finset V} {a b : V} :
    (a, b) ∈ Fr J s W ↔ (a, b) ∈ Es s W ∧ ¬ Rp J a b ∧ ∀ p q, (p, q) ∈ J → ¬ (Rs J p a ∧ Rs J b q) := by
  simp [Fr]

theorem touch_sub (H : Finset (V × V)) (X : Finset V) : touch H X ⊆ H := filter_subset _ _

theorem Rp_mono {H H' : Finset (V × V)} (h : H ⊆ H') {a b : V} (p : Rp H a b) : Rp H' a b :=
  TransGen.mono (fun _ _ e => h e) _ _ p

theorem Rs_mono {H H' : Finset (V × V)} (h : H ⊆ H') {a b : V} (p : Rs H a b) : Rs H' a b :=
  ReflTransGen.mono (fun _ _ e => h e) _ _ p

theorem Rs_cases {H : Finset (V × V)} {a b : V} (p : Rs H a b) : a = b ∨ Rp H a b := by
  rcases reflTransGen_iff_eq_or_transGen.1 p with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

theorem IsDiag.sub {H H' : Finset (V × V)} (h : IsDiag H) (hs : H' ⊆ H) : IsDiag H' :=
  ⟨fun a p => h.1 a (Rp_mono hs p), fun p q e m h1 h2 => h.2 p q (hs e) m (Rp_mono hs h1) (Rp_mono hs h2)⟩

/-- Along a walk that starts in `W` the levels of the visited elements of `W` increase strictly. -/
theorem walk {H : Finset (V × V)} {s : V → ℤ} {W : Finset V} (h : Lay H s W) {x y : V} (hx : x ∈ W)
    (p : Rp H x y) : (y ∈ W → s x < s y) ∧
      (y ∉ W → ∃ w ∈ W, s x ≤ s w ∧ Rp (touch H Wᶜ) w y) := by
  induction p with
  | single hb =>
    refine ⟨fun hy => ?_, fun hy => ⟨x, hx, le_rfl, TransGen.single (mem_touch.2 ⟨hb, Or.inr (mem_compl.2 hy)⟩)⟩⟩
    have := h.std _ _ hb hx hy; omega
  | tail hab hbc ih =>
    rename_i b c
    by_cases hb : b ∈ W
    · have h1 := ih.1 hb
      refine ⟨fun hc => ?_, fun hc => ⟨b, hb, h1.le, TransGen.single (mem_touch.2 ⟨hbc, Or.inr (mem_compl.2 hc)⟩)⟩⟩
      have := h.std _ _ hbc hb hc; omega
    · obtain ⟨w, hw, h1, h2⟩ := ih.2 hb
      have h3 : Rp (touch H Wᶜ) w c := h2.tail (mem_touch.2 ⟨hbc, Or.inl (mem_compl.2 hb)⟩)
      exact ⟨fun hc => lt_of_le_of_lt h1 (h.conf.1 w hw c hc h3), fun _ => ⟨w, hw, h1, h3⟩⟩

/-- First visit to `W`. -/
theorem first {H : Finset (V × V)} {s : V → ℤ} {W : Finset V} (h : Lay H s W) {p x : V} (hx : x ∈ W)
    (hp : Rs H p x) : ∃ x' ∈ W, Rs (touch H Wᶜ) p x' ∧ (x' = x ∨ s x' < s x) := by
  induction hp using ReflTransGen.head_induction_on with
  | refl => exact ⟨x, hx, .refl, Or.inl rfl⟩
  | head h1 h2 ih =>
    rename_i a c
    by_cases ha : a ∈ W
    · exact ⟨a, ha, .refl, Or.inr ((walk h ha (TransGen.head' h1 h2)).1 hx)⟩
    · obtain ⟨x', hx', h3, h4⟩ := ih
      exact ⟨x', hx', h3.head (mem_touch.2 ⟨h1, Or.inl (mem_compl.2 ha)⟩), h4⟩

/-- Last visit to `W`. -/
theorem last {H : Finset (V × V)} {s : V → ℤ} {W : Finset V} (h : Lay H s W) {y q : V} (hy : y ∈ W)
    (hp : Rs H y q) : ∃ y' ∈ W, Rs (touch H Wᶜ) y' q ∧ (y' = y ∨ s y < s y') := by
  induction hp with
  | refl => exact ⟨y, hy, .refl, Or.inl rfl⟩
  | tail h1 h2 ih =>
    rename_i b c
    by_cases hc : c ∈ W
    · exact ⟨c, hc, .refl, Or.inr ((walk h hy (TransGen.tail' h1 h2)).1 hc)⟩
    · obtain ⟨y', hy', h3, h4⟩ := ih
      exact ⟨y', hy', h3.tail (mem_touch.2 ⟨h2, Or.inr (mem_compl.2 hc)⟩), h4⟩

/-- **Lemma 1.** Enlarging the exceptional set creates no conflict. -/
theorem noConf_mono {H : Finset (V × V)} {s : V → ℤ} {W X : Finset V} (h : Lay H s W) (hX : Wᶜ ⊆ X) :
    NoConf (touch H X) s Xᶜ := by
  have hW : ∀ {x}, x ∈ Xᶜ → x ∈ W := fun {x} hx => by
    by_contra hc; exact (mem_compl.1 hx) (hX (mem_compl.2 hc))
  refine ⟨fun x hx y hy p => (walk h (hW hx) (Rp_mono (touch_sub _ _) p)).1 (hW hy), ?_⟩
  intro x hx y hy p q hpq h1 h2
  have hpq' := (mem_touch.1 hpq).1
  obtain ⟨x', hx', h3, h4⟩ := first h (hW hx) (Rs_mono (touch_sub _ _) h1)
  obtain ⟨y', hy', h5, h6⟩ := last h (hW hy) (Rs_mono (touch_sub _ _) h2)
  have h4' : s x' ≤ s x := by rcases h4 with h4 | h4; exacts [h4 ▸ le_rfl, h4.le]
  have h6' : s y ≤ s y' := by rcases h6 with h6 | h6; exacts [h6 ▸ le_rfl, h6.le]
  by_cases hin : p ∈ W ∧ q ∈ W
  · have h7 := h.std _ _ hpq' hin.1 hin.2
    have h8 : s p ≤ s x := by
      rcases Rs_cases (Rs_mono (touch_sub _ _) h1) with h8 | h8
      · exact h8 ▸ le_rfl
      · exact ((walk h hin.1 h8).1 (hW hx)).le
    have h9 : s y ≤ s q := by
      rcases Rs_cases (Rs_mono (touch_sub _ _) h2) with h9 | h9
      · exact h9 ▸ le_rfl
      · exact ((walk h (hW hy) h9).1 hin.2).le
    omega
  · have h7 : (p, q) ∈ touch H Wᶜ := mem_touch.2 ⟨hpq', by
      simp only [mem_compl]; tauto⟩
    have := h.conf.2 x' hx' y' hy' p q h7 h3 h5
    omega

/-- (K2), (K4) pass to smaller sets. -/
theorem Lay.sub {H : Finset (V × V)} {s : V → ℤ} {W W' : Finset V} (h : Lay H s W) (hs : W' ⊆ W) : Lay H s W' :=
  ⟨fun u v e hu hv => h.std u v e (hs hu) (hs hv), by
    have := noConf_mono h (compl_subset_compl.2 hs); rwa [compl_compl] at this⟩

/-- A path avoids the edges inside `W` or contains one. -/
theorem dich {H : Finset (V × V)} (W : Finset V) {a b : V} (p : Rp H a b) :
    Rp (touch H Wᶜ) a b ∨ ∃ u v, (u, v) ∈ H ∧ u ∈ W ∧ v ∈ W ∧ Rs H a u ∧ Rs H v b := by
  induction p with
  | single hb =>
    rename_i b
    by_cases hin : a ∈ W ∧ b ∈ W
    · exact Or.inr ⟨a, b, hb, hin.1, hin.2, .refl, .refl⟩
    · exact Or.inl (TransGen.single (mem_touch.2 ⟨hb, by simp only [mem_compl]; tauto⟩))
  | tail hab hbc ih =>
    rename_i b c
    by_cases hin : b ∈ W ∧ c ∈ W
    · exact Or.inr ⟨b, c, hbc, hin.1, hin.2, hab.to_reflTransGen, .refl⟩
    · rcases ih with ih | ⟨u, v, h1, h2, h3, h4, h5⟩
      · exact Or.inl (ih.tail (mem_touch.2 ⟨hbc, by simp only [mem_compl]; tauto⟩))
      · exact Or.inr ⟨u, v, h1, h2, h3, h4, h5.tail hbc⟩

theorem touch_union {J S : Finset (V × V)} {s : V → ℤ} {W : Finset V}
    (hT : ∀ u v, (u, v) ∈ J → u ∈ W → v ∉ W) (hS : S ⊆ Es s W) : touch (J ∪ S) Wᶜ = J := by
  ext ⟨a, b⟩
  rw [mem_touch, mem_union, mem_compl, mem_compl]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact h
    · have := (mem_Es.1 (hS h)).1; tauto
  · intro h; have := hT a b h; tauto

/-- `J ∪ S` satisfies (K2), (K4) if `S` is standard and `J` has no conflict. -/
theorem lay_union {J S : Finset (V × V)} {s : V → ℤ} {W : Finset V}
    (hT : ∀ u v, (u, v) ∈ J → u ∈ W → v ∉ W) (hc : NoConf J s W) (hS : S ⊆ Es s W) : Lay (J ∪ S) s W := by
  refine ⟨fun u v e hu hv => ?_, by rwa [touch_union hT hS]⟩
  rcases mem_union.1 e with e | e
  · exact absurd hv (hT u v e hu)
  · exact (mem_Es.1 (hS e)).2

/-- **Lemma 2 (cubes).** The diagrams over a conflict-free `J` form a full cube. -/
theorem cube {J S : Finset (V × V)} {s : V → ℤ} {W : Finset V} (hJ : IsDiag J)
    (hT : ∀ u v, (u, v) ∈ J → u ∈ W → v ∉ W) (hc : NoConf J s W) (hS : S ⊆ Es s W) :
    IsDiag (J ∪ S) ↔ S ⊆ Fr J s W := by
  have hJS : J ⊆ J ∪ S := subset_union_left
  constructor
  · rintro hD ⟨u, v⟩ he
    have hE := mem_Es.1 (hS he)
    have heU : (u, v) ∈ J ∪ S := mem_union_right _ he
    refine mem_Fr.2 ⟨hS he, fun h => ?_, fun p q hpq h => ?_⟩
    · rcases TransGen.head'_iff.1 h with ⟨m, h1, h2⟩
      rcases Rs_cases h2 with h3 | h3
      · subst h3; exact hT _ _ h1 hE.1.1 hE.1.2
      · exact hD.2 u v heU m (TransGen.single (hJS h1)) (Rp_mono hJS h3)
    · have h1 := Rs_mono hJS h.1
      have h2 := Rs_mono hJS h.2
      rcases Rs_cases h1 with h3 | h3
      · rcases Rs_cases h2 with h4 | h4
        · subst h3; subst h4; exact hT _ _ hpq hE.1.1 hE.1.2
        · exact hD.2 p q (hJS hpq) v (TransGen.tail' h1 heU) h4
      · exact hD.2 p q (hJS hpq) u h3 (TransGen.head' heU h2)
  · intro hF
    have hL := lay_union hT hc hS
    have ht := touch_union hT hS
    have hcyc : ∀ a, ¬ Rp (J ∪ S) a a := by
      intro a p
      rcases dich W p with h | ⟨u, v, h1, h2, h3, h4, h5⟩
      · rw [ht] at h; exact hJ.1 a h
      · exact lt_irrefl _ ((walk hL h2 ((TransGen.head' h1 h5).trans_left h4)).1 h2)
    refine ⟨hcyc, fun p q hpq m h1 h2 => ?_⟩
    -- an edge inside `W` on the path, or a path in `J`
    have key : (Rp J p m ∧ Rp J m q) ∨
        ∃ u v, (u, v) ∈ J ∪ S ∧ u ∈ W ∧ v ∈ W ∧ Rs (J ∪ S) p u ∧ Rs (J ∪ S) v q ∧ ¬ (p = u ∧ v = q) := by
      rcases dich W h1 with h | ⟨u, v, e, hu, hv, h4, h5⟩
      · rcases dich W h2 with h' | ⟨u, v, e, hu, hv, h4, h5⟩
        · rw [ht] at h h'; exact Or.inl ⟨h, h'⟩
        · refine Or.inr ⟨u, v, e, hu, hv, h1.to_reflTransGen.trans h4, h5, fun hh => ?_⟩
          rw [← hh.1] at h4; exact hcyc p (h1.trans_left h4)
      · refine Or.inr ⟨u, v, e, hu, hv, h4, h5.trans h2.to_reflTransGen, fun hh => ?_⟩
        rw [hh.2] at h5; exact hcyc q (TransGen.trans_right h5 h2)
    rcases mem_union.1 hpq with hpJ | hpS
    · rcases key with ⟨h3, h4⟩ | ⟨u, v, e, hu, hv, h4, h5, -⟩
      · exact hJ.2 p q hpJ m h3 h4
      · have heS : (u, v) ∈ S := by
          rcases mem_union.1 e with e | e
          · exact absurd hv (hT _ _ e hu)
          · exact e
        have h6 := (mem_Es.1 (hS heS)).2
        obtain ⟨x, hx, h7, h8⟩ := first hL hu h4
        obtain ⟨y, hy, h9, h10⟩ := last hL hv h5
        rw [ht] at h7 h9
        have h11 := hc.2 x hx y hy p q hpJ h7 h9
        rcases h8 with h8 | h8
        · rcases h10 with h10 | h10
          · subst h8; subst h10; exact (mem_Fr.1 (hF heS)).2.2 p q hpJ ⟨h7, h9⟩
          · subst h8; omega
        · rcases h10 with h10 | h10
          · subst h10; omega
          · omega
    · have hE := mem_Es.1 (hS hpS)
      rcases key with ⟨h3, h4⟩ | ⟨u, v, e, hu, hv, h4, h5, hne⟩
      · exact (mem_Fr.1 (hF hpS)).2.1 (h3.trans h4)
      · have h6 := hL.std _ _ e hu hv
        have h7 : p = u ∨ s p < s u := (Rs_cases h4).imp id fun h => (walk hL hE.1.1 h).1 hu
        have h8 : v = q ∨ s v < s q := (Rs_cases h5).imp id fun h => (walk hL hv h).1 hE.1.2
        rcases h7 with h7 | h7
        · rcases h8 with h8 | h8
          · exact hne ⟨h7, h8⟩
          · subst h7; omega
        · rcases h8 with h8 | h8
          · subst h8; omega
          · omega

/-- The weighted sum over one cube. -/
theorem cube_sum {J : Finset (V × V)} {s : V → ℤ} {W : Finset V} (hJ : IsDiag J)
    (hT : ∀ u v, (u, v) ∈ J → u ∈ W → v ∉ W) (hc : NoConf J s W) (z : ℂ) :
    ∑ S ∈ (Es s W).powerset.filter (fun S => IsDiag (J ∪ S)), z ^ S.card = (1 + z) ^ (Fr J s W).card := by
  have h : (Es s W).powerset.filter (fun S => IsDiag (J ∪ S)) = (Fr J s W).powerset := by
    ext S
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => (cube hJ hT hc h.1).1 h.2, fun h =>
      ⟨h.trans (filter_subset _ _), (cube hJ hT hc (h.trans (filter_subset _ _))).2 h⟩⟩
  rw [h, add_comm, ← Finset.sum_pow_mul_eq_add_pow]
  simp

end gen

/-! ## Labelled orders and their diagrams -/
open QGCF
variable {n : ℕ}

/-- All diagrams on `Fin n`. -/
def diags (n : ℕ) : Finset (Rel n) := univ.filter IsDiag

theorem mem_diags {H : Rel n} : H ∈ diags n ↔ IsDiag H := by simp [diags]

/-- The order generated by a digraph. -/
def cl (H : Rel n) : Rel n := univ.filter fun p => Rp H p.1 p.2

theorem mem_cl {H : Rel n} {a b : Fin n} : (a, b) ∈ cl H ↔ Rp H a b := by simp [cl]

theorem isOrd_cl {H : Rel n} (h : IsDiag H) : IsOrd (cl H) :=
  ⟨fun a ha => h.1 a (mem_cl.1 ha), fun _ _ _ h1 h2 => mem_cl.2 ((mem_cl.1 h1).trans (mem_cl.1 h2))⟩

theorem links_cl {H : Rel n} (h : IsDiag H) : links (cl H) = H := by
  ext ⟨a, b⟩
  rw [mem_links, mem_cl]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨m, h3, h4⟩ := TransGen.head'_iff.1 h1
    rcases Rs_cases h4 with h5 | h5
    · exact h5 ▸ h3
    · exact absurd ⟨mem_cl.2 (TransGen.single h3), mem_cl.2 h5⟩ (h2 m)
  · exact fun h1 => ⟨TransGen.single h1, fun m hm => h.2 a b h1 m (mem_cl.1 hm.1) (mem_cl.1 hm.2)⟩

theorem Rp_links {r : Rel n} (hr : IsOrd r) {a b : Fin n} (h : Rp (links r) a b) : (a, b) ∈ r := by
  induction h with
  | single h => exact (mem_links.1 h).1
  | tail _ h ih => exact hr.2 _ _ _ ih (mem_links.1 h).1

theorem isDiag_links {r : Rel n} (hr : IsOrd r) : IsDiag (links r) :=
  ⟨fun a h => hr.1 a (Rp_links hr h), fun p q h m h1 h2 =>
    (mem_links.1 h).2 m ⟨Rp_links hr h1, Rp_links hr h2⟩⟩

/-- The path sum over all labelled orders, link action. -/
def Z (n : ℕ) (z : ℂ) : ℂ := ∑ r ∈ orders n, z ^ Nj r 0

theorem Nj_zero (r : Rel n) : Nj r 0 = (links r).card := by
  unfold Nj links; congr 1; ext p; simp

/-- Orders and diagrams: the path sum is the sum over the diagrams. -/
theorem Z_eq (n : ℕ) (z : ℂ) : Z n z = ∑ H ∈ diags n, z ^ H.card := by
  refine sum_bij (fun r _ => links r) (fun r hr => mem_diags.2 (isDiag_links (mem_orders.1 hr)))
    (fun r hr r' hr' h => links_inj (mem_orders.1 hr) (mem_orders.1 hr') h)
    (fun H hH => ⟨cl H, mem_orders.2 (isOrd_cl (mem_diags.1 hH)), links_cl (mem_diags.1 hH)⟩)
    (fun r _ => by rw [Nj_zero])

end
end QGCW
#print axioms QGCW.noConf_mono
#print axioms QGCW.cube
#print axioms QGCW.cube_sum
#print axioms QGCW.Z_eq
