import QGCRAReason
import QGCRARows
import QGCRCost
import QGCRB1

/-! # Lemma "stage1" of the paper: many exceptional elements, first stage

The core of the Lean files counts the degree in `[n]` (not in the core), so a partner has `a - 2 η - r` known columns; `r = 0.02` (paper `0.0161`).
Only the bound of stage 2 enters `κ`, so the larger `r` does no harm. -/

namespace QGCR
open Finset Filter QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The blocks of an element `x`: the pairs with `K`, in the order (even, odd). -/
def Bk (t : Fin n → ℤ) (x : Fin n) (K : Finset (Fin n)) : Finset (Fin n × Fin n) := if t x % 2 = 0 then {x} ×ˢ K else K ×ˢ {x}

theorem mem_Bk {t : Fin n → ℤ} {x : Fin n} {K : Finset (Fin n)} {e : Fin n × Fin n} :
    e ∈ Bk t x K ↔ (t x % 2 = 0 ∧ e.1 = x ∧ e.2 ∈ K) ∨ (¬ t x % 2 = 0 ∧ e.1 ∈ K ∧ e.2 = x) := by
  unfold Bk; split_ifs with h
  · rw [mem_product, mem_singleton]; tauto
  · rw [mem_product, mem_singleton]; tauto

theorem Bk_card (t : Fin n → ℤ) (x : Fin n) (K : Finset (Fin n)) : (Bk t x K).card = K.card := by
  unfold Bk; split_ifs <;> simp

/-- **Costs at the rows of `R`**, for given edges `J` at the complement of the core. -/
theorem block_count {t : Fin n → ℤ} {W R : Finset (Fin n)} (hRW : R ⊆ W) (K : Fin n → Finset (Fin n)) (hK : ∀ x ∈ R, K x ⊆ side t W (t x) \ R)
    (k : Fin n → ℕ) (c : Fin n → ℝ)
    (hc : ∀ x ∈ R, (((Bk t x (K x)).powerset.filter fun S => S.card ≤ k x).card : ℝ) ≤ (2 : ℝ) ^ (((Bk t x (K x)).card : ℝ) - c x))
    (F : Finset (Finset (Fin n × Fin n))) (J : Finset (Fin n × Fin n))
    (hF : ∀ H ∈ F, QGCW.inn H W ⊆ Es t W ∧ touch H Wᶜ = J ∧ ∀ x ∈ R, (nb H x ∩ K x).card ≤ k x) :
    (F.card : ℝ) ≤ (2 : ℝ) ^ (((Pev t W).card : ℝ) * (Pod t W).card - ∑ x ∈ R, c x) := by
  have pe : ∀ v, v ∈ Pev t W ↔ v ∈ W ∧ t v % 2 = 0 := fun v => by rw [Pev, mem_filter, Int.even_iff]
  have po : ∀ v, v ∈ Pod t W ↔ v ∈ W ∧ t v % 2 = 1 := fun v => by rw [Pod, mem_filter, Int.not_even_iff]
  have hK' : ∀ x ∈ R, ∀ w ∈ K x, w ∈ W ∧ (t w - t x) % 2 = 1 ∧ w ∉ R := fun x hx w hw => by
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 (hK x hx hw)
    obtain ⟨a1, a2⟩ := mem_filter.1 a
    exact ⟨a1, Int.odd_iff.1 a2, b⟩
  have h := add_cost (fun x => Bk t x (K x)) (fun x => (Bk t x (K x)).powerset.filter fun S => S.card ≤ k x) c R (Pev t W ×ˢ Pod t W)
    (fun x hx e he => by
      rcases mem_Bk.1 he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · obtain ⟨g1, g2, -⟩ := hK' x hx _ h3
        exact mem_product.2 ⟨(pe _).2 ⟨h2 ▸ hRW hx, by rw [h2]; exact h1⟩, (po _).2 ⟨g1, by omega⟩⟩
      · obtain ⟨g1, g2, -⟩ := hK' x hx _ h2
        exact mem_product.2 ⟨(pe _).2 ⟨g1, by omega⟩, (po _).2 ⟨h3 ▸ hRW hx, by rw [h3]; omega⟩⟩)
    (fun x hx y hy hxy => disjoint_left.2 fun e he he' => by
      rcases mem_Bk.1 he with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;> rcases mem_Bk.1 he' with ⟨-, h2', h3'⟩ | ⟨-, h2', h3'⟩
      · exact hxy (h2.symm.trans h2')
      · exact (hK' y hy _ h2').2.2 (h2 ▸ hx)
      · exact (hK' x hx _ h2).2.2 (h2' ▸ hy)
      · exact hxy (h3.symm.trans h3')) hc
  have h1 : F.card ≤ ((Pev t W ×ˢ Pod t W).powerset.filter fun S => ∀ x ∈ R, S ∩ Bk t x (K x) ∈
      (Bk t x (K x)).powerset.filter fun S => S.card ≤ k x).card := by
    refine card_le_card_of_injOn (fun H => (Pev t W ×ˢ Pod t W).filter fun e => e ∈ H ∨ (e.2, e.1) ∈ H) (fun H hH => ?_) fun H hH H' hH' e => ?_
    · obtain ⟨-, -, g3⟩ := hF H (mem_coe.1 hH)
      refine mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), fun x hx => mem_filter.2 ⟨mem_powerset.2 inter_subset_right, le_trans ?_ (g3 x hx)⟩⟩)
      refine card_le_card_of_injOn (fun e => if t x % 2 = 0 then e.2 else e.1) (fun e he => ?_) fun e he e' he' q => ?_
      · obtain ⟨a, b⟩ := mem_inter.1 (mem_coe.1 he)
        have a := (mem_filter.1 a).2
        rcases mem_Bk.1 b with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
        · dsimp only; rw [if_pos b1]; exact mem_coe.2 (mem_inter.2 ⟨mem_nb.2 (by rw [← b2]; exact a), b3⟩)
        · dsimp only; rw [if_neg b1]; exact mem_coe.2 (mem_inter.2 ⟨mem_nb.2 (by rw [← b3]; exact a.symm), b2⟩)
      · have b := (mem_inter.1 (mem_coe.1 he)).2; have b' := (mem_inter.1 (mem_coe.1 he')).2
        dsimp only at q
        rcases mem_Bk.1 b with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> rcases mem_Bk.1 b' with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
        · rw [if_pos b1, if_pos b1] at q; exact Prod.ext (b2.trans c2.symm) q
        · exact absurd b1 c1
        · exact absurd c1 b1
        · rw [if_neg b1, if_neg b1] at q; exact Prod.ext q (b3.trans c3.symm)
    · have aux : ∀ H ∈ F, ∀ H' ∈ F, ((Pev t W ×ˢ Pod t W).filter fun e => e ∈ H ∨ (e.2, e.1) ∈ H) =
          ((Pev t W ×ˢ Pod t W).filter fun e => e ∈ H' ∨ (e.2, e.1) ∈ H') → QGCW.inn H W ⊆ QGCW.inn H' W := fun H hH H' hH' e ⟨a, b⟩ hab => by
        obtain ⟨⟨a1, b1⟩, l1⟩ := mem_Es.1 ((hF H hH).1 hab)
        have hab' := (QGCW.mem_inn.1 hab).1
        have back : (b, a) ∈ H' → (a, b) ∈ H' := fun q => by
          have := (mem_Es.1 ((hF H' hH').1 (QGCW.mem_inn.2 ⟨q, b1, a1⟩))).2; omega
        refine QGCW.mem_inn.2 ⟨?_, a1, b1⟩
        by_cases q : t a % 2 = 0
        · have m1 : (a, b) ∈ (Pev t W ×ˢ Pod t W).filter fun e => e ∈ H ∨ (e.2, e.1) ∈ H :=
            mem_filter.2 ⟨mem_product.2 ⟨(pe a).2 ⟨a1, q⟩, (po b).2 ⟨b1, by omega⟩⟩, Or.inl hab'⟩
          rw [e] at m1; exact (mem_filter.1 m1).2.elim id back
        · have m1 : (b, a) ∈ (Pev t W ×ˢ Pod t W).filter fun e => e ∈ H ∨ (e.2, e.1) ∈ H :=
            mem_filter.2 ⟨mem_product.2 ⟨(pe b).2 ⟨b1, by omega⟩, (po a).2 ⟨a1, by omega⟩⟩, Or.inr hab'⟩
          rw [e] at m1; exact (mem_filter.1 m1).2.elim back id
      have hH := mem_coe.1 hH; have hH' := mem_coe.1 hH'
      have e1 := Subset.antisymm (aux H hH H' hH' e) (aux H' hH' H hH e.symm)
      rw [← touch_inn H W, ← touch_inn H' W, (hF H hH).2.1, (hF H' hH').2.1, e1]
  refine ((Nat.cast_le (α := ℝ)).2 h1).trans (le_trans (le_of_eq (by congr!)) (h.trans (le_of_eq ?_)))
  rw [card_product, Nat.cast_mul]

/-- Parts of at least `0.4736 n` elements without a hole of area `6.91e-4 n²` (the complement of `F0`). -/
def NoH12 (H : Finset (Fin n × Fin n)) : Prop := ∃ A : Finset (Fin n), 4736 / 10 ^ 4 * (n : ℝ) ≤ A.card ∧ 4736 / 10 ^ 4 * (n : ℝ) ≤ Aᶜ.card ∧
  NoHole H A (691 / 10 ^ 6 * (n : ℝ) ^ 2)

theorem TT_of {H : Finset (Fin n × Fin n)} {s : Fin n → ℤ} {Th : Finset (Fin n)} (n0 : (0 : ℝ) < n) (hH : NoH12 H) (hT : (Thᶜ.card : ℝ) ≤ 44 / 1000 * n)
    (hstd : ∀ u v, (u, v) ∈ H → u ∈ Th → v ∈ Th → s v = s u + 1) :
    TT H s Th ∧ 47195 / 10 ^ 5 * (n : ℝ) - Thᶜ.card ≤ (Pev s Th).card ∧ 47195 / 10 ^ 5 * (n : ℝ) - Thᶜ.card ≤ (Pod s Th).card := by
  obtain ⟨A, h1, h2, h3⟩ := hH
  obtain ⟨B, -, -, -, k1, k2, k3⟩ := transfer12 (N := (n : ℝ)) n0 h1 h2 hT hstd h3
  exact ⟨k3, k1, k2⟩

/-- The columns of `x` that are known: neighbours of the partner `y` in the other side of the core. -/
def Kc (J : Finset (Fin n × Fin n)) (t : Fin n → ℤ) (W R : Finset (Fin n)) (x y : Fin n) : Finset (Fin n) := nb J y ∩ (side t W (t x) \ R)

/-- One case of stage 1. -/
structure C1 (d k0 : ℕ) (t : Fin n → ℤ) (W R : Finset (Fin n)) (y : Fin n → Fin n) (H : Finset (Fin n × Fin n)) : Prop where
  diag : IsDiag H
  lay : Lay H t W
  tt : TT H t W
  part : ∀ x ∈ R, d ≤ (Kc (touch H Wᶜ) t W R x (y x)).card + 2 * k0 + R.card ∧ (nb H x ∩ Kc (touch H Wᶜ) t W R x (y x)).card ≤ k0

theorem case1_few : ∀ᶠ n : ℕ in atTop, ∀ (d k0 : ℕ) (t : Fin n → ℤ) (W R : Finset (Fin n)) (y : Fin n → Fin n), 114 / 1000 * (n : ℝ) ≤ d →
    (k0 : ℝ) ≤ 77 / 10 ^ 4 * n → (∀ v, 0 ≤ t v ∧ t v ≤ 3) → (Wᶜ.card : ℝ) ≤ 77 / 10 ^ 4 * n → R ⊆ W → (R.card : ℝ) ≤ 20 / 1000 * n →
    20 / 1000 * (n : ℝ) - 1 ≤ R.card → ((univ.filter fun H => C1 d k0 t W R y H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 651 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [rowsR, eventually_ge_atTop (10 ^ 6)] with n h hn d k0 t W R y hd hk hr hW hRW hR1 hR2
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  refine h t W _ (R.card * (42 / 1000 * n)) (fun v _ => hr v) hW (fun H hH => ?_) (fun J => ?_) (by nlinarith)
  · have := (mem_filter.1 hH).2; exact ⟨this.diag, this.lay, this.tt⟩
  refine QGCW.bd _ (by positivity) fun ⟨H0, h0⟩ => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 h0
  have p0 := (mem_filter.1 h1).2.part
  rw [h2] at p0
  have hsum : ∑ _x ∈ R, 42 / 1000 * (n : ℝ) = R.card * (42 / 1000 * n) := by rw [sum_const, nsmul_eq_mul]
  rw [← hsum]
  refine block_count hRW (fun x => Kc J t W R x (y x)) (fun x _ => inter_subset_right) (fun _ => k0) (fun _ => 42 / 1000 * n) (fun x hx => ?_) _ J fun H hH => ?_
  · have hK : 786 / 10 ^ 4 * (n : ℝ) ≤ (Bk t x (Kc J t W R x (y x))).card := by
      rw [Bk_card]
      have : (d : ℝ) ≤ (Kc J t W R x (y x)).card + 2 * k0 + R.card := by exact_mod_cast (p0 x hx).1
      linarith
    refine (small_cost c20_3 (by norm_num) (Bk t x (Kc J t W R x (y x))) hk hK).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    linarith
  · obtain ⟨a1, a2⟩ := mem_filter.1 hH
    have a := (mem_filter.1 a1).2
    refine ⟨fun ⟨u, v⟩ e => ?_, a2, fun x hx => ?_⟩
    · obtain ⟨e1, e2, e3⟩ := QGCW.mem_inn.1 e; exact mem_Es.2 ⟨⟨e2, e3⟩, a.lay.std u v e1 e2 e3⟩
    · have := (a.part x hx).2; rw [a2] at this; exact this

set_option maxHeartbeats 800000 in
theorem cover1 {d k0 g : ℕ} {X : Finset (Fin n)} {t0 : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (hn : 10 ^ 6 ≤ n) (hd : 114 / 1000 * (n : ℝ) ≤ d)
    (hk : (k0 : ℝ) ≤ 77 / 10 ^ 4 * n) (hD : IsDiag H) (hG : Good d k0 H) (hF : NoH12 H) (hψ : psi d k0 X t0 H ≠ 0)
    (hX : 278 / 10 ^ 4 * (n : ℝ) ≤ X.card) (hg : (g : ℝ) ≤ 20 / 1000 * n) :
    ∃ (t : Fin n → ℤ) (W R : Finset (Fin n)) (y : Fin n → Fin n), (∀ v, 0 ≤ t v ∧ t v ≤ 3) ∧ Wᶜ.card ≤ k0 ∧ R ⊆ W ∧ R.card = g ∧ C1 d k0 t W R y H := by
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨s', W, hc'⟩ := hG.1
  obtain ⟨c, hc⟩ := hc'.lev
  obtain ⟨s, hs⟩ : ∃ s : Fin n → ℤ, s = fun v => if v ∈ W then s' v - c else 0 := ⟨_, rfl⟩
  have hsW : ∀ v ∈ W, s v = s' v + -c := fun v hv => by rw [hs]; simp only [hv, if_true]; ring
  have hcs : Core d k0 H s W := core_J.2 ((core_J.1 hc').shift (-c) hsW)
  have hr' : ∀ v, 0 ≤ s v ∧ s v ≤ 3 := fun v => by
    by_cases hv : v ∈ W
    · have := hc v hv; rw [hsW v hv]; omega
    · rw [hs]; simp only [hv, if_false]; omega
  have hWc : (Wᶜ.card : ℝ) ≤ 77 / 10 ^ 4 * n := le_trans (by exact_mod_cast hcs.size) hk
  obtain ⟨hT, e1, e2⟩ := TT_of n0 hF (hWc.trans (by linarith)) hcs.lay.std
  obtain ⟨hQ, hB⟩ := TT_bal hn (fun v _ => hr' v) hcs.lay.std hT (by linarith) (by linarith)
  have hk' : k0 ≤ 77 * n / 10 ^ 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : (k0 : ℝ) * 10 ^ 4 ≤ 77 * n := by linarith
    exact_mod_cast this
  have hdm : 2 * k0 + 2 * (49 * n / 1000) ≤ d := by
    have : ((49 * n / 1000 : ℕ) : ℝ) ≤ 49 / 1000 * n := by
      have : 1000 * (49 * n / 1000) ≤ 49 * n := by omega
      have : 1000 * ((49 * n / 1000 : ℕ) : ℝ) ≤ 49 * n := by exact_mod_cast this
      linarith
    have : ((2 * k0 + 2 * (49 * n / 1000) : ℕ) : ℝ) ≤ d := by push_cast at this ⊢; linarith
    exact_mod_cast this
  have c3 : g ≤ (X ∩ W).card := by
    have h1 := card_sdiff_add_card_inter X W
    have h2 : (X \ W).card ≤ Wᶜ.card := card_le_card fun v hv => mem_compl.2 (Finset.mem_sdiff.1 hv).2
    have h3 : (X.card : ℝ) ≤ (X ∩ W).card + Wᶜ.card := by exact_mod_cast (show X.card ≤ (X ∩ W).card + Wᶜ.card by omega)
    have : (g : ℝ) ≤ (X ∩ W).card := by linarith
    exact_mod_cast this
  obtain ⟨R, hR, hRg⟩ := exists_subset_card_eq c3
  have hRW : R ⊆ W := hR.trans inter_subset_right
  have py : ∀ x, ∃ y, x ∈ R → y ∉ W ∧ ∃ R' : Finset (Fin n), R'.card ≤ k0 ∧ d ≤ (nb H y ∩ (W \ R')).card + 2 * k0 ∧
      ∀ w ∈ nb H y ∩ (W \ R'), Odd (s w - s x) ∧ (x, w) ∉ H ∧ (w, x) ∉ H := fun x => by
    by_cases hx : x ∈ R
    · obtain ⟨h1, h2⟩ := mem_inter.1 (hR hx)
      rcases reason12 hD hG hψ hcs (fun v _ => hr' v) (fun Th a b => hB Th a (b.trans hk')) hQ hdm h1 h2 with h | ⟨y, -, h3, h4⟩
      · exact absurd (hcs.deg x h2) (not_le.2 h)
      · exact ⟨y, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨x, fun a => absurd a hx⟩
  choose y hy using py
  refine ⟨s, W, R, y, hr', hcs.size, hRW, hRg, ⟨hD, hcs.lay, hT, fun x hx => ?_⟩⟩
  obtain ⟨h1, R', h2, h3, h4⟩ := hy x hx
  have mk : ∀ w, w ∈ Kc (touch H Wᶜ) s W R x (y x) ↔ w ∈ nb H (y x) ∧ (w ∈ W ∧ Odd (s w - s x)) ∧ w ∉ R := fun w => by
    rw [Kc, nb_touch (mem_compl.2 h1), mem_inter, Finset.mem_sdiff, side, mem_filter]
  constructor
  · have : (nb H (y x) ∩ (W \ R')).card ≤ (Kc (touch H Wᶜ) s W R x (y x)).card + R.card := by
      refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
      obtain ⟨a1, a2⟩ := mem_inter.1 hw
      by_cases q : w ∈ R
      · exact mem_union_right _ q
      · exact mem_union_left _ ((mk w).2 ⟨a1, ⟨(Finset.mem_sdiff.1 a2).1, (h4 w hw).1⟩, q⟩)
    omega
  · refine (card_le_card fun w hw => ?_).trans h2
    obtain ⟨a1, a2⟩ := mem_inter.1 hw
    obtain ⟨b1, ⟨b2, -⟩, -⟩ := (mk w).1 a2
    by_contra q
    obtain ⟨-, n1, n2⟩ := h4 w (mem_inter.2 ⟨b1, Finset.mem_sdiff.2 ⟨b2, q⟩⟩)
    exact (mem_nb.1 a1).elim n1 n2

/-- **Stage 1.** For every `d >= 0.114 n`, `k0 <= 0.0077 n`: few diagrams for given `X`, `t0` with `|X| >= 0.0278 n`. -/
theorem stage1 : ∀ᶠ n : ℕ in atTop, ∀ (d k0 : ℕ) (X : Finset (Fin n)) (t0 : Fin n → ℤ), 114 / 1000 * (n : ℝ) ≤ d → (k0 : ℝ) ≤ 77 / 10 ^ 4 * n →
    278 / 10 ^ 4 * (n : ℝ) ≤ X.card → (((diags n).filter fun H => (Good d k0 H ∧ NoH12 H) ∧ psi d k0 X t0 H ≠ 0).card : ℝ) ≤
      (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [case1_few, lin_exp 1 (ε := 1 / 10 ^ 7) (by norm_num), eventually_ge_atTop (10 ^ 8)] with n h1 hln hn d k0 X t0 hd hk hX
  have hn' : (10 : ℝ) ^ 8 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [one_mul] at hln
  obtain ⟨g, hg⟩ : ∃ g, g = ⌊20 / 1000 * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  have hg1 : (g : ℝ) ≤ 20 / 1000 * n := by rw [hg]; exact Nat.floor_le (by positivity)
  have hg2 : 20 / 1000 * (n : ℝ) - 1 ≤ g := by have := Nat.lt_floor_add_one (20 / 1000 * (n : ℝ)); rw [← hg] at this; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((1 / 4 - 651 / 10 ^ 6) * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  obtain ⟨Ps, hPs⟩ : ∃ Ps : Finset (((Fin n → ℤ) × Finset (Fin n)) × (Finset (Fin n) × (Fin n → Fin n))),
    Ps = (F4 n ×ˢ univ) ×ˢ (univ ×ˢ univ) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (((Fin n → ℤ) × Finset (Fin n)) × (Finset (Fin n) × (Fin n → Fin n))) → Finset (Finset (Fin n × Fin n)), f = fun q =>
    if q.1.2ᶜ.card ≤ k0 ∧ q.2.1 ⊆ q.1.2 ∧ q.2.1.card = g then univ.filter fun H => C1 d k0 q.1.1 q.1.2 q.2.1 q.2.2 H else ∅ := ⟨_, rfl⟩
  have hsub : ((diags n).filter fun H => (Good d k0 H ∧ NoH12 H) ∧ psi d k0 X t0 H ≠ 0) ⊆ Ps.biUnion f := fun H hH => by
    obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := mem_filter.1 hH
    obtain ⟨t, W, R, y, b1, b2, b3, b4, b5⟩ := cover1 (by omega) hd hk (mem_diags.1 a1) a2 a3 a4 hX hg1
    refine mem_biUnion.2 ⟨((t, W), (R, y)), ?_, ?_⟩
    · rw [hPs]
      exact mem_product.2 ⟨mem_product.2 ⟨Fintype.mem_piFinset.2 fun v => mem_Icc.2 (b1 v), mem_univ _⟩, mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩
    · rw [hf]; dsimp only; rw [if_pos ⟨b2, b3, b4⟩]; exact mem_filter.2 ⟨mem_univ _, b5⟩
  have hone : ∀ q ∈ Ps, ((f q).card : ℝ) ≤ r := fun q hq => by
    rw [hPs] at hq
    have ht : ∀ v, 0 ≤ q.1.1 v ∧ q.1.1 v ≤ 3 := fun v => mem_Icc.1 (Fintype.mem_piFinset.1 (mem_product.1 (mem_product.1 hq).1).1 v)
    rw [hf]; dsimp only
    split_ifs with k
    · rw [hr]
      exact h1 d k0 q.1.1 q.1.2 q.2.1 q.2.2 hd hk ht (le_trans (by exact_mod_cast k.1) hk) k.2.1 (by rw [k.2.2]; exact hg1) (by rw [k.2.2]; exact hg2)
    · simpa using hr0
  have h2 : (((diags n).filter fun H => (Good d k0 H ∧ NoH12 H) ∧ psi d k0 X t0 H ≠ 0).card : ℝ) ≤ ∑ q ∈ Ps, ((f q).card : ℝ) := by
    rw [← Nat.cast_sum]; exact Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)
  refine h2.trans ((sum_le_card_nsmul _ _ _ hone).trans ?_)
  have hF : (F4 n).card = 4 ^ n := by unfold F4; simp [Fintype.card_piFinset]
  rw [nsmul_eq_mul, hPs, card_product, card_product, card_product, hF, card_univ, card_univ, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have e8 : ∀ {a : ℝ}, 0 ≤ a → a ≤ 8 → a ^ n ≤ (2 : ℝ) ^ (3 * (n : ℝ)) := fun h0 h => pw h0 (e := 3)
    (h.trans (le_of_eq (by rw [show (2 : ℝ) ^ (3 : ℝ) = 2 ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast 2 3]; norm_num))) le_rfl
  refine (mm (mm (mm (e8 (by norm_num) (by norm_num)) (e8 (by norm_num) (by norm_num)) (by positivity))
    (mm (e8 (by norm_num) (by norm_num)) (pw (E := 1 / 10 ^ 7 * ((n : ℝ) * n)) hn0 hln (le_of_eq (by ring))) (by positivity)) (by positivity))
    hr.le hr0).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have e4 : (10 : ℝ) ^ 8 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' hn0
  rw [sq]; linarith

end
end QGCR
#print axioms QGCR.block_count
#print axioms QGCR.stage1
