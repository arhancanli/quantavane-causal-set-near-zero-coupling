import QGCDFamX
import QGCDNumD

/-! # Range |b| <= 1/100, step 8b: many exceptional elements, (A1) -/

namespace QGCD
open Finset QGCW Filter
open scoped Classical
noncomputable section

theorem mem_rowX {V : Type*} [Fintype V] [DecidableEq V] {t : V → ℤ} {Th : Finset V} {i : ℤ} {k0 : ℕ} {B : Finset V}
    {r : Finset V × Finset V} : r ∈ rowX t Th i k0 B ↔ r ∈ Th.powerset ×ˢ Th.powerset ∧ Disjoint r.1 r.2 ∧
      ((∀ w ∈ r.1, t w = i + 1) ∧ ∀ w ∈ r.2, t w = i - 1) ∧ ((r.1 ∪ r.2) ∩ B).card ≤ k0 := mem_filter

variable {n : ℕ}

theorem row_mem {H : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {Th : Finset (Fin n)} (hD : IsDiag H) {v : Fin n} (hv : v ∉ Th) (i : ℤ)
    (M s : ℕ) (h1 : (Ns H t Th v i).card ≤ M) (h2 : (nb H v ∩ Th).card ≤ s ∨ Th.card ≤ s) : rowf H Th v ∈ rowD t Th i M s ∅ := by
  have rU : ∀ w, w ∈ (rowf H Th v).1 ↔ w ∈ Th ∧ (v, w) ∈ H := fun w => by rw [rowf_out hv, mem_filter]
  have rL : ∀ w, w ∈ (rowf H Th v).2 ↔ w ∈ Th ∧ (w, v) ∈ H := fun w => by rw [rowf_out hv, mem_filter]
  refine mem_rowD.2 ⟨mem_product.2 ⟨mem_powerset.2 fun w hw => ((rU w).1 hw).1, mem_powerset.2 fun w hw => ((rL w).1 hw).1⟩,
    disjoint_left.2 fun w a b => hD.1 v (.head ((rU w).1 a).2 (.single ((rL w).1 b).2)),
    (card_le_card fun w hw => ?_).trans h1, ?_, fun w hw => absurd hw (notMem_empty _)⟩
  · obtain ⟨g1, g2⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨g1, g2.imp (fun g => ⟨((rU w).1 g.1).2, g.2⟩) fun g => ⟨((rL w).1 g.1).2, g.2⟩⟩
  · rcases h2 with h2 | h2
    · refine (card_le_card fun w hw => ?_).trans h2
      obtain ⟨g1, g2⟩ := mem_filter.1 hw
      exact mem_inter.2 ⟨mem_nb.2 (g2.imp (fun g => ((rU w).1 g.1).2) fun g => ((rL w).1 g.1).2), g1⟩
    · exact (card_le_card (filter_subset _ _)).trans h2

theorem mem_KB {H : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {Th : Finset (Fin n)} {y w : Fin n} {i : ℤ} :
    w ∈ KB (inn H Th) t Th (rowf H Th y) y i ↔ w ∈ nb H y ∧ w ∈ Th ∧ Odd (t w - i) := by
  have hs : w ∈ side t Th i ↔ w ∈ Th ∧ Odd (t w - i) := mem_filter
  rw [KB, mem_inter, mem_union, mem_inter, hs, Kn, mem_union]
  by_cases hy : y ∈ Th
  · have e : rowf H Th y = (∅, ∅) := if_pos hy
    rw [e, mem_nb, mem_nb, mem_inn, mem_inn]
    simp only [notMem_empty, or_false]; tauto
  · rw [rowf_out hy, mem_nb, mem_nb, mem_inn, mem_inn, mem_filter, mem_filter]; tauto

/-- One choice of the parameters for a diagram of (A1): `W` core, `Xs` a part of `X ∩ W`, `L` its elements of low degree. -/
structure CaseX (g : ℕ) (t : Fin n → ℤ) (W Xs L : Finset (Fin n)) (i : Fin n → ℤ) (y : Fin n → Fin n) (H : Finset (Fin n × Fin n)) : Prop where
  diag : IsDiag H
  std : inn H (W \ Xs) ⊆ Es t (W \ Xs)
  hW : Wᶜ.card ≤ n / 1000
  hX : Xs ⊆ W
  hg : Xs.card = g
  hL : L ⊆ Xs
  hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3
  hm : 48 / 100 * (n : ℝ) ≤ (side t (W \ Xs) 0).card
  fam : FamX t (W \ Xs) Wᶜ L (Xs \ L) (inn H (W \ Xs)) (3 * n / 25) ⌊6 / 100 * (n : ℝ)⌋₊ ⌊47 / 10000 * (n : ℝ)⌋₊
    ⌊2 / 1000 * (n : ℝ)⌋₊ (n / 1000) (3 * n / 25 - (2 * (n / 1000) + g)) i y (rowf H (W \ Xs))

theorem compl_sd {W Xs : Finset (Fin n)} (h : Xs ⊆ W) : (W \ Xs)ᶜ = Wᶜ ∪ Xs := by
  ext v; rw [mem_compl, mem_union, mem_compl, Finset.mem_sdiff]; tauto

set_option maxHeartbeats 1000000 in
/-- Every diagram of (A1) is in one of the cases. -/
theorem coverX {g : ℕ} {X : Finset (Fin n)} {t0 : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (hn : 10 ^ 7 ≤ n) (hD : IsDiag H)
    (hG : Good (3 * n / 25) (n / 1000) H) (hF : NF H) (hψ : psi (3 * n / 25) (n / 1000) X t0 H ≠ 0)
    (hX : 26 / 10000 * (n : ℝ) < X.card) (hg : (g : ℝ) ≤ 16 / 10000 * n) :
    ∃ (t : Fin n → ℤ) (W Xs L : Finset (Fin n)) (i : Fin n → ℤ) (y : Fin n → Fin n), (∀ v, i v ∈ Icc (-1 : ℤ) 4) ∧ CaseX g t W Xs L i y H := by
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s', W, hc'⟩ := hG.1
  obtain ⟨c, hc⟩ := hc'.lev
  obtain ⟨s, hs⟩ : ∃ s : Fin n → ℤ, s = fun v => if v ∈ W then s' v - c else 0 := ⟨_, rfl⟩
  have hsW : ∀ v ∈ W, s v = s' v + -c := fun v hv => by rw [hs]; simp only [hv, if_true]; ring
  have hcs : Core (3 * n / 25) (n / 1000) H s W := core_J.2 ((core_J.1 hc').shift (-c) hsW)
  have hr' : ∀ v, 0 ≤ s v ∧ s v ≤ 3 := fun v => by
    by_cases hv : v ∈ W
    · have := hc v hv; rw [hsW v hv]; omega
    · rw [hs]; simp only [hv, if_false]; omega
  have hWc := hcs.size
  have k1 : ((n / 1000 : ℕ) : ℝ) ≤ n / 1000 := by have := Nat.cast_div_le (α := ℝ) (m := n) (n := 1000); push_cast at this; exact this
  have hWc' : (Wᶜ.card : ℝ) ≤ n / 1000 := le_trans (by exact_mod_cast hWc) k1
  have bt := fun (Th : Finset (Fin n)) (h : Th ⊆ W) (hk : (Thᶜ.card : ℝ) ≤ n / 100) =>
    base_tight hn hD hF (t := s) (fun v _ => hr' v) (fun u v e hu hv => hcs.lay.std u v e (h hu) (h hv)) hk
  have hQ : QR H s W (n / 20) := (bt W subset_rfl (hWc'.trans (by linarith))).1
  have hB : ∀ Th ⊆ W, (W \ Th).card ≤ n / 1000 → Bal s Th (n / 20) := fun Th h1 h2 => by
    refine (bt Th h1 ?_).2.1
    have h3 : Thᶜ.card ≤ Wᶜ.card + (W \ Th).card := (card_le_card fun v hv => by
      rw [mem_union, mem_compl, Finset.mem_sdiff]; rw [mem_compl] at hv; tauto).trans (card_union_le _ _)
    have h4 : (Thᶜ.card : ℝ) ≤ ((n / 1000 : ℕ) : ℝ) + ((n / 1000 : ℕ) : ℝ) := by exact_mod_cast h3.trans (Nat.add_le_add hWc h2)
    linarith
  have c2 : (X.card : ℝ) ≤ (X ∩ W).card + Wᶜ.card := by
    have h1 := card_sdiff_add_card_inter X W
    have h2 : (X \ W).card ≤ Wᶜ.card := card_le_card fun v hv => mem_compl.2 (mem_sdiff.1 hv).2
    exact_mod_cast (show X.card ≤ (X ∩ W).card + Wᶜ.card by omega)
  have c3 : g ≤ (X ∩ W).card := by
    have : (g : ℝ) ≤ (X ∩ W).card := by linarith
    exact_mod_cast this
  obtain ⟨Xs, hXs, hXg⟩ := exists_subset_card_eq c3
  have hXW : Xs ⊆ W := hXs.trans inter_subset_right
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = W \ Xs := ⟨_, rfl⟩
  have hTW : Th ⊆ W := hTh ▸ sdiff_subset
  have hTc : (Thᶜ.card : ℝ) ≤ n / 100 := by
    have : Thᶜ.card ≤ Wᶜ.card + Xs.card := by rw [hTh, compl_sd hXW]; exact card_union_le _ _
    have : (Thᶜ.card : ℝ) ≤ Wᶜ.card + g := by rw [← hXg]; exact_mod_cast this
    linarith
  obtain ⟨-, -, -, b2, i6, i11⟩ := bt Th hTW hTc
  have b3 : ((Pod s Th).card : ℝ) ≤ (side s Th 0).card := by exact_mod_cast Pod_side s Th
  obtain ⟨d1, d2⟩ := d_low n
  have hstd := hcs.lay.std
  -- indices outside the core
  have pi : ∀ v, ∃ i : ℤ, i ∈ Icc (-1 : ℤ) 4 ∧ (v ∉ Th → rowf H Th v ∈ rowA s Th (3 * n / 25) ⌊6 / 100 * (n : ℝ)⌋₊ ⌊47 / 10000 * (n : ℝ)⌋₊
      ⌊2 / 1000 * (n : ℝ)⌋₊ i) := fun v => by
    by_cases e1 : 113 / 1000 * (n : ℝ) ≤ (nb H v ∩ Th).card
    · obtain ⟨i, g1, g2, g3⟩ := i11 v e1
      exact ⟨i, mem_Icc.2 ⟨g1, g2⟩, fun hv => mem_union_left _ (row_mem hD hv i _ _ (Nat.le_floor g3) (Or.inr le_rfl))⟩
    by_cases e2 : 6 / 100 * (n : ℝ) ≤ (nb H v ∩ Th).card
    · obtain ⟨i, g1, g2, g3⟩ := i6 v e2
      refine ⟨i, mem_Icc.2 ⟨g1, g2⟩, fun hv => mem_union_right _ (mem_union_left _ (row_mem hD hv i _ _ (Nat.le_floor g3) (Or.inl ?_)))⟩
      have : ((nb H v ∩ Th).card : ℝ) ≤ ((3 * n / 25 : ℕ) : ℝ) := by linarith [not_le.1 e1]
      exact_mod_cast this
    · refine ⟨0, mem_Icc.2 ⟨by norm_num, by norm_num⟩, fun hv => mem_union_right _ (mem_union_right _ ?_)⟩
      have h1 := mem_rowD.1 (row_mem (t := s) hD hv 0 _ _ le_rfl (Or.inr le_rfl))
      refine mem_filter.2 ⟨h1.1, ?_⟩
      rw [← card_union_of_disjoint h1.2.1]
      refine (card_le_card fun w hw => ?_).trans (Nat.le_floor (not_le.1 e2).le)
      rw [rowf_out hv, mem_union, mem_filter, mem_filter] at hw
      rw [mem_inter, mem_nb]; tauto
  choose i i1 i2 using pi
  -- partners
  have py : ∀ x, ∃ y, x ∈ Xs → ¬ (nb H x).card < 3 * n / 25 → y ≠ x ∧ ∃ R : Finset (Fin n), R.card ≤ n / 1000 ∧
      3 * n / 25 ≤ (nb H y ∩ (W \ R)).card + 2 * (n / 1000) ∧
        ∀ w ∈ nb H y ∩ (W \ R), Odd (s w - s x) ∧ (x, w) ∉ H ∧ (w, x) ∉ H := fun x => by
    by_cases hx : x ∈ Xs ∧ ¬ (nb H x).card < 3 * n / 25
    · obtain ⟨h1, h2⟩ := mem_inter.1 (hXs hx.1)
      rcases reason_core hD hG hψ hcs (fun v _ => hr' v) hB hQ (by omega) h1 h2 with h | ⟨y, h3⟩
      · exact absurd h hx.2
      · exact ⟨y, fun _ _ => h3⟩
    · exact ⟨x, fun a b => absurd ⟨a, b⟩ hx⟩
  choose y hy using py
  have hXT : ∀ {v}, v ∈ Xs → v ∉ Th := fun hv k => (mem_sdiff.1 (hTh ▸ k)).2 hv
  refine ⟨s, W, Xs, Xs.filter fun x => (nb H x).card < 3 * n / 25, i, y, i1, ⟨hD, ?_, hWc, hXW, hXg, filter_subset _ _, hr', ?_, ?_⟩⟩
  · exact fun ⟨a, b⟩ e => by
      obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
      exact mem_Es.2 ⟨⟨e2, e3⟩, hstd a b e1 (sdiff_subset e2) (sdiff_subset e3)⟩
  · rw [← hTh]; linarith
  rw [← hTh]
  refine ⟨fun v hv => if_pos hv, fun v hv => i2 v fun k => mem_compl.1 hv (hTW k), fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hv
    refine row_mem hD (hXT h1) _ _ _ ?_ (Or.inl ((card_le_card inter_subset_left).trans h2.le))
    rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨g1, g2⟩ := mem_filter.1 hw
    rcases g2 with g | g
    · exact g.2 (hstd v w g.1 (hXW h1) (hTW g1))
    · have := hstd w v g.1 (hTW g1) (hXW h1); omega
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨h3, R, h4, h5, h6⟩ := hy v h1 fun k => h2 (mem_filter.2 ⟨h1, k⟩)
    refine ⟨h3, ?_, ?_⟩
    · have h7 : (nb H (y v) ∩ (W \ R)).card ≤ (KB (inn H Th) s Th (rowf H Th (y v)) (y v) (s v)).card + Xs.card := by
        refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
        obtain ⟨a1, a2⟩ := mem_inter.1 hw
        by_cases hwX : w ∈ Xs
        · exact mem_union_right _ hwX
        · exact mem_union_left _ (mem_KB.2 ⟨a1, hTh ▸ mem_sdiff.2 ⟨(mem_sdiff.1 a2).1, hwX⟩, (h6 w hw).1⟩)
      omega
    · obtain ⟨a1, a2, -⟩ := mem_rowD.1 (row_mem (t := s) hD (hXT h1) 0 _ _ le_rfl (Or.inr le_rfl))
      refine mem_rowX.2 ⟨a1, a2, ⟨fun w hw => ?_, fun w hw => ?_⟩, (card_le_card fun w hw => ?_).trans h4⟩
      · rw [rowf_out (hXT h1), mem_filter] at hw
        exact hstd v w hw.2 (hXW h1) (hTW hw.1)
      · rw [rowf_out (hXT h1), mem_filter] at hw
        have := hstd w v hw.2 (hTW hw.1) (hXW h1); omega
      · obtain ⟨g1, g2⟩ := mem_inter.1 hw
        obtain ⟨g3, g4, -⟩ := mem_KB.1 g2
        by_contra hR
        obtain ⟨-, n1, n2⟩ := h6 w (mem_inter.2 ⟨g3, mem_sdiff.2 ⟨hTW g4, hR⟩⟩)
        rw [rowf_out (hXT h1), mem_union, mem_filter, mem_filter] at g1
        exact g1.elim (fun k => n1 k.2) fun k => n2 k.2

/-- The number of diagrams for one choice of the parameters. -/
theorem caseX_count : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ^ 7 ≤ n → ∀ (g : ℕ), (g : ℝ) ≤ 16 / 10000 * n → ∀ (t : Fin n → ℤ) (W Xs L : Finset (Fin n))
    (i : Fin n → ℤ) (y : Fin n → Fin n), (univ.filter fun H => CaseX g t W Xs L i y H).Nonempty → ∃ (k μ E v0 : ℕ), v0 ≤ n / 1000 ∧ k = v0 + g ∧
      E + μ * k ≤ n ^ 2 / 4 ∧ ((univ.filter fun H => CaseX g t W Xs L i y H).card : ℝ) ≤
        2 ^ E * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (2 : ℝ) ^ ((μ : ℝ) * k + (229 / 10000 * n + 2) * v0 - 3 / 100 * n * g)) := by
  obtain ⟨C, hC, hsm⟩ := small_diag
  refine ⟨C, hC, fun n hn g hg t W Xs L i y ⟨H0, h0⟩ => ?_⟩
  have h0 := (mem_filter.1 h0).2
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = W \ Xs := ⟨_, rfl⟩
  have hThc : Thᶜ = Wᶜ ∪ (L ∪ (Xs \ L)) := by rw [hTh, compl_sd h0.hX, union_sdiff_of_subset h0.hL]
  have hLX : L ∪ (Xs \ L) = Xs := union_sdiff_of_subset h0.hL
  have dWX : Disjoint Wᶜ (L ∪ (Xs \ L)) := by rw [hLX]; exact disjoint_left.2 fun v a b => mem_compl.1 a (h0.hX b)
  have hk : Thᶜ.card = Wᶜ.card + g := by rw [hThc, card_union_of_disjoint dWX, hLX, h0.hg]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
  refine ⟨Thᶜ.card, μ, (Es t Th).card, Wᶜ.card, h0.hW, hk, by rw [hμ]; exact Es_side fun v _ => h0.hr v, ?_⟩
  obtain ⟨d1, d2⟩ := d_low n
  have k1 : ((n / 1000 : ℕ) : ℝ) ≤ n / 1000 := by have := Nat.cast_div_le (α := ℝ) (m := n) (n := 1000); push_cast at this; exact this
  have hT : (Th.card : ℝ) ≤ n := by
    have := card_le_univ Th; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hβ : 113 / 1000 * (n : ℝ) ≤ ((3 * n / 25 - (2 * (n / 1000) + g) : ℕ) : ℝ) := by
    have h1 : 2 * (n / 1000) + g ≤ 3 * n / 25 := by
      have : ((2 * (n / 1000) + g : ℕ) : ℝ) ≤ ((3 * n / 25 : ℕ) : ℝ) := by push_cast at k1 ⊢; linarith
      exact_mod_cast this
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_mul]; push_cast at k1 ⊢; linarith
  have hμ1 : 48 / 100 * (n : ℝ) ≤ μ := by
    have h1 := h0.hm; rw [← hTh] at h1
    have h2 : ((side t Th 0).card : ℝ) ≤ μ := by rw [hμ]; exact_mod_cast le_max_left _ _
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ ((μ : ℝ) * Thᶜ.card + (229 / 10000 * n + 2) * Wᶜ.card - 3 / 100 * n * g) := ⟨_, rfl⟩
  have cF : ∀ S, ((univ.filter (FamX t Th Wᶜ L (Xs \ L) S (3 * n / 25) ⌊6 / 100 * (n : ℝ)⌋₊ ⌊47 / 10000 * (n : ℝ)⌋₊
      ⌊2 / 1000 * (n : ℝ)⌋₊ (n / 1000) (3 * n / 25 - (2 * (n / 1000) + g)) i y)).card : ℝ) ≤ R := fun S => by
    have := famX_count (S := S) (i := i) (y := y) (N := (n : ℝ)) (μ := (μ : ℝ)) hThc dWX disjoint_sdiff (by positivity) hT
      (fun i => by rw [hμ]; exact_mod_cast side_max t Th i) hμ1 d2
      (Nat.floor_le (show 0 ≤ 6 / 100 * (n : ℝ) by positivity)) (Nat.floor_le (show 0 ≤ 47 / 10000 * (n : ℝ) by positivity))
      (Nat.floor_le (show 0 ≤ 2 / 1000 * (n : ℝ) by positivity)) (k0 := n / 1000) (by linarith) hβ
    rw [hLX, h0.hg] at this; rw [hR]; exact this
  rw [← hR]
  have hmap : ∀ H ∈ univ.filter (fun H => CaseX g t W Xs L i y H), inn H Th ∈ (Es t Th).powerset := fun H hH =>
    mem_powerset.2 (by rw [hTh]; exact (mem_filter.1 hH).2.std)
  have h2 : ((univ.filter fun H => CaseX g t W Xs L i y H).card : ℝ) =
      ∑ S ∈ (Es t Th).powerset, (((univ.filter fun H => CaseX g t W Xs L i y H).filter fun H => inn H Th = S).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hmap
  rw [h2]
  refine (sum_le_card_nsmul _ _ (C * (2 : ℝ) ^ ((Thᶜ.card : ℝ) ^ 2 / 4 + 2 * Thᶜ.card) * R) fun S _ => ?_).trans (le_of_eq ?_)
  swap
  · rw [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h3 := card_le_card_of_injOn (s := (univ.filter fun H => CaseX g t W Xs L i y H).filter fun H => inn H Th = S)
    (t := (univ.filter fun J : Finset (Fin n × Fin n) => IsDiag J ∧ ∀ e ∈ J, e.1 ∈ Thᶜ ∧ e.2 ∈ Thᶜ) ×ˢ
      univ.filter (FamX t Th Wᶜ L (Xs \ L) S (3 * n / 25) ⌊6 / 100 * (n : ℝ)⌋₊ ⌊47 / 10000 * (n : ℝ)⌋₊
        ⌊2 / 1000 * (n : ℝ)⌋₊ (n / 1000) (3 * n / 25 - (2 * (n / 1000) + g)) i y)) (fun H => (inn H Thᶜ, rowf H Th))
    (fun H hH => by
      obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 hH)
      have a1 := (mem_filter.1 a1).2
      refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, a1.diag.sub (filter_subset _ _), fun e he => (mem_filter.1 he).2⟩,
        mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
      have a3 := a1.fam
      rw [← hTh, a2] at a3; exact a3)
    (fun H hH H' hH' e => by
      obtain ⟨-, a2⟩ := mem_filter.1 (mem_coe.1 hH)
      obtain ⟨-, b2⟩ := mem_filter.1 (mem_coe.1 hH')
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact rowf_inj (a2.trans b2.symm) e1 e2)
  rw [card_product] at h3
  refine (Nat.cast_le.2 h3).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul (hsm n Thᶜ) (cF S) (Nat.cast_nonneg _) (by positivity)

theorem num_manyD {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in atTop, ∀ (k μ E v0 g : ℕ), (g : ℝ) ≤ 16 / 10000 * n → 16 / 10000 * (n : ℝ) - 1 ≤ g →
    v0 ≤ n / 1000 → k = v0 + g → E + μ * k ≤ n ^ 2 / 4 →
    2 ^ E * (C * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 4 + 2 * k) * (2 : ℝ) ^ ((μ : ℝ) * k + (229 / 10000 * n + 2) * v0 - 3 / 100 * n * g)) ≤
      (2 : ℝ) ^ ((1 / 4 - 2 / 10 ^ 5) * (n : ℝ) ^ 2) := by
  filter_upwards [lin_exp C (ε := 1 / 10 ^ 6) (by norm_num), eventually_ge_atTop (10 ^ 7)] with n h1 hn k μ E v0 g g1 g2 hv hk hE
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1' : C ≤ (2 : ℝ) ^ (1 / 10 ^ 6 * (n : ℝ)) := le_trans (by nlinarith) h1
  have k1 : ((n / 1000 : ℕ) : ℝ) ≤ n / 1000 := by have := Nat.cast_div_le (α := ℝ) (m := n) (n := 1000); push_cast at this; exact this
  have hv' : (v0 : ℝ) ≤ n / 1000 := le_trans (by exact_mod_cast hv) k1
  have hk' : (k : ℝ) = v0 + g := by exact_mod_cast hk
  have hk2 : (k : ℝ) ≤ 26 / 10000 * n := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have e1 : (k : ℝ) * k ≤ 26 / 10000 * n * (26 / 10000 * n) := mul_le_mul hk2 hk2 hk0 (by positivity)
  have e2 : (n : ℝ) * (16 / 10000 * n - 1) ≤ n * g := mul_le_mul_of_nonneg_left g2 hn0
  have e3 : (n : ℝ) * v0 ≤ n * (n / 1000) := mul_le_mul_of_nonneg_left hv' hn0
  have e4 : (10 : ℝ) ^ 7 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' hn0
  have e5 : (E : ℝ) + μ * k ≤ (n : ℝ) ^ 2 / 4 := by
    have h1 : (((E + μ * k : ℕ)) : ℝ) ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by exact_mod_cast hE
    have h2 := Nat.cast_div_le (α := ℝ) (m := n ^ 2) (n := 4)
    push_cast at h1 h2; linarith
  refine (mm (pw (E := (E : ℝ)) (by norm_num) two_one.le (by linarith)) (mm (mm h1' le_rfl (by positivity)) le_rfl (by positivity))
    (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  rw [sq] at e5 ⊢
  rw [sq]
  linarith

/-- **(A1).** -/
theorem X_manyD : ∀ᶠ n : ℕ in atTop, ∀ (X : Finset (Fin n)) (t0 : Fin n → ℤ), 26 / 10000 * (n : ℝ) < X.card →
    (((diags n).filter fun H => (Good (3 * n / 25) (n / 1000) H ∧ NF H) ∧ psi (3 * n / 25) (n / 1000) X t0 H ≠ 0).card : ℝ) ≤
      (2 : ℝ) ^ ((1 / 4 - 1 / 10 ^ 5) * (n : ℝ) ^ 2) := by
  obtain ⟨C, hC, h9⟩ := caseX_count
  filter_upwards [num_manyD hC, lin_exp 1 (ε := 1 / 10 ^ 6) (by norm_num), eventually_ge_atTop (10 ^ 7)] with n h1 hln hn X t0 hX
  have hn' : (10 : ℝ) ^ 7 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [one_mul] at hln
  obtain ⟨g, hg⟩ : ∃ g, g = ⌊16 / 10000 * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  have hg1 : (g : ℝ) ≤ 16 / 10000 * n := by rw [hg]; exact Nat.floor_le (by positivity)
  have hg2 : 16 / 10000 * (n : ℝ) - 1 ≤ g := by
    have := Nat.lt_floor_add_one (16 / 10000 * (n : ℝ)); rw [← hg] at this; linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((1 / 4 - 2 / 10 ^ 5) * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  obtain ⟨Is, hIs⟩ : ∃ Is : Finset (Fin n → ℤ), Is = Fintype.piFinset fun _ => Icc (-1 : ℤ) 4 := ⟨_, rfl⟩
  have cI : Is.card = 6 ^ n := by rw [hIs, Fintype.card_piFinset]; simp
  obtain ⟨f, hf⟩ : ∃ f : (((Fin n → ℤ) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n))) × ((Fin n → ℤ) × (Fin n → Fin n)) →
    Finset (Finset (Fin n × Fin n)), f = fun q => univ.filter fun H => CaseX g q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2 H := ⟨_, rfl⟩
  have hsub : ((diags n).filter fun H => (Good (3 * n / 25) (n / 1000) H ∧ NF H) ∧ psi (3 * n / 25) (n / 1000) X t0 H ≠ 0) ⊆
      (((F4 n ×ˢ univ) ×ˢ (univ ×ˢ univ)) ×ˢ (Is ×ˢ univ)).biUnion f := fun H hH => by
    obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := mem_filter.1 hH
    obtain ⟨t, W, Xs, L, i, y, hi, hc⟩ := coverX hn (mem_diags.1 a1) a2 a3 a4 hX hg1
    refine mem_biUnion.2 ⟨(((t, W), (Xs, L)), (i, y)), ?_, by rw [hf]; exact mem_filter.2 ⟨mem_univ _, hc⟩⟩
    refine mem_product.2 ⟨mem_product.2 ⟨mem_product.2 ⟨Fintype.mem_piFinset.2 fun v => mem_Icc.2 (hc.hr v), mem_univ _⟩,
      mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩, mem_product.2 ⟨?_, mem_univ _⟩⟩
    rw [hIs]; exact Fintype.mem_piFinset.2 hi
  have hone : ∀ q ∈ (((F4 n ×ˢ univ) ×ˢ (univ ×ˢ univ)) ×ˢ (Is ×ˢ univ)), ((f q).card : ℝ) ≤ r := fun q _ => by
    rw [hf]
    refine bd _ hr0 fun hne => ?_
    obtain ⟨k, μ, E, v0, b1, b2, b3, b4⟩ := h9 n hn g hg1 q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2 hne
    rw [hr]; exact b4.trans (h1 k μ E v0 g hg1 hg2 b1 b2 b3)
  have h2 : (((diags n).filter fun H => (Good (3 * n / 25) (n / 1000) H ∧ NF H) ∧ psi (3 * n / 25) (n / 1000) X t0 H ≠ 0).card : ℝ) ≤
      ∑ _q ∈ (((F4 n ×ˢ univ) ×ˢ (univ ×ˢ univ)) ×ˢ (Is ×ˢ univ) :
        Finset ((((Fin n → ℤ) × Finset (Fin n)) × (Finset (Fin n) × Finset (Fin n))) × ((Fin n → ℤ) × (Fin n → Fin n)))), r := by
    refine le_trans ?_ (sum_le_sum hone)
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine h2.trans ?_
  have hF : (F4 n).card = 4 ^ n := by unfold F4; simp [Fintype.card_piFinset]
  rw [sum_const, nsmul_eq_mul, card_product, card_product, card_product, card_product, card_product, hF, cI, card_univ, card_univ,
    Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have e8 : ∀ {a : ℝ}, 0 ≤ a → a ≤ 8 → a ^ n ≤ (2 : ℝ) ^ (3 * (n : ℝ)) := fun h0 h => pw h0 (e := 3)
    (h.trans (le_of_eq (by rw [show (2 : ℝ) ^ (3 : ℝ) = 2 ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast 2 3]; norm_num))) le_rfl
  refine (mm (mm (mm (mm (e8 (by norm_num) (by norm_num)) (e8 (by norm_num) (by norm_num)) (by positivity))
    (mm (e8 (by norm_num) (by norm_num)) (e8 (by norm_num) (by norm_num)) (by positivity)) (by positivity))
    (mm (e8 (by norm_num) (by norm_num)) (pw (E := 1 / 10 ^ 6 * ((n : ℝ) * n)) hn0 hln (le_of_eq (by ring))) (by positivity)) (by positivity))
    hr.le hr0).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have e4 : (10 : ℝ) ^ 7 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' hn0
  rw [sq]; linarith

end
end QGCD
#print axioms QGCD.caseX_count
#print axioms QGCD.coverX
#print axioms QGCD.X_manyD
