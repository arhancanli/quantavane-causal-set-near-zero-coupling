import QGCDFam
import QGCDPart
import QGCDTight
import QGCWCount

/-! # Range |b| <= 1/100, step 7f: an admissible diagram without holes gives a family of rows (data of Lemma 8) -/

namespace QGCD
open Finset QGCW
open scoped Classical
noncomputable section
theorem mem_rowD {V : Type*} [Fintype V] [DecidableEq V] {t : V → ℤ} {Th : Finset V} {i : ℤ} {M s : ℕ} {B : Finset V}
    {r : Finset V × Finset V} : r ∈ rowD t Th i M s B ↔ r ∈ Th.powerset ×ˢ Th.powerset ∧ Disjoint r.1 r.2 ∧
    (Th.filter fun w => (w ∈ r.1 ∧ t w ≠ i + 1) ∨ (w ∈ r.2 ∧ t w ≠ i - 1)).card ≤ M ∧ (StS t Th i r).card ≤ s ∧
      ∀ w ∈ B, ¬ StdR t i r w := mem_filter

variable {n : ℕ}

/-- Admissible diagrams for `(X, D, Y, t)`; `Y`: the partners outside `X`. -/
structure AdmD (d k0 : ℕ) (X D Y : Finset (Fin n)) (t : Fin n → ℤ) (H : Finset (Fin n × Fin n)) : Prop where
  diag : IsDiag H
  std : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1
  coef : psiJ d k0 X t (touch H X) ≠ 0
  par : Yq d k0 X t (touch H X) = Y
  low : ∀ u ∈ D, (nb H u).card < d
  kept : ∀ u ∈ Y, d ≤ (nb H u).card

set_option maxHeartbeats 1000000 in
theorem adm_dataD {k0 : ℕ} {X D Y Th : Finset (Fin n)} {t : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (hn : 10 ^ 7 ≤ n)
    (h : AdmD (3 * n / 25) k0 X D Y t H) (hF : NF H) (hTh : Thᶜ = X ∪ (Y ∪ D)) (hDX : Disjoint D X) (hDY : Disjoint D Y)
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (hk : (Thᶜ.card : ℝ) ≤ 68 / 10000 * n) :
    ∃ (τ : Fin n → Fin 6) (i : Fin n → ℤ) (y : Fin n → Fin n), (∀ v, τ v = 0 ↔ v ∈ Th) ∧ (∀ v, (τ v ≠ 0 ∧ τ v ≠ 1) ↔ v ∈ X ∪ D) ∧
      (∀ v, i v ∈ Icc (-1 : ℤ) 4) ∧ (∀ v ∈ Th, i v = 0 ∧ y v = v) ∧
      Fam t Th (3 * n / 25) ⌊6 / 100 * (n : ℝ)⌋₊ ⌊47 / 10000 * (n : ℝ)⌋₊ ⌊2 / 1000 * (n : ℝ)⌋₊ (3 * n / 25 - Thᶜ.card) τ i y (rowf H Th) := by
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hin : ∀ {v}, v ∈ X ∪ (Y ∪ D) → v ∉ Th := fun {v} hv => mem_compl.1 (hTh ▸ hv)
  have hout : ∀ {v}, v ∉ Th → v ∈ X ∨ v ∈ Y ∨ v ∈ D := fun {v} hv => by
    have : v ∈ X ∪ (Y ∪ D) := hTh ▸ mem_compl.2 hv
    simpa [mem_union] using this
  have hThX : Th ⊆ Xᶜ := fun v hv => mem_compl.2 fun hx => hin (mem_union_left _ hx) hv
  have hYX : ∀ {v}, v ∈ Y → v ∉ X := fun hv => mem_compl.1 (Yq_sub _ _ _ _ _ (h.par ▸ hv))
  obtain ⟨hQ, hB, -, -, i6, i11⟩ := base_tight hn h.diag hF (fun v _ => hr v) (fun u v e hu hv =>
    h.std u v e (mem_compl.1 (hThX hu)) (mem_compl.1 (hThX hv))) (hk.trans (by linarith))
  -- rows
  have rU : ∀ {v}, v ∉ Th → ∀ w, w ∈ (rowf H Th v).1 ↔ w ∈ Th ∧ (v, w) ∈ H := fun hv w => by rw [rowf_out hv, mem_filter]
  have rL : ∀ {v}, v ∉ Th → ∀ w, w ∈ (rowf H Th v).2 ↔ w ∈ Th ∧ (w, v) ∈ H := fun hv w => by rw [rowf_out hv, mem_filter]
  have hKn : ∀ {v}, v ∉ Th → Kn (rowf H Th v) = nb H v ∩ Th := fun {v} hv => by
    ext w; rw [Kn, mem_union, rU hv, rL hv, mem_inter, mem_nb]; tauto
  have hdis : ∀ {v}, v ∉ Th → Disjoint (rowf H Th v).1 (rowf H Th v).2 := fun {v} hv => disjoint_left.2 fun w h1 h2 =>
    h.diag.1 v (.head ((rU hv w).1 h1).2 (.single ((rL hv w).1 h2).2))
  have hpw : ∀ {v}, v ∉ Th → rowf H Th v ∈ Th.powerset ×ˢ Th.powerset := fun hv =>
    mem_product.2 ⟨mem_powerset.2 fun w hw => ((rU hv w).1 hw).1, mem_powerset.2 fun w hw => ((rL hv w).1 hw).1⟩
  have hrow : ∀ {v}, v ∉ Th → ∀ (i : ℤ) (M s : ℕ), (Ns H t Th v i).card ≤ M → ((nb H v ∩ Th).card ≤ s ∨ Th.card ≤ s) →
      rowf H Th v ∈ rowD t Th i M s ∅ := fun {v} hv i M s h1 h2 => by
    refine mem_rowD.2 ⟨hpw hv, hdis hv, (card_le_card fun w hw => ?_).trans h1, ?_, fun w hw => absurd hw (notMem_empty _)⟩
    · obtain ⟨g1, g2⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨g1, g2.imp (fun g => ⟨((rU hv w).1 g.1).2, g.2⟩) fun g => ⟨((rL hv w).1 g.1).2, g.2⟩⟩
    · rcases h2 with h2 | h2
      · refine (card_le_card fun w hw => ?_).trans h2
        obtain ⟨g1, g2⟩ := mem_filter.1 hw
        exact mem_inter.2 ⟨mem_nb.2 (g2.imp (fun g => ((rU hv w).1 g.1).2) fun g => ((rL hv w).1 g.1).2), g1⟩
      · exact (card_le_card (filter_subset _ _)).trans h2
  have hstd0 : ∀ {v}, v ∉ X → (Ns H t Th v (t v)).card ≤ 0 := fun {v} hv => by
    rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨g1, g2⟩ := mem_filter.1 hw
    have wX := mem_compl.1 (hThX g1)
    rcases g2 with g | g
    · exact g.2 (h.std v w g.1 hv wX)
    · have := h.std w v g.1 wX hv; omega
  have inT : ∀ v, (nb H v ∩ Th).card ≤ (nb H v).card := fun v => card_le_card inter_subset_left
  -- numbers
  have k1 : Thᶜ.card * 10000 ≤ 68 * n := by
    have : ((Thᶜ.card * 10000 : ℕ) : ℝ) ≤ ((68 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have M2 : ⌊2 / 1000 * (n : ℝ)⌋₊ * 1000 ≤ 2 * n := by
    have := Nat.floor_le (show 0 ≤ 2 / 1000 * (n : ℝ) by positivity)
    have : ((⌊2 / 1000 * (n : ℝ)⌋₊ * 1000 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have point : ∀ v, ∃ (a : Fin 6) (i : ℤ) (y : Fin n), (a = 0 ↔ v ∈ Th) ∧ ((a ≠ 0 ∧ a ≠ 1) ↔ v ∈ X ∪ D) ∧ i ∈ Icc (-1 : ℤ) 4 ∧
      (v ∈ Th → i = 0 ∧ y = v) ∧ (a = 1 → rowf H Th v ∈ rowD t Th i 0 Th.card ∅) ∧ (a = 2 → rowf H Th v ∈ rowD t Th i 0 (3 * n / 25) ∅) ∧
      (a = 3 → rowf H Th v ∈ prs Th ⌊6 / 100 * (n : ℝ)⌋₊) ∧ (a = 4 → rowf H Th v ∈ rowD t Th i ⌊47 / 10000 * (n : ℝ)⌋₊ (3 * n / 25) ∅) ∧
      (a = 5 → rowf H Th v ∈ rowD t Th i ⌊2 / 1000 * (n : ℝ)⌋₊ Th.card ∅) ∧ (a = 5 → ¬ BigL t Th (3 * n / 25 - Thᶜ.card) i →
        y ≠ v ∧ 3 * n / 25 - Thᶜ.card ≤ (Kn (rowf H Th y)).card ∧ Kn (rowf H Th y) ⊆ side t Th i ∧
          ∀ w ∈ Kn (rowf H Th y), ¬ StdR t i (rowf H Th v) w) := by
    intro v
    have it : t v ∈ Icc (-1 : ℤ) 4 := mem_Icc.2 ⟨by have := hr v; omega, by have := hr v; omega⟩
    by_cases hv : v ∈ Th
    · have nXD : v ∉ X ∪ D := fun k => hin (by rcases mem_union.1 k with k | k
                                               · exact mem_union_left _ k
                                               · exact mem_union_right _ (mem_union_right _ k)) hv
      exact ⟨0, 0, v, by simp [hv], by simp [nXD], mem_Icc.2 ⟨by norm_num, by norm_num⟩, fun _ => ⟨rfl, rfl⟩, (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)),
        (absurd · (by decide)), (absurd · (by decide))⟩
    by_cases hvX : v ∈ X
    · have iXD : v ∈ X ∪ D := mem_union_left _ hvX
      by_cases c1 : (nb H v ∩ Th).card ≤ ⌊6 / 100 * (n : ℝ)⌋₊
      · refine ⟨3, 0, v, by simp [hv], by simp [iXD], mem_Icc.2 ⟨by norm_num, by norm_num⟩, fun k => absurd k hv, (absurd · (by decide)), (absurd · (by decide)), fun _ => ?_, (absurd · (by decide)),
          (absurd · (by decide)), (absurd · (by decide))⟩
        refine mem_filter.2 ⟨hpw hv, ?_⟩
        rw [← card_union_of_disjoint (hdis hv)]
        exact (le_of_eq (congrArg card (hKn hv))).trans c1
      have c1' : 6 / 100 * (n : ℝ) ≤ (nb H v ∩ Th).card := ((Nat.floor_lt (by positivity)).1 (not_le.1 c1)).le
      by_cases c2 : (nb H v).card < 3 * n / 25
      · obtain ⟨i, g1, g2, g3⟩ := i6 v c1'
        exact ⟨4, i, v, by simp [hv], by simp [iXD], mem_Icc.2 ⟨g1, g2⟩, fun k => absurd k hv, (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)),
          fun _ => hrow hv i _ _ (Nat.le_floor g3) (Or.inl ((inT v).trans c2.le)), (absurd · (by decide)), (absurd · (by decide))⟩
      · rcases reasonD (D := 113 * n / 1000 + 1) (k := Thᶜ.card) (M := ⌊2 / 1000 * (n : ℝ)⌋₊) (m := n / 20) h.diag h.std h.coef hThX hB hQ
          (fun u hu => by
            obtain ⟨i, g1, g2, g3⟩ := i11 u (by
              have e1 : 113 * n ≤ 1000 * (nb H u ∩ Th).card := by omega
              have e2 : 113 * (n : ℝ) ≤ 1000 * (nb H u ∩ Th).card := by exact_mod_cast e1
              linarith)
            exact ⟨i, g1, g2, Nat.le_floor g3⟩)
          (by rw [h.par]; exact h.kept) le_rfl (by omega) (by omega) (by omega) hvX with g | ⟨i, g1, g2, g3, g4⟩
        · exact absurd g c2
        have r5 := hrow hv i _ Th.card g3 (Or.inr le_rfl)
        rcases g4 with g4 | ⟨y, hy, hyv, e1, e2, e3⟩
        · refine ⟨5, i, v, by simp [hv], by simp [iXD], mem_Icc.2 ⟨g1, g2⟩, fun k => absurd k hv, (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)),
            (absurd · (by decide)), fun _ => r5, fun _ hn => absurd ?_ hn⟩
          exact g4.imp (fun k => by omega) fun k => by omega
        · have hyT : y ∉ Th := hin (by
            rw [h.par] at hy
            rcases mem_union.1 hy with k | k
            · exact mem_union_left _ k
            · exact mem_union_right _ (mem_union_left _ k))
          refine ⟨5, i, y, by simp [hv], by simp [iXD], mem_Icc.2 ⟨g1, g2⟩, fun k => absurd k hv, (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)),
            (absurd · (by decide)), fun _ => r5, fun _ _ => ?_⟩
          rw [hKn hyT]
          refine ⟨hyv, by omega, fun w hw => mem_filter.2 ⟨(mem_inter.1 hw).2, e2 w hw⟩, fun w hw k => e3 w hw ?_⟩
          exact k.imp (fun g => ⟨((rU hv w).1 g.1).2, g.2⟩) fun g => ⟨((rL hv w).1 g.1).2, g.2⟩
    · by_cases hvD : v ∈ D
      · have iXD : v ∈ X ∪ D := mem_union_right _ hvD
        exact ⟨2, t v, v, by simp [hv], by simp [iXD], it, fun k => absurd k hv, (absurd · (by decide)),
          fun _ => hrow hv _ _ _ (hstd0 hvX) (Or.inl ((inT v).trans (h.low v hvD).le)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide))⟩
      · have nXD : v ∉ X ∪ D := fun k => (mem_union.1 k).elim hvX hvD
        exact ⟨1, t v, v, by simp [hv], by simp [nXD], it, fun k => absurd k hv,
          fun _ => hrow hv _ _ _ (hstd0 hvX) (Or.inr le_rfl), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide))⟩
  choose τ i y q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 using point
  exact ⟨τ, i, y, q0, q1, q2, q3, ⟨fun v hv => if_pos ((q0 v).1 hv), q4, q5, q6, q7, q8, q9⟩⟩

end
end QGCD
#print axioms QGCD.adm_dataD
