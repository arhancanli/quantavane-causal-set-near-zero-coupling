import QGCERow
import QGCUInv

/-! # Isomorphism classes, step 3: rows, when more elements than `X ∪ Y ∪ Δ ∪ D` are exposed (`adm_dataW` with `⊆`), and rows of moved points -/

namespace QGCU
open Finset QGCW QGCD QGCE
open scoped Classical
noncomputable section
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem adm_dataU {k0 : ℕ} {X D Y Δ Th : Finset (Fin n)} {t : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (hn : 10 ^ 7 ≤ n)
    (h : AdmW (3 * n / 25) k0 X D Y Δ t H) (hF : NF H) (hTh : X ∪ ((Y ∪ Δ) ∪ D) ⊆ Thᶜ) (hDX : Disjoint D X) (hDY : Disjoint D (Y ∪ Δ)) (hΔX : Δ ⊆ Xᶜ)
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (hk : (Thᶜ.card : ℝ) ≤ 69 / 10000 * n) :
    ∃ (τ : Fin n → Fin 6) (i : Fin n → ℤ) (y : Fin n → Fin n), (∀ v, τ v = 0 ↔ v ∈ Th) ∧ (∀ v, (τ v ≠ 0 ∧ τ v ≠ 1) ↔ v ∈ X ∪ D ∪ Δ) ∧
      (∀ v, i v ∈ Icc (-1 : ℤ) 4) ∧ (∀ v ∈ Th, i v = 0 ∧ y v = v) ∧
      (∀ v, τ v = 5 → ¬ BigL t Th (3 * n / 25 - Thᶜ.card) (i v) → y v ∈ X ∪ (Y ∪ Δ)) ∧
      Fam t Th (3 * n / 25) ⌊6 / 100 * (n : ℝ)⌋₊ ⌊47 / 10000 * (n : ℝ)⌋₊ ⌊2 / 1000 * (n : ℝ)⌋₊ (3 * n / 25 - Thᶜ.card) τ i y (flR Δ y (rowf H Th)) := by
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hin : ∀ {v}, v ∈ X ∪ ((Y ∪ Δ) ∪ D) → v ∉ Th := fun {v} hv => mem_compl.1 (hTh hv)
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
  have k1 : Thᶜ.card * 10000 ≤ 69 * n := by
    have : ((Thᶜ.card * 10000 : ℕ) : ℝ) ≤ ((69 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have M2 : ⌊2 / 1000 * (n : ℝ)⌋₊ * 1000 ≤ 2 * n := by
    have := Nat.floor_le (show 0 ≤ 2 / 1000 * (n : ℝ) by positivity)
    have : ((⌊2 / 1000 * (n : ℝ)⌋₊ * 1000 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨F, hFd⟩ : ∃ F : Fin n → Fin n → Finset (Fin n) × Finset (Fin n), F = fun v y =>
      if v ∈ Δ then flipR (rowf H Th v) (Kn (rowf H Th y)) else rowf H Th v := ⟨_, rfl⟩
  have point : ∀ v, ∃ (a : Fin 6) (i : ℤ) (y : Fin n), (a = 0 ↔ v ∈ Th) ∧ ((a ≠ 0 ∧ a ≠ 1) ↔ v ∈ X ∪ D ∪ Δ) ∧ i ∈ Icc (-1 : ℤ) 4 ∧
      (v ∈ Th → i = 0 ∧ y = v) ∧ (a = 1 → F v y ∈ rowD t Th i 0 Th.card ∅) ∧ (a = 2 → F v y ∈ rowD t Th i 0 (3 * n / 25) ∅) ∧
      (a = 3 → F v y ∈ prs Th ⌊6 / 100 * (n : ℝ)⌋₊) ∧ (a = 4 → F v y ∈ rowD t Th i ⌊47 / 10000 * (n : ℝ)⌋₊ (3 * n / 25) ∅) ∧
      (a = 5 → F v y ∈ rowD t Th i ⌊2 / 1000 * (n : ℝ)⌋₊ Th.card ∅) ∧ (a = 5 → ¬ BigL t Th (3 * n / 25 - Thᶜ.card) i →
        y ∈ X ∪ (Y ∪ Δ) ∧ y ≠ v ∧ 3 * n / 25 - Thᶜ.card ≤ (Kn (rowf H Th y)).card ∧ Kn (rowf H Th y) ⊆ side t Th i ∧
          ∀ w ∈ Kn (rowf H Th y), ¬ StdR t i (F v y) w) := by
    intro v
    by_cases hvΔ : v ∈ Δ
    · -- an element of a poor pair
      have hvX : v ∉ X := mem_compl.1 (hΔX hvΔ)
      have inE : ∀ {x}, x ∈ Δ → x ∈ X ∪ ((Y ∪ Δ) ∪ D) := fun hx => mem_union_right _ (mem_union_left _ (mem_union_right _ hx))
      have hv : v ∉ Th := hin (inE hvΔ)
      obtain ⟨y, hy, k1, k2, k3⟩ := h.poor v hvΔ
      have hyX : y ∉ X := mem_compl.1 (hΔX hy)
      have hyT : y ∉ Th := hin (inE hy)
      have hsub : ∀ x, nb H x ∩ Th ⊆ nb (inn H Xᶜ) x ∨ x ∈ X := fun x => by
        by_cases hx : x ∈ X
        · exact Or.inr hx
        · refine Or.inl fun w hw => ?_
          obtain ⟨g1, g2⟩ := mem_inter.1 hw
          rw [mem_nb, mem_inn, mem_inn]
          rcases mem_nb.1 g1 with g | g
          · exact Or.inl ⟨g, mem_compl.2 hx, hThX g2⟩
          · exact Or.inr ⟨g, hThX g2, mem_compl.2 hx⟩
      have hB : (Kn (rowf H Th v) ∩ Kn (rowf H Th y)).card ≤ ⌊2 / 1000 * (n : ℝ)⌋₊ := by
        rw [hKn hv, hKn hyT]
        have g1 := (card_le_card (inter_subset_inter ((hsub v).resolve_right hvX) ((hsub y).resolve_right hyX))).trans_lt k3
        refine le_trans g1.le (Nat.le_floor ?_)
        push_cast; linarith
      obtain ⟨p1, p2⟩ := flip_rowD (t := t) (i := t v) (hpw hv) (hdis hv)
        (fun w hw => h.std v w ((rU hv w).1 hw).2 hvX (mem_compl.1 (hThX ((rU hv w).1 hw).1)))
        (fun w hw => by have := h.std w v ((rL hv w).1 hw).2 (mem_compl.1 (hThX ((rL hv w).1 hw).1)) hvX; omega) hB
      have e : F v y = flipR (rowf H Th v) (Kn (rowf H Th y)) := by rw [hFd]; exact if_pos hvΔ
      refine ⟨5, t v, y, by simp [hv], by simp [hvΔ], mem_Icc.2 ⟨by have := hr v; omega, by have := hr v; omega⟩, fun k => absurd k hv,
        (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), fun _ => by rw [e]; exact p1, fun _ _ => ?_⟩
      refine ⟨mem_union_right _ (mem_union_right _ hy), k1, ?_, fun w hw => ?_, fun w hw => by rw [e]; exact p2 w hw⟩
      · rw [hKn hyT]
        have g1 := h.kept y (mem_union_right _ hy)
        have g2 : (nb H y).card ≤ (nb H y ∩ Th).card + Thᶜ.card := (card_le_card fun x hx => by
          by_cases g : x ∈ Th
          · exact mem_union_left _ (mem_inter.2 ⟨hx, g⟩)
          · exact mem_union_right _ (mem_compl.2 g)).trans (card_union_le _ _)
        omega
      · rw [hKn hyT] at hw
        obtain ⟨g1, g2⟩ := mem_inter.1 hw
        have g3 := mem_compl.1 (hThX g2)
        refine mem_filter.2 ⟨g2, ?_⟩
        rw [Int.odd_iff]; rw [Int.even_iff] at k2
        rcases mem_nb.1 g1 with g | g
        · have := h.std y w g hyX g3; omega
        · have := h.std w y g g3 hyX; omega
    have hFv : ∀ y, F v y = rowf H Th v := fun y => by rw [hFd]; exact if_neg hvΔ
    simp only [hFv]
    have it : t v ∈ Icc (-1 : ℤ) 4 := mem_Icc.2 ⟨by have := hr v; omega, by have := hr v; omega⟩
    by_cases hv : v ∈ Th
    · have nXD : v ∉ X ∪ D ∪ Δ := fun k => hin (by simp only [mem_union] at k ⊢; tauto) hv
      exact ⟨0, 0, v, by simp [hv], by simpa using nXD, mem_Icc.2 ⟨by norm_num, by norm_num⟩, fun _ => ⟨rfl, rfl⟩, (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)),
        (absurd · (by decide)), (absurd · (by decide))⟩
    by_cases hvX : v ∈ X
    · have iXD : v ∈ X ∪ D ∪ Δ := mem_union_left _ (mem_union_left _ hvX)
      by_cases c1 : (nb H v ∩ Th).card ≤ ⌊6 / 100 * (n : ℝ)⌋₊
      · refine ⟨3, 0, v, by simp [hv], by simpa using iXD, mem_Icc.2 ⟨by norm_num, by norm_num⟩, fun k => absurd k hv, (absurd · (by decide)), (absurd · (by decide)), fun _ => ?_, (absurd · (by decide)),
          (absurd · (by decide)), (absurd · (by decide))⟩
        refine mem_filter.2 ⟨hpw hv, ?_⟩
        rw [← card_union_of_disjoint (hdis hv)]
        exact (le_of_eq (congrArg card (hKn hv))).trans c1
      have c1' : 6 / 100 * (n : ℝ) ≤ (nb H v ∩ Th).card := ((Nat.floor_lt (by positivity)).1 (not_le.1 c1)).le
      by_cases c2 : (nb H v).card < 3 * n / 25
      · obtain ⟨i, g1, g2, g3⟩ := i6 v c1'
        exact ⟨4, i, v, by simp [hv], by simpa using iXD, mem_Icc.2 ⟨g1, g2⟩, fun k => absurd k hv, (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)),
          fun _ => hrow hv i _ _ (Nat.le_floor g3) (Or.inl ((inT v).trans c2.le)), (absurd · (by decide)), (absurd · (by decide))⟩
      · rcases reasonD (D := 113 * n / 1000 + 1) (k := Thᶜ.card) (M := ⌊2 / 1000 * (n : ℝ)⌋₊) (m := n / 20) h.diag h.std h.coef hThX hB hQ
          (fun u hu => by
            obtain ⟨i, g1, g2, g3⟩ := i11 u (by
              have e1 : 113 * n ≤ 1000 * (nb H u ∩ Th).card := by omega
              have e2 : 113 * (n : ℝ) ≤ 1000 * (nb H u ∩ Th).card := by exact_mod_cast e1
              linarith)
            exact ⟨i, g1, g2, Nat.le_floor g3⟩)
          (by rw [h.par]; exact fun u hu => h.kept u (mem_union_left _ hu)) le_rfl (by omega) (by omega) (by omega) hvX with g | ⟨i, g1, g2, g3, g4⟩
        · exact absurd g c2
        have r5 := hrow hv i _ Th.card g3 (Or.inr le_rfl)
        rcases g4 with g4 | ⟨y, hy, hyv, e1, e2, e3⟩
        · refine ⟨5, i, v, by simp [hv], by simpa using iXD, mem_Icc.2 ⟨g1, g2⟩, fun k => absurd k hv, (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)),
            (absurd · (by decide)), fun _ => r5, fun _ hn => absurd ?_ hn⟩
          exact g4.imp (fun k => by omega) fun k => by omega
        · have hyU : y ∈ X ∪ (Y ∪ Δ) := by
            rw [h.par] at hy
            exact (mem_union.1 hy).elim (mem_union_left _) fun k => mem_union_right _ (mem_union_left _ k)
          have hyT : y ∉ Th := hin (by
            rw [h.par] at hy
            rcases mem_union.1 hy with k | k
            · exact mem_union_left _ k
            · exact mem_union_right _ (mem_union_left _ (mem_union_left _ k)))
          refine ⟨5, i, y, by simp [hv], by simpa using iXD, mem_Icc.2 ⟨g1, g2⟩, fun k => absurd k hv, (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)),
            (absurd · (by decide)), fun _ => r5, fun _ _ => ?_⟩
          rw [hKn hyT]
          refine ⟨hyU, hyv, by omega, fun w hw => mem_filter.2 ⟨(mem_inter.1 hw).2, e2 w hw⟩, fun w hw k => e3 w hw ?_⟩
          exact k.imp (fun g => ⟨((rU hv w).1 g.1).2, g.2⟩) fun g => ⟨((rL hv w).1 g.1).2, g.2⟩
    · by_cases hvD : v ∈ D
      · have iXD : v ∈ X ∪ D ∪ Δ := mem_union_left _ (mem_union_right _ hvD)
        exact ⟨2, t v, v, by simp [hv], by simpa using iXD, it, fun k => absurd k hv, (absurd · (by decide)),
          fun _ => hrow hv _ _ _ (hstd0 hvX) (Or.inl ((inT v).trans (h.low v hvD).le)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide))⟩
      · have nXD : v ∉ X ∪ D ∪ Δ := fun k => by simp only [mem_union] at k; tauto
        exact ⟨1, t v, v, by simp [hv], by simpa using nXD, it, fun k => absurd k hv,
          fun _ => hrow hv _ _ _ (hstd0 hvX) (Or.inr le_rfl), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide))⟩
  choose τ i y q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 using point
  have hFe : ∀ v, flR Δ y (rowf H Th) v = F v (y v) := fun v => by rw [hFd]; rfl
  refine ⟨τ, i, y, q0, q1, q2, q3, fun v g g' => (q9 v g g').1, ⟨fun v hv => ?_, fun v g => by rw [hFe]; exact q4 v g, fun v g => by rw [hFe]; exact q5 v g,
    fun v g => by rw [hFe]; exact q6 v g, fun v g => by rw [hFe]; exact q7 v g, fun v g => by rw [hFe]; exact q8 v g, fun v g g' => ?_⟩⟩
  · have hv2 := (q0 v).1 hv
    have : v ∉ Δ := fun k => hin (mem_union_right _ (mem_union_left _ (mem_union_right _ k))) hv2
    unfold flR; rw [if_neg this]; exact if_pos hv2
  · rw [Kn_flR, hFe]; exact (q9 v g g').2


/-- `flR_inj` at one point. -/
theorem flR_at {H H' : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {X Th Δ : Finset (Fin n)} {y : Fin n → Fin n}
    (hs : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) (hs' : ∀ u v, (u, v) ∈ H' → u ∉ X → v ∉ X → t v = t u + 1)
    (hTh : ∀ {w}, w ∈ Th → w ∉ X) (hΔ : ∀ {w}, w ∈ Δ → w ∉ X ∧ w ∉ Th) {v : Fin n}
    (e : flR Δ y (rowf H Th) v = flR Δ y (rowf H' Th) v) : rowf H Th v = rowf H' Th v := by
  by_cases hv : v ∈ Δ
  · have k : Kn (rowf H Th v) = Kn (rowf H' Th v) := by rw [← Kn_flR Δ y (rowf H Th) v, e, Kn_flR]
    rw [row_std hs hTh (hΔ hv).1 (hΔ hv).2, row_std hs' hTh (hΔ hv).1 (hΔ hv).2, k]
  · unfold flR at e
    rwa [if_neg hv, if_neg hv] at e

/-- Elements of one orbit have the same row over a base of fixed points. -/
theorem row_inv {α : Equiv.Perm (Fin n)} {H : Finset (Fin n × Fin n)} (h : Inv α H) {Th : Finset (Fin n)} (hM : α.support ⊆ Thᶜ) {v : Fin n}
    (hv : v ∉ Th) : rowf H Th v = rowf H Th (α v) := by
  have hv' : α v ∉ Th := mem_compl.1 ((mem_sup_iff hM v).2 (mem_compl.2 hv))
  have fx : ∀ {w}, w ∈ Th → α w = w := fun {w} hw => sup_fix fun k => mem_compl.1 (hM k) hw
  rw [rowf_out hv, rowf_out hv']
  refine Prod.ext (filter_congr fun w hw => ?_) (filter_congr fun w hw => ?_)
  · rw [h v w, fx hw]
  · rw [h w v, fx hw]

/-- Delete the rows of `I`. -/
def cutI (I : Finset (Fin n)) (r : Fin n → Finset (Fin n) × Finset (Fin n)) (v : Fin n) : Finset (Fin n) × Finset (Fin n) := if v ∈ I then (∅, ∅) else r v

/-- Deleted rows are rows of type 2. -/
theorem Fam_cut {t : Fin n → ℤ} {Th I U : Finset (Fin n)} {s K M1 M2 β : ℕ} {τ : Fin n → Fin 6} {i : Fin n → ℤ} {y : Fin n → Fin n}
    {r : Fin n → Finset (Fin n) × Finset (Fin n)} (h : Fam t Th s K M1 M2 β τ i y r) (hy : ∀ v, τ v = 5 → ¬ BigL t Th β (i v) → y v ∈ U) (hU : Disjoint I U) :
    Fam t Th s K M1 M2 β (fun v => if v ∈ I then 2 else τ v) i y (cutI I r) := by
  have k : ∀ {v} {a : Fin 6}, a ≠ 2 → (if v ∈ I then 2 else τ v) = a → v ∉ I ∧ τ v = a := fun {v a} ha e => by
    by_cases hv : v ∈ I
    · rw [if_pos hv] at e; exact absurd e.symm ha
    · rw [if_neg hv] at e; exact ⟨hv, e⟩
  have c : ∀ {v}, v ∉ I → cutI I r v = r v := fun hv => if_neg hv
  refine ⟨fun v e => ?_, fun v e => ?_, fun v e => ?_, fun v e => ?_, fun v e => ?_, fun v e => ?_, fun v e hb => ?_⟩
  · obtain ⟨e1, e2⟩ := k (by decide) e; rw [c e1]; exact h.f0 v e2
  · obtain ⟨e1, e2⟩ := k (by decide) e; rw [c e1]; exact h.f1 v e2
  · by_cases hv : v ∈ I
    · have e0 : cutI I r v = (∅, ∅) := if_pos hv
      rw [e0]
      exact mem_rowD.2 ⟨by simp, by simp, by simp, by simp [StS, StdR], fun w hw => absurd hw (notMem_empty _)⟩
    · rw [if_neg hv] at e; rw [c hv]; exact h.f2 v e
  · obtain ⟨e1, e2⟩ := k (by decide) e; rw [c e1]; exact h.f3 v e2
  · obtain ⟨e1, e2⟩ := k (by decide) e; rw [c e1]; exact h.f4 v e2
  · obtain ⟨e1, e2⟩ := k (by decide) e; rw [c e1]; exact h.f5 v e2
  · obtain ⟨e1, e2⟩ := k (by decide) e
    rw [c e1, c fun g => disjoint_left.1 hU g (hy v e2 hb)]; exact h.f6 v e2 hb

end
end QGCU
#print axioms QGCU.adm_dataU
#print axioms QGCU.Fam_cut
