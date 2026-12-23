import QGCDAdm
import QGCKBlk

/-! # Rows of an admissible diagram with a set `Δ` of poor pairs

An element `v` of `Δ` has a partner `y ∈ Δ` on its side with fewer than 4 common neighbours. In the row of `v` the common neighbours are
moved to the other half of the row ("flipped"). Then they are not standard any more, the known set `Kn` does not change, and the row is a
row of type 5 of `Fam`. So `fam_count` applies word for word. -/

namespace QGCE
open Finset QGCW QGCD
open scoped Classical
noncomputable section
section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

def flipR (r : Finset V × Finset V) (B : Finset V) : Finset V × Finset V := ((r.1 \ B) ∪ (r.2 ∩ B), (r.2 \ B) ∪ (r.1 ∩ B))

theorem Kn_flip (r : Finset V × Finset V) (B : Finset V) : Kn (flipR r B) = Kn r := by
  ext w; simp only [Kn, flipR, mem_union, Finset.mem_sdiff, mem_inter]; tauto

theorem flip_rowD {t : V → ℤ} {Th : Finset V} {i : ℤ} {M : ℕ} {r : Finset V × Finset V} {B : Finset V} (h1 : r ∈ Th.powerset ×ˢ Th.powerset)
    (h2 : Disjoint r.1 r.2) (hs1 : ∀ w ∈ r.1, t w = i + 1) (hs2 : ∀ w ∈ r.2, t w = i - 1) (hM : (Kn r ∩ B).card ≤ M) :
    flipR r B ∈ rowD t Th i M Th.card ∅ ∧ ∀ w ∈ B, ¬ StdR t i (flipR r B) w := by
  constructor
  · refine mem_rowD.2 ⟨?_, ?_, (card_le_card fun w hw => ?_).trans hM, card_le_card (filter_subset _ _), fun w hw => absurd hw (notMem_empty _)⟩
    · obtain ⟨a, b⟩ := mem_product.1 h1
      have a := mem_powerset.1 a; have b := mem_powerset.1 b
      exact mem_product.2 ⟨mem_powerset.2 (union_subset (sdiff_subset.trans a) (inter_subset_left.trans b)),
        mem_powerset.2 (union_subset (sdiff_subset.trans b) (inter_subset_left.trans a))⟩
    · refine disjoint_left.2 fun w a b => ?_
      have k : w ∈ r.1 → w ∉ r.2 := fun g => disjoint_left.1 h2 g
      simp only [flipR, mem_union, Finset.mem_sdiff, mem_inter] at a b; tauto
    · obtain ⟨-, g⟩ := mem_filter.1 hw
      simp only [flipR, mem_union, Finset.mem_sdiff, mem_inter] at g
      have k1 := hs1 w; have k2 := hs2 w
      rw [mem_inter, Kn, mem_union]; tauto
  · intro w hw g
    unfold StdR at g; simp only [flipR, mem_union, Finset.mem_sdiff, mem_inter] at g
    rcases g with ⟨g | g, e⟩ | ⟨g | g, e⟩
    · exact g.2 hw
    · have := hs2 w g.1; omega
    · exact g.2 hw
    · have := hs1 w g.1; omega

/-- The rows with flipped common neighbours for the elements of `Δ`; `y`: partners. -/
def flR (Δ : Finset V) (y : V → V) (r : V → Finset V × Finset V) (v : V) : Finset V × Finset V :=
  if v ∈ Δ then flipR (r v) (Kn (r (y v))) else r v

theorem Kn_flR (Δ : Finset V) (y : V → V) (r : V → Finset V × Finset V) (v : V) : Kn (flR Δ y r v) = Kn (r v) := by
  unfold flR; split_ifs
  · exact Kn_flip _ _
  · rfl

theorem row_std {H : Finset (V × V)} {t : V → ℤ} {X Th : Finset V} (hs : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1)
    (hTh : ∀ {w}, w ∈ Th → w ∉ X) {v : V} (hv : v ∉ X) (hv2 : v ∉ Th) :
    rowf H Th v = ((Kn (rowf H Th v)).filter fun w => t w = t v + 1, (Kn (rowf H Th v)).filter fun w => t w = t v - 1) := by
  rw [rowf_out hv2]
  refine Prod.ext ?_ ?_ <;> ext w <;> simp only [Kn, mem_filter, mem_union]
  · constructor
    · exact fun g => ⟨Or.inl g, hs v w g.2 hv (hTh g.1)⟩
    · rintro ⟨g | g, e⟩
      · exact g
      · have := hs w v g.2 (hTh g.1) hv; omega
  · constructor
    · exact fun g => ⟨Or.inr g, by have := hs w v g.2 (hTh g.1) hv; omega⟩
    · rintro ⟨g | g, e⟩
      · have := hs v w g.2 hv (hTh g.1); omega
      · exact g

theorem flR_inj {H H' : Finset (V × V)} {t : V → ℤ} {X Th Δ : Finset V} {y : V → V}
    (hs : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1) (hs' : ∀ u v, (u, v) ∈ H' → u ∉ X → v ∉ X → t v = t u + 1)
    (hTh : ∀ {w}, w ∈ Th → w ∉ X) (hΔ : ∀ {w}, w ∈ Δ → w ∉ X ∧ w ∉ Th) (e : flR Δ y (rowf H Th) = flR Δ y (rowf H' Th)) :
    rowf H Th = rowf H' Th := by
  funext v
  by_cases hv : v ∈ Δ
  · have k : Kn (rowf H Th v) = Kn (rowf H' Th v) := by rw [← Kn_flR Δ y (rowf H Th) v, e, Kn_flR]
    rw [row_std hs hTh (hΔ hv).1 (hΔ hv).2, row_std hs' hTh (hΔ hv).1 (hΔ hv).2, k]
  · have := congrFun e v
    unfold flR at this
    rwa [if_neg hv, if_neg hv] at this

end gen

variable {n : ℕ}

/-- Admissible diagrams for `(X, D, Y0, Δ, t)`; `Y0`: partners outside `X`, `Δ`: poor pairs. -/
structure AdmW (d k0 : ℕ) (X D Y0 Δ : Finset (Fin n)) (t : Fin n → ℤ) (H : Finset (Fin n × Fin n)) : Prop where
  diag : IsDiag H
  std : ∀ u v, (u, v) ∈ H → u ∉ X → v ∉ X → t v = t u + 1
  coef : psiJ d k0 X t (touch H X) ≠ 0
  par : Yq d k0 X t (touch H X) = Y0
  low : ∀ u ∈ D, (nb H u).card < d
  kept : ∀ u ∈ Y0 ∪ Δ, d ≤ (nb H u).card
  poor : Poor 4 (inn H Xᶜ) t Δ

set_option maxHeartbeats 1000000 in
theorem adm_dataW {k0 : ℕ} {X D Y Δ Th : Finset (Fin n)} {t : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (hn : 10 ^ 7 ≤ n)
    (h : AdmW (3 * n / 25) k0 X D Y Δ t H) (hF : NF H) (hTh : Thᶜ = X ∪ ((Y ∪ Δ) ∪ D)) (hDX : Disjoint D X) (hDY : Disjoint D (Y ∪ Δ)) (hΔX : Δ ⊆ Xᶜ)
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (hk : (Thᶜ.card : ℝ) ≤ 68 / 10000 * n) :
    ∃ (τ : Fin n → Fin 6) (i : Fin n → ℤ) (y : Fin n → Fin n), (∀ v, τ v = 0 ↔ v ∈ Th) ∧ (∀ v, (τ v ≠ 0 ∧ τ v ≠ 1) ↔ v ∈ X ∪ D ∪ Δ) ∧
      (∀ v, i v ∈ Icc (-1 : ℤ) 4) ∧ (∀ v ∈ Th, i v = 0 ∧ y v = v) ∧
      Fam t Th (3 * n / 25) ⌊6 / 100 * (n : ℝ)⌋₊ ⌊47 / 10000 * (n : ℝ)⌋₊ ⌊2 / 1000 * (n : ℝ)⌋₊ (3 * n / 25 - Thᶜ.card) τ i y (flR Δ y (rowf H Th)) := by
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hin : ∀ {v}, v ∈ X ∪ ((Y ∪ Δ) ∪ D) → v ∉ Th := fun {v} hv => mem_compl.1 (hTh ▸ hv)
  have hout : ∀ {v}, v ∉ Th → v ∈ X ∨ (v ∈ Y ∨ v ∈ Δ) ∨ v ∈ D := fun {v} hv => by
    have : v ∈ X ∪ ((Y ∪ Δ) ∪ D) := hTh ▸ mem_compl.2 hv
    simp only [mem_union] at this; exact this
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
  obtain ⟨F, hFd⟩ : ∃ F : Fin n → Fin n → Finset (Fin n) × Finset (Fin n), F = fun v y =>
      if v ∈ Δ then flipR (rowf H Th v) (Kn (rowf H Th y)) else rowf H Th v := ⟨_, rfl⟩
  have point : ∀ v, ∃ (a : Fin 6) (i : ℤ) (y : Fin n), (a = 0 ↔ v ∈ Th) ∧ ((a ≠ 0 ∧ a ≠ 1) ↔ v ∈ X ∪ D ∪ Δ) ∧ i ∈ Icc (-1 : ℤ) 4 ∧
      (v ∈ Th → i = 0 ∧ y = v) ∧ (a = 1 → F v y ∈ rowD t Th i 0 Th.card ∅) ∧ (a = 2 → F v y ∈ rowD t Th i 0 (3 * n / 25) ∅) ∧
      (a = 3 → F v y ∈ prs Th ⌊6 / 100 * (n : ℝ)⌋₊) ∧ (a = 4 → F v y ∈ rowD t Th i ⌊47 / 10000 * (n : ℝ)⌋₊ (3 * n / 25) ∅) ∧
      (a = 5 → F v y ∈ rowD t Th i ⌊2 / 1000 * (n : ℝ)⌋₊ Th.card ∅) ∧ (a = 5 → ¬ BigL t Th (3 * n / 25 - Thᶜ.card) i →
        y ≠ v ∧ 3 * n / 25 - Thᶜ.card ≤ (Kn (rowf H Th y)).card ∧ Kn (rowf H Th y) ⊆ side t Th i ∧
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
      refine ⟨k1, ?_, fun w hw => ?_, fun w hw => by rw [e]; exact p2 w hw⟩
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
        · have hyT : y ∉ Th := hin (by
            rw [h.par] at hy
            rcases mem_union.1 hy with k | k
            · exact mem_union_left _ k
            · exact mem_union_right _ (mem_union_left _ (mem_union_left _ k)))
          refine ⟨5, i, y, by simp [hv], by simpa using iXD, mem_Icc.2 ⟨g1, g2⟩, fun k => absurd k hv, (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide)),
            (absurd · (by decide)), fun _ => r5, fun _ _ => ?_⟩
          rw [hKn hyT]
          refine ⟨hyv, by omega, fun w hw => mem_filter.2 ⟨(mem_inter.1 hw).2, e2 w hw⟩, fun w hw k => e3 w hw ?_⟩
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
  refine ⟨τ, i, y, q0, q1, q2, q3, ⟨fun v hv => ?_, fun v g => by rw [hFe]; exact q4 v g, fun v g => by rw [hFe]; exact q5 v g,
    fun v g => by rw [hFe]; exact q6 v g, fun v g => by rw [hFe]; exact q7 v g, fun v g => by rw [hFe]; exact q8 v g, fun v g g' => ?_⟩⟩
  · have hv2 := (q0 v).1 hv
    have : v ∉ Δ := fun k => hin (mem_union_right _ (mem_union_left _ (mem_union_right _ k))) hv2
    unfold flR; rw [if_neg this]; exact if_pos hv2
  · rw [Kn_flR, hFe]; exact q9 v g g'

end
end QGCE
#print axioms QGCE.adm_dataW
