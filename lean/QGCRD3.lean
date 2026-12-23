import QGCRD1
import QGCRD2
import QGCRAStage1

/-! # Range |b| <= 3/25: an admissible diagram outside F0 gives labels, main rows and lost pairs (classes of the paper for K = 1) -/

namespace QGCR
open Finset QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem touch_two {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (V × V)} {X Z : Finset V} (h : X ⊆ Z) : touch (touch H Z) X = touch H X := by
  ext ⟨a, b⟩; simp only [mem_touch]
  constructor
  · rintro ⟨⟨a1, -⟩, a2⟩; exact ⟨a1, a2⟩
  · rintro ⟨a1, a2⟩; exact ⟨⟨a1, a2.imp (@h _) (@h _)⟩, a2⟩

theorem lay_adm {d k0 : ℕ} {X D Y : Finset (Fin n)} {t : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (h : AdmD d k0 X D Y t H) : Lay H t Xᶜ :=
  ⟨fun u v e hu hv => h.std u v e (mem_compl.1 hu) (mem_compl.1 hv), by
    rw [compl_compl]; exact psiJ_noConf (touch_two subset_rfl) h.coef⟩

theorem St_nb {H : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {Th : Finset (Fin n)} {x : Fin n} {i : ℤ} : St H t Th x i ⊆ nb H x ∩ Th := fun w hw => by
  obtain ⟨h1, h2⟩ := mem_St.1 hw
  exact mem_inter.2 ⟨mem_nb.2 (h2.imp And.left And.left), h1⟩

/-- **The classes of an element of `X`** (K = 1): class 4 = low row, class 1 = less than `d` neighbours, class 2 = outer level or partner. -/
theorem classX (hn : 10 ^ 6 ≤ n) {d k0 : ℕ} {X Y D Th : Finset (Fin n)} {t : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (h : AdmD d k0 X D Y t H)
    (hF : NoH12 H) (hTh : Thᶜ = X ∪ (Y ∪ D)) (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (hd : 114 / 1000 * (n : ℝ) ≤ d) (hk : (Thᶜ.card : ℝ) ≤ 376 / 10 ^ 4 * n)
    {x : Fin n} (hx : x ∈ X) : ∃ i ∈ Icc (-1 : ℤ) 4, rowf H Th x ∈ RW t Th n ∨ (95 / 1000 * (n : ℝ) ≤ (St H t Th x i).card ∧ ((nb H x).card < d ∨
      (BigL t Th (d - Thᶜ.card) i ∨ ∃ y ∈ X ∪ Y, y ≠ x ∧ d ≤ (nb H y ∩ Th).card + Thᶜ.card ∧
        (∀ w ∈ nb H y ∩ Th, Odd (t w - i)) ∧ ∀ w ∈ nb H y ∩ Th, ¬ Std H t x i w))) := by
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have hThX : Th ⊆ Xᶜ := fun v hv => mem_compl.2 fun hx => mem_compl.1 (hTh ▸ mem_union_left _ hx : v ∈ Thᶜ) hv
  have hO : ∀ u v, (u, v) ∈ H → u ∈ Th → v ∈ Th → t v = t u + 1 := fun u v e hu hv => h.std u v e (mem_compl.1 (hThX hu)) (mem_compl.1 (hThX hv))
  obtain ⟨hT, -, -⟩ := TT_of n0 hF (hk.trans (by linarith)) hO
  obtain ⟨i, hi, h1 | ⟨h1, h2⟩⟩ := row_dich h.diag (lay_adm h) (fun v _ => hr v) hThX hT (x := x) (fun k => mem_compl.1 k hx)
  · exact ⟨i, hi, Or.inl h1.2⟩
  refine ⟨i, hi, Or.inr ⟨h1, ?_⟩⟩
  by_cases hlow : (nb H x).card < d
  · exact Or.inl hlow
  right
  obtain ⟨M, hM⟩ : ∃ M, M = ⌊91 / 10 ^ 4 * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  have M1 : (M : ℝ) ≤ 91 / 10 ^ 4 * n := by rw [hM]; exact Nat.floor_le (by positivity)
  have c1 : ((St H t Th x i).card : ℝ) ≤ (nb H x ∩ Th).card := by exact_mod_cast card_le_card St_nb
  have c2 : 2 * M + Thᶜ.card < (nb H x ∩ Th).card := by
    have : ((2 * M + Thᶜ.card : ℕ) : ℝ) < (nb H x ∩ Th).card := by push_cast; linarith
    exact_mod_cast this
  have a1 : 9 / 100 * (n : ℝ) ≤ (St H t Th x i).card - 165 / 10 ^ 5 * n := by linarith
  have a2 : 7 / 100 * (n : ℝ) ≤ (d : ℝ) - Thᶜ.card - 165 / 10 ^ 5 * n := by linarith
  have a3 := mul_le_mul a1 a2 (by positivity) (by linarith)
  have key := reason13 n0 h.diag h.std h.coef hThX hT (by rw [h.par]; exact fun y hy => h.kept y hy) le_rfl hx (not_lt.1 hlow) (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
    (M := M) (by rw [hM]; exact Nat.le_floor h2) c2 (by linarith) (by linarith) (le_trans (by nlinarith [mul_pos n0 n0]) a3)
  rw [h.par] at key
  refine key.imp (fun k => ?_) id
  rcases k with k | k
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem Kn_rowf {H : Finset (Fin n × Fin n)} {Th : Finset (Fin n)} {v : Fin n} (hv : v ∉ Th) : Kn (rowf H Th v) = nb H v ∩ Th := by
  ext w; rw [Kn, rowf_out hv, mem_union, mem_filter, mem_filter, mem_inter, mem_nb]; tauto

theorem StdR_rowf {H : Finset (Fin n × Fin n)} {t : Fin n → ℤ} {Th : Finset (Fin n)} {v w : Fin n} {i : ℤ} (hv : v ∉ Th) (hw : w ∈ Th) :
    StdR t i (rowf H Th v) w ↔ Std H t v i w := by
  unfold StdR Std; rw [rowf_out hv, mem_filter, mem_filter]; tauto

set_option maxHeartbeats 1000000 in
/-- **Labels, partners and main rows of an admissible diagram.** -/
theorem adm_data12 (hn : 10 ^ 6 ≤ n) {d k0 : ℕ} {X Y D Th : Finset (Fin n)} {t : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (h : AdmD d k0 X D Y t H)
    (hF : NoH12 H) (hTh : Thᶜ = X ∪ (Y ∪ D)) (hDX : Disjoint D X) (hDY : Disjoint D Y) (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3)
    (hd : 114 / 1000 * (n : ℝ) ≤ d) (hk : (Thᶜ.card : ℝ) ≤ 376 / 10 ^ 4 * n) :
    ∃ (τ : Fin n → Fin 5) (i : Fin n → ℤ) (y : Fin n → Fin n), ((∀ v, τ v = 0 ↔ v ∈ Th) ∧ (∀ v, (τ v ≠ 0 ∧ τ v ≠ 1) ↔ v ∈ X ∪ D) ∧
      (∀ v, i v ∈ Icc (-1 : ℤ) 4) ∧ ∀ v ∈ Th, i v = 0 ∧ y v = v) ∧ (∀ v, v ∉ Th → v ∉ X → Ns H t Th v (i v) = ∅) ∧
      (∀ v ∈ X, τ v ≠ 3 → 95 / 1000 * (n : ℝ) ≤ (St H t Th v (i v)).card) ∧
      Fam12 t Th d (d - Thᶜ.card) (RW t Th n) τ i y (mrow t τ i (rowf H Th)) := by
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have hin : ∀ {v}, v ∈ X ∪ (Y ∪ D) → v ∉ Th := fun {v} hv => mem_compl.1 (hTh ▸ hv)
  have hout : ∀ {v}, v ∉ Th → v ∈ X ∨ v ∈ Y ∨ v ∈ D := fun {v} hv => by
    have : v ∈ X ∪ (Y ∪ D) := hTh ▸ mem_compl.2 hv
    simpa [mem_union] using this
  have hThX : Th ⊆ Xᶜ := fun v hv => mem_compl.2 fun hx => hin (mem_union_left _ hx) hv
  have hstd0 : ∀ v, v ∉ X → Ns H t Th v (t v) = ∅ := fun v hv => by
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨g1, g2⟩ := mem_filter.1 hw
    have wX := mem_compl.1 (hThX g1)
    rcases g2 with g | g
    · exact g.2 (h.std v w g.1 hv wX)
    · have := h.std w v g.1 wX hv; omega
  have point : ∀ v, ∃ (a : Fin 5) (i : ℤ) (y : Fin n), (a = 0 ↔ v ∈ Th) ∧ ((a ≠ 0 ∧ a ≠ 1) ↔ v ∈ X ∪ D) ∧ i ∈ Icc (-1 : ℤ) 4 ∧ (v ∈ Th → i = 0 ∧ y = v) ∧
      (v ∉ Th → v ∉ X → Ns H t Th v i = ∅) ∧ (v ∈ X → a ≠ 3 → 95 / 1000 * (n : ℝ) ≤ (St H t Th v i).card) ∧
      (a = 2 → (nb H v).card < d) ∧ (a = 3 → rowf H Th v ∈ RW t Th n) ∧
      (a = 4 → ¬ BigL t Th (d - Thᶜ.card) i → y ∈ X ∪ Y ∧ y ≠ v ∧ d ≤ (nb H y ∩ Th).card + Thᶜ.card ∧
        (∀ w ∈ nb H y ∩ Th, Odd (t w - i)) ∧ ∀ w ∈ nb H y ∩ Th, ¬ Std H t v i w) := by
    intro v
    have it : t v ∈ Icc (-1 : ℤ) 4 := mem_Icc.2 ⟨by have := hr v; omega, by have := hr v; omega⟩
    by_cases hv : v ∈ Th
    · have nXD : v ∉ X ∪ D := fun k => hin (by rcases mem_union.1 k with k | k
                                               · exact mem_union_left _ k
                                               · exact mem_union_right _ (mem_union_right _ k)) hv
      exact ⟨0, 0, v, by simp [hv], by simp [nXD], by decide, fun _ => ⟨rfl, rfl⟩, fun k => absurd hv k, fun k => absurd k (mem_compl.1 (hThX hv)),
        (absurd · (by decide)), (absurd · (by decide)), (absurd · (by decide))⟩
    by_cases hvX : v ∈ X
    · have iXD : v ∈ X ∪ D := mem_union_left _ hvX
      obtain ⟨i, hi, c1 | ⟨c1, c2 | c2⟩⟩ := classX hn h hF hTh hr hd hk hvX
      · exact ⟨3, i, v, by simp [hv], by simp [iXD], hi, fun k => absurd k hv, fun _ k => absurd hvX k, fun _ k => absurd rfl k, (absurd · (by decide)), fun _ => c1,
          (absurd · (by decide))⟩
      · exact ⟨2, i, v, by simp [hv], by simp [iXD], hi, fun k => absurd k hv, fun _ k => absurd hvX k, fun _ _ => c1, fun _ => c2, (absurd · (by decide)),
          (absurd · (by decide))⟩
      · by_cases hb : BigL t Th (d - Thᶜ.card) i
        · exact ⟨4, i, v, by simp [hv], by simp [iXD], hi, fun k => absurd k hv, fun _ k => absurd hvX k, fun _ _ => c1, (absurd · (by decide)), (absurd · (by decide)),
            fun _ k => absurd hb k⟩
        · obtain ⟨y, hy, e⟩ := c2.resolve_left hb
          exact ⟨4, i, y, by simp [hv], by simp [iXD], hi, fun k => absurd k hv, fun _ k => absurd hvX k, fun _ _ => c1, (absurd · (by decide)), (absurd · (by decide)),
            fun _ _ => ⟨hy, e⟩⟩
    · by_cases hvD : v ∈ D
      · have iXD : v ∈ X ∪ D := mem_union_right _ hvD
        exact ⟨2, t v, v, by simp [hv], by simp [iXD], it, fun k => absurd k hv, fun _ _ => hstd0 v hvX, fun k => absurd k hvX, fun _ => h.low v hvD,
          (absurd · (by decide)), (absurd · (by decide))⟩
      · have nXD : v ∉ X ∪ D := fun k => (mem_union.1 k).elim hvX hvD
        exact ⟨1, t v, v, by simp [hv], by simp [nXD], it, fun k => absurd k hv, fun _ _ => hstd0 v hvX, fun k => absurd k hvX, (absurd · (by decide)),
          (absurd · (by decide)), (absurd · (by decide))⟩
  choose τ i y q0 q1 q2 q3 q4 q5 q6 q7 q8 using point
  have nTh : ∀ {v}, τ v ≠ 0 → v ∉ Th := fun {v} k hv => k ((q0 v).2 hv)
  have mr : ∀ {v}, τ v ≠ 3 → mrow t τ i (rowf H Th) v = stdp t (i v) (rowf H Th v) := fun k => if_neg k
  have full : ∀ {v}, τ v ≠ 0 → τ v ≠ 3 → mrow t τ i (rowf H Th) v ∈ rowD t Th (i v) 0 Th.card ∅ := fun {v} k0' k3 => by
    rw [mr k3]
    exact stdp_mem (rowf_ok h.diag (nTh k0')).1 (rowf_ok h.diag (nTh k0')).2 (card_le_card (filter_subset _ _))
  refine ⟨τ, i, y, ⟨q0, q1, q2, q3⟩, q4, q5, ⟨fun v hv => ?_, fun v hv => full (by rw [hv]; decide) (by rw [hv]; decide), fun v hv => ?_, fun v hv => ?_,
    fun v hv => full (by rw [hv]; decide) (by rw [hv]; decide), fun v hv hb => ?_⟩⟩
  · rw [mr (by rw [hv]; decide), rowf, if_pos ((q0 v).1 hv)]; simp [stdp]
  · have k0' : v ∉ Th := nTh (by rw [hv]; decide)
    rw [mr (by rw [hv]; decide)]
    refine stdp_mem (rowf_ok h.diag k0').1 (rowf_ok h.diag k0').2 ?_
    rw [(rowf_St k0' (i v)).1]
    exact (card_le_card (St_nb.trans inter_subset_left)).trans (q6 v hv).le
  · show (if τ v = 3 then _ else _) ∈ _
    rw [if_pos hv]; exact q7 v hv
  · obtain ⟨p1, p2, p3, p4, p5⟩ := q8 v hv hb
    have k0' : v ∉ Th := nTh (by rw [hv]; decide)
    have yT : y v ∉ Th := hin (by
      rcases mem_union.1 p1 with k | k
      · exact mem_union_left _ k
      · exact mem_union_right _ (mem_union_left _ k))
    have e1 : mrow t τ i (rowf H Th) (y v) = rowf H Th (y v) := by
      by_cases k3 : τ (y v) = 3
      · exact if_pos k3
      rw [mr k3]
      refine stdp_eq (rowf_ok h.diag yT).1 ?_
      rw [(rowf_St yT (i (y v))).2]
      by_cases kX : y v ∈ X
      · obtain ⟨u, hu⟩ : (St H t Th (y v) (i (y v))).Nonempty := card_pos.1 (by
          have := q5 (y v) kX k3
          have : (0 : ℝ) < (St H t Th (y v) (i (y v))).card := lt_of_lt_of_le (by positivity) this
          exact_mod_cast this)
        rw [eq_empty_iff_forall_notMem]
        intro w hw
        have g1 := wrong_even h.diag (lay_adm h) (fun v _ => hr v) (fun k => mem_compl.1 k kX) ⟨u, St_sub hThX hu⟩ (Ns_sub hThX hw)
        have g2 := p4 u (St_nb hu)
        have g3 := p4 w (mem_inter.2 ⟨mem_nb.2 ((mem_Ns.1 hw).2.imp And.left And.left), (mem_Ns.1 hw).1⟩)
        have g4 : t u = i (y v) + 1 ∨ t u = i (y v) - 1 := (mem_St.1 hu).2.imp And.right And.right
        rw [Int.even_iff] at g1; rw [Int.odd_iff] at g2 g3; omega
      · exact q4 _ yT kX
    rw [e1, Kn_rowf yT]
    refine ⟨p2, by omega, fun w hw => mem_filter.2 ⟨(mem_inter.1 hw).2, p4 w hw⟩, fun w hw k => p5 w hw ?_⟩
    rw [mr (by rw [hv]; decide), stdp_R] at k
    exact (StdR_rowf k0' (mem_inter.1 hw).2).1 k

end
end QGCR
#print axioms QGCR.classX
#print axioms QGCR.adm_data12
