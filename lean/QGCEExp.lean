import QGCKMain
import QGCDPart

/-! # The exact expansion with the partners `Yq` of the explicit proof (copies of `QGCKExp`, `QGCKMain` with `Yq` in place of `Yp`) -/

namespace QGCE
open Finset QGCW QGCD
open scoped Classical
noncomputable section
section gen
variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ} {δ : ℝ} {w : ℕ → ℂ}

def termQ (w : ℕ → ℂ) (d k0 : ℕ) (z : ℂ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) (Δ D : Finset V) : ℂ :=
  (psiJ d k0 X t J : ℂ) * (z ^ J.card * ∏ p ∈ P0 J t Xᶜ, Fac w J p) * ((-1) ^ D.card * AS w d z X t J (Yq d k0 X t J ∪ Δ) Δ D)

theorem sum_omRQ (hw : Wt K δ w) (d k0 : ℕ) (z : ℂ) {X : Finset V} {t : V → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) :
    ∑ H ∈ univ.filter (fun H : Finset (V × V) => IsDiag H), (psi d k0 X t H : ℂ) * (z ^ H.card * omR w (touch H X) t Xᶜ H) =
    ∑ J ∈ univ.filter (fun J : Finset (V × V) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset,
      ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset, termQ w d k0 z X t J Δ D := by
  rw [sum_psiG]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨hJD, hJX⟩ := (mem_filter.1 hJ).2
  by_cases h0 : psiJ d k0 X t J = 0
  · rw [h0, Int.cast_zero, zero_mul]
    exact (sum_eq_zero fun Δ _ => sum_eq_zero fun D _ => by unfold termQ; rw [h0]; simp).symm
  have hC := cub_of hr hJD hJX h0
  obtain ⟨c, hc⟩ : ∃ c, c = z ^ J.card * ∏ p ∈ P0 J t Xᶜ, Fac w J p := ⟨_, rfl⟩
  have hf : (Fr J t Xᶜ).powerset.filter (fun S => ∀ u, u ∉ X → d ≤ (nb (J ∪ S) u).card) =
      (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card) := by
    ext S; simp only [mem_filter, mem_compl]
  rw [hf]
  have e1 : ∀ S ∈ (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card),
      z ^ (J ∪ S).card * omR w (touch (J ∪ S) X) t Xᶜ (J ∪ S) =
      c * ∑ Δ ∈ Xᶜ.powerset, z ^ S.card * ((∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ S) p) * hD w J t Xᶜ Δ S) := by
    intro S hS
    have h := hC.of (mem_powerset.1 (mem_filter.1 hS).1)
    have h1 := h.tch
    rw [compl_compl] at h1
    rw [h1, omR_expand hw h, card_union_of_disjoint h.dj, pow_add, hc]
    simp only [mul_sum]
    exact sum_congr rfl fun Δ _ => by ring
  have e2 : ∀ Δ ∈ Xᶜ.powerset, ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset, termQ w d k0 z X t J Δ D =
      (psiJ d k0 X t J : ℂ) * c * ∑ S ∈ (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card),
        z ^ S.card * ((∏ p ∈ P1 J t Xᶜ, Fac w (J ∪ S) p) * hD w J t Xᶜ Δ S) := by
    intro Δ hΔ
    rw [low_expandG (Fr J t Xᶜ) J (union_subset (Yq_sub d k0 X t J) (mem_powerset.1 hΔ)) d, mul_sum, hc]
    rfl
  rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ← mul_sum, sum_comm, mul_assoc]

/-- The term without exposed elements. -/
theorem termQ_empty (hw : Wt K δ w) (d k0 : ℕ) (z : ℂ) {t : V → ℤ} (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) :
    termQ w d k0 z (∅ : Finset V) t ∅ ∅ ∅ = (1 + z) ^ (Es t univ).card := by
  have h0 : ∀ {a b : V}, ¬ Rp (∅ : Finset (V × V)) a b := fun h => by
    obtain ⟨m, h1, -⟩ := Relation.TransGen.head'_iff.1 h; exact absurd h1 (notMem_empty _)
  have hC : Cub (∅ : Finset (V × V)) ∅ t (∅ : Finset V)ᶜ :=
    cub_of (d := d) (k0 := k0) hr ⟨fun a h => h0 h, fun p q h => absurd h (notMem_empty _)⟩ (by simp [touch]) (by rw [psiJ_empty d k0 hr]; norm_num)
  have h1 : ∏ p ∈ P0 (∅ : Finset (V × V)) t (∅ : Finset V)ᶜ, Fac w ∅ p = 1 := prod_eq_one fun p _ => by unfold Fac; rw [if_neg h0]
  have h2 : P1 (∅ : Finset (V × V)) t (∅ : Finset V)ᶜ = ∅ := filter_eq_empty_iff.2 fun p _ h => h.2 (by simp)
  unfold termQ AS
  rw [psiJ_empty d k0 hr, h1, h2, Yq_empty, filter_true_of_mem (fun S _ => ⟨fun u h => absurd h (notMem_empty _), fun u h => by simp at h⟩)]
  have h3 : ∀ S ∈ (Fr (∅ : Finset (V × V)) t (∅ : Finset V)ᶜ).powerset, z ^ S.card * ((∏ p ∈ (∅ : Finset (V × V)), Fac w (∅ ∪ S) p) *
      hD w ∅ t (∅ : Finset V)ᶜ ∅ S) = z ^ S.card := fun S hS => by
    rw [hD_empty w (hC.of (mem_powerset.1 hS)), prod_empty]; ring
  rw [sum_congr rfl h3, Fr_empty, compl_empty]
  have h4 : ∑ S ∈ (Es t (univ : Finset V)).powerset, z ^ S.card = (1 + z) ^ (Es t univ).card := by
    rw [add_comm, ← Finset.sum_pow_mul_eq_add_pow]; simp
  rw [h4]; simp

end gen

/-- The main term of the terms without exposed elements. -/
theorem main_termQ {n : ℕ} {K : ℕ} {δ : ℝ} {w : ℕ → ℂ} (hw : Wt K δ w) (d k0 : ℕ) (z : ℂ) (B : Finset (Finset (Fin n))) (hB : ∅ ∈ B) :
    ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
      (if X = ∅ then termQ w d k0 z X t J ∅ ∅ else 0) = M n z := by
  rw [sum_eq_single (∅ : Finset (Fin n)) (fun X _ hX => by simp [hX]) (fun h => absurd hB h), compl_empty]
  unfold M
  refine sum_congr rfl fun t ht => ?_
  have h4 : univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J ∅ = J) = {∅} := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; rw [← h]; simp [touch]
    · rintro rfl
      refine ⟨⟨fun a h => ?_, fun p q h => absurd h (notMem_empty _)⟩, by simp [touch]⟩
      obtain ⟨m, h1, -⟩ := Relation.TransGen.head'_iff.1 h; exact absurd h1 (notMem_empty _)
  rw [h4, sum_singleton, if_pos rfl, termQ_empty hw d k0 z (mem_Lev.1 ht).1]

/-- The terms with few exceptional elements for the reduced weight: main term, small terms, terms with many low or poor elements. -/
theorem small_partQ {n : ℕ} {K : ℕ} {δ : ℝ} {w : ℕ → ℂ} (hw : Wt K δ w) (d k0 : ℕ) (z : ℂ) (B : Finset (Finset (Fin n))) (hB : ∅ ∈ B)
    (a b : Finset (Fin n) → Prop) [DecidablePred a] [DecidablePred b] {r1 r2 : ℝ}
    (h1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter a, ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset.filter (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ b D),
          ‖termQ w d k0 z X t J Δ D‖ ≤ r1)
    (h2 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun _ => True), ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset.filter
          (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ ¬ (a Δ ∧ b D)), ‖termQ w d k0 z X t J Δ D‖ ≤ r2) :
    ‖∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * (z ^ H.card * omR w (touch H X) t Xᶜ H) - M n z‖ ≤ r1 + r2 := by
  have e1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * (z ^ H.card * omR w (touch H X) t Xᶜ H) = M n z +
      ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset,
        ∑ D ∈ (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset.filter (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅)), termQ w d k0 z X t J Δ D := by
    rw [← main_termQ hw d k0 z B hB, ← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    unfold diags
    rw [← sum_add_distrib, sum_omRQ hw d k0 z (mem_Lev.1 ht).1]
    refine sum_congr rfl fun J _ => ?_
    exact split0 (X := X) Xᶜ.powerset (empty_mem_powerset _) (fun Δ => (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset) (fun Δ => empty_mem_powerset _)
      (fun Δ D => termQ w d k0 z X t J Δ D)
  rw [e1, add_sub_cancel_left]
  refine le_trans ?_ (add_le_add h1 h2)
  simp only [← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun X _ => (norm_sum_le _ _).trans (sum_le_sum fun t _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun J _ => ((norm_sum_le _ _).trans (sum_le_sum fun Δ _ => norm_sum_le _ _)).trans (le_of_eq ?_))))
  exact split1 Xᶜ.powerset (fun Δ => (Xᶜ \ (Yq d k0 X t J ∪ Δ)).powerset) a b (fun Δ D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅))
    (fun Δ D => ‖termQ w d k0 z X t J Δ D‖)

end
end QGCE
#print axioms QGCE.small_partQ
