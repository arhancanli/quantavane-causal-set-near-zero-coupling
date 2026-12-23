import QGCKMany
import QGCK1

/-! # The theorem for `K ≥ 2`: assembly -/

namespace QGCW
open Finset Filter Topology
open scoped Classical
noncomputable section

theorem om_omR {n : ℕ} {K : ℕ} {δ : ℝ} {w : ℕ → ℂ} (hw : Wt K δ w) {d k0 m : ℕ} {X : Finset (Fin n)} {t : Fin n → ℤ}
    (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) {H : Finset (Fin n × Fin n)} (hH : IsDiag H) (hψ : psi d k0 X t H ≠ 0) (hd : X.card + K + m ≤ d)
    (hQ : QR (inn H Xᶜ) t Xᶜ m) : om w H = omR w (touch H X) t Xᶜ H := by
  rw [psi_dep] at hψ
  have hR : Reg d X t H := by by_contra h; exact hψ (if_neg h)
  rw [if_pos hR] at hψ
  obtain ⟨J, hJ⟩ : ∃ J, J = touch H X := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = inn H Xᶜ := ⟨_, rfl⟩
  have hJD : IsDiag J := hH.sub (hJ ▸ touch_sub _ _)
  have hJX : touch J X = J := by rw [hJ]; exact touch_touch subset_rfl
  have hHe : H = J ∪ S := by
    ext ⟨a, b⟩; rw [hJ, hS, mem_union, mem_touch, mem_inn, mem_compl, mem_compl]; tauto
  have hSE : S ⊆ Es t Xᶜ := fun ⟨a, b⟩ e => by
    rw [hS] at e
    obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
    exact mem_Es.2 ⟨⟨e2, e3⟩, hR.1 a b e1 (mem_compl.1 e2) (mem_compl.1 e3)⟩
  rw [← hJ] at hψ ⊢
  rw [← hS] at hQ
  have h0 := cub_of hr hJD hJX hψ
  have h := h0.of ((cube hJD h0.tr h0.nc hSE).1 (by rw [← hHe]; exact hH))
  have h2 := om_eq hw h (d := d) (m := m) (by rw [compl_compl]; exact hd) (fun u hu => by rw [← hHe]; exact hR.2 u (mem_compl.1 hu)) hQ
  rwa [← hHe] at h2

/-- Sums with coefficients that vanish outside few diagrams. -/
theorem few_gen {c2 : ℝ} (h0 : 0 < c2) : ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ δ →
    ∀ (B : Finset (Finset (Fin n))) (b : Finset (Fin n) → (Fin n → ℤ) → Finset (Fin n × Fin n) → ℂ)
      (F0 : Finset (Finset (Fin n × Fin n))) (G : Finset (Fin n) → (Fin n → ℤ) → Finset (Finset (Fin n × Fin n))),
      F0 ⊆ diags n → (∀ X t, G X t ⊆ diags n) → (F0.card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2) →
      (∀ X ∈ B, ∀ t ∈ Lev Xᶜ, ((G X t).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2)) → (∀ X t H, ‖b X t H‖ ≤ 2 * 2 ^ n) →
      (∀ X ∈ B, ∀ t ∈ Lev Xᶜ, ∀ H ∈ diags n, H ∉ F0 → H ∉ G X t → b X t H = 0) →
      ‖∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, b X t H * z ^ H.card‖ ≤ (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * ‖T n z‖ := by
  obtain ⟨c, hc⟩ : ∃ c, c = min (c2 / 2) 1 := ⟨_, rfl⟩
  have k0 : 0 < c := by rw [hc]; exact lt_min (by linarith) one_pos
  have k1 : c ≤ 1 := by rw [hc]; exact min_le_right _ _
  have k3 : c ≤ c2 / 2 := by rw [hc]; exact min_le_left _ _
  obtain ⟨δ, hδ, h3⟩ := few_sum k0 k1
  refine ⟨c / 2, by positivity, δ, hδ, ?_⟩
  filter_upwards [h3, tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / c), eventually_ge_atTop 1]
    with n e3 hn hn1 z hz B b F0 G hF0 hG cF cG hb hv
  have hn2 : 8 ≤ c * n := by rw [div_le_iff₀ k0] at hn; linarith
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have f1 : 8 * (n : ℝ) ≤ c * (n : ℝ) ^ 2 := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : Finset (Fin n × Fin n) → ℂ, ∀ H, a H = ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, b X t H := ⟨_, fun _ => rfl⟩
  have s1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, b X t H * z ^ H.card = ∑ H ∈ diags n, a H * z ^ H.card := by
    rw [sum_congr rfl fun X _ => sum_comm, sum_comm]
    refine sum_congr rfl fun H _ => ?_
    rw [ha, sum_mul]; exact sum_congr rfl fun X _ => by rw [sum_mul]
  obtain ⟨F, hF⟩ : ∃ F, F = F0 ∪ B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t := ⟨_, rfl⟩
  have hFd : F ⊆ diags n := fun H hH => by
    rw [hF] at hH
    rcases mem_union.1 hH with h | h
    · exact hF0 h
    · obtain ⟨X, -, h⟩ := mem_biUnion.1 h
      obtain ⟨t, -, h⟩ := mem_biUnion.1 h
      exact hG X t h
  have s2 : ∑ H ∈ F, a H * z ^ H.card = ∑ H ∈ diags n, a H * z ^ H.card := by
    refine sum_subset hFd fun H hH hno => ?_
    have h0 : a H = 0 := by
      rw [ha]
      refine sum_eq_zero fun X hX => sum_eq_zero fun t ht => hv X hX t ht H hH (fun k => hno ?_) fun k => hno ?_
      · rw [hF]; exact mem_union_left _ k
      · rw [hF]; exact mem_union_right _ (mem_biUnion.2 ⟨X, hX, mem_biUnion.2 ⟨t, ht, k⟩⟩)
    rw [h0, zero_mul]
  rw [s1, ← s2]
  refine e3 z hz F a hFd (fun H _ => ?_) ?_
  · rw [ha]
    refine (norm_sum_le _ _).trans ((sc B _ (r := 4 ^ n * (2 * 2 ^ n)) (by positivity) (cs B) fun X _ => (norm_sum_le _ _).trans
      (sc _ _ (by positivity) (Lev_cardR Xᶜ) fun t _ => hb X t H)).trans ?_)
    have e : (2 : ℝ) ^ n * (4 ^ n * (2 * 2 ^ n)) = 2 ^ (4 * n + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    rw [e]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have hp : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2) := Real.rpow_nonneg (by norm_num) _
    have g1 : (F.card : ℝ) ≤ (F0.card : ℝ) + ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
      rw [hF]; exact_mod_cast card_union_le _ _
    have g2 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ 2 ^ n * (4 ^ n * (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2)) := by
      have r1 : ((B.biUnion fun X => (Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ X ∈ B, (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      refine r1.trans (sc B _ (by positivity) (cs B) fun X hX => ?_)
      have r2 : (((Lev Xᶜ).biUnion fun t => G X t).card : ℝ) ≤ ∑ t ∈ Lev Xᶜ, ((G X t).card : ℝ) := by exact_mod_cast card_biUnion_le
      exact r2.trans (sc _ _ hp (Lev_cardR Xᶜ) fun t ht => cG X hX t ht)
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) ^ (2 : ℝ) = 2 ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast 2 2]; norm_num
    have q2 : c * (n : ℝ) ^ 2 ≤ c2 / 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right k3 (by positivity)
    have g3 : (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have g4 : 2 ^ n * (4 ^ n * (2 : ℝ) ^ ((1 / 4 - c2) * (n : ℝ) ^ 2)) ≤ (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2 - 1) := by
      refine (mm (pw (E := (n : ℝ)) (by norm_num) two_one.le (by linarith)) (mm (pw (E := 2 * (n : ℝ)) (by norm_num) h4 le_rfl) le_rfl hp)
        (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have g5 : (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2) = (2 : ℝ) ^ ((1 / 4 - c) * (n : ℝ) ^ 2 - 1) * 2 := by
      rw [← Real.rpow_add_one (by norm_num)]; congr 1; ring
    rw [g5]; linarith

section split
variable {α M' : Type*} [AddCommMonoid M']

theorem split1 (Q : Finset α) (P : α → Finset α) (a b : α → Prop) (c : α → α → Prop) (h : α → α → ℝ)
    [DecidablePred a] [DecidablePred b] [∀ Δ, DecidablePred (c Δ)] :
    ∑ Δ ∈ Q, ∑ D ∈ (P Δ).filter (c Δ), h Δ D = ∑ Δ ∈ Q.filter a, ∑ D ∈ (P Δ).filter (fun D => c Δ D ∧ b D), h Δ D +
      ∑ Δ ∈ Q.filter (fun _ => True), ∑ D ∈ (P Δ).filter (fun D => c Δ D ∧ ¬ (a Δ ∧ b D)), h Δ D := by
  rw [filter_true_of_mem (p := fun _ : α => True) (fun _ _ => trivial), sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun Δ _ => ?_
  by_cases ha : a Δ
  · rw [if_pos ha, filt_split (P Δ) (c Δ) b]
    congr 1
    exact sum_congr (filter_congr fun D _ => by simp only [ha, true_and]) fun _ _ => rfl
  · rw [if_neg ha, zero_add]
    exact sum_congr (filter_congr fun D _ => by simp only [ha, false_and, not_false_eq_true, and_true]) fun _ _ => rfl

theorem split0 [DecidableEq α] {X : Finset α} (Q : Finset (Finset α)) (hQ : ∅ ∈ Q) (P : Finset α → Finset (Finset α)) (hP : ∀ Δ, ∅ ∈ P Δ)
    (f : Finset α → Finset α → M') : ∑ Δ ∈ Q, ∑ D ∈ P Δ, f Δ D = (if X = ∅ then f ∅ ∅ else 0) +
      ∑ Δ ∈ Q, ∑ D ∈ (P Δ).filter (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅)), f Δ D := by
  have h1 : ∀ Δ, ∑ D ∈ P Δ, f Δ D = (if X = ∅ ∧ Δ = ∅ then f Δ ∅ else 0) +
      ∑ D ∈ (P Δ).filter (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅)), f Δ D := by
    intro Δ
    rw [← sum_filter_add_sum_filter_not (P Δ) (fun D => X = ∅ ∧ Δ = ∅ ∧ D = ∅)]
    congr 1
    by_cases h : X = ∅ ∧ Δ = ∅
    · rw [if_pos h, sum_filter]
      simp only [h.1, h.2, true_and]
      rw [sum_ite_eq', if_pos (hP _)]
    · rw [if_neg h]
      exact sum_eq_zero fun D hD => absurd ⟨(mem_filter.1 hD).2.1, (mem_filter.1 hD).2.2.1⟩ h
  rw [sum_congr rfl fun Δ _ => h1 Δ, sum_add_distrib]
  congr 1
  by_cases h : X = ∅
  · simp only [h, true_and, if_true]
    rw [sum_ite_eq' Q ∅ (fun Δ => f Δ ∅), if_pos hQ]
  · simp [h]

end split

/-- The main term of the terms without exposed elements. -/
theorem main_term {n : ℕ} {K : ℕ} {δ : ℝ} {w : ℕ → ℂ} (hw : Wt K δ w) (d k0 : ℕ) (z : ℂ) (B : Finset (Finset (Fin n))) (hB : ∅ ∈ B) :
    ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
      (if X = ∅ then termK w d k0 z X t J ∅ ∅ else 0) = M n z := by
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
  rw [h4, sum_singleton, if_pos rfl, termK_empty hw d k0 z (mem_Lev.1 ht).1]

/-- The terms with few exceptional elements for the reduced weight: main term, small terms, terms with many low or poor elements. -/
theorem small_part {n : ℕ} {K : ℕ} {δ : ℝ} {w : ℕ → ℂ} (hw : Wt K δ w) (d k0 : ℕ) (z : ℂ) (B : Finset (Finset (Fin n))) (hB : ∅ ∈ B)
    (a b : Finset (Fin n) → Prop) [DecidablePred a] [DecidablePred b] {r1 r2 : ℝ}
    (h1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter a, ∑ D ∈ (Xᶜ \ (Yp d k0 X t J ∪ Δ)).powerset.filter (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ b D),
          ‖termK w d k0 z X t J Δ D‖ ≤ r1)
    (h2 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ Δ ∈ Xᶜ.powerset.filter (fun _ => True), ∑ D ∈ (Xᶜ \ (Yp d k0 X t J ∪ Δ)).powerset.filter
          (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅) ∧ ¬ (a Δ ∧ b D)), ‖termK w d k0 z X t J Δ D‖ ≤ r2) :
    ‖∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * (z ^ H.card * omR w (touch H X) t Xᶜ H) - M n z‖ ≤ r1 + r2 := by
  have e1 : ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * (z ^ H.card * omR w (touch H X) t Xᶜ H) = M n z +
      ∑ X ∈ B, ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J), ∑ Δ ∈ Xᶜ.powerset,
        ∑ D ∈ (Xᶜ \ (Yp d k0 X t J ∪ Δ)).powerset.filter (fun D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅)), termK w d k0 z X t J Δ D := by
    rw [← main_term hw d k0 z B hB, ← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    unfold diags
    rw [← sum_add_distrib, sum_omR hw d k0 z (mem_Lev.1 ht).1]
    refine sum_congr rfl fun J _ => ?_
    exact split0 (X := X) Xᶜ.powerset (empty_mem_powerset _) (fun Δ => (Xᶜ \ (Yp d k0 X t J ∪ Δ)).powerset) (fun Δ => empty_mem_powerset _)
      (fun Δ D => termK w d k0 z X t J Δ D)
  rw [e1, add_sub_cancel_left]
  refine le_trans ?_ (add_le_add h1 h2)
  simp only [← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun X _ => (norm_sum_le _ _).trans (sum_le_sum fun t _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun J _ => ((norm_sum_le _ _).trans (sum_le_sum fun Δ _ => norm_sum_le _ _)).trans (le_of_eq ?_))))
  exact split1 Xᶜ.powerset (fun Δ => (Xᶜ \ (Yp d k0 X t J ∪ Δ)).powerset) a b (fun Δ D => ¬ (X = ∅ ∧ Δ = ∅ ∧ D = ∅))
    (fun Δ D => ‖termK w d k0 z X t J Δ D‖)

end
end QGCW
#print axioms QGCW.few_gen
#print axioms QGCW.small_part
