import QGCDAtt

/-! # Range |b| <= 1/100, step 7c: what a diagram without holes gives over any base

`Th` misses at most `n / 100` elements and all edges in `Th` are standard for `t`: quasi-random and balanced at the scale `n / 20`, both sides
`>= 0.48 n`, and an index with few non-standard neighbours for every element with `0.06 n`, resp. `0.113 n` neighbours in `Th`. -/

namespace QGCD
open Finset QGCW
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- `H` has parts of at least `0.496 n` elements without a hole of area `1e-5 n²` (the complement of the set F0). -/
def NF (H : Finset (Fin n × Fin n)) : Prop := ∃ A : Finset (Fin n), 62 / 125 * (n : ℝ) ≤ A.card ∧ 62 / 125 * (n : ℝ) ≤ Aᶜ.card ∧
  NoHole H A (1 / 10 ^ 5 * (n : ℝ) ^ 2)

theorem Pev_card {V : Type*} [Fintype V] [DecidableEq V] {t : V → ℤ} {Th : Finset V} (hr : ∀ v ∈ Th, 0 ≤ t v ∧ t v ≤ 3) :
    (Pev t Th).card ≤ (Lv t Th 0).card + (Lv t Th 2).card ∧ (Pod t Th).card ≤ (Lv t Th 1).card + (Lv t Th 3).card := by
  constructor <;> refine (card_le_card fun v hv => ?_).trans (card_union_le _ _) <;> obtain ⟨h1, h2⟩ := mem_filter.1 hv <;>
    have h3 := hr v h1 <;> rw [Int.even_iff] at h2 <;> rw [mem_union, mem_Lv, mem_Lv]
  · have : t v = 0 ∨ t v = 2 := by omega
    exact this.imp (fun k => ⟨h1, k⟩) fun k => ⟨h1, k⟩
  · have : t v = 1 ∨ t v = 3 := by omega
    exact this.imp (fun k => ⟨h1, k⟩) fun k => ⟨h1, k⟩

set_option maxHeartbeats 1000000 in
theorem base_tight {H : Finset (Fin n × Fin n)} {Th : Finset (Fin n)} {t : Fin n → ℤ} (hn : 10 ^ 7 ≤ n) (hD : IsDiag H) (hF : NF H)
    (hr : ∀ v ∈ Th, 0 ≤ t v ∧ t v ≤ 3) (hstd : ∀ u v, (u, v) ∈ H → u ∈ Th → v ∈ Th → t v = t u + 1) (hk : (Thᶜ.card : ℝ) ≤ n / 100) :
    QR H t Th (n / 20) ∧ Bal t Th (n / 20) ∧ 12 / 25 * (n : ℝ) ≤ (Pev t Th).card ∧ 12 / 25 * (n : ℝ) ≤ (Pod t Th).card ∧
    (∀ v, 6 / 100 * (n : ℝ) ≤ (nb H v ∩ Th).card → ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ ((Ns H t Th v i).card : ℝ) ≤ 47 / 10000 * n) ∧
    ∀ v, 113 / 1000 * (n : ℝ) ≤ (nb H v ∩ Th).card → ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ ((Ns H t Th v i).card : ℝ) ≤ 2 / 1000 * n := by
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨A, hA, hA', hG⟩ := hF
  obtain ⟨B, -, -, -, hT, h1, h2⟩ := tight_of_noHole hn0 hA hA' hk hstd hG
  obtain ⟨p1, p2⟩ := Pev_card hr
  have p1' : ((Pev t Th).card : ℝ) ≤ (Lv t Th 0).card + (Lv t Th 2).card := by exact_mod_cast p1
  have p2' : ((Pod t Th).card : ℝ) ≤ (Lv t Th 1).card + (Lv t Th 3).card := by exact_mod_cast p2
  have sq : ∀ a b : ℕ, (0 : ℝ) < a → (0 : ℝ) < b → (a : ℝ) ≤ n / 10 → (b : ℝ) ≤ n / 10 → 15 / 10 ^ 6 * (n : ℝ) ^ 2 ≤ (a : ℝ) * b →
      Sq H t Th a b := by
    intro a b pa pb ha hb hab
    refine hT.sq hr (by exact_mod_cast pa) (by exact_mod_cast pb) ha hb hab ?_ ?_
    · have : ((2 * (a + b) : ℕ) : ℝ) ≤ ((Lv t Th 0).card + (Lv t Th 2).card : ℕ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((2 * (a + b) : ℕ) : ℝ) ≤ ((Lv t Th 1).card + (Lv t Th 3).card : ℕ) := by push_cast; linarith
      exact_mod_cast this
  have sc : ∀ α β α' β' δ μ : ℝ, 1 / 10 ^ 4 ≤ α → α ≤ 1 / 11 → 1 / 10 ^ 4 ≤ β → β ≤ 1 / 11 → 1 / 10 ^ 4 ≤ α' → α' ≤ 1 / 11 →
      1 / 10 ^ 4 ≤ β' → β' ≤ 1 / 11 → 1501 / 10 ^ 8 ≤ α * β → 1501 / 10 ^ 8 ≤ α' * β' → 8 * α ≤ δ → 2 * α' + 7 * β + 1 / 10 ^ 6 ≤ δ →
      7 * β' + 1 / 10 ^ 6 ≤ μ → ∀ v, δ * (n : ℝ) ≤ (nb H v ∩ Th).card →
        ∃ i : ℤ, -1 ≤ i ∧ i ≤ 4 ∧ ((Ns H t Th v i).card : ℝ) ≤ μ * n := by
    intro α β α' β' δ μ a1 a2 b1 b2 a1' a2' b1' b2' e1 e2 e3 e4 e5 v hv
    have mk : ∀ α β : ℝ, 1 / 10 ^ 4 ≤ α → α ≤ 1 / 11 → 1 / 10 ^ 4 ≤ β → β ≤ 1 / 11 → 1501 / 10 ^ 8 ≤ α * β →
        Sq H t Th ⌊α * (n : ℝ)⌋₊ ⌈β * (n : ℝ)⌉₊ := by
      intro α β a1 a2 b1 b2 e
      have f1 : 1 / 10 ^ 4 * (n : ℝ) ≤ α * n := mul_le_mul_of_nonneg_right a1 hn0.le
      have f2 : α * (n : ℝ) ≤ 1 / 11 * n := mul_le_mul_of_nonneg_right a2 hn0.le
      have g1 : 1 / 10 ^ 4 * (n : ℝ) ≤ β * n := mul_le_mul_of_nonneg_right b1 hn0.le
      have g2 : β * (n : ℝ) ≤ 1 / 11 * n := mul_le_mul_of_nonneg_right b2 hn0.le
      have x1 := Nat.floor_le (show 0 ≤ α * (n : ℝ) by linarith)
      have x2 := Nat.lt_floor_add_one (α * (n : ℝ))
      have y1 := Nat.le_ceil (β * (n : ℝ))
      have y2 := Nat.ceil_lt_add_one (show 0 ≤ β * (n : ℝ) by linarith)
      refine sq _ _ (by linarith) (by linarith) (by linarith) (by linarith) ?_
      have h3 : (α * (n : ℝ) - 1) * (β * n) ≤ (⌊α * (n : ℝ)⌋₊ : ℝ) * (⌈β * (n : ℝ)⌉₊ : ℝ) :=
        mul_le_mul (by linarith) y1 (by linarith) (Nat.cast_nonneg _)
      have h4 : 1501 / 10 ^ 8 * (n : ℝ) ^ 2 ≤ α * β * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right e (by positivity)
      have h5 : (10 ^ 7 : ℝ) * n ≤ n * n := mul_le_mul_of_nonneg_right hnR hn0.le
      nlinarith
    obtain ⟨i, i1, i2, i3⟩ := attach_deg (D := (nb H v ∩ Th).card) hD (mk α β a1 a2 b1 b2 e1) (mk α' β' a1' a2' b1' b2' e2) (by
        have k1 := Nat.floor_le (show 0 ≤ α * (n : ℝ) by nlinarith)
        have k2 : 8 * α * (n : ℝ) ≤ δ * n := mul_le_mul_of_nonneg_right e3 hn0.le
        have : ((8 * ⌊α * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ (nb H v ∩ Th).card := by push_cast; linarith
        exact_mod_cast this) (by
        have k1 := Nat.floor_le (show 0 ≤ α' * (n : ℝ) by nlinarith)
        have k2 := Nat.ceil_lt_add_one (show 0 ≤ β * (n : ℝ) by nlinarith)
        have k3 : (2 * α' + 7 * β + 1 / 10 ^ 6) * (n : ℝ) ≤ δ * n := mul_le_mul_of_nonneg_right e4 hn0.le
        have : ((2 * ⌊α' * (n : ℝ)⌋₊ + 7 * ⌈β * (n : ℝ)⌉₊ : ℕ) : ℝ) ≤ (nb H v ∩ Th).card := by push_cast; linarith
        exact_mod_cast this) le_rfl
    refine ⟨i, i1, i2, ?_⟩
    have k2 := Nat.ceil_lt_add_one (show 0 ≤ β' * (n : ℝ) by nlinarith)
    have k3 : (7 * β' + 1 / 10 ^ 6) * (n : ℝ) ≤ μ * n := mul_le_mul_of_nonneg_right e5 hn0.le
    have k4 : ((Ns H t Th v i).card : ℝ) ≤ 7 * (⌈β' * (n : ℝ)⌉₊ : ℝ) := by exact_mod_cast i3
    linarith
  have m1 : ((n / 20 : ℕ) : ℝ) ≤ n / 20 := Nat.cast_div_le
  have m2 : (n : ℝ) / 20 - 1 ≤ ((n / 20 : ℕ) : ℝ) := by
    have : n ≤ 20 * (n / 20) + 20 := by omega
    have : (n : ℝ) ≤ 20 * ((n / 20 : ℕ) : ℝ) + 20 := by exact_mod_cast this
    linarith
  have m3 : 11 * (15 / 10 ^ 6 * (n : ℝ) ^ 2) ≤ ((n / 20 : ℕ) : ℝ) * ((n / 20 : ℕ) : ℝ) := by
    have h3 : 4 / 100 * (n : ℝ) ≤ ((n / 20 : ℕ) : ℝ) := by linarith
    have := mul_le_mul h3 h3 (by positivity) (by positivity)
    nlinarith [sq_nonneg (n : ℝ)]
  have hS := sq (n / 20) (n / 20) (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith [sq_nonneg (n : ℝ)])
  have hQB := hT.bal hS (q := n / 10) (K := 11) Nat.cast_div_le (by omega)
    ((card_le_univ Th).trans (by rw [Fintype.card_fin]; omega)) (by push_cast; exact m3) (by norm_num) (by positivity)
  exact ⟨hQB.1, hQB.2, h1, h2,
    sc (75 / 10 ^ 4) (201 / 10 ^ 5) (229 / 10 ^ 4) (656 / 10 ^ 6) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sc (141 / 10 ^ 4) (1066 / 10 ^ 6) (527 / 10 ^ 4) (285 / 10 ^ 6) _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end
end QGCD
#print axioms QGCD.base_tight
