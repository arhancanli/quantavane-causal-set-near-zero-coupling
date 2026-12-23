import QGCRD3
import QGCDWeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Range |b| <= 3/25: weighted count for the link action (K = 1)

An element `a` of the family is known from a key and from a table `g a w x ∈ {0, 1, 2}` (rows `w`, columns `x ∈ X`). Every nonzero row costs `c` free pairs.
The sum over all tables is a product over the rows, each factor is at most `1 + 3^|X| q^(-c)`, and `n 3^|X| q^(-c) ≤ 1`: the tables cost a factor 3 only.
In the application the rows are the wrong neighbours; a wrong neighbour has an edge to `X`, so its row is not zero. -/

namespace QGCR
open Finset QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The possible rows of a table with columns in `X`. -/
def tRow (X : Finset (Fin n)) : Finset (Fin n → Fin 3) := Fintype.piFinset fun x => if x ∈ X then univ else {0}

theorem tRow_card (X : Finset (Fin n)) : (tRow X).card = 3 ^ X.card := by
  unfold tRow
  rw [Fintype.card_piFinset]
  have : ∀ x, (if x ∈ X then (univ : Finset (Fin 3)) else {0}).card = if x ∈ X then 3 else 1 := fun x => by split_ifs <;> simp
  simp only [this]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- Weight of one row: `1` for the zero row, `p` for the others. -/
def lineW (p : ℝ) (r : Fin n → Fin 3) : ℝ := if r = 0 then 1 else p

theorem lineW_nonneg {p : ℝ} (hp : 0 ≤ p) (r : Fin n → Fin 3) : 0 ≤ lineW p r := by
  unfold lineW; split_ifs
  · exact zero_le_one
  · exact hp

theorem row_total {p : ℝ} (hp : 0 ≤ p) (X : Finset (Fin n)) : ∑ r ∈ tRow X, lineW p r ≤ 1 + 3 ^ X.card * p := by
  have h1 : ∀ r ∈ tRow X, lineW p r ≤ (if r = 0 then (1 : ℝ) else 0) + p := fun r _ => by
    unfold lineW; split_ifs <;> linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_const, tRow_card, nsmul_eq_mul]
  push_cast
  have h2 : ∑ r ∈ tRow X, (if r = 0 then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  linarith

theorem table_total {p : ℝ} (hp : 0 ≤ p) (X : Finset (Fin n)) (h : (n : ℝ) * (3 ^ X.card * p) ≤ 1) :
    ∑ g ∈ Fintype.piFinset (fun _ : Fin n => tRow X), ∏ w, lineW p (g w) ≤ 3 := by
  rw [← prod_univ_sum (fun _ : Fin n => tRow X) fun _ r => lineW p r, prod_const, card_univ, Fintype.card_fin]
  have h0 : 0 ≤ (3 : ℝ) ^ X.card * p := by positivity
  have h1 : ∑ r ∈ tRow X, lineW p r ≤ Real.exp (3 ^ X.card * p) := (row_total hp X).trans (by linarith [Real.add_one_le_exp ((3 : ℝ) ^ X.card * p)])
  have h2 := pow_le_pow_left₀ (sum_nonneg fun r _ => lineW_nonneg hp r) h1 n
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp ((n : ℝ) * (3 ^ X.card * p)) ≤ Real.exp 1 := Real.exp_le_exp.2 h
  linarith [Real.exp_one_lt_d9]

/-- **Weighted count.** -/
theorem wcount {α κ : Type*} (𝒥 : Finset α) (f : α → ℕ) (key : α → κ) (g : α → Fin n → Fin n → Fin 3) (X : Finset (Fin n)) {q M : ℝ} {E c : ℕ}
    (hq : 1 ≤ q) (supp : ∀ a ∈ 𝒥, ∀ w x, x ∉ X → g a w x = 0) (cost : ∀ a ∈ 𝒥, f a + c * (univ.filter fun w => g a w ≠ 0).card ≤ E)
    (inj : ∀ a ∈ 𝒥, ∀ b ∈ 𝒥, key a = key b → g a = g b → a = b) (hM : ((𝒥.image key).card : ℝ) ≤ M)
    (small : (n : ℝ) * (3 ^ X.card * (q⁻¹) ^ c) ≤ 1) : ∑ a ∈ 𝒥, q ^ f a ≤ 3 * M * q ^ E := by
  have q0 : 0 < q := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (q⁻¹) ^ c := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; positivity
  rw [← hp] at small
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → Fin n → Fin 3) → ℝ, F = fun s => ∏ w, lineW p (s w) := ⟨_, rfl⟩
  have F0 : ∀ s, 0 ≤ F s := fun s => by rw [hF]; exact prod_nonneg fun w _ => lineW_nonneg p0 _
  -- the weight of one element
  have one : ∀ a ∈ 𝒥, q ^ f a ≤ q ^ E * F (g a) := fun a ha => by
    have e1 : F (g a) = (q⁻¹) ^ (c * (univ.filter fun w => g a w ≠ 0).card) := by
      rw [hF]; dsimp only; unfold lineW
      rw [prod_ite, prod_const_one, one_mul, prod_const, hp, ← pow_mul]
    have e2 : q ^ E * (q⁻¹) ^ (c * (univ.filter fun w => g a w ≠ 0).card) * q ^ (c * (univ.filter fun w => g a w ≠ 0).card) = q ^ E := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ q0.ne', one_pow, mul_one]
    rw [e1]
    refine le_of_mul_le_mul_right ?_ (pow_pos q0 (c * (univ.filter fun w => g a w ≠ 0).card))
    rw [e2, ← pow_add]
    exact pow_le_pow_right₀ hq (cost a ha)
  -- the elements with one key
  have fib : ∀ k ∈ 𝒥.image key, ∑ a ∈ 𝒥 with key a = k, F (g a) ≤ 3 := fun k _ => by
    have i1 : Set.InjOn g ((𝒥.filter fun a => key a = k : Finset α) : Set α) := fun a ha b hb e => by
      obtain ⟨a1, a2⟩ := mem_filter.1 (mem_coe.1 ha)
      obtain ⟨b1, b2⟩ := mem_filter.1 (mem_coe.1 hb)
      exact inj a a1 b b1 (a2.trans b2.symm) e
    rw [← sum_image (f := F) i1]
    refine (sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun _ : Fin n => tRow X) (fun s hs => ?_) fun s _ _ => F0 s).trans ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
      refine Fintype.mem_piFinset.2 fun w => Fintype.mem_piFinset.2 fun x => ?_
      by_cases hx : x ∈ X
      · rw [if_pos hx]; exact mem_univ _
      · rw [if_neg hx]; exact mem_singleton.2 (supp a (mem_filter.1 ha).1 w x hx)
    · rw [hF]; exact table_total p0 X small
  have tot : ∑ a ∈ 𝒥, F (g a) ≤ M * 3 := by
    rw [← sum_fiberwise_of_maps_to (g := key) (t := 𝒥.image key) fun a ha => mem_image_of_mem key ha]
    refine (sum_le_card_nsmul _ _ 3 fib).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hM (by norm_num)
  refine (sum_le_sum one).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans (le_of_eq (by ring))

/-- The free links inside the rest, for an exposed set `J'` of edges: those of the part of `J'` at `X`. -/
def FreeX (X D Y : Finset (Fin n)) (t : Fin n → ℤ) (J' : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) := Fm X D Y t (touch J' X)

/-- A sum over pairs `(a, b)`, `b ∈ s a`, that are known from `u a b ∈ 𝒢`. -/
theorem pair_sum {α β γ : Type*} [DecidableEq γ] (A : Finset α) (s : α → Finset β) (u : α → β → γ) (𝒢 : Finset γ) (w : α → ℝ) (v : γ → ℝ)
    (hv : ∀ c, 0 ≤ v c) (h1 : ∀ a ∈ A, ∀ b ∈ s a, u a b ∈ 𝒢 ∧ v (u a b) = w a)
    (h2 : ∀ a ∈ A, ∀ b ∈ s a, ∀ a' ∈ A, ∀ b' ∈ s a', u a b = u a' b' → a = a' ∧ b = b') : ∑ a ∈ A, ∑ _b ∈ s a, w a ≤ ∑ c ∈ 𝒢, v c := by
  have inj : Set.InjOn (fun x : (_ : α) × β => u x.1 x.2) ((A.sigma s : Finset ((_ : α) × β)) : Set ((_ : α) × β)) := by
    rintro ⟨a, b⟩ ha ⟨a', b'⟩ hb e
    obtain ⟨a1, a2⟩ := mem_sigma.1 (mem_coe.1 ha)
    obtain ⟨b1, b2⟩ := mem_sigma.1 (mem_coe.1 hb)
    obtain ⟨e1, e2⟩ := h2 a a1 b a2 a' b1 b' b2 e
    subst e1; subst e2; rfl
  rw [sum_sigma' A s fun a _ => w a]
  calc ∑ x ∈ A.sigma s, w x.1 = ∑ x ∈ A.sigma s, v (u x.1 x.2) :=
        sum_congr rfl fun x hx => (h1 x.1 (mem_sigma.1 hx).1 x.2 (mem_sigma.1 hx).2).2.symm
    _ = ∑ c ∈ (A.sigma s).image (fun x => u x.1 x.2), v c := (sum_image (f := v) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun c hc => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
        exact (h1 x.1 (mem_sigma.1 hx).1 x.2 (mem_sigma.1 hx).2).1) fun c _ _ => hv c

/-- The condition `small` for `|X| ≤ 0.0188 n` and `c ≥ 0.0465 n`, by logarithms: `1/500 + 0.0188 * 1.6 log 2 - 0.0465 * 0.9 log 2 < 0`. -/
theorem table_small {n x c : ℕ} {q : ℝ} (hq : 2 * (9982 / 10000) ≤ q) (hn : 10 ^ 6 ≤ n) (hx : (x : ℝ) ≤ 188 / 10 ^ 4 * n)
    (hc : 465 / 10 ^ 4 * (n : ℝ) ≤ c) : (n : ℝ) * (3 ^ x * (q⁻¹) ^ c) ≤ 1 := by
  have q0 : 0 < q := by linarith
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have L0 := Real.log_two_gt_d9
  have L1 := Real.log_two_lt_d9
  have l3 : Real.log 3 ≤ 8 / 5 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num) (show (3 : ℝ) ^ 5 ≤ 2 ^ 8 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have lq : 9 / 10 * Real.log 2 ≤ Real.log q := by
    have h1 : (2 : ℝ) ^ 9 ≤ q ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq 10)
    have h := Real.log_le_log (by norm_num) h1
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have ln : Real.log n ≤ 1 / 500 * n := by
    have h1 : Real.log (n / 1000) ≤ n / 1000 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log 1000 ≤ 10 * Real.log 2 := by
      have h := Real.log_le_log (by norm_num) (show (1000 : ℝ) ≤ 2 ^ 10 by norm_num)
      rw [Real.log_pow] at h; push_cast at h; exact h
    rw [Real.log_div n0.ne' (by norm_num)] at h1
    linarith
  have key : Real.log ((n : ℝ) * (3 ^ x * (q⁻¹) ^ c)) ≤ 0 := by
    rw [Real.log_mul n0.ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv]
    have a1 : (x : ℝ) * Real.log 3 ≤ 188 / 10 ^ 4 * n * (8 / 5 * Real.log 2) := mul_le_mul hx l3 (Real.log_nonneg (by norm_num)) (by positivity)
    have a2 : 465 / 10 ^ 4 * n * (9 / 10 * Real.log 2) ≤ (c : ℝ) * Real.log q := mul_le_mul hc lq (by positivity) (Nat.cast_nonneg _)
    have a3 : 693 / 1000 * (n : ℝ) ≤ n * Real.log 2 := by nlinarith
    nlinarith
  exact (Real.log_nonpos_iff (by positivity)).1 key

/-- `q ≥ 1.9964` against 2: a factor `2^(1/384)` for each free pair. -/
theorem two_le_mul12 {q : ℝ} (h : 2 * (9982 / 10000) ≤ q) : 2 ≤ q * (2 : ℝ) ^ (1 / 384 : ℝ) := by
  have h1 : 1 + 18050 / 10 ^ 7 ≤ (2 : ℝ) ^ (1 / 384 : ℝ) := by
    rw [Real.rpow_def_of_pos two_pos]
    linarith [Real.add_one_le_exp (Real.log 2 * (1 / 384)), Real.log_two_gt_d9]
  nlinarith

end
end QGCR
#print axioms QGCR.wcount
#print axioms QGCR.pair_sum
#print axioms QGCR.table_small
#print axioms QGCR.two_le_mul12
