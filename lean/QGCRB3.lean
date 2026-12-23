import QGCRB2

/-! # Range |b| <= 3/25: one good frame for all costs of the rough base and of the exceptional set

`CG H A c0`: every configuration of rows (five classes) and pairs in the frame `(σ, A)` costs less than `c0`. All but few diagrams have a frame
with no hole of area `6.91e-4 n²` and `CG` with `c0 = 6.909e-4 n²`. -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

def tot (U Z : Finset (Fin n)) (k : Fin n → Fin 5) (O : Fin 5 → Finset (Fin n)) (d : Fin 5 → ℕ) : ℝ :=
  ∑ u ∈ U, cst (O (k u)).card (d (k u)) + ∑ u ∈ Z, 83 / 200 * ((O (k u)).card : ℝ)

def CG (H : Rel n) (A : Finset (Fin n)) (c0 : ℝ) : Prop :=
  ∀ (U Z : Finset (Fin n)) (g : Fin n → Fin n) (k : Fin n → Fin 5) (O : Fin 5 → Finset (Fin n)) (d : Fin 5 → Fin (n + 1)),
    Dat A U Z g (fun u => O (k u)) → (∀ u ∈ U, ((O (k u)).filter fun t => Aj H u t).card ≤ (d (k u)).val) →
    (∀ u ∈ Z, ∀ t ∈ O (k u), ¬ (Aj H u t ∧ Aj H (g u) t)) → tot U Z k O (fun j => (d j).val) < c0

theorem CG.mono {H H' : Rel n} {A : Finset (Fin n)} {c0 : ℝ} (h : CG H A c0) (hs : H ⊆ H') : CG H' A c0 :=
  fun U Z g k O d h1 h2 h3 => h U Z g k O d h1
    (fun u hu => (card_le_card (monotone_filter_right _ fun _ _ e => e.mono hs)).trans (h2 u hu))
    fun u hu t ht e => h3 u hu t ht ⟨e.1.mono hs, e.2.mono hs⟩

theorem CG.compl {H : Rel n} {A : Finset (Fin n)} {c0 : ℝ} (h : CG H A c0) : CG H Aᶜ c0 :=
  fun U Z g k O d h1 h2 h3 => h U Z g k O d ⟨h1.uz, h1.gi, fun u hu => ⟨(h1.gu u hu).1, (h1.gu u hu).2.1, by
      have := (h1.gu u hu).2.2; simp only [mem_compl] at this; tauto⟩, fun u hu t ht => by
      have := h1.opp u hu t ht; simp only [mem_compl] at this; tauto, h1.out⟩ h2 h3

/-- The data of a configuration. -/
abbrev Cf (n : ℕ) := Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n) × (Fin n → Fin 5) × (Fin 5 → Finset (Fin n)) × (Fin 5 → Fin (n + 1))

theorem cf_card : Fintype.card (Cf n) = 2 ^ n * (2 ^ n * (n ^ n * (5 ^ n * ((2 ^ n) ^ 5 * (n + 1) ^ 5)))) := by
  simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]

theorem ev_cf {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, (Fintype.card (Cf n) : ℝ) ≤ (2 : ℝ) ^ (e * (n : ℝ) ^ 2) := by
  filter_upwards [asymp 0 (e / 2) le_rfl (by positivity), ev_quad (e / 2) 10 (by positivity), eventually_ge_atTop 1] with n h1 h2 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [zero_mul, Real.rpow_zero, mul_one] at h1
  have a1 : (5 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * n) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have a2 : ((n : ℝ) + 1) ^ 5 ≤ (2 : ℝ) ^ (5 * n) := by
    have : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) this 5
  rw [cf_card]; push_cast
  calc (2 : ℝ) ^ n * (2 ^ n * ((n : ℝ) ^ n * (5 ^ n * ((2 ^ n) ^ 5 * ((n : ℝ) + 1) ^ 5))))
      ≤ (2 : ℝ) ^ n * (2 ^ n * ((n : ℝ) ^ n * (2 ^ (3 * n) * ((2 ^ n) ^ 5 * 2 ^ (5 * n))))) := by gcongr
    _ = ((2 : ℝ) ^ (10 * n) * (n : ℝ) ^ n) * 2 ^ (5 * n) := by ring
    _ ≤ ((2 : ℝ) ^ (10 * (n : ℝ) + 10) * (n : ℝ) ^ n) * (2 : ℝ) ^ (e / 2 * (n : ℝ) ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) ?_ (by positivity) (by positivity)
        · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
        · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    _ ≤ (2 : ℝ) ^ (e / 2 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (e / 2 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring

theorem cg_count (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (c0 : ℝ) :
    (((cross σ A).powerset.filter fun R => ¬ CG R A c0).card : ℝ) ≤ (Fintype.card (Cf n) : ℝ) * (2 : ℝ) ^ (1 / 4 * (n : ℝ) ^ 2 - c0) := by
  have hsub : ((cross σ A).powerset.filter fun R => ¬ CG R A c0) ⊆
      ((univ : Finset (Cf n)).filter fun q => Dat A q.1 q.2.1 q.2.2.1 (fun u => q.2.2.2.2.1 (q.2.2.2.1 u)) ∧
        c0 ≤ tot q.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 fun j => (q.2.2.2.2.2 j).val).biUnion fun q =>
      (cross σ A).powerset.filter fun R => (∀ u ∈ q.1, ((q.2.2.2.2.1 (q.2.2.2.1 u)).filter fun t => Aj R u t).card ≤
        (fun u => (q.2.2.2.2.2 (q.2.2.2.1 u)).val) u) ∧ ∀ u ∈ q.2.1, ∀ t ∈ q.2.2.2.2.1 (q.2.2.2.1 u), ¬ (Aj R u t ∧ Aj R (q.2.2.1 u) t) := by
    intro R hR
    obtain ⟨h1, h2⟩ := mem_filter.1 hR
    unfold CG at h2
    push Not at h2
    obtain ⟨U, Z, g, k, O, d, a1, a2, a3, a4⟩ := h2
    exact mem_biUnion.2 ⟨(U, Z, g, k, O, d), mem_filter.2 ⟨mem_univ _, a1, a4⟩, mem_filter.2 ⟨h1, a2, fun u hu t ht e => a3 u hu t ht e.1 e.2⟩⟩
  refine (card_mono_real hsub).trans (union_card _ _ (Nat.cast_le.2 (card_le_univ _)) (by positivity) fun q hq => ?_)
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hq
  refine (blocks_count h1 fun u => (q.2.2.2.2.2 (q.2.2.2.1 u)).val).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have := cross_quarter σ A
  unfold tot at h2
  linarith

/-- **One good frame** for all but few diagrams. -/
theorem good_frame12 : ∀ᶠ n : ℕ in atTop, (((diags n).filter fun H => ¬ ∃ (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)), UpS σ H ∧
    4736 / 10 ^ 4 * (n : ℝ) ≤ A.card ∧ 4736 / 10 ^ 4 * (n : ℝ) ≤ Aᶜ.card ∧ NoHole H A (691 / 10 ^ 6 * (n : ℝ) ^ 2) ∧
      CG H A (6909 / 10 ^ 7 * (n : ℝ) ^ 2)).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [few_cost12, ev_quad (1 / 10 ^ 7) 1 (by norm_num), ev_cf (e := 1 / 10 ^ 7) (by norm_num)] with n h hn hc
  refine (Nat.cast_le.2 (card_le_card fun H hH => ?_)).trans (h (fun σ A => HoleQ σ A (691 / 10 ^ 6 * (n : ℝ) ^ 2) ∪
    (cross σ A).powerset.filter fun R => ¬ CG R A (6909 / 10 ^ 7 * (n : ℝ) ^ 2)) fun σ A _ _ => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hH
    refine mem_filter.2 ⟨h1, fun ⟨σ, A, h3, h4, h5, h6⟩ => h2 ⟨σ, A, h3, h4, h5, ?_, ?_⟩⟩
    · by_contra k
      exact h6 (mem_union_left _ (mem_filter.2 ⟨mem_powerset.2 inter_subset_right, fun k' => k (k'.mono inter_subset_left)⟩))
    · by_contra k
      exact h6 (mem_union_right _ (mem_filter.2 ⟨mem_powerset.2 inter_subset_right, fun k' => k (k'.mono inter_subset_left)⟩))
  · have g : ∀ a : ℝ, a ≤ (1 / 4 - 6907 / 10 ^ 7) * (n : ℝ) ^ 2 → (2 : ℝ) ^ a ≤ (2 : ℝ) ^ ((1 / 4 - 6907 / 10 ^ 7) * (n : ℝ) ^ 2) := fun a ha =>
      Real.rpow_le_rpow_of_exponent_le one_le_two ha
    have g1 := (hole_count σ A (691 / 10 ^ 6 * (n : ℝ) ^ 2)).trans (g _ (by linarith))
    have g2 := (cg_count σ A (6909 / 10 ^ 7 * (n : ℝ) ^ 2)).trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans
      ((Real.rpow_add two_pos _ _).symm.le.trans (g _ (by linarith))))
    refine (Nat.cast_le.2 (card_union_le _ _)).trans ?_
    push_cast
    calc _ ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 / 4 - 6907 / 10 ^ 7) * (n : ℝ) ^ 2) := by rw [Real.rpow_one]; linarith
      _ = (2 : ℝ) ^ (1 + (1 / 4 - 6907 / 10 ^ 7) * (n : ℝ) ^ 2) := (Real.rpow_add two_pos _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) n])

end
end QGCR
#print axioms QGCR.good_frame12
