import QGCWT

/-! # The main term of the expansion against the three-layer sum (Lemma 11, second half)

`M n z` is the term `X = ∅` of the expansion: the sum of `(1+z)^|E_t|` over all level maps with four levels, modulo
constants. A level map is a triple: `P` (levels 0, 2), `L ⊆ P` (level 0), `K ⊆ Pᶜ` (level 3), and
`|E_t| = |P| |Pᶜ| - |L| |K|`. -/

namespace QGCW
open Finset Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

def F4 (n : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc (0 : ℤ) 3

/-- The level map of a triple. -/
def enc (P L K : Finset (Fin n)) (v : Fin n) : ℤ :=
  if v ∈ P then (if v ∈ L then 0 else 2) else (if v ∈ K then 3 else 1)

theorem enc_spec {P L K : Finset (Fin n)} (hL : L ⊆ P) (hK : K ⊆ Pᶜ) (v : Fin n) :
    (enc P L K v = 0 ↔ v ∈ L) ∧ (enc P L K v = 3 ↔ v ∈ K) ∧ (enc P L K v = 1 ↔ v ∈ Pᶜ \ K) ∧
      (enc P L K v = 2 ↔ v ∈ P \ L) ∧ 0 ≤ enc P L K v ∧ enc P L K v ≤ 3 := by
  unfold enc
  by_cases h1 : v ∈ P
  · have h3 : v ∉ K := fun h => mem_compl.1 (hK h) h1
    by_cases h2 : v ∈ L <;> simp [h1, h2, h3]
  · have h2 : v ∉ L := fun h => h1 (hL h)
    by_cases h3 : v ∈ K <;> simp [h1, h2, h3]

theorem card_Es_enc {P L K : Finset (Fin n)} (hL : L ⊆ P) (hK : K ⊆ Pᶜ) :
    (Es (enc P L K) univ).card + L.card * K.card = P.card * Pᶜ.card := by
  have h : Es (enc P L K) univ = (L ×ˢ (Pᶜ \ K)) ∪ (((Pᶜ \ K) ×ˢ (P \ L)) ∪ ((P \ L) ×ˢ K)) := by
    ext ⟨u, v⟩
    obtain ⟨u0, u3, u1, u2, ub, uc⟩ := enc_spec hL hK u
    obtain ⟨v0, v3, v1, v2, vb, vc⟩ := enc_spec hL hK v
    rw [mem_Es, mem_union, mem_union, mem_product, mem_product, mem_product]
    simp only [← u0, ← u1, ← u2, ← v1, ← v2, ← v3, mem_univ, true_and]
    omega
  have d1 : Disjoint ((Pᶜ \ K) ×ˢ (P \ L)) ((P \ L) ×ˢ K) := disjoint_left.2 fun ⟨u, v⟩ h1 h2 => by
    have e1 := ((enc_spec hL hK u).2.2.1).2 (mem_product.1 h1).1
    have e2 := ((enc_spec hL hK u).2.2.2.1).2 (mem_product.1 h2).1
    omega
  have d2 : Disjoint (L ×ˢ (Pᶜ \ K)) (((Pᶜ \ K) ×ˢ (P \ L)) ∪ ((P \ L) ×ˢ K)) := disjoint_left.2 fun ⟨u, v⟩ h1 h2 => by
    have e1 := ((enc_spec hL hK u).1).2 (mem_product.1 h1).1
    rcases mem_union.1 h2 with h2 | h2
    · have e2 := ((enc_spec hL hK u).2.2.1).2 (mem_product.1 h2).1; omega
    · have e2 := ((enc_spec hL hK u).2.2.2.1).2 (mem_product.1 h2).1; omega
  rw [h, card_union_of_disjoint d2, card_union_of_disjoint d1, card_product, card_product, card_product]
  have h1 := card_sdiff_add_card_eq_card hL
  have h2 := card_sdiff_add_card_eq_card hK
  rw [← h1, ← h2]; ring

theorem sum_F4 {M : Type*} [AddCommMonoid M] (f : (Fin n → ℤ) → M) : ∑ t ∈ F4 n, f t =
    ∑ P : Finset (Fin n), ∑ L ∈ P.powerset, ∑ K ∈ Pᶜ.powerset, f (enc P L K) := by
  have h : ∀ P : Finset (Fin n), ∑ L ∈ P.powerset, ∑ K ∈ Pᶜ.powerset, f (enc P L K) =
      ∑ q ∈ P.powerset ×ˢ Pᶜ.powerset, f (enc P q.1 q.2) := fun P =>
    (sum_product' _ _ (fun L K => f (enc P L K))).symm
  rw [sum_congr rfl fun P _ => h P, sum_sigma']
  symm
  refine sum_nbij' (fun x => enc x.1 x.2.1 x.2.2) (fun t => ⟨univ.filter (fun v => t v = 0 ∨ t v = 2),
    (univ.filter (fun v => t v = 0), univ.filter (fun v => t v = 3))⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, L, K⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_sigma.1 h).2
    exact Fintype.mem_piFinset.2 fun v => mem_Icc.2 (enc_spec (mem_powerset.1 h1) (mem_powerset.1 h2) v).2.2.2.2
  · intro t _
    refine mem_sigma.2 ⟨mem_univ _, mem_product.2 ⟨mem_powerset.2 fun v hv => ?_, mem_powerset.2 fun v hv => ?_⟩⟩
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact Or.inl hv
    · simp only [mem_filter, mem_univ, true_and, mem_compl] at hv ⊢; omega
  · rintro ⟨P, L, K⟩ h
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_sigma.1 h).2
    have hLP : L ⊆ P := mem_powerset.1 h1
    have hKP : K ⊆ Pᶜ := mem_powerset.1 h2
    have hs := enc_spec hLP hKP
    have e1 : univ.filter (fun v => enc P L K v = 0 ∨ enc P L K v = 2) = P := by
      ext v; rw [mem_filter, (hs v).1, (hs v).2.2.2.1]
      have h3 := @hLP v
      by_cases h4 : v ∈ L <;> by_cases h5 : v ∈ P <;> simp_all
    have e2 : univ.filter (fun v => enc P L K v = 0) = L := by ext v; rw [mem_filter, (hs v).1]; simp
    have e3 : univ.filter (fun v => enc P L K v = 3) = K := by ext v; rw [mem_filter, (hs v).2.1]; simp
    exact Sigma.ext e1 (heq_of_eq (Prod.ext e2 e3))
  · intro t ht
    funext v
    have := mem_Icc.1 (Fintype.mem_piFinset.1 ht v)
    simp only [enc, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  · intro x _; rfl

/-- The three-layer sum as a sum over the sets of the even levels. -/
theorem T_sets (n : ℕ) (z : ℂ) :
    T n z = ∑ P : Finset (Fin n), ∑ _L ∈ P.powerset, (1 + z) ^ (P.card * Pᶜ.card) := by
  have h1 : ∀ P : Finset (Fin n), ∑ _L ∈ P.powerset, (1 + z) ^ (P.card * Pᶜ.card) =
      (fun m => (2 : ℂ) ^ m * (1 + z) ^ (m * (n - m))) P.card := fun P => by
    rw [sum_const, card_powerset, nsmul_eq_mul, card_compl, Fintype.card_fin]; push_cast; rfl
  have h2 := Finset.sum_powerset_apply_card (f := fun m => (2 : ℂ) ^ m * (1 + z) ^ (m * (n - m)))
    (x := (univ : Finset (Fin n)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h2
  rw [sum_congr rfl fun P _ => h1 P]
  refine Eq.trans ?_ h2.symm
  unfold T
  rw [← Finset.sum_flip]
  refine sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := by have := mem_range.1 hm; omega
  rw [Nat.choose_symm hmn, Nat.sub_sub_self hmn, nsmul_eq_mul, mul_comm (n - m) m]; ring

/-- The main term: all level maps with at most four levels, modulo constants. -/
def M (n : ℕ) (z : ℂ) : ℂ := ∑ t ∈ Lev (univ : Finset (Fin n)), (1 + z) ^ (Es t univ).card

theorem M_sets (hn : 1 ≤ n) (z : ℂ) : M n z = ∑ P : Finset (Fin n), ∑ L ∈ P.powerset, ∑ K ∈ Pᶜ.powerset,
    if L.Nonempty then (1 + z) ^ (Es (enc P L K) univ).card else 0 := by
  have h1 : Lev (univ : Finset (Fin n)) = (F4 n).filter fun t => ∃ v, t v = 0 := by
    ext t
    rw [mem_Lev, mem_filter, F4, Fintype.mem_piFinset]
    simp only [mem_Icc, mem_univ, not_true_eq_false, false_imp_iff, implies_true, true_and]
    have : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    simp [this]
  unfold M
  rw [h1, sum_filter, sum_F4]
  refine sum_congr rfl fun P _ => sum_congr rfl fun L hL => sum_congr rfl fun K hK => ?_
  have hs := enc_spec (mem_powerset.1 hL) (mem_powerset.1 hK)
  have h2 : (∃ v, enc P L K v = 0) ↔ L.Nonempty := exists_congr fun v => (hs v).1
  by_cases h : L.Nonempty
  · rw [if_pos h, if_pos (h2.2 h)]
  · rw [if_neg h, if_neg fun h' => h (h2.1 h')]

/-- `M - T`: maps with both end levels, minus the maps `(P, ∅, ∅)`. -/
theorem M_sub_T (hn : 1 ≤ n) (z : ℂ) : M n z - T n z = ∑ P : Finset (Fin n),
    (∑ L ∈ P.powerset, ∑ K ∈ Pᶜ.powerset,
      (if L.Nonempty ∧ K.Nonempty then (1 + z) ^ (Es (enc P L K) univ).card else 0) - (1 + z) ^ (P.card * Pᶜ.card)) := by
  rw [M_sets hn, T_sets, ← sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + z) ^ (P.card * Pᶜ.card) := ⟨_, rfl⟩
  have h1 : ∀ L ∈ P.powerset, ∑ K ∈ Pᶜ.powerset, (if L.Nonempty then (1 + z) ^ (Es (enc P L K) univ).card else 0) =
      ∑ K ∈ Pᶜ.powerset, (if L.Nonempty ∧ K.Nonempty then (1 + z) ^ (Es (enc P L K) univ).card else 0) +
        (c - if L = ∅ then c else 0) := by
    intro L hL
    have h2 : ∀ K ∈ Pᶜ.powerset, (if L.Nonempty then (1 + z) ^ (Es (enc P L K) univ).card else 0) =
        (if L.Nonempty ∧ K.Nonempty then (1 + z) ^ (Es (enc P L K) univ).card else 0) +
          if K = ∅ then (c - if L = ∅ then c else 0) else 0 := by
      intro K hK
      rcases K.eq_empty_or_nonempty with rfl | h
      · have h3 := card_Es_enc (mem_powerset.1 hL) (mem_powerset.1 hK)
        rw [card_empty, mul_zero, add_zero] at h3
        rw [h3, ← hc]
        rcases L.eq_empty_or_nonempty with rfl | h'
        · simp
        · simp [h', h'.ne_empty]
      · simp [h, h.ne_empty]
    rw [sum_congr rfl h2, sum_add_distrib, sum_ite_eq', if_pos (empty_mem_powerset _)]
  rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_ite_eq', if_pos (empty_mem_powerset _), ← hc]
  ring

/-! ## Real estimates -/

theorem pt {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) :
    x ^ (l * k) ≤ (if l = 1 then 1 else 0) * x ^ k + (if k = 1 then 1 else 0) * x ^ l +
      x⁻¹ ^ 4 * ((x ^ 2) ^ l * (x ^ 2) ^ k) := by
  have p1 : 0 < x⁻¹ ^ 4 * ((x ^ 2) ^ l * (x ^ 2) ^ k) := by positivity
  have p2 : 0 < x ^ l := by positivity
  have p3 : 0 < x ^ k := by positivity
  by_cases e1 : l = 1
  · subst e1; rw [if_pos rfl, one_mul, one_mul]
    split_ifs <;> linarith
  by_cases e2 : k = 1
  · subst e2; rw [if_neg e1, if_pos rfl, mul_one]; linarith
  rw [if_neg e1, if_neg e2]
  have h2 : 2 * l + 2 * k ≤ l * k + 4 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ l by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
    nlinarith
  have h3 := pow_le_pow_of_le_one h0.le h1 h2
  have h4 : x ^ (l * k) = x⁻¹ ^ 4 * x ^ (l * k + 4) := by
    rw [pow_add, inv_pow]; field_simp
  have h5 : (x ^ 2) ^ l * (x ^ 2) ^ k = x ^ (2 * l + 2 * k) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  rw [h4, h5]
  have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ x⁻¹ ^ 4 by positivity)
  linarith

theorem sum_pow_card {α : Type*} [DecidableEq α] (P : Finset α) (x : ℝ) : ∑ L ∈ P.powerset, x ^ L.card = (1 + x) ^ P.card := by
  rw [add_comm, ← Finset.sum_pow_mul_eq_add_pow]; simp

theorem count_one {α : Type*} [DecidableEq α] (P : Finset α) :
    ∑ L ∈ P.powerset, (if L.card = 1 then (1 : ℝ) else 0) = P.card := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, ← powersetCard_eq_filter, card_powersetCard,
    Nat.choose_one_right]

/-- The sum over the two end levels. -/
theorem ends_sum {α : Type*} [DecidableEq α] (P Q : Finset α) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    ∑ L ∈ P.powerset, ∑ K ∈ Q.powerset, (if L.Nonempty ∧ K.Nonempty then x ^ (L.card * K.card) else 0) ≤
      P.card * (1 + x) ^ Q.card + Q.card * (1 + x) ^ P.card + x⁻¹ ^ 4 * ((1 + x ^ 2) ^ P.card * (1 + x ^ 2) ^ Q.card) := by
  have h2 : ∀ L ∈ P.powerset, ∀ K ∈ Q.powerset, (if L.Nonempty ∧ K.Nonempty then x ^ (L.card * K.card) else 0) ≤
      (if L.card = 1 then 1 else 0) * x ^ K.card + (if K.card = 1 then 1 else 0) * x ^ L.card +
        x⁻¹ ^ 4 * ((x ^ 2) ^ L.card * (x ^ 2) ^ K.card) := by
    intro L _ K _
    split_ifs with h
    all_goals first
      | (have := pt h0 h1 (card_pos.2 h.1) (card_pos.2 h.2); simp_all) 
      | positivity
  refine (sum_le_sum fun L hL => sum_le_sum fun K hK => h2 L hL K hK).trans (le_of_eq ?_)
  have e1 : ∀ L ∈ P.powerset, ∑ K ∈ Q.powerset, ((if L.card = 1 then 1 else 0) * x ^ K.card +
      (if K.card = 1 then 1 else 0) * x ^ L.card + x⁻¹ ^ 4 * ((x ^ 2) ^ L.card * (x ^ 2) ^ K.card)) =
      (if L.card = 1 then 1 else 0) * (1 + x) ^ Q.card + Q.card * x ^ L.card +
        x⁻¹ ^ 4 * (1 + x ^ 2) ^ Q.card * (x ^ 2) ^ L.card := by
    intro L _
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_pow_card, ← sum_mul, count_one, ← mul_sum, ← mul_sum, sum_pow_card]
    ring
  rw [sum_congr rfl e1, sum_add_distrib, sum_add_distrib, ← sum_mul, count_one, ← mul_sum, sum_pow_card, ← mul_sum, sum_pow_card]
  ring

theorem root_bound {c n : ℕ} (h : 5 * c ≤ 4 * n) : (1503 / 1000 : ℝ) ^ c ≤ (1386 / 1000) ^ n := by
  refine le_of_pow_le_pow_left₀ (show (5 : ℕ) ≠ 0 by norm_num) (by positivity) ?_
  calc ((1503 / 1000 : ℝ) ^ c) ^ 5 = (1503 / 1000) ^ (5 * c) := by rw [← pow_mul, mul_comm]
    _ ≤ (1503 / 1000) ^ (4 * n) := pow_le_pow_right₀ (by norm_num) h
    _ = ((1503 / 1000) ^ 4) ^ n := by rw [pow_mul]
    _ ≤ ((1386 / 1000) ^ 5) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]

theorem far_N {a b n : ℕ} (hn : 23 ≤ n) (hab : a + b = n) (h : 4 * n < 5 * a) : a * b + 2 * n ≤ n ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 : 25 * (a * b) ≤ 4 * n ^ 2 := by
    subst hab; nlinarith [Nat.zero_le a, Nat.zero_le b]
  nlinarith

/-- One set `P`. -/
theorem side_bound (hn : 23 ≤ n) {q : ℝ} (h1 : 199 / 100 ≤ q) (h2 : q ≤ 201 / 100) (P : Finset (Fin n)) :
    q ^ (P.card * Pᶜ.card) * (∑ L ∈ P.powerset, ∑ K ∈ Pᶜ.powerset,
      (if L.Nonempty ∧ K.Nonempty then q⁻¹ ^ (L.card * K.card) else 0) + 1) ≤
      q ^ (n ^ 2 / 4) * ((2 * n + 18) * (1386 / 1000) ^ n) := by
  have hq : 0 < q := by linarith
  have hab : P.card + Pᶜ.card = n := by rw [card_add_card_compl, Fintype.card_fin]
  have habR : (P.card : ℝ) + Pᶜ.card = n := by exact_mod_cast hab
  have hx0 : 0 < q⁻¹ := by positivity
  have hx1 : q⁻¹ ≤ 503 / 1000 := by
    rw [inv_le_comm₀ hq (by norm_num)]; norm_num; linarith
  have hY1 : (1 : ℝ) ≤ (1386 / 1000) ^ n := one_le_pow₀ (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1386 / 1000) ^ n := ⟨_, rfl⟩
  rw [← hY] at hY1 ⊢
  by_cases hbal : 5 * P.card ≤ 4 * n ∧ 5 * Pᶜ.card ≤ 4 * n
  · have e1 := ends_sum P Pᶜ hx0 (by linarith)
    have g1 : ∀ c, 5 * c ≤ 4 * n → (1 + q⁻¹) ^ c ≤ Y := fun c hc =>
      (pow_le_pow_left₀ (by positivity) (by linarith) c).trans (hY ▸ root_bound hc)
    have g2 : (1 + q⁻¹ ^ 2) ^ P.card * (1 + q⁻¹ ^ 2) ^ Pᶜ.card ≤ Y := by
      rw [← pow_add, hab, hY]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
    have g3 : q⁻¹⁻¹ ^ 4 ≤ 17 := by
      rw [inv_inv]; exact (pow_le_pow_left₀ hq.le h2 4).trans (by norm_num)
    have g4 := mul_le_mul_of_nonneg_left (g1 _ hbal.2) (Nat.cast_nonneg (α := ℝ) P.card)
    have g5 := mul_le_mul_of_nonneg_left (g1 _ hbal.1) (Nat.cast_nonneg (α := ℝ) Pᶜ.card)
    have g6 : q⁻¹⁻¹ ^ 4 * ((1 + q⁻¹ ^ 2) ^ P.card * (1 + q⁻¹ ^ 2) ^ Pᶜ.card) ≤ 17 * Y :=
      mul_le_mul g3 g2 (by positivity) (by norm_num)
    have g7 : (P.card : ℝ) * Y + Pᶜ.card * Y = n * Y := by rw [← add_mul, habR]
    refine mul_le_mul (pow_le_pow_right₀ (by linarith) (mul_le_N hab)) ?_ ?_ (by positivity)
    · nlinarith
    · refine add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) zero_le_one
      split_ifs <;> positivity
  · have hfar : P.card * Pᶜ.card + 2 * n ≤ n ^ 2 / 4 := by
      rcases not_and_or.1 hbal with h | h
      · exact far_N hn hab (not_le.1 h)
      · rw [mul_comm]; exact far_N hn (by omega) (not_le.1 h)
    have e1 : ∑ L ∈ P.powerset, ∑ K ∈ Pᶜ.powerset,
        (if L.Nonempty ∧ K.Nonempty then q⁻¹ ^ (L.card * K.card) else 0) ≤ (2 : ℝ) ^ n := by
      calc _ ≤ ∑ _L ∈ P.powerset, ∑ _K ∈ Pᶜ.powerset, (1 : ℝ) :=
            sum_le_sum fun L _ => sum_le_sum fun K _ => by
              split_ifs
              · exact pow_le_one₀ hx0.le (by linarith)
              · norm_num
        _ = _ := by simp only [sum_const, card_powerset, nsmul_eq_mul, mul_one]; push_cast; rw [← pow_add, hab]
    have e2 : (2 : ℝ) ^ n ≤ q ^ (2 * n) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) n
    have e3 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have e4 : q ^ (P.card * Pᶜ.card) * q ^ (2 * n) ≤ q ^ (n ^ 2 / 4) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) hfar
    have e5 : 0 < q ^ (P.card * Pᶜ.card) := by positivity
    have e6 : (2 : ℝ) ≤ (2 * n + 18) * Y := by nlinarith
    have e7 : 0 < q ^ (n ^ 2 / 4) := by positivity
    calc _ ≤ q ^ (P.card * Pᶜ.card) * (2 * q ^ (2 * n)) := mul_le_mul_of_nonneg_left (by linarith) e5.le
      _ = 2 * (q ^ (P.card * Pᶜ.card) * q ^ (2 * n)) := by ring
      _ ≤ 2 * q ^ (n ^ 2 / 4) := by linarith
      _ ≤ _ := by nlinarith

theorem q_range {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 100) : 199 / 100 ≤ ‖1 + z‖ ∧ ‖1 + z‖ ≤ 201 / 100 := by
  constructor
  · have : ‖(2 : ℂ)‖ ≤ ‖1 + z‖ + ‖z - 1‖ := by
      calc ‖(2 : ℂ)‖ = ‖(1 + z) - (z - 1)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [Complex.norm_ofNat] at this; linarith
  · have : ‖1 + z‖ ≤ ‖(2 : ℂ)‖ + ‖z - 1‖ := by
      calc ‖1 + z‖ = ‖2 + (z - 1)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [Complex.norm_ofNat] at this; linarith

theorem M_T_bound (hn : 23 ≤ n) {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 100) :
    ‖M n z - T n z‖ ≤ 2 ^ n * (‖1 + z‖ ^ (n ^ 2 / 4) * ((2 * n + 18) * (1386 / 1000) ^ n)) := by
  obtain ⟨h1, h2⟩ := q_range hz
  have hq : 0 < ‖1 + z‖ := by linarith
  rw [M_sub_T (by omega)]
  have h3 : ∀ P ∈ (univ : Finset (Finset (Fin n))), ‖∑ L ∈ P.powerset, ∑ K ∈ Pᶜ.powerset,
      (if L.Nonempty ∧ K.Nonempty then (1 + z) ^ (Es (enc P L K) univ).card else 0) - (1 + z) ^ (P.card * Pᶜ.card)‖ ≤
      ‖1 + z‖ ^ (n ^ 2 / 4) * ((2 * n + 18) * (1386 / 1000) ^ n) := by
    intro P _
    refine le_trans ?_ (side_bound hn h1 h2 P)
    refine (norm_sub_le _ _).trans ?_
    rw [mul_add, mul_one, norm_pow, mul_sum]
    refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun L hL => ?_)) le_rfl
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun K hK => ?_)
    split_ifs with h
    · have h4 := card_Es_enc (mem_powerset.1 hL) (mem_powerset.1 hK)
      rw [norm_pow, ← h4, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
    · simp
  refine (norm_sum_le _ _).trans ((sum_le_sum h3).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl

/-- **Lemma 11, second half.** The main term is the three-layer sum up to an exponentially small relative error. -/
theorem M_near_T : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 100 →
    ‖M n z - T n z‖ ≤ (99 / 100) ^ n * ‖T n z‖ := by
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (show |(1386 / 1399 : ℝ)| < 1 by rw [abs_of_pos] <;> norm_num)).const_mul (54 : ℝ)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), eventually_ge_atTop 23] with n hl hn z hz
  refine (M_T_bound hn hz).trans ?_
  have hT := T_lower (n := n) hz
  have hC := choose_mid n
  have hn' : (23 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : (1414 / 1000 : ℝ) ^ n ≤ 2 ^ (n - n / 2) := by
    refine le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by norm_num) (by positivity) ?_
    rw [← pow_mul, ← pow_mul, mul_comm n 2, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (show ((1414 / 1000 : ℝ) ^ 2) ≤ 2 by norm_num) n).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hr : (0 : ℝ) < (99 / 100) ^ n := by positivity
  have hY : 4 / 3 * ((2 * n + 18) * (n + 1)) * (1386 / 1000 : ℝ) ^ n ≤ (99 / 100) ^ n * (1414 / 1000) ^ n := by
    have e1 : (1386 / 1000 : ℝ) ^ n = (1386 / 1399) ^ n * (1399 / 1000) ^ n := by rw [← mul_pow]; norm_num
    have e2 : (1399 / 1000 : ℝ) ^ n ≤ (99 / 100) ^ n * (1414 / 1000) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have e3 : 4 / 3 * ((2 * (n : ℝ) + 18) * (n + 1)) ≤ 54 * n ^ 2 := by nlinarith
    have e4 : (0 : ℝ) < (1386 / 1399) ^ n := by positivity
    have e5 : (0 : ℝ) < (1399 / 1000) ^ n := by positivity
    refine le_trans ?_ e2
    rw [e1, ← mul_assoc]
    have e6 : 4 / 3 * ((2 * (n : ℝ) + 18) * (n + 1)) * (1386 / 1399) ^ n ≤ 1 := by
      have := mul_le_mul_of_nonneg_right e3 e4.le
      linarith
    nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖1 + z‖ ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  rw [← hQ] at hT ⊢
  have hc0 : (0 : ℝ) ≤ n.choose (n / 2) := Nat.cast_nonneg _
  have hW : 0 ≤ Q * ((2 * n + 18) * (1386 / 1000 : ℝ) ^ n) := by positivity
  calc (2 : ℝ) ^ n * (Q * ((2 * n + 18) * (1386 / 1000) ^ n))
      ≤ ((n + 1) * n.choose (n / 2)) * (Q * ((2 * n + 18) * (1386 / 1000) ^ n)) := mul_le_mul_of_nonneg_right hC hW
    _ = 3 / 4 * (Q * n.choose (n / 2)) * (4 / 3 * ((2 * n + 18) * (n + 1)) * (1386 / 1000 : ℝ) ^ n) := by ring
    _ ≤ 3 / 4 * (Q * n.choose (n / 2)) * ((99 / 100) ^ n * (1414 / 1000) ^ n) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ ≤ 3 / 4 * (Q * n.choose (n / 2)) * ((99 / 100) ^ n * 2 ^ (n - n / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hr.le) (by positivity)
    _ = (99 / 100) ^ n * (3 / 4 * (Q * (n.choose (n / 2) * 2 ^ (n - n / 2)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT hr.le

end
end QGCW
#print axioms QGCW.M_sub_T
#print axioms QGCW.M_near_T
