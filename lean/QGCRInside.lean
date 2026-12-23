import QGCRIns

/-! # Range |b| <= 3/25, Lemma "inside", end: `y <= 4e-5` and both parts have at least `0.4736 n` elements -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem sm01 (A : Finset (Fin n)) (u v : Fin n) : sm A u v = 0 ∨ sm A u v = 1 := by unfold sm; split_ifs <;> simp
theorem fa0 (G : SimpleGraph (Fin n)) (u v : Fin n) : 0 ≤ fa G u v := by rcases fa01 G u v with h | h <;> rw [h]; norm_num
theorem sm0 (A : Finset (Fin n)) (u v : Fin n) : 0 ≤ sm A u v := by rcases sm01 A u v with h | h <;> rw [h]; norm_num

theorem sum_split (h : Fin n → Fin n → ℝ) (X : Finset (Fin n)) :
    ∑ u : Fin n, ∑ v : Fin n, (h u v + ((if u ∈ X then (1 : ℝ) else 0) + if v ∈ X then 1 else 0)) = ∑ u, ∑ v, h u v + 2 * (X.card * (n : ℝ)) := by
  have a1 : ∑ u : Fin n, ∑ _v : Fin n, (if u ∈ X then (1 : ℝ) else 0) = X.card * n := by
    rw [sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_boole, filter_mem_eq_inter, univ_inter, mul_comm]
  have a2 : ∑ _u : Fin n, ∑ v : Fin n, (if v ∈ X then (1 : ℝ) else 0) = X.card * n := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_boole, filter_mem_eq_inter, univ_inter, mul_comm]
  have a3 : ∀ u : Fin n, ∑ v : Fin n, (h u v + ((if u ∈ X then (1 : ℝ) else 0) + if v ∈ X then 1 else 0)) =
      ∑ v, h u v + (∑ _v : Fin n, (if u ∈ X then (1 : ℝ) else 0) + ∑ v : Fin n, (if v ∈ X then (1 : ℝ) else 0)) := fun u => by
    rw [sum_add_distrib, sum_add_distrib]
  rw [sum_congr rfl fun u _ => a3 u, sum_add_distrib, sum_add_distrib, a1, a2]; ring

set_option maxHeartbeats 1600000 in
/-- **Lemma "inside", all inequalities.** `x`: loss of the container, `y n²`: edges inside the parts of a minimal partition, `r`: weight. -/
theorem inside_gen {e1 e2 x : ℝ} (he1 : 0 < e1) (he2 : 0 < e2) (hx : 0 ≤ x) (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hq : 54 * ((G.cliqueSet 3).ncard : ℝ) ≤ e1 * e2 * (n : ℝ) ^ 3) (hm : (1 / 2 - 2 * x) * (n : ℝ) ^ 2 ≤ (adjP G).card) :
    ∃ (A : Finset (Fin n)) (y δ r : ℝ), inn G A = 2 * y * (n : ℝ) ^ 2 ∧ 0 ≤ y ∧ y ≤ x + e1 * e2 ∧ 0 < δ ∧ δ ^ 2 = x + y + e1 ∧ 0 ≤ r ∧
      δ * r ≤ y ∧ y ≤ δ * r + e2 ∧ (1 / 2 - δ - r) * (δ * r) ≤ (x + y) * δ + e1 * e2 ∧
      (1 / 2 - δ) * n ≤ A.card ∧ (1 / 2 - δ) * n ≤ Aᶜ.card := by
  obtain ⟨A, hA⟩ := Finite.exists_min (fun A : Finset (Fin n) => inn G A)
  obtain ⟨A0, h0⟩ := stability hn G
  rw [inn_card] at h0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = n := ⟨_, rfl⟩
  have N0 : 0 < N := by rw [hN]; exact hn0
  have N2 : 0 < N ^ 2 := by positivity
  have hT := tr_sum G
  obtain ⟨q, hqq⟩ : ∃ q : ℝ, q = ((G.cliqueSet 3).ncard : ℝ) := ⟨_, rfl⟩
  rw [← hqq] at h0 hq hT
  rw [← hN] at h0 hq hm ⊢
  have hdeg : ∀ v, ∑ w, fa G v w * sm A v w ≤ ∑ w, fa G v w * (1 - sm A v w) := by
    intro v
    have h1 := hA (symmDiff A {v})
    rw [flip_sum] at h1
    have h2 : ∑ w, fa G v w * (1 - 2 * sm A v w) = ∑ w, fa G v w * (1 - sm A v w) - ∑ w, fa G v w * sm A v w := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun w _ => by ring
    linarith
  have i0 : 0 ≤ inn G A := sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (fa0 G u v) (sm0 A u v)
  have q1 : 54 * q / N ≤ e1 * e2 * N ^ 2 := by rw [div_le_iff₀ N0]; linarith
  have i1 : inn G A ≤ (2 * x + e1 * e2) * N ^ 2 := by have := (hA A0).trans h0; linarith
  obtain ⟨y, hy⟩ : ∃ y, y = inn G A / (2 * N ^ 2) := ⟨_, rfl⟩
  have hyi : inn G A = 2 * y * N ^ 2 := by rw [hy]; field_simp
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have ee : 0 < e1 * e2 := mul_pos he1 he2
  have y1 : y ≤ x + e1 * e2 := by
    have := mul_pos ee N2
    rw [hy, div_le_iff₀ (by positivity)]; linarith
  have hside : (A.card : ℝ) + Aᶜ.card = N := by rw [hN]; exact card_side A
  have hmis := mis_eq G A
  rw [← adj_card, hyi] at hmis
  have m1 : mis G A ≤ (x + y) * N ^ 2 := by
    have a1 : (A.card : ℝ) * Aᶜ.card ≤ N ^ 2 / 4 := by rw [← hside]; nlinarith [sq_nonneg ((A.card : ℝ) - Aᶜ.card)]
    rw [hmis]; linarith
  have m0 : 0 ≤ mis G A := sum_nonneg fun u _ => sum_nonneg fun v _ => by
    rcases al01 A u with e | e <;> rcases al01 A v with e' | e' <;> rcases fa01 G u v with e'' | e'' <;> rw [e, e', e''] <;> norm_num
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.sqrt (x + y + e1) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact Real.sqrt_pos.2 (by linarith)
  have δ2 : δ ^ 2 = x + y + e1 := by rw [hδ]; exact Real.sq_sqrt (by linarith)
  have sz : (1 / 2 - δ) * N ≤ A.card ∧ (1 / 2 - δ) * N ≤ Aᶜ.card := by
    have a1 : ((A.card : ℝ) - Aᶜ.card) ^ 2 ≤ (2 * δ * N) ^ 2 := by
      have b1 : ((A.card : ℝ) - Aᶜ.card) ^ 2 = N ^ 2 - 4 * ((A.card : ℝ) * Aᶜ.card) := by rw [← hside]; ring
      have b2 : (2 * δ * N) ^ 2 = 4 * (x + y + e1) * N ^ 2 := by rw [← δ2]; ring
      have b3 := mul_pos he1 N2
      rw [b1, b2]; linarith
    have a2 := abs_le.1 (abs_le_of_sq_le_sq a1 (by positivity))
    constructor <;> linarith [a2.1, a2.2]
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin n), X = univ.filter fun v => e1 * N ^ 2 < tr G v := ⟨_, rfl⟩
  have tr0 : ∀ v, 0 ≤ tr G v := fun v => sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (fa0 G _ _) (mul_nonneg (fa0 G _ _) (fa0 G _ _))
  have Xc : (X.card : ℝ) ≤ e2 / 2 * N := by
    have a1 : (X.card : ℝ) * (e1 * N ^ 2) ≤ ∑ v, tr G v := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum X (fun v => tr G v) _ fun v hv => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun v _ _ => tr0 v)
      rw [hX] at hv; exact (mem_filter.1 hv).2.le
    have a2 : (X.card : ℝ) * (e1 * N ^ 2) ≤ e2 / 2 * N * (e1 * N ^ 2) := by linarith
    exact le_of_mul_le_mul_right a2 (by positivity)
  obtain ⟨h, hh⟩ : ∃ h : Fin n → Fin n → ℝ, h = fun u v => if u ∉ X ∧ v ∉ X then fa G u v * sm A u v else 0 := ⟨_, rfl⟩
  have hfs : ∀ u v, 0 ≤ fa G u v * sm A u v := fun u v => mul_nonneg (fa0 G u v) (sm0 A u v)
  have h00 : ∀ u v, 0 ≤ h u v := fun u v => by rw [hh]; dsimp only; split_ifs; exacts [hfs u v, le_rfl]
  have hle : ∀ u v, h u v ≤ fa G u v * sm A u v := fun u v => by rw [hh]; dsimp only; split_ifs; exacts [le_rfl, hfs u v]
  have hD0 : 0 < δ * N := by positivity
  have key := frac (fa G) h (al A) (D := δ * N) (β := (1 / 2 - δ) * N) hD0 (fa01 G) (al01 A) (fa_symm G)
    (fun u v => by rw [hh]; dsimp only; rw [fa_symm G u v]; simp only [sm, and_comm, iff_comm (a := u ∈ A)]) h00
    (fun u v => (hle u v).trans (by rcases sm01 A u v with e | e <;> rw [e]; · simpa using fa0 G u v
                                    · simp))
    (fun u v huv => by
      have a1 : sm A u v ≠ 0 := fun e => huv (le_antisymm ((hle u v).trans (by rw [e, mul_zero])) (h00 u v))
      unfold sm at a1
      have a2 : u ∈ A ↔ v ∈ A := by by_contra k; exact a1 (if_neg k)
      unfold al; simp only [a2])
    (fun u => by
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_al, sum_al']
      rcases al01 A u with e | e <;> rw [e] <;> linarith [sz.1, sz.2])
    (fun v => by
      by_cases hv : v ∈ X
      · refine (sum_nonpos fun w _ => ?_).trans hD0.le
        rw [hh]; simp [hv]
      · refine (sum_le_sum fun w _ => hle v w).trans ?_
        refine le_of_sq_le_sq ?_ hD0.le
        refine (deg_sq G A v (hdeg v)).trans ?_
        have b1 : tr G v ≤ e1 * N ^ 2 := by rw [hX] at hv; simpa using hv
        rw [mul_pow, δ2]; linarith)
  obtain ⟨H, hH⟩ : ∃ H, H = ∑ u, ∑ v, h u v := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; exact sum_nonneg fun u _ => sum_nonneg fun v _ => h00 u v
  have H1 : H ≤ 2 * y * N ^ 2 := by rw [hH, ← hyi]; exact sum_le_sum fun u _ => sum_le_sum fun v _ => hle u v
  have H2 : 2 * y * N ^ 2 ≤ H + e2 * N ^ 2 := by
    have a1 : inn G A ≤ ∑ u : Fin n, ∑ v : Fin n, (h u v + ((if u ∈ X then 1 else 0) + if v ∈ X then 1 else 0)) := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      have a2 : fa G u v * sm A u v ≤ 1 := by
        rcases fa01 G u v with e | e <;> rcases sm01 A u v with e' | e' <;> rw [e, e'] <;> norm_num
      have a3 := h00 u v
      by_cases c1 : u ∈ X <;> by_cases c2 : v ∈ X
      · rw [if_pos c1, if_pos c2]; linarith
      · rw [if_pos c1, if_neg c2]; linarith
      · rw [if_neg c1, if_pos c2]; linarith
      · rw [if_neg c1, if_neg c2, hh]; dsimp only; rw [if_pos ⟨c1, c2⟩]; linarith
    have a4 := sum_split h X
    rw [← hH, ← hN] at a4
    have a5 := mul_le_mul_of_nonneg_right Xc N0.le
    rw [a4, hyi] at a1
    linarith
  rw [← hH] at key
  obtain ⟨r, hr⟩ : ∃ r, r = H / (2 * (δ * N) * N) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have Hr : H = 2 * (δ * r) * N ^ 2 := by rw [hr]; field_simp
  refine ⟨A, y, δ, r, hyi, y0, y1, δ0, δ2, r0, ?_, ?_, ?_, sz.1, sz.2⟩
  · rw [Hr] at H1; exact le_of_mul_le_mul_right (by linarith : δ * r * N ^ 2 ≤ y * N ^ 2) N2
  · rw [Hr] at H2
    have a1 := mul_pos he2 N2
    exact le_of_mul_le_mul_right (by linarith : y * N ^ 2 ≤ (δ * r + e2) * N ^ 2) N2
  · have k0 : mis G A = ∑ u, ∑ v, al A u * (1 - al A v) * (1 - fa G u v) := rfl
    have k7 : ∑ v, tr G v = ∑ u, ∑ v, ∑ w, fa G u v * (fa G u w * fa G v w) := rfl
    rw [← k0, ← k7] at key
    obtain ⟨T3, hT3⟩ : ∃ T3, T3 = ∑ v, tr G v := ⟨_, rfl⟩
    rw [← hT3] at key hT
    have T1 : T3 ≤ e1 * e2 * N ^ 3 / 2 := by linarith
    have k1 : (1 / 2 - δ) * N * H / (2 * (δ * N)) = (1 / 2 - δ) * r * N ^ 2 := by rw [Hr]; field_simp
    have k2 : (H / (δ * N)) ^ 2 / 4 = r ^ 2 * N ^ 2 := by rw [Hr]; field_simp; ring
    have k3 : T3 / (2 * (δ * N)) ≤ e1 * e2 / (4 * δ) * N ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      refine T1.trans (le_of_eq ?_)
      field_simp; ring
    rw [k1, k2] at key
    have k4 : ((1 / 2 - δ) * r) * N ^ 2 ≤ ((x + y) + r ^ 2 + e1 * e2 / (4 * δ)) * N ^ 2 := by
      rw [add_mul, add_mul]; linarith
    have k5 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right k4 N2) δ0.le
    have k6 : δ * (e1 * e2 / (4 * δ)) = e1 * e2 / 4 := by field_simp
    rw [mul_add, k6] at k5
    linarith

/-- One step of the iteration for `y`. -/
theorem in_step {x y δ r e1 e2 c Y d R Y' : ℝ} (he2 : 0 ≤ e2) (he1 : 0 ≤ e1) (δ0 : 0 < δ) (δ2 : δ ^ 2 = x + y + e1) (r0 : 0 ≤ r) (y0 : 0 ≤ y)
    (h1 : δ * r ≤ y) (h2 : y ≤ δ * r + e2) (h3 : (1 / 2 - δ - r) * (δ * r) ≤ (x + y) * δ + e1 * e2) (c0 : 0 < c) (hc : c ^ 2 ≤ x) (hce : e2 ≤ c)
    (hY : y ≤ Y) (d0 : 0 ≤ d) (hd : x + Y + e1 ≤ d ^ 2) (hR : Y ≤ R * c) (hR0 : 0 ≤ R) (hs : d + R < 1 / 2) (num : d ^ 3 ≤ (1 / 2 - d - R) * (Y' - e2)) :
    y ≤ Y' := by
  have a1 : δ ≤ d := le_of_sq_le_sq (by linarith) d0
  have a2 : c ≤ δ := le_of_sq_le_sq (by linarith) δ0.le
  have a3 : r ≤ R := by
    have : δ * r ≤ δ * R := h1.trans (hY.trans (hR.trans (by nlinarith)))
    exact le_of_mul_le_mul_left this δ0
  have a4 : (1 / 2 - d - R) * (δ * r) ≤ (1 / 2 - δ - r) * (δ * r) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have a5 : (x + y) * δ + e1 * e2 ≤ δ ^ 3 := by
    have : δ ^ 3 = (x + y + e1) * δ := by rw [← δ2]; ring
    rw [this]; nlinarith
  have a6 : δ ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ δ0.le a1 3
  have a7 : (1 / 2 - d - R) * (δ * r) ≤ (1 / 2 - d - R) * (Y' - e2) := by linarith
  have a8 := le_of_mul_le_mul_left a7 (by linarith)
  linarith

/-- **Lemma "inside" for `|b| <= 3/25`.** A graph with few triangles and at least `(1/4 - 6.53e-4) n²` edges has a partition with at most
`4e-5 n²` edges inside the parts and parts of at least `0.4736 n` elements. (Paper: `8.5e-5` and `0.4728 n`.) -/
theorem inside (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (hq : 54 * ((G.cliqueSet 3).ncard : ℝ) ≤ 1 / 10 ^ 16 * (n : ℝ) ^ 3)
    (hm : (1 / 2 - 2 * (653 / 10 ^ 6)) * (n : ℝ) ^ 2 ≤ (adjP G).card) : ∃ A : Finset (Fin n),
      (((adjP G).filter fun p => (p.1 ∈ A ↔ p.2 ∈ A)).card : ℝ) ≤ 2 * (4 / 10 ^ 5) * (n : ℝ) ^ 2 ∧
      4736 / 10 ^ 4 * (n : ℝ) ≤ A.card ∧ 4736 / 10 ^ 4 * (n : ℝ) ≤ Aᶜ.card := by
  obtain ⟨A, y, δ, r, hi, y0, y1, δ0, δ2, r0, h1, h2, h3, s1, s2⟩ := inside_gen (e1 := 1 / 10 ^ 8) (e2 := 1 / 10 ^ 8) (x := 653 / 10 ^ 6)
    (by norm_num) (by norm_num) (by norm_num) hn G (hq.trans (le_of_eq (by ring))) hm
  have t1 := in_step (x := 653 / 10 ^ 6) (e1 := 1 / 10 ^ 8) (e2 := 1 / 10 ^ 8) (c := 255 / 10 ^ 4) (Y := 654 / 10 ^ 6) (d := 3616 / 10 ^ 5) (R := 257 / 10 ^ 4) (Y' := 11 / 10 ^ 5)
     (by norm_num) (by norm_num) δ0 δ2 r0 y0 h1 h2 h3 (by norm_num) (by norm_num)
    (by norm_num) (y1.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := in_step (x := 653 / 10 ^ 6) (e1 := 1 / 10 ^ 8) (e2 := 1 / 10 ^ 8) (c := 255 / 10 ^ 4) (Y := 11 / 10 ^ 5) (d := 2763 / 10 ^ 5) (R := 44 / 10 ^ 4) (Y' := 46 / 10 ^ 6)
     (by norm_num) (by norm_num) δ0 δ2 r0 y0 h1 h2 h3 (by norm_num) (by norm_num)
    (by norm_num) t1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := in_step (x := 653 / 10 ^ 6) (e1 := 1 / 10 ^ 8) (e2 := 1 / 10 ^ 8) (c := 255 / 10 ^ 4) (Y := 46 / 10 ^ 6) (d := 2644 / 10 ^ 5) (R := 19 / 10 ^ 4) (Y' := 4 / 10 ^ 5)
     (by norm_num) (by norm_num) δ0 δ2 r0 y0 h1 h2 h3 (by norm_num) (by norm_num)
    (by norm_num) t2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d1 : δ ≤ 264 / 10 ^ 4 := le_of_sq_le_sq (by rw [δ2]; norm_num; linarith) (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [inn_card, hi]; nlinarith [sq_nonneg (n : ℝ)]
  · nlinarith
  · nlinarith

/-- The same for the range `|b| <= 7/500`: `7e-8 n²` edges inside. -/
theorem inside_small (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (hq : 54 * ((G.cliqueSet 3).ncard : ℝ) ≤ 1 / 10 ^ 20 * (n : ℝ) ^ 3)
    (hm : (1 / 2 - 2 * (97 / 10 ^ 7)) * (n : ℝ) ^ 2 ≤ (adjP G).card) : ∃ A : Finset (Fin n),
      (((adjP G).filter fun p => (p.1 ∈ A ↔ p.2 ∈ A)).card : ℝ) ≤ 2 * (7 / 10 ^ 8) * (n : ℝ) ^ 2 ∧
      62 / 125 * (n : ℝ) ≤ A.card ∧ 62 / 125 * (n : ℝ) ≤ Aᶜ.card := by
  obtain ⟨A, y, δ, r, hi, y0, y1, δ0, δ2, r0, h1, h2, h3, s1, s2⟩ := inside_gen (e1 := 1 / 10 ^ 10) (e2 := 1 / 10 ^ 10) (x := 97 / 10 ^ 7)
    (by norm_num) (by norm_num) (by norm_num) hn G (hq.trans (le_of_eq (by ring))) hm
  have t1 := in_step (x := 97 / 10 ^ 7) (e1 := 1 / 10 ^ 10) (e2 := 1 / 10 ^ 10) (c := 31 / 10 ^ 4) (Y := 98 / 10 ^ 7) (d := 442 / 10 ^ 5) (R := 32 / 10 ^ 4) (Y' := 18 / 10 ^ 8)
     (by norm_num) (by norm_num) δ0 δ2 r0 y0 h1 h2 h3 (by norm_num) (by norm_num)
    (by norm_num) (y1.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := in_step (x := 97 / 10 ^ 7) (e1 := 1 / 10 ^ 10) (e2 := 1 / 10 ^ 10) (c := 31 / 10 ^ 4) (Y := 18 / 10 ^ 8) (d := 3145 / 10 ^ 6) (R := 6 / 10 ^ 5) (Y' := 7 / 10 ^ 8)
     (by norm_num) (by norm_num) δ0 δ2 r0 y0 h1 h2 h3 (by norm_num) (by norm_num)
    (by norm_num) t1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d1 : δ ≤ 32 / 10 ^ 4 := le_of_sq_le_sq (by rw [δ2]; norm_num; linarith) (by norm_num)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [inn_card, hi]; nlinarith [sq_nonneg (n : ℝ)]
  · nlinarith
  · nlinarith

end
end QGCR
#print axioms QGCR.inside
#print axioms QGCR.inside_small
