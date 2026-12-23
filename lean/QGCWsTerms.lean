import QGCWsNum

/-! # Step S2: all terms with small exposed sets

`block_num`: the terms with given `(X, Y, D)`, summed over the level maps. `small_terms`: the sum over `(X, Y, D)`. -/

namespace QGCW
open Finset Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem side_max (t : Fin n → ℤ) (Th : Finset (Fin n)) (i : ℤ) :
    (side t Th i).card ≤ max (side t Th 0).card (side t Th 1).card := by
  have key : ∀ j, (i - j) % 2 = 0 → side t Th i = side t Th j := fun j hj => filter_congr fun v _ => by
    rw [Int.odd_iff, Int.odd_iff]; omega
  rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h
  · rw [key 0 (by omega)]; exact le_max_left _ _
  · rw [key 1 (by omega)]; exact le_max_right _ _

theorem side_two (t : Fin n → ℤ) (Th : Finset (Fin n)) : Th.card ≤ 2 * max (side t Th 0).card (side t Th 1).card := by
  have h : Th ⊆ side t Th 0 ∪ side t Th 1 := fun v hv => by
    simp only [side, mem_union, mem_filter, Int.odd_iff]
    rcases (show (t v - 0) % 2 = 1 ∨ (t v - 1) % 2 = 1 by omega) with h | h
    exacts [Or.inl ⟨hv, h⟩, Or.inr ⟨hv, h⟩]
  have h1 := (card_le_card h).trans (card_union_le _ _)
  have h2 := le_max_left (side t Th 0).card (side t Th 1).card
  have h3 := le_max_right (side t Th 0).card (side t Th 1).card
  omega

theorem adm_count {V : Type*} [Fintype V] [DecidableEq V] {d k0 : ℕ} {X D Y Th : Finset V} {t : V → ℤ}
    (hTh : Thᶜ = X ∪ (Y ∪ D)) : ((univ.filter fun H => Adm d k0 X D Y t H).card : ℝ) ≤
      2 ^ (Es t Th).card * 2 ^ (2 * Thᶜ.card * Fintype.card V) := by
  have hThX : ∀ {v}, v ∈ Th → v ∉ X := fun {v} hv hx => by
    have : v ∈ Thᶜ := by rw [hTh]; exact mem_union_left _ hx
    exact mem_compl.1 this hv
  have hmap : ∀ H ∈ univ.filter (fun H => Adm d k0 X D Y t H), inn H Th ∈ (Es t Th).powerset := fun H hH =>
    mem_powerset.2 fun ⟨a, b⟩ e => by
      obtain ⟨e1, e2, e3⟩ := mem_inn.1 e
      exact mem_Es.2 ⟨⟨e2, e3⟩, (mem_filter.1 hH).2.std a b e1 (hThX e2) (hThX e3)⟩
  have h2 : (univ.filter fun H => Adm d k0 X D Y t H).card =
      ∑ S ∈ (Es t Th).powerset, ((univ.filter fun H => Adm d k0 X D Y t H).filter fun H => inn H Th = S).card :=
    card_eq_sum_card_fiberwise hmap
  have h3 : (univ.filter fun H => Adm d k0 X D Y t H).card ≤ ∑ _S ∈ (Es t Th).powerset, 2 ^ (2 * Thᶜ.card * Fintype.card V) := by
    rw [h2]
    exact sum_le_sum fun S _ => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (trivial_count Th S)
  rw [sum_const, card_powerset, smul_eq_mul] at h3
  exact_mod_cast h3

theorem Lev_cardR (O : Finset (Fin n)) : ((Lev O).card : ℝ) ≤ 4 ^ n := by
  have h : (Lev O).card ≤ 4 ^ n := (card_le_card (t := Fintype.piFinset fun _ : Fin n => Icc (0 : ℤ) 3)
    fun _ ht => Fintype.mem_piFinset.2 fun v => mem_Icc.2 ((mem_Lev.1 ht).1 v)).trans (le_of_eq (by simp [Fintype.card_piFinset]))
  exact_mod_cast h

/-- The terms with given exposed sets, summed over the level maps. -/
theorem block_num : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 10 ^ 6 → ∀ (k0 : ℕ) (X D Y : Finset (Fin n)),
    1 ≤ (X ∪ (Y ∪ D)).card → ((X ∪ (Y ∪ D)).card : ℝ) ≤ 1 / 10 ^ 15 * n → Y.card ≤ 8 * X.card →
    ∑ t ∈ Lev Xᶜ, ∑ J ∈ Js (n / 100) k0 X Y t, ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ ≤
      (4 * btS ^ n) ^ (X ∪ (Y ∪ D)).card * (57 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4))) := by
  filter_upwards [num_bal, num_unbal, num_sig, eventually_ge_atTop (10 ^ 10)] with n h1 h2 h3 hn z hz k0 X D Y hk1 hk hY
  have hn' : (10 : ℝ) ^ 10 ≤ n := by exact_mod_cast hn
  obtain ⟨Th, hTh⟩ : ∃ Th, Th = (X ∪ (Y ∪ D))ᶜ := ⟨_, rfl⟩
  have hThc : Thᶜ = X ∪ (Y ∪ D) := by rw [hTh, compl_compl]
  obtain ⟨k, hkd⟩ : ∃ k, k = Thᶜ.card := ⟨_, rfl⟩
  rw [← hThc, ← hkd] at hk1 hk ⊢
  have hcard : Th.card + k = n := by
    have h := card_le_univ Th
    rw [hkd, card_compl]; rw [Fintype.card_fin] at h ⊢; omega
  have hXk : X.card ≤ k := by rw [hkd, hThc]; exact card_le_card subset_union_left
  have ha : k ≤ 9 * (X ∪ D).card := by
    have e1 : k ≤ (X ∪ D).card + Y.card := by
      rw [hkd, hThc]
      refine (card_le_card fun v => ?_).trans (card_union_le _ _)
      simp only [mem_union]; tauto
    have e2 : X.card ≤ (X ∪ D).card := card_le_card subset_union_left
    omega
  have hqr := q_range (z := z) (hz.trans (by norm_num))
  have hq2 : 2 ≤ ‖1 + z‖ + 1 / 10 ^ 6 := by
    have e : ‖(2 : ℂ)‖ = 2 := by simp
    have : ‖(2 : ℂ)‖ ≤ ‖1 + z‖ + ‖z - 1‖ := by
      calc ‖(2 : ℂ)‖ = ‖(1 + z) - (z - 1)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    rw [e] at this; linarith
  have hzn : ‖z‖ ≤ 1 + 1 / 10 ^ 6 := by
    have : ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := by
      calc ‖z‖ = ‖(z - 1) + 1‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    rw [norm_one] at this; linarith
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hqd] at hqr hq2 ⊢
  have hq1 : 1 ≤ q := by linarith [hqr.1]
  have hq0 : 0 < q := by linarith
  have hωq : 2 ≤ (1 + 1 / 10 ^ 6) * q := by linarith [hqr.1]
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈(1 / 10 ^ 7 : ℝ) * n⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 / 10 ^ 7 * (n : ℝ) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 1 / 10 ^ 7 * n + 1 := by rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hb : 0 < btS ^ (n * k) := pow_pos btS_pos _
  have key : ∀ t ∈ Lev Xᶜ, ∑ J ∈ Js (n / 100) k0 X Y t, ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ ≤
      btS ^ (n * k) * q ^ ((Es t Th).card + max (side t Th 0).card (side t Th 1).card * k) +
        q ^ (n ^ 2 / 4) * btS ^ (n * k) * (1 / 4) ^ n := by
    intro t ht
    have hr := (mem_Lev.1 ht).1
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = max (side t Th 0).card (side t Th 1).card := ⟨_, rfl⟩
    rw [← hμ]
    have p1 : 0 ≤ btS ^ (n * k) * q ^ ((Es t Th).card + μ * k) := by positivity
    have p2 : 0 ≤ q ^ (n ^ 2 / 4) * btS ^ (n * k) * (1 / 4) ^ n := by positivity
    by_cases hB : Bal t Th m
    · have hd : Thᶜ.card + 10 * m ≤ n / 100 := by
        have : ((k + 10 * m : ℕ) : ℝ) ≤ ((n / 100 : ℕ) : ℝ) := by push_cast; linarith [(d_real n).1]
        rw [← hkd]; exact_mod_cast this
      have hμ2 : Th.card ≤ 2 * μ := by rw [hμ]; exact side_two t Th
      have hμn : μ ≤ n := by
        have e : ∀ i, (side t Th i).card ≤ n := fun i => (card_le_univ _).trans (by rw [Fintype.card_fin])
        rw [hμ]; exact max_le (e 0) (e 1)
      obtain ⟨s1, s2⟩ := h3 k Th.card μ m hcard hk hμ2 hm2
      have g := block_nine (d := n / 100) (k0 := k0) (m := m) (μ := μ) hThc hB hd
        (fun i => by rw [hμ]; exact side_max t Th i) (x := 1 / 10 ^ 7) (by norm_num) (by norm_num) s1
        (by rw [← hkd]; exact s2) (z := z) (Λ := 1 + 1 / 10 ^ 6) (ω := 1 + 1 / 10 ^ 6) (by norm_num) hzn
        (by rw [← hqd]; exact hq1) (by norm_num) (by rw [← hqd]; exact hωq) (4 * k * n)
      have e1 : Th.card = n - k := by omega
      rw [← hkd, ← hqd, Fintype.card_fin, e1] at g
      have g2 := h1 k X.card (X ∪ D).card μ m q hk1 hk hXk ha hμn hm1 hq1 hωq
      have g3 := mul_le_mul_of_nonneg_left g2 (pow_nonneg hq0.le (Es t Th).card)
      rw [mul_left_comm] at g
      have g4 : q ^ (Es t Th).card * (q ^ (μ * k) * btS ^ (n * k)) = btS ^ (n * k) * q ^ ((Es t Th).card + μ * k) := by
        rw [pow_add]; ring
      rw [g4] at g3
      linarith [g.trans g3]
    · have hE : (Es t Th).card + m * m ≤ n ^ 2 / 4 := by
        have hT : Th.card ≤ n := by omega
        rcases unbal (fun v _ => hr v) hB with h | h
        · exact h.trans (Nat.div_le_div_right (Nat.pow_le_pow_left hT 2))
        · have hm3 : m * 10 ^ 6 ≤ n := by
            have : ((m * 10 ^ 6 : ℕ) : ℝ) ≤ n := by push_cast; linarith
            exact_mod_cast this
          have a1 := Nat.mul_le_mul_right n hm3
          have a2 : m * m ≤ m * n := Nat.mul_le_mul_left m (by omega)
          have a3 : m * Th.card ≤ m * n := Nat.mul_le_mul_left m hT
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          nlinarith
      have g := block (d := n / 100) (k0 := k0) (t := t) hThc (z := z) (Λ := 1 + 1 / 10 ^ 6) (ω := 1 + 1 / 10 ^ 6) (by norm_num) hzn
        (by rw [← hqd]; exact hq1) (by norm_num) (by rw [← hqd]; exact hωq) (4 * k * n)
      have hA := adm_count (d := n / 100) (k0 := k0) (t := t) hThc
      have g2 := h2 k X.card m (Es t Th).card q hk1 hk hXk hm1 hE hq1 hωq
      rw [← hkd, ← hqd, Fintype.card_fin] at g
      rw [← hkd, Fintype.card_fin] at hA
      refine (g.trans (le_trans ?_ g2)).trans (by linarith)
      refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA ?_) le_rfl) ?_ <;> positivity
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have s1 := lev_sum X Th hcard hqr.1 hqr.2
  have s2 := Lev_cardR (n := n) Xᶜ
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q ^ (n ^ 2 / 4) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  rw [← hQ] at s1 ⊢
  have c1 : (2 : ℝ) ^ (n - k) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have c2 : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
  have c3 : (1 : ℝ) ≤ 4 ^ k * (2 ^ n * 2 ^ (n - n / 2)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
  calc _ ≤ btS ^ (n * k) * (4 ^ k * (56 * 2 ^ (n - k) * (2 ^ (n - n / 2) * Q))) +
        4 ^ n * (Q * btS ^ (n * k) * (1 / 4) ^ n) :=
        add_le_add (mul_le_mul_of_nonneg_left s1 hb.le) (mul_le_mul_of_nonneg_right s2 (by positivity))
    _ ≤ btS ^ (n * k) * (4 ^ k * (56 * 2 ^ n * (2 ^ (n - n / 2) * Q))) +
        (btS ^ (n * k) * Q) * (4 ^ k * (2 ^ n * 2 ^ (n - n / 2))) := by
        refine add_le_add ?_ ?_
        · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) hb.le
          linarith
        · calc _ = (btS ^ (n * k) * Q) * (4 ^ n * (1 / 4) ^ n) := by ring
            _ = (btS ^ (n * k) * Q) * 1 := by rw [c2]
            _ ≤ _ := mul_le_mul_of_nonneg_left c3 (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-! ## The sum over the exposed sets -/

theorem triple_sum {α : Type*} (s : Finset α) (a b c : α → ℝ) :
    ∑ X ∈ s, ∑ Y ∈ s, ∑ D ∈ s, a X * b Y * c D = (∑ X ∈ s, a X) * (∑ Y ∈ s, b Y) * (∑ D ∈ s, c D) := by
  simp only [← mul_sum, ← sum_mul]

/-- **S2. All terms with small exposed sets.** -/
theorem small_terms : ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 10 ^ 6 → ∀ k0 : ℕ,
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => (X.card : ℝ) ≤ 1 / (2 * 10 ^ 17) * n), ∑ t ∈ Lev Xᶜ,
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Yp (n / 100) k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n),
          ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ ≤ (2 : ℝ) ^ (-((n : ℝ) / 5000)) * ‖T n z‖ := by
  filter_upwards [block_num, num_end] with n h1 h2 z hz k0
  have h1 := h1 z hz k0
  have h2 := h2 ‖1 + z‖ (norm_nonneg _)
  have hT := T_lower (n := n) (hz.trans (by norm_num : (1 / 10 ^ 6 : ℝ) ≤ 1 / 100))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 4 * btS ^ n := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 57 * 2 ^ n * (2 ^ (n - n / 2) * ‖1 + z‖ ^ (n ^ 2 / 4)) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; have := btS_pos; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  simp only [← hρ, ← hB] at h1 h2
  refine le_trans ?_ (h2.trans (mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg (by norm_num) _)))
  obtain ⟨e, he⟩ : ∃ e : Finset (Fin n) → ℝ, e = fun X => if X = ∅ then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ, g = fun X Y D =>
    ρ ^ X.card * ρ ^ Y.card * ρ ^ D.card - e X * e Y * e D := ⟨_, rfl⟩
  have hg0 : ∀ X Y D, 0 ≤ g X Y D := by
    intro X Y D
    have p : 0 ≤ ρ ^ X.card * ρ ^ Y.card * ρ ^ D.card := by positivity
    rw [hg, he]
    by_cases a1 : X = ∅ <;> by_cases a2 : Y = ∅ <;> by_cases a3 : D = ∅ <;>
      simp only [a1, a2, a3, if_true, if_false, mul_one, mul_zero, zero_mul, sub_zero, card_empty, pow_zero, sub_self, le_refl] <;>
      positivity
  have hgs : ∑ X, ∑ Y, ∑ D, g X Y D = ((1 + ρ) ^ n) ^ 3 - 1 := by
    have a1 : ∑ X : Finset (Fin n), ρ ^ X.card = (1 + ρ) ^ n := by
      have := sum_pow_card (univ : Finset (Fin n)) ρ
      rwa [powerset_univ, card_univ, Fintype.card_fin] at this
    have a2 : ∑ X : Finset (Fin n), e X = 1 := by rw [he]; simp
    rw [hg]
    simp only [sum_sub_distrib]
    rw [triple_sum, triple_sum, a1, a2]; ring
  rw [← hgs, sum_mul]
  refine (sum_le_sum (g := fun X => (∑ Y, ∑ D, g X Y D) * B) fun X hX => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun X _ _ =>
      mul_nonneg (sum_nonneg fun Y _ => sum_nonneg fun D _ => hg0 X Y D) hB0)
  have hXc := (mem_filter.1 hX).2
  obtain ⟨Ys, hYs⟩ : ∃ Ys, Ys = univ.filter fun Y : Finset (Fin n) => Y ⊆ Xᶜ ∧ Y.card ≤ 8 * X.card := ⟨_, rfl⟩
  obtain ⟨Ds, hDs⟩ : ∃ Ds : Finset (Fin n) → Finset (Finset (Fin n)), Ds = fun Y => (Xᶜ \ Y).powerset.filter
    (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n) := ⟨_, rfl⟩
  have step : ∀ t : Fin n → ℤ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
      ∑ D ∈ (Xᶜ \ Yp (n / 100) k0 X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n),
          ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ =
      ∑ Y ∈ Ys, ∑ D ∈ Ds Y, ∑ J ∈ Js (n / 100) k0 X Y t, ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ := by
    intro t
    rw [← sum_fiberwise_of_maps_to (t := Ys) (g := fun J => Yp (n / 100) k0 X t J) (fun J _ => by
      rw [hYs]; exact mem_filter.2 ⟨mem_univ _, Yp_sub _ _ _ _ _, Yp_card _ _ _ _ _⟩)]
    refine sum_congr rfl fun Y _ => ?_
    have a1 : ∑ J ∈ (univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J)).filter
        (fun J => Yp (n / 100) k0 X t J = Y), ∑ D ∈ (Xᶜ \ Yp (n / 100) k0 X t J).powerset.filter
          (fun D => ¬ (X = ∅ ∧ D = ∅) ∧ (D.card : ℝ) ≤ 1 / (2 * 10 ^ 15) * n),
          ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ =
        ∑ J ∈ (univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J)).filter
        (fun J => Yp (n / 100) k0 X t J = Y), ∑ D ∈ Ds Y, ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ :=
      sum_congr rfl fun J hJ => by rw [hDs, (mem_filter.1 hJ).2]
    have a2 : ∑ J ∈ Js (n / 100) k0 X Y t, ∑ D ∈ Ds Y, ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ =
        ∑ J ∈ (univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J)).filter
        (fun J => Yp (n / 100) k0 X t J = Y), ∑ D ∈ Ds Y, ‖term (n / 100) k0 (Yp (n / 100) k0) z X t J D‖ := by
      refine sum_subset (fun J hJ => ?_) fun J hJ hn => ?_
      · obtain ⟨b1, -, b2⟩ := (mem_filter.1 hJ).2
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, b1⟩, b2⟩
      · obtain ⟨b1, b2⟩ := mem_filter.1 hJ
        have b3 : psiJ (n / 100) k0 X t J = 0 := by
          by_contra hc; exact hn (mem_filter.2 ⟨mem_univ _, (mem_filter.1 b1).2, hc, b2⟩)
        exact sum_eq_zero fun D _ => by unfold term; rw [b3]; simp
    exact a1.trans (a2.symm.trans sum_comm)
  rw [sum_congr rfl fun t _ => step t, sum_comm]
  have ext1 : ∑ Y ∈ Ys, ∑ D ∈ Ds Y, g X Y D ≤ ∑ Y, ∑ D, g X Y D :=
    (sum_le_sum fun Y _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun D _ _ => hg0 X Y D).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Y _ _ => sum_nonneg fun D _ => hg0 X Y D)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ext1 hB0)
  rw [sum_mul]
  refine sum_le_sum fun Y hY => ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun D hD => ?_
  rw [hYs] at hY; rw [hDs] at hD
  obtain ⟨b1, b2⟩ := (mem_filter.1 hY).2
  obtain ⟨c1, c2, c3⟩ := mem_filter.1 hD
  have c1 := mem_powerset.1 c1
  have d1 : Disjoint Y D := disjoint_left.2 fun v v1 v2 => (mem_sdiff.1 (c1 v2)).2 v1
  have d2 : Disjoint X (Y ∪ D) := disjoint_left.2 fun v v1 v2 => by
    rcases mem_union.1 v2 with v2 | v2
    · exact mem_compl.1 (b1 v2) v1
    · exact mem_compl.1 (mem_sdiff.1 (c1 v2)).1 v1
  have hU : (X ∪ (Y ∪ D)).card = X.card + (Y.card + D.card) := by
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1]
  have hU1 : 1 ≤ (X ∪ (Y ∪ D)).card := by
    rw [hU]; by_contra hc
    exact c2 ⟨card_eq_zero.1 (by omega), card_eq_zero.1 (by omega)⟩
  have hU2 : ((X ∪ (Y ∪ D)).card : ℝ) ≤ 1 / 10 ^ 15 * n := by
    have b2' : (Y.card : ℝ) ≤ 8 * X.card := by exact_mod_cast b2
    have hn0 : (0 : ℝ) ≤ n := by positivity
    rw [hU]; push_cast; linarith
  refine (h1 X D Y hU1 hU2 b2).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_) hB0)
  have h0 : e X * e Y * e D = 0 := by
    rw [he]
    by_cases a1 : X = ∅
    · have a3 : D ≠ ∅ := fun h => c2 ⟨a1, h⟩
      simp [a3]
    · simp [a1]
  rw [hg]
  simp only [h0, sub_zero]
  rw [hU, pow_add, pow_add]; ring

end
end QGCW
#print axioms QGCW.block_num
#print axioms QGCW.small_terms
