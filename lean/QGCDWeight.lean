import QGCDNine

/-! # Range |b| <= 1/100, step 7h: the weights of Lemma 8

Terms with given `(X, t, D, Y)` for `‖z‖ = 1`: the modulus of every complete cube is taken first; only then the cube is split
into the diagrams without and with holes. -/

namespace QGCD
open Finset QGCW
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The `J` that occur with partner set `Y`. -/
def JsD (d k0 : ℕ) (X Y : Finset (Fin n)) (t : Fin n → ℤ) : Finset (Finset (Fin n × Fin n)) :=
  univ.filter fun J => (IsDiag J ∧ touch J X = J) ∧ psiJ d k0 X t J ≠ 0 ∧ Yq d k0 X t J = Y

theorem Fr_sub {J : Finset (Fin n × Fin n)} {s : Fin n → ℤ} {W : Finset (Fin n)} : Fr J s W ⊆ Es s W := fun ⟨_, _⟩ e => (mem_Fr.1 e).1

theorem glueD {d k0 : ℕ} {X D Y : Finset (Fin n)} {t : Fin n → ℤ} {J S1 S2 : Finset (Fin n × Fin n)} (hJ : J ∈ JsD d k0 X Y t)
    (h1 : S1 ∈ Ss d X D Y t J) (h2 : S2 ⊆ Fm X D Y t J) : AdmD d k0 X D Y t (J ∪ (S1 ∪ S2)) ∧
      touch (J ∪ (S1 ∪ S2)) X = J ∧ touch ((J ∪ (S1 ∪ S2)) \ J) (Y ∪ D) = S1 ∧ Disjoint S1 S2 ∧ Disjoint J (S1 ∪ S2) := by
  obtain ⟨⟨hJD, hJX⟩, h0, hY⟩ := (mem_filter.1 hJ).2
  obtain ⟨h3, h4⟩ := mem_filter.1 h1
  have h3 := mem_powerset.1 h3
  have hF : S1 ∪ S2 ⊆ Fr J t Xᶜ := union_subset (h3.trans (touch_sub _ _)) (h2.trans sdiff_subset)
  have hE : S1 ∪ S2 ⊆ Es t Xᶜ := hF.trans Fr_sub
  have hT : ∀ u v, (u, v) ∈ J → u ∈ Xᶜ → v ∉ Xᶜ := fun u v e hu hv => by
    rw [← hJX, mem_touch] at e; rw [mem_compl] at hu hv; tauto
  have hN := psiJ_noConf hJX h0
  have hX : touch (J ∪ (S1 ∪ S2)) X = J := by have := touch_union hT hE; rwa [compl_compl] at this
  have hd : Disjoint J (S1 ∪ S2) := disjoint_left.2 fun ⟨a, b⟩ g1 g2 => by
    have := (mem_Es.1 (hE g2)).1; exact hT a b g1 this.1 this.2
  have hS : touch (S1 ∪ S2) (Y ∪ D) = S1 := by
    ext ⟨a, b⟩
    rw [mem_touch, mem_union]
    constructor
    · rintro ⟨g | g, g'⟩
      · exact g
      · exact absurd (mem_touch.2 ⟨(mem_sdiff.1 (h2 g)).1, g'⟩) (mem_sdiff.1 (h2 g)).2
    · exact fun g => ⟨Or.inl g, (mem_touch.1 (h3 g)).2⟩
  have hnb : ∀ u ∈ Y ∪ D, nb (J ∪ (S1 ∪ S2)) u = nb (J ∪ S1) u := fun u hu => by rw [nb_union_touch hu, hS]
  refine ⟨⟨(cube hJD hT hN hE).2 hF, fun u v e hu hv => ?_, by rwa [hX], by rwa [hX], fun u hu => ?_, fun u hu => ?_⟩, hX, ?_, ?_, hd⟩
  · rcases mem_union.1 e with e | e
    · exact absurd (mem_compl.2 hv) (hT u v e (mem_compl.2 hu))
    · exact (mem_Es.1 (hE e)).2
  · rw [hnb u (mem_union_right _ hu)]; exact h4.1 u hu
  · rw [hnb u (mem_union_left _ hu)]; exact h4.2 u hu
  · rw [union_sdiff_cancel_left hd, hS]
  · exact disjoint_left.2 fun e g1 g2 => (mem_sdiff.1 (h2 g2)).2 (h3 g1)

theorem glue_inj {d k0 : ℕ} {X D Y : Finset (Fin n)} {t : Fin n → ℤ} {J S1 S2 J' S1' S2' : Finset (Fin n × Fin n)}
    (hJ : J ∈ JsD d k0 X Y t) (h1 : S1 ∈ Ss d X D Y t J) (h2 : S2 ⊆ Fm X D Y t J) (hJ' : J' ∈ JsD d k0 X Y t)
    (h1' : S1' ∈ Ss d X D Y t J') (h2' : S2' ⊆ Fm X D Y t J') (e : J ∪ (S1 ∪ S2) = J' ∪ (S1' ∪ S2')) :
    J = J' ∧ S1 = S1' ∧ S2 = S2' := by
  obtain ⟨-, a1, a2, a3, a4⟩ := glueD hJ h1 h2
  obtain ⟨-, b1, b2, b3, b4⟩ := glueD hJ' h1' h2'
  have c1 : J = J' := by rw [← a1, ← b1, e]
  subst c1
  have c2 : S1 = S1' := by rw [← a2, ← b2, e]
  subst c2
  have c3 : S1 ∪ S2 = S1 ∪ S2' := by rw [← union_sdiff_cancel_left a4, ← union_sdiff_cancel_left b4, e]
  exact ⟨rfl, rfl, by rw [← union_sdiff_cancel_left a3, ← union_sdiff_cancel_left b3, c3]⟩

/-- The points with property `P` of the cubes over the exposed parts are different admissible diagrams. -/
theorem cubes_sub (d k0 : ℕ) (X D Y : Finset (Fin n)) (t : Fin n → ℤ) (P : Finset (Fin n × Fin n) → Prop)
    [DecidablePred P] :
    ∑ J ∈ JsD d k0 X Y t, ∑ S1 ∈ Ss d X D Y t J, (((Fm X D Y t J).powerset.filter fun S2 => P (J ∪ (S1 ∪ S2))).card : ℝ) ≤
      ((univ.filter fun H => AdmD d k0 X D Y t H ∧ P H).card : ℝ) := by
  have h1 : ((JsD d k0 X Y t).sigma fun J => (Ss d X D Y t J).sigma fun S1 =>
      (Fm X D Y t J).powerset.filter fun S2 => P (J ∪ (S1 ∪ S2))).card ≤ (univ.filter fun H => AdmD d k0 X D Y t H ∧ P H).card := by
    refine card_le_card_of_injOn (fun p => p.1 ∪ (p.2.1 ∪ p.2.2)) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_sigma.1 g2
      obtain ⟨g5, g6⟩ := mem_filter.1 g4
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (glueD g1 g3 (mem_powerset.1 g5)).1, g6⟩)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g3, g4⟩ := mem_sigma.1 g2
      obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hp')
      obtain ⟨g3', g4'⟩ := mem_sigma.1 g2'
      obtain ⟨J, S1, S2⟩ := p
      obtain ⟨J', S1', S2'⟩ := p'
      obtain ⟨rfl, rfl, rfl⟩ := glue_inj g1 g3 (mem_powerset.1 (mem_filter.1 g4).1) g1' g3' (mem_powerset.1 (mem_filter.1 g4').1) e
      rfl
  simp only [card_sigma] at h1
  exact_mod_cast h1

theorem exposed_countD {d k0 : ℕ} {X D Y Th : Finset (Fin n)} {t : Fin n → ℤ} (hTh : Thᶜ = X ∪ (Y ∪ D)) :
    ∑ J ∈ JsD d k0 X Y t, ∑ _S ∈ Ss d X D Y t J, (1 : ℝ) ≤ 2 ^ (2 * Thᶜ.card * n) := by
  have h1 : ((JsD d k0 X Y t).sigma fun J => Ss d X D Y t J).card ≤ (touch univ Thᶜ).powerset.card := by
    refine card_le_card_of_injOn (fun p => p.1 ∪ p.2) (fun p hp => ?_) (fun p hp p' hp' e => ?_)
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      refine mem_coe.2 (mem_powerset.2 fun ⟨a, b⟩ e => mem_touch.2 ⟨mem_univ _, ?_⟩)
      rw [hTh]; simp only [mem_union]
      rcases mem_union.1 e with e | e
      · have hJX := (mem_filter.1 g1).2.1.2
        rw [← hJX, mem_touch] at e; tauto
      · have := (mem_touch.1 (mem_powerset.1 (mem_filter.1 g2).1 e)).2
        simp only [mem_union] at this; tauto
    · obtain ⟨g1, g2⟩ := mem_sigma.1 (mem_coe.1 hp)
      obtain ⟨g1', g2'⟩ := mem_sigma.1 (mem_coe.1 hp')
      obtain ⟨J, S⟩ := p
      obtain ⟨J', S'⟩ := p'
      obtain ⟨rfl, rfl, -⟩ := glue_inj g1 g2 (empty_subset _) g1' g2' (empty_subset _) (by
        rw [union_empty, union_empty]; exact e)
      rfl
  rw [card_sigma, card_powerset] at h1
  have h2 := h1.trans (Nat.pow_le_pow_right (by norm_num) (card_touch_le univ Thᶜ))
  rw [Fintype.card_fin] at h2
  refine le_trans (le_of_eq ?_) (show ((∑ J ∈ JsD d k0 X Y t, (Ss d X D Y t J).card : ℕ) : ℝ) ≤ _ by exact_mod_cast h2)
  push_cast
  exact sum_congr rfl fun J _ => by rw [sum_const, nsmul_eq_mul, mul_one]

/-- One weight, one cube: `a` points without holes, `b` points with holes. -/
theorem weight_split {q a b : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) {f E : ℕ} (hf : f ≤ E) (N : ℕ)
    (hab : a + b = 2 ^ f) : q ^ f ≤ (q / 2) ^ E * (2 / q) ^ N * a + b + q ^ E * (1 / q) ^ N := by
  have hq0 : 0 < q := by linarith
  have e0 : q ^ f = (q / 2) ^ f * (a + b) := by rw [hab, ← mul_pow]; congr 1; ring
  have p1 : (0 : ℝ) ≤ q ^ E * (1 / q) ^ N := by positivity
  have p2 : (0 : ℝ) ≤ (q / 2) ^ E * (2 / q) ^ N * a := by positivity
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hf
  rcases le_total g N with h | h
  · have h1 : (q / 2) ^ f ≤ (q / 2) ^ (f + g) * (2 / q) ^ N := by
      have h2 : (q / 2) ^ g * (2 / q) ^ g = 1 := by
        rw [← mul_pow, show q / 2 * (2 / q) = 1 by field_simp, one_pow]
      have h3 : (2 / q) ^ g ≤ (2 / q) ^ N := pow_le_pow_right₀ (by rw [le_div_iff₀ hq0]; linarith) h
      calc (q / 2) ^ f = (q / 2) ^ f * ((q / 2) ^ g * (2 / q) ^ g) := by rw [h2, mul_one]
        _ ≤ (q / 2) ^ f * ((q / 2) ^ g * (2 / q) ^ N) := by gcongr
        _ = _ := by rw [pow_add]; ring
    have h4 : (q / 2) ^ f ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h5 := mul_le_mul_of_nonneg_right h1 ha
    have h6 := mul_le_mul_of_nonneg_right h4 hb
    rw [e0, mul_add]; linarith
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : q ^ f ≤ q ^ (f + (N + r)) * (1 / q) ^ N := by
      have h2 : q ^ (f + (N + r)) * (1 / q) ^ N = q ^ (f + r) * (q * (1 / q)) ^ N := by
        rw [mul_pow, pow_add, pow_add, pow_add]; ring
      rw [h2, mul_one_div_cancel hq0.ne', one_pow, mul_one]
      exact pow_le_pow_right₀ hq (by omega)
    linarith

theorem term_normD {d k0 : ℕ} {X D Y : Finset (Fin n)} {t : Fin n → ℤ} {J : Finset (Fin n × Fin n)} (hJ : J ∈ JsD d k0 X Y t) {z : ℂ}
    (hz : ‖z‖ = 1) : ‖term d k0 (Yq d k0) z X t J D‖ ≤ 2 ^ X.card * ∑ _S ∈ Ss d X D Y t J, ‖1 + z‖ ^ (Fm X D Y t J).card := by
  obtain ⟨-, h0, hY⟩ := (mem_filter.1 hJ).2
  unfold term
  rw [hY, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, hz, one_pow, mul_one]
  have h1 : ‖(psiJ d k0 X t J : ℂ)‖ ≤ 2 ^ X.card := by
    rw [Complex.norm_intCast]; exact_mod_cast alt_abs _ _
  refine mul_le_mul h1 ((norm_sum_le _ _).trans (sum_le_sum fun S _ => ?_)) (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_pow, norm_pow, hz, one_pow, one_mul]; rfl

set_option maxHeartbeats 1000000 in
/-- **The terms of one block**: diagrams without holes with full weight, diagrams with holes by their number. -/
theorem blockD {d k0 : ℕ} {X D Y Th : Finset (Fin n)} {t : Fin n → ℤ} (hTh : Thᶜ = X ∪ (Y ∪ D)) {z : ℂ}
    (hz : ‖z‖ = 1) (hq : 1 ≤ ‖1 + z‖) (hq2 : ‖1 + z‖ ≤ 2) (N : ℕ) :
    ∑ J ∈ JsD d k0 X Y t, ‖term d k0 (Yq d k0) z X t J D‖ ≤ 2 ^ X.card *
      ((‖1 + z‖ / 2) ^ (Es t Th).card * (2 / ‖1 + z‖) ^ N * ((univ.filter fun H => AdmD d k0 X D Y t H ∧ NF H).card : ℝ) +
        ((diags n).filter fun H => ¬ NF H).card + ‖1 + z‖ ^ (Es t Th).card * (1 / ‖1 + z‖) ^ N * 2 ^ (2 * Thᶜ.card * n)) := by
  obtain ⟨q, hqd⟩ : ∃ q, q = ‖1 + z‖ := ⟨_, rfl⟩
  rw [← hqd] at hq hq2 ⊢
  have hq0 : 0 < q := by linarith
  refine (sum_le_sum fun J hJ => term_normD (z := z) hJ hz).trans ?_
  rw [← mul_sum, ← hqd]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∀ J ∈ JsD d k0 X Y t, ∑ _S ∈ Ss d X D Y t J, q ^ (Fm X D Y t J).card ≤
      (q / 2) ^ (Es t Th).card * (2 / q) ^ N * (∑ S1 ∈ Ss d X D Y t J, (((Fm X D Y t J).powerset.filter fun S2 => NF (J ∪ (S1 ∪ S2))).card : ℝ)) +
        (∑ S1 ∈ Ss d X D Y t J, (((Fm X D Y t J).powerset.filter fun S2 => ¬ NF (J ∪ (S1 ∪ S2))).card : ℝ)) +
        q ^ (Es t Th).card * (1 / q) ^ N * ∑ _S ∈ Ss d X D Y t J, (1 : ℝ) := by
    intro J _
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun S1 _ => ?_
    rw [mul_one]
    refine weight_split hq hq2 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (card_le_card (Fm_sub hTh)) N ?_
    have h := sum_filter_add_sum_filter_not (Fm X D Y t J).powerset (fun S2 => NF (J ∪ (S1 ∪ S2))) fun _ => (1 : ℝ)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (cubes_sub d k0 X D Y t NF) (by positivity))
    ((cubes_sub d k0 X D Y t fun H => ¬ NF H).trans (Nat.cast_le.2 (card_le_card fun H hH => ?_))))
    (mul_le_mul_of_nonneg_left (exposed_countD hTh) (by positivity))
  obtain ⟨-, g1, g2⟩ := mem_filter.1 hH
  exact mem_filter.2 ⟨mem_diags.2 g1.diag, g2⟩

end
end QGCD
#print axioms QGCD.blockD
