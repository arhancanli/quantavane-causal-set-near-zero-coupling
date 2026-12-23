import QGCDHole

/-! # Range |b| <= 1/100, step 4: densities (costs C2, C3) and good frames

One notion for all events: between `Y ⊆ A` and `O ⊆ Aᶜ` with `|Y| |O| >= c` there are more than `θ |Y| |O|` edges (`Dn`); for pairs
`{u, g u}` in `Y ∪ g Y` more than `θ |Y| |O|` common neighbours (`Dp`). `good_frame`: all but few diagrams have a frame `(σ, A)` with
all these properties. The counts are single generating functions (`markov`), no row by row argument. -/

namespace QGCD
open Finset Filter QGCF QGCW
open scoped Classical
noncomputable section

/-! ## Numbers -/

theorem le_two_rpow {x : ℝ} (hx : 0 ≤ x) {p q : ℕ} (hq : 0 < q) (h : x ^ q * 2 ^ p ≤ 1) : x ≤ (2 : ℝ) ^ (-((p : ℝ) / q)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : x ^ q ≤ ((2 : ℝ) ^ (-((p : ℝ) / q))) ^ q := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((p : ℝ) / q))), ← Real.rpow_mul two_pos.le,
      show -((p : ℝ) / q) * q = -(p : ℝ) by field_simp, Real.rpow_neg two_pos.le, Real.rpow_natCast, ← one_div,
      le_div_iff₀ (by positivity)]
    exact h
  exact le_of_pow_le_pow_left₀ hq.ne' (by positivity) h1

theorem root_le {x ρ : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) {q : ℕ} (hq : q ≠ 0) (h : x ≤ ρ ^ q) : x ^ (1 / (q : ℝ)) ≤ ρ := by
  have := Real.rpow_le_rpow hx h (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  rw [one_div] at this ⊢
  rwa [Real.pow_rpow_inv_natCast hρ hq] at this

/-- Few elements with a small value of `f`, from the generating function. -/
theorem markov {β : Type*} (F : Finset β) (f : β → ℕ) {N : ℕ} {θ y ρ g Ω K : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (hK : 0 ≤ K)
    (hs : ∑ R ∈ F, y ^ f R ≤ (2 : ℝ) ^ Ω * K ^ N) (hρ : y⁻¹ ^ θ ≤ ρ) (hg : ρ * K ≤ (2 : ℝ) ^ (-g)) :
    ((F.filter fun R => (f R : ℝ) ≤ θ * N).card : ℝ) ≤ (2 : ℝ) ^ (Ω - g * N) := by
  have hx : 1 ≤ y⁻¹ := (one_le_inv₀ hy).2 hy1
  have hρ0 : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ y⁻¹ ^ θ).trans hρ
  have h1 : ∀ R ∈ F.filter (fun R => (f R : ℝ) ≤ θ * N), (1 : ℝ) ≤ y ^ f R * ρ ^ N := by
    intro R hR
    have h2 : y⁻¹ ^ f R ≤ ρ ^ N := by
      calc y⁻¹ ^ f R = y⁻¹ ^ (f R : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ y⁻¹ ^ (θ * N) := Real.rpow_le_rpow_of_exponent_le hx (mem_filter.1 hR).2
        _ = (y⁻¹ ^ θ) ^ N := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ ≤ ρ ^ N := pow_le_pow_left₀ (by positivity) hρ N
    calc (1 : ℝ) = y ^ f R * y⁻¹ ^ f R := by rw [← mul_pow, mul_inv_cancel₀ hy.ne', one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ((F.filter fun R => (f R : ℝ) ≤ θ * N).card : ℝ) = ∑ _R ∈ F.filter (fun R => (f R : ℝ) ≤ θ * N), (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ R ∈ F.filter (fun R => (f R : ℝ) ≤ θ * N), y ^ f R * ρ ^ N := sum_le_sum h1
    _ ≤ ∑ R ∈ F, y ^ f R * ρ ^ N := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (∑ R ∈ F, y ^ f R) * ρ ^ N := (sum_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ Ω * K ^ N * ρ ^ N := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (2 : ℝ) ^ Ω * (ρ * K) ^ N := by rw [mul_pow]; ring
    _ ≤ (2 : ℝ) ^ Ω * ((2 : ℝ) ^ (-g)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg N) (by positivity)
    _ = _ := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-g)), ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; ring

/-- Generating function of `|S ∩ W|`. -/
theorem set_weight {α : Type*} [DecidableEq α] {Ω W : Finset α} (hW : W ⊆ Ω) (y : ℝ) :
    ∑ S ∈ Ω.powerset, y ^ (S ∩ W).card = (2 : ℝ) ^ (Ω.card : ℝ) * ((1 + y) / 2) ^ W.card := by
  have e : ∑ S ∈ Ω.powerset, y ^ (S ∩ W).card = ∏ i ∈ Ω, (1 + if i ∈ W then y else 1) := by
    rw [prod_one_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter]
  have e2 : ∏ i ∈ Ω, (1 + if i ∈ W then y else 1) = ∏ i ∈ Ω, if i ∈ W then 1 + y else 2 :=
    prod_congr rfl fun i _ => by split_ifs <;> norm_num
  have h3 := card_sdiff_add_card_eq_card hW
  rw [e, e2, prod_ite, prod_const, prod_const, filter_mem_eq_inter, inter_eq_right.2 hW, filter_notMem_eq_sdiff,
    Real.rpow_natCast, ← h3, pow_add, div_pow]
  field_simp

/-- Generating function of the number of pairs contained in a set, for disjoint pairs. -/
theorem pair_weight {ι α : Type*} [DecidableEq ι] [DecidableEq α] (a b : ι → α) (y : ℝ) (J : Finset ι) :
    ∀ C : Finset α, (∀ j ∈ J, a j ∈ C ∧ b j ∈ C ∧ a j ≠ b j) →
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ b j) →
    ∑ R ∈ C.powerset, y ^ (J.filter fun j => a j ∈ R ∧ b j ∈ R).card = (2 : ℝ) ^ C.card * ((3 + y) / 4) ^ J.card := by
  induction J using Finset.induction_on with
  | empty =>
    intro C _ _
    simp [card_powerset]
  | insert j J hj ih =>
    intro C h1 h2
    obtain ⟨ha, hb, hab⟩ := h1 j (mem_insert_self _ _)
    obtain ⟨P, hP⟩ : ∃ P : Finset α, P = {a j, b j} := ⟨_, rfl⟩
    have hPC : P ⊆ C := by rw [hP]; exact insert_subset ha (singleton_subset_iff.2 hb)
    have hPc : P.card = 2 := by rw [hP]; exact card_pair hab
    have hC : (C \ P).card + 2 = C.card := by
      have := card_sdiff_add_card_eq_card hPC; omega
    have hout : ∀ i ∈ J, a i ∉ P ∧ b i ∉ P := fun i hi => by
      have hij : j ≠ i := fun e => hj (e ▸ hi)
      obtain ⟨m1, m2, m3⟩ := h2 j (mem_insert_self _ _) i (mem_insert_of_mem hi) hij
      obtain ⟨l1, l2, l3⟩ := h2 i (mem_insert_of_mem hi) j (mem_insert_self _ _) hij.symm
      rw [hP]; simp only [mem_insert, mem_singleton, not_or]
      exact ⟨⟨l1, l2⟩, fun e => m2 e.symm, l3⟩
    have key := ih (C \ P) (fun i hi => by
        obtain ⟨k1, k2, k3⟩ := h1 i (mem_insert_of_mem hi)
        exact ⟨Finset.mem_sdiff.2 ⟨k1, (hout i hi).1⟩, Finset.mem_sdiff.2 ⟨k2, (hout i hi).2⟩, k3⟩)
      (fun i hi k hk => h2 i (mem_insert_of_mem hi) k (mem_insert_of_mem hk))
    have hsum : ∑ R ∈ C.powerset, y ^ ((insert j J).filter fun j => a j ∈ R ∧ b j ∈ R).card =
        ∑ q ∈ (C \ P).powerset ×ˢ P.powerset, y ^ (J.filter fun j => a j ∈ q.1 ∧ b j ∈ q.1).card * (if q.2 = P then y else 1) := by
      refine sum_nbij' (fun R => (R \ P, R ∩ P)) (fun q => q.1 ∪ q.2) (fun R hR => ?_) (fun q hq => ?_) (fun R _ => ?_)
        (fun q hq => ?_) fun R hR => ?_
      · exact mem_product.2 ⟨mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 hR) le_rfl), mem_powerset.2 inter_subset_right⟩
      · obtain ⟨q1, q2⟩ := mem_product.1 hq
        exact mem_powerset.2 (union_subset ((mem_powerset.1 q1).trans sdiff_subset) ((mem_powerset.1 q2).trans hPC))
      · exact sdiff_union_inter R P
      · obtain ⟨q1, q2⟩ := mem_product.1 hq
        have q1 := mem_powerset.1 q1; have q2 := mem_powerset.1 q2
        refine Prod.ext ?_ ?_
        · ext v
          simp only [Finset.mem_sdiff, mem_union]
          have k1 : v ∈ q.1 → v ∉ P := fun h => (Finset.mem_sdiff.1 (q1 h)).2
          have k2 : v ∈ q.2 → v ∈ P := fun h => q2 h
          tauto
        · ext v
          simp only [mem_inter, mem_union]
          have k1 : v ∈ q.1 → v ∉ P := fun h => (Finset.mem_sdiff.1 (q1 h)).2
          have k2 : v ∈ q.2 → v ∈ P := fun h => q2 h
          tauto
      · have e1 : (R ∩ P = P) ↔ (a j ∈ R ∧ b j ∈ R) := by
          rw [inter_eq_right, hP, insert_subset_iff, singleton_subset_iff]
        have e2 : (J.filter fun j => a j ∈ R \ P ∧ b j ∈ R \ P) = J.filter fun j => a j ∈ R ∧ b j ∈ R :=
          filter_congr fun i hi => by
            have := hout i hi
            simp only [Finset.mem_sdiff]; tauto
        dsimp only
        rw [e2, filter_insert]
        by_cases k : a j ∈ R ∧ b j ∈ R
        · rw [if_pos k, if_pos (e1.2 k), card_insert_of_notMem (fun h => hj (mem_filter.1 h).1), pow_succ]
        · rw [if_neg k, if_neg (fun h => k (e1.1 h)), mul_one]
    have hP4 : ∑ Q ∈ P.powerset, (if Q = P then y else 1) = 3 + y := by
      have : ∀ Q ∈ P.powerset, (if Q = P then y else 1) = 1 + if Q = P then y - 1 else 0 := fun Q _ => by
        split_ifs <;> ring
      rw [sum_congr rfl this, sum_add_distrib, sum_const, card_powerset, hPc, sum_ite_eq' P.powerset P,
        if_pos (mem_powerset_self P)]
      norm_num; ring
    rw [hsum, sum_product]
    simp_rw [← mul_sum, hP4]
    rw [← sum_mul, key, card_insert_of_notMem hj, ← hC, pow_add, pow_succ]
    ring

/-! ## Densities between the parts -/

section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

def Aj (H : Finset (V × V)) (u w : V) : Prop := (u, w) ∈ H ∨ (w, u) ∈ H
theorem Aj.symm {H : Finset (V × V)} {u w : V} (h : Aj H u w) : Aj H w u := Or.symm h
theorem Aj.mono {H H' : Finset (V × V)} (hs : H ⊆ H') {u w : V} (h : Aj H u w) : Aj H' u w := h.imp (fun k => hs k) fun k => hs k

/-- Number of edges between `Y` and `O`. -/
def eb (H : Finset (V × V)) (Y O : Finset V) : ℕ := ((Y ×ˢ O).filter fun e => Aj H e.1 e.2).card
/-- Number of common neighbours in `O` of the pairs `u`, `g u`, `u ∈ Y`. -/
def cb (H : Finset (V × V)) (g : V → V) (Y O : Finset V) : ℕ := ((Y ×ˢ O).filter fun e => Aj H e.1 e.2 ∧ Aj H (g e.1) e.2).card

def Dn (H : Finset (V × V)) (A : Finset V) (θ c : ℝ) : Prop :=
  ∀ Y ⊆ A, ∀ O ⊆ Aᶜ, c ≤ (Y.card : ℝ) * O.card → θ * ((Y.card : ℝ) * O.card) < eb H Y O
def Dp (H : Finset (V × V)) (A : Finset V) (θ c : ℝ) : Prop :=
  ∀ Y ⊆ A, ∀ O ⊆ Aᶜ, ∀ g : V → V, (∀ u ∈ Y, g u ∈ A ∧ g u ∉ Y) → Set.InjOn g (Y : Set V) →
    c ≤ (Y.card : ℝ) * O.card → θ * ((Y.card : ℝ) * O.card) < cb H g Y O

theorem eb_comm (H : Finset (V × V)) (Y O : Finset V) : eb H Y O = eb H O Y := by
  refine card_nbij' (fun e => (e.2, e.1)) (fun e => (e.2, e.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) <;>
  · intro e he
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 he)
    exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨(mem_product.1 h1).2, (mem_product.1 h1).1⟩, h2.symm⟩)

theorem Dn.compl {H : Finset (V × V)} {A : Finset V} {θ c : ℝ} (h : Dn H A θ c) : Dn H Aᶜ θ c := by
  intro Y hY O hO hc
  rw [compl_compl] at hO
  rw [eb_comm, mul_comm (Y.card : ℝ)]
  exact h O hO Y hY (by rwa [mul_comm])

theorem Dn.mono {H H' : Finset (V × V)} {A : Finset V} {θ c : ℝ} (h : Dn H A θ c) (hs : H ⊆ H') : Dn H' A θ c :=
  fun Y hY O hO hc => (h Y hY O hO hc).trans_le (Nat.cast_le.2 (card_le_card fun _ he =>
    mem_filter.2 ⟨(mem_filter.1 he).1, (mem_filter.1 he).2.mono hs⟩))
theorem Dp.mono {H H' : Finset (V × V)} {A : Finset V} {θ c : ℝ} (h : Dp H A θ c) (hs : H ⊆ H') : Dp H' A θ c :=
  fun Y hY O hO g h1 h2 hc => (h Y hY O hO g h1 h2 hc).trans_le (Nat.cast_le.2 (card_le_card fun _ he =>
    mem_filter.2 ⟨(mem_filter.1 he).1, (mem_filter.1 he).2.1.mono hs, (mem_filter.1 he).2.2.mono hs⟩))

/-- All properties of a good frame; `N` is the number of elements. -/
structure GF (H : Finset (V × V)) (A : Finset V) (N : ℝ) : Prop where
  hole : NoHole H A (1 / 10 ^ 5 * N ^ 2)
  quarter : Dn H A (1 / 4) (54 / 10 ^ 6 * N ^ 2)
  fiftieth : Dn H A (1 / 50) (12 / 10 ^ 6 * N ^ 2)
  pairs : Dp H A (1 / 100) (3 / 10 ^ 5 * N ^ 2)
  pairs' : Dp H Aᶜ (1 / 100) (3 / 10 ^ 5 * N ^ 2)

theorem GF.compl {H : Finset (V × V)} {A : Finset V} {N : ℝ} (h : GF H A N) : GF H Aᶜ N :=
  ⟨h.hole.compl, h.quarter.compl, h.fiftieth.compl, h.pairs', by rw [compl_compl]; exact h.pairs⟩
theorem GF.mono {H H' : Finset (V × V)} {A : Finset V} {N : ℝ} (h : GF H A N) (hs : H ⊆ H') : GF H' A N :=
  ⟨h.hole.mono hs, h.quarter.mono hs, h.fiftieth.mono hs, h.pairs.mono hs, h.pairs'.mono hs⟩

end gen

variable {n : ℕ}

theorem aj_of_ed {σ : Equiv.Perm (Fin n)} {R : Rel n} {u w : Fin n} (h : ed σ u w ∈ R) : Aj R u w := by
  unfold ed at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h

theorem cross_compl (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : cross σ Aᶜ = cross σ A := by
  ext ⟨a, b⟩; rw [mem_cross, mem_cross, mem_compl, mem_compl]; tauto

/-- Cost (C2). `g`: gain per pair at the density `θ`. -/
theorem dens_count {θ g c : ℝ} (hg : 0 ≤ g) (H0 : ∀ Ω W : Finset (Fin n × Fin n), W ⊆ Ω →
      ((Ω.powerset.filter fun S => ((S ∩ W).card : ℝ) ≤ θ * W.card).card : ℝ) ≤ (2 : ℝ) ^ ((Ω.card : ℝ) - g * W.card))
    (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (((cross σ A).powerset.filter fun R => ¬ Dn R A θ c).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + (1 / 4 * (n : ℝ) ^ 2 - g * c)) := by
  have hsub : ((cross σ A).powerset.filter fun R => ¬ Dn R A θ c) ⊆
      ((A.powerset ×ˢ Aᶜ.powerset).filter fun q => c ≤ (q.1.card : ℝ) * q.2.card).biUnion fun q =>
      (cross σ A).powerset.filter fun R => ((R ∩ (q.1 ×ˢ q.2).image fun e => ed σ e.1 e.2).card : ℝ) ≤
        θ * ((q.1 ×ˢ q.2).image fun e => ed σ e.1 e.2).card := by
    intro R hR
    obtain ⟨h1, h2⟩ := mem_filter.1 hR
    unfold Dn at h2
    push Not at h2
    obtain ⟨Y, hY, O, hO, h3, h4⟩ := h2
    have ho : Opp A Y O := fun u hu w hw k => (mem_compl.1 (hO hw)) (k.1 (hY hu))
    refine mem_biUnion.2 ⟨(Y, O), mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 hY, mem_powerset.2 hO⟩, h3⟩, mem_filter.2 ⟨h1, ?_⟩⟩
    have e1 : ((Y ×ˢ O).image fun e => ed σ e.1 e.2).card = Y.card * O.card := by
      rw [card_image_of_injOn, card_product]
      rintro ⟨u, w⟩ hi ⟨u', w'⟩ hj e
      obtain ⟨hu, hw⟩ := mem_product.1 (mem_coe.1 hi)
      obtain ⟨hu', hw'⟩ := mem_product.1 (mem_coe.1 hj)
      obtain ⟨k1, k2⟩ := ed_inj ho hu hw hu' hw' e
      exact Prod.ext k1 k2
    have e2 : (R ∩ (Y ×ˢ O).image fun e => ed σ e.1 e.2).card ≤ eb R Y O := by
      refine (card_le_card (t := ((Y ×ˢ O).filter fun e => Aj R e.1 e.2).image fun e => ed σ e.1 e.2) fun p hp => ?_).trans
        card_image_le
      obtain ⟨p1, p2⟩ := mem_inter.1 hp
      obtain ⟨e, he, rfl⟩ := mem_image.1 p2
      exact mem_image.2 ⟨e, mem_filter.2 ⟨he, aj_of_ed p1⟩, rfl⟩
    dsimp only
    rw [e1]; push_cast
    exact (Nat.cast_le.2 e2).trans h4
  refine (card_mono_real hsub).trans ?_
  rw [Real.rpow_add two_pos]
  refine union_card _ _ ?_ (by positivity) fun q hq => ?_
  · refine (card_mono_real (filter_subset _ _)).trans (le_of_eq ?_)
    have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    rw [card_product, card_powerset, card_powerset, ← pow_add, h, Real.rpow_natCast]
    push_cast; rfl
  · obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    have ho : Opp A q.1 q.2 := fun u hu w hw k => (mem_compl.1 (mem_powerset.1 h4 hw)) (k.1 (mem_powerset.1 h3 hu))
    have q1 : ((q.1 ×ˢ q.2).image fun e => ed σ e.1 e.2) ⊆ cross σ A := by
      intro e he
      obtain ⟨⟨u, w⟩, hj, rfl⟩ := mem_image.1 he
      exact ed_mem ho (mem_product.1 hj).1 (mem_product.1 hj).2
    have e1 : ((q.1 ×ˢ q.2).image fun e => ed σ e.1 e.2).card = q.1.card * q.2.card := by
      rw [card_image_of_injOn, card_product]
      rintro ⟨u, w⟩ hi ⟨u', w'⟩ hj e
      obtain ⟨hu, hw⟩ := mem_product.1 (mem_coe.1 hi)
      obtain ⟨hu', hw'⟩ := mem_product.1 (mem_coe.1 hj)
      obtain ⟨k1, k2⟩ := ed_inj ho hu hw hu' hw' e
      exact Prod.ext k1 k2
    refine (H0 _ _ q1).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rw [e1]; push_cast
    linarith [cross_quarter σ A, mul_le_mul_of_nonneg_left h2 hg]

/-- Cost (C3): pairs with few common neighbours; gain 1/3 per cell at the density 1/100. -/
theorem pairs_count {c : ℝ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (((cross σ A).powerset.filter fun R => ¬ Dp R A (1 / 100) c).card : ℝ) ≤
      (2 : ℝ) ^ (10 * (n : ℝ) + 10) * (n : ℝ) ^ n * (2 : ℝ) ^ (1 / 4 * (n : ℝ) ^ 2 - 1 / 3 * c) := by
  have hsub : ((cross σ A).powerset.filter fun R => ¬ Dp R A (1 / 100) c) ⊆
      ((univ : Finset (Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n))).filter fun q => (q.1 ⊆ A ∧ q.2.1 ⊆ Aᶜ ∧
        (∀ u ∈ q.1, q.2.2 u ∈ A ∧ q.2.2 u ∉ q.1) ∧ Set.InjOn q.2.2 (q.1 : Set (Fin n))) ∧
          c ≤ (q.1.card : ℝ) * q.2.1.card).biUnion fun q =>
      (cross σ A).powerset.filter fun R => ((((q.1 ×ˢ q.2.1).filter fun e =>
        ed σ e.1 e.2 ∈ R ∧ ed σ (q.2.2 e.1) e.2 ∈ R).card : ℕ) : ℝ) ≤ 1 / 100 * ((q.1 ×ˢ q.2.1).card : ℕ) := by
    intro R hR
    obtain ⟨h1, h2⟩ := mem_filter.1 hR
    unfold Dp at h2
    push Not at h2
    obtain ⟨Y, hY, O, hO, g, h5, h6, h3, h4⟩ := h2
    refine mem_biUnion.2 ⟨(Y, O, g), mem_filter.2 ⟨mem_univ _, ⟨hY, hO, h5, h6⟩, h3⟩, mem_filter.2 ⟨h1, ?_⟩⟩
    dsimp only
    rw [card_product]; push_cast
    refine le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) h4
    exact mem_filter.2 ⟨(mem_filter.1 he).1, aj_of_ed (mem_filter.1 he).2.1, aj_of_ed (mem_filter.1 he).2.2⟩
  refine (card_mono_real hsub).trans (union_card _ _ ?_ (by positivity) fun q hq => ?_)
  · refine (card_mono_real (filter_subset _ _)).trans ?_
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have e : ((univ : Finset (Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n))).card : ℝ) = 2 ^ n * (2 ^ n * (n : ℝ) ^ n) := by
      rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
      push_cast; rfl
    rw [e, ← mul_assoc, ← pow_add, ← Real.rpow_natCast 2]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
    push_cast; linarith
  · obtain ⟨-, ⟨h3, h4, h5, h6⟩, h2⟩ := mem_filter.1 hq
    have ho : Opp A A q.2.1 := fun u hu w hw k => (mem_compl.1 (h4 hw)) (k.1 hu)
    have hw := pair_weight (fun e : Fin n × Fin n => ed σ e.1 e.2) (fun e => ed σ (q.2.2 e.1) e.2) (1 / 33) (q.1 ×ˢ q.2.1)
      (cross σ A)
      (by
        rintro ⟨u, w⟩ hj
        obtain ⟨hu, hw⟩ := mem_product.1 hj
        refine ⟨ed_mem ho (h3 hu) hw, ed_mem ho (h5 u hu).1 hw, fun e => (h5 u hu).2 ?_⟩
        have := (ed_inj ho (h3 hu) hw (h5 u hu).1 hw e).1
        rw [← this]; exact hu)
      (by
        rintro ⟨u, w⟩ hi ⟨u', w'⟩ hj hne
        obtain ⟨hu, hw⟩ := mem_product.1 hi
        obtain ⟨hu', hw'⟩ := mem_product.1 hj
        refine ⟨fun e => hne ?_, fun e => (h5 u' hu').2 ?_, fun e => hne ?_⟩
        · obtain ⟨k1, k2⟩ := ed_inj ho (h3 hu) hw (h3 hu') hw' e
          exact Prod.ext k1 k2
        · have := (ed_inj ho (h3 hu) hw (h5 u' hu').1 hw' e).1
          rw [← this]; exact hu
        · obtain ⟨k1, k2⟩ := ed_inj ho (h5 u hu).1 hw (h5 u' hu').1 hw' e
          exact Prod.ext (h6 (mem_coe.2 hu) (mem_coe.2 hu') k1) k2)
    have hm := markov (cross σ A).powerset (fun R => ((q.1 ×ˢ q.2.1).filter fun e =>
        ed σ e.1 e.2 ∈ R ∧ ed σ (q.2.2 e.1) e.2 ∈ R).card) (N := (q.1 ×ˢ q.2.1).card) (θ := 1 / 100) (y := 1 / 33)
      (ρ := 10356 / 10000) (g := 1 / 3) (Ω := (cross σ A).card) (K := (3 + 1 / 33) / 4) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hw, Real.rpow_natCast])
      (by
        have := root_le (x := (1 / 33 : ℝ)⁻¹) (ρ := 10356 / 10000) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        exact_mod_cast this)
      (by
        have := le_two_rpow (x := 10356 / 10000 * ((3 + 1 / 33) / 4)) (p := 1) (q := 3) (by norm_num) (by norm_num) (by norm_num)
        exact_mod_cast this)
    refine hm.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rw [card_product]; push_cast
    linarith [cross_quarter σ A]

theorem fifty (Ω W : Finset (Fin n × Fin n)) (hW : W ⊆ Ω) :
    ((Ω.powerset.filter fun S => ((S ∩ W).card : ℝ) ≤ 1 / 50 * W.card).card : ℝ) ≤ (2 : ℝ) ^ ((Ω.card : ℝ) - 17 / 20 * W.card) :=
  markov Ω.powerset (fun S => (S ∩ W).card) (y := 1 / 49) (ρ := 1081 / 1000) (K := (1 + 1 / 49) / 2) (by norm_num) (by norm_num)
    (by norm_num) (le_of_eq (set_weight hW _))
    (by
      have := root_le (x := (1 / 49 : ℝ)⁻¹) (ρ := 1081 / 1000) (q := 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact_mod_cast this)
    (by
      have := le_two_rpow (x := 1081 / 1000 * ((1 + 1 / 49) / 2)) (p := 17) (q := 20) (by norm_num) (by norm_num) (by norm_num)
      exact_mod_cast this)

theorem quart (Ω W : Finset (Fin n × Fin n)) (hW : W ⊆ Ω) :
    ((Ω.powerset.filter fun S => ((S ∩ W).card : ℝ) ≤ 1 / 4 * W.card).card : ℝ) ≤ (2 : ℝ) ^ ((Ω.card : ℝ) - 3 / 16 * W.card) :=
  markov Ω.powerset (fun S => (S ∩ W).card) (y := 1 / 3) (ρ := 13161 / 10000) (K := (1 + 1 / 3) / 2) (by norm_num) (by norm_num)
    (by norm_num) (le_of_eq (set_weight hW _))
    (by
      have := root_le (x := (1 / 3 : ℝ)⁻¹) (ρ := 13161 / 10000) (q := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact_mod_cast this)
    (by
      have := le_two_rpow (x := 13161 / 10000 * ((1 + 1 / 3) / 2)) (p := 3) (q := 16) (by norm_num) (by norm_num) (by norm_num)
      exact_mod_cast this)

/-- **Good frames.** All but few diagrams go up along some `σ` and have a side `A` with all density properties. -/
theorem good_frame : ∀ᶠ n : ℕ in atTop, (((diags n).filter fun H => ¬ ∃ (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)), UpS σ H ∧
    62 / 125 * (n : ℝ) ≤ A.card ∧ 62 / 125 * (n : ℝ) ≤ Aᶜ.card ∧ GF H A n).card : ℝ) ≤
      (2 : ℝ) ^ ((1 / 4 - 465 / 10 ^ 8) * (n : ℝ) ^ 2) := by
  filter_upwards [few_cost, ev_quad (1 / 10 ^ 9) 3 (by norm_num), asymp 0 (1 / 10 ^ 9) le_rfl (by norm_num)] with n h hn has
  rw [zero_mul, Real.rpow_zero, mul_one] at has
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  refine (Nat.cast_le.2 (card_le_card fun H hH => ?_)).trans (h (fun σ A => (cross σ A).powerset.filter fun R => ¬ GF R A n)
    fun σ A _ _ => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hH
    refine mem_filter.2 ⟨h1, fun ⟨σ, A, h3, h4, h5, h6⟩ => h2 ⟨σ, A, h3, h4, h5, ?_⟩⟩
    by_contra k
    exact h6 (mem_filter.2 ⟨mem_powerset.2 inter_subset_right, fun k' => k (k'.mono inter_subset_left)⟩)
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ ((1 / 4 - 9998 / 10 ^ 9) * (n : ℝ) ^ 2) := ⟨_, rfl⟩
    have le1 : ∀ {x : ℝ}, x ≤ (1 / 4 - 9998 / 10 ^ 9) * (n : ℝ) ^ 2 → (2 : ℝ) ^ x ≤ M := fun hx => by
      rw [hM]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hx
    have b1 := (hole_count σ A (1 / 10 ^ 5 * (n : ℝ) ^ 2)).trans (le1 (by linarith))
    have b2 := (dens_count (c := 54 / 10 ^ 6 * (n : ℝ) ^ 2) (by norm_num) quart σ A).trans (le1 (by linarith))
    have b3 := (dens_count (c := 12 / 10 ^ 6 * (n : ℝ) ^ 2) (by norm_num) fifty σ A).trans (le1 (by linarith))
    have p0 : ∀ B : Finset (Fin n), (((cross σ B).powerset.filter fun R => ¬ Dp R B (1 / 100) (3 / 10 ^ 5 * (n : ℝ) ^ 2)).card : ℝ) ≤ M :=
      fun B => (pairs_count σ B).trans ((mul_le_mul_of_nonneg_right has (by positivity)).trans (by
        rw [← Real.rpow_add two_pos]; exact le1 (by linarith)))
    have b4 := p0 A
    have b5 := p0 Aᶜ
    rw [cross_compl] at b5
    have hsub : ((cross σ A).powerset.filter fun R => ¬ GF R A n) ⊆ HoleQ σ A (1 / 10 ^ 5 * (n : ℝ) ^ 2) ∪
        (((cross σ A).powerset.filter fun R => ¬ Dn R A (1 / 4) (54 / 10 ^ 6 * (n : ℝ) ^ 2)) ∪
        (((cross σ A).powerset.filter fun R => ¬ Dn R A (1 / 50) (12 / 10 ^ 6 * (n : ℝ) ^ 2)) ∪
        (((cross σ A).powerset.filter fun R => ¬ Dp R A (1 / 100) (3 / 10 ^ 5 * (n : ℝ) ^ 2)) ∪
        ((cross σ A).powerset.filter fun R => ¬ Dp R Aᶜ (1 / 100) (3 / 10 ^ 5 * (n : ℝ) ^ 2))))) := by
      intro R hR
      obtain ⟨h1, h2⟩ := mem_filter.1 hR
      simp only [HoleQ, mem_union, mem_filter, h1, true_and]
      by_contra k
      push Not at k
      exact h2 ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩
    refine (card_le_five hsub b1 b2 b3 b4 b5).trans ?_
    calc 5 * M ≤ (2 : ℝ) ^ (3 : ℝ) * M := mul_le_mul_of_nonneg_right (by norm_num) (by rw [hM]; positivity)
      _ = (2 : ℝ) ^ (3 + (1 / 4 - 9998 / 10 ^ 9) * (n : ℝ) ^ 2) := by rw [hM, Real.rpow_add two_pos]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end
end QGCD
#print axioms QGCD.good_frame
