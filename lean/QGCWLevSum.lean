import QGCWBlock
import QGCWSum

/-! # Lemma 10 for level maps (step S1 of PLAN.md) -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The triple of a level map on `Th`. -/
def tri (Th : Finset (Fin n)) (t : Fin n → ℤ) : (_ : Finset (Fin n)) × (_ : Finset (Fin n)) × Finset (Fin n) :=
  ⟨Th.filter fun v => t v = 0 ∨ t v = 2, Lv t Th 0, Lv t Th 3⟩

def triples (Th : Finset (Fin n)) : Finset ((_ : Finset (Fin n)) × (_ : Finset (Fin n)) × Finset (Fin n)) :=
  Th.powerset.sigma fun P => P.powerset.sigma fun _ => (Th \ P).powerset

theorem tri_mem {Th : Finset (Fin n)} {t : Fin n → ℤ} : tri Th t ∈ triples Th := by
  refine mem_sigma.2 ⟨mem_powerset.2 (filter_subset _ _), mem_sigma.2 ⟨mem_powerset.2 fun v hv => ?_, mem_powerset.2 fun v hv => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := mem_Lv.1 hv; exact mem_filter.2 ⟨h1, Or.inl h2⟩
  · obtain ⟨h1, h2⟩ := mem_Lv.1 hv
    exact mem_sdiff.2 ⟨h1, fun h => by have := (mem_filter.1 h).2; omega⟩

/-- At most `4 ^ |Thᶜ|` level maps have the same triple. -/
theorem tri_fiber {X Th : Finset (Fin n)} (p) : ((Lev Xᶜ).filter fun t => tri Th t = p).card ≤ 4 ^ Thᶜ.card := by
  have h1 : ((Lev Xᶜ).filter fun t => tri Th t = p).card ≤
      (Fintype.piFinset fun v => if v ∈ Thᶜ then Icc (0 : ℤ) 3 else {0}).card := by
    refine card_le_card_of_injOn (fun t v => if v ∈ Thᶜ then t v else 0) (fun t ht => ?_) (fun t ht t' ht' e => ?_)
    · have hr := (mem_Lev.1 (mem_filter.1 (mem_coe.1 ht)).1).1
      refine mem_coe.2 (Fintype.mem_piFinset.2 fun v => ?_)
      by_cases hv : v ∈ Thᶜ
      · simp only [hv, if_true]; exact mem_Icc.2 (hr v)
      · simp [hv]
    · obtain ⟨g1, g2⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨g1', g2'⟩ := mem_filter.1 (mem_coe.1 ht')
      have hr := (mem_Lev.1 g1).1; have hr' := (mem_Lev.1 g1').1
      have hp := g2.trans g2'.symm
      unfold tri at hp
      rw [Sigma.mk.inj_iff] at hp
      obtain ⟨e1, e2⟩ := hp
      have e2 := eq_of_heq e2
      rw [Sigma.mk.inj_iff] at e2
      obtain ⟨e2, e3⟩ := e2
      have e3 := eq_of_heq e3
      funext v
      by_cases hv : v ∈ Th
      · have a1 := Finset.ext_iff.1 e1 v; have a2 := Finset.ext_iff.1 e2 v; have a3 := Finset.ext_iff.1 e3 v
        simp only [mem_filter, mem_Lv, hv, true_and] at a1 a2 a3
        have b := hr v; have b' := hr' v
        omega
      · have := congrFun e v
        simpa [hv] using this
  refine h1.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  have : ∀ v, (if v ∈ Thᶜ then Icc (0 : ℤ) 3 else {0}).card = if v ∈ Thᶜ then 4 else 1 := fun v => by split_ifs <;> simp
  simp only [this]; rw [prod_ite_mem, univ_inter, prod_const]

/-- **Lemma 10 for level maps.** -/
theorem lev_sum {k : ℕ} (X Th : Finset (Fin n)) (hk : Th.card + k = n) {q : ℝ} (h1 : 199 / 100 ≤ q) (h2 : q ≤ 201 / 100) :
    ∑ t ∈ Lev Xᶜ, q ^ ((Es t Th).card + max (side t Th 0).card (side t Th 1).card * k) ≤
      4 ^ k * (56 * 2 ^ (n - k) * (2 ^ (n - n / 2) * q ^ (n ^ 2 / 4))) := by
  have hq : 0 < q := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ((_ : Finset (Fin n)) × (_ : Finset (Fin n)) × Finset (Fin n)) → ℝ, g = fun p =>
    q ^ (p.1.card * (Th \ p.1).card + max p.1.card (Th \ p.1).card * k) * q⁻¹ ^ (p.2.1.card * p.2.2.card) := ⟨_, rfl⟩
  have hg0 : ∀ p, 0 ≤ g p := fun p => by rw [hg]; positivity
  have e1 : ∀ t ∈ Lev Xᶜ, q ^ ((Es t Th).card + max (side t Th 0).card (side t Th 1).card * k) = g (tri Th t) := by
    intro t ht
    have hr := (mem_Lev.1 ht).1
    have a1 := card_Es_levels (t := t) (Th := Th) fun v _ => hr v
    have a2 : (Th.filter fun v => t v = 0 ∨ t v = 2).card = (Lv t Th 0).card + (Lv t Th 2).card := by
      rw [filter_or]
      exact card_union_of_disjoint (disjoint_left.2 fun v g1 g2 => by
        have := (mem_filter.1 g1).2; have := (mem_filter.1 g2).2; omega)
    have a3 : (Th \ Th.filter fun v => t v = 0 ∨ t v = 2).card = (Lv t Th 1).card + (Lv t Th 3).card := by
      have b1 := card_sdiff_add_card_eq_card (filter_subset (fun v => t v = 0 ∨ t v = 2) Th)
      have b2 := card_levels (t := t) (Th := Th) fun v _ => hr v
      omega
    have a4 : side t Th 1 = Th.filter fun v => t v = 0 ∨ t v = 2 := filter_congr fun v _ => by
      have := hr v
      constructor
      · rintro ⟨r, h⟩; omega
      · rintro (h | h)
        exacts [⟨-1, by omega⟩, ⟨0, by omega⟩]
    have a5 : side t Th 0 = Th \ Th.filter fun v => t v = 0 ∨ t v = 2 := by
      ext v
      have := hr v
      rw [side, mem_filter, mem_sdiff, mem_filter]
      constructor
      · rintro ⟨h, r, h'⟩; exact ⟨h, fun h3 => by omega⟩
      · rintro ⟨h, h'⟩
        have h3 : ¬ (t v = 0 ∨ t v = 2) := fun h3 => h' ⟨h, h3⟩
        rcases (show t v = 1 ∨ t v = 3 by omega) with h4 | h4
        exacts [⟨h, 0, by omega⟩, ⟨h, 1, by omega⟩]
    rw [hg]
    simp only [tri]
    rw [a4, a5, max_comm (Th \ _).card, a2, a3, ← a1]
    have c1 : ∀ a b c : ℕ, q ^ (a + b + c) * q⁻¹ ^ b = q ^ (a + c) := fun a b c => by
      rw [show a + b + c = (a + c) + b by ring, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
    rw [c1]
  have e2 : ∑ t ∈ Lev Xᶜ, g (tri Th t) ≤ ∑ p ∈ triples Th, 4 ^ k * g p := by
    rw [← sum_fiberwise_of_maps_to (t := triples Th) (g := tri Th) (fun t _ => tri_mem)]
    refine sum_le_sum fun p _ => ?_
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
    have hc : Thᶜ.card = k := by rw [card_compl, Fintype.card_fin]; omega
    have := tri_fiber (X := X) (Th := Th) p
    rw [hc] at this; exact_mod_cast this
  rw [sum_congr rfl e1]
  refine e2.trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e3 := level_sum Th hk h1 h2
  refine le_trans (le_of_eq ?_) e3
  unfold triples
  rw [sum_sigma]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_sigma, hg]

end
end QGCW
#print axioms QGCW.lev_sum
