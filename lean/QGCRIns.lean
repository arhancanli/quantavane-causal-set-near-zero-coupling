import QGCDFrame

/-! # Range |b| <= 3/25, Lemma "inside": a container has few edges inside the parts of a minimal partition

Paper, section "Containers and a cost rule". The matching of the text is replaced by the weights `x v = d v / D` (`d v`: inner degree),
which gains a factor 2: `y <= u^(3/2) / (1/2 - ...)` with `u = x + y`, so `y <= 4e-5` instead of `8.5e-5`. No deletion of edges in few triangles. -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section

section frac
variable {V : Type*} [Fintype V]

/-- Weighted double count. `f`: edges, `α`: indicator of `A`, `h`: inner edges, `D`: bound for the inner degrees. -/
theorem frac (f h : V → V → ℝ) (α : V → ℝ) {D β : ℝ} (hD : 0 < D) (f01 : ∀ u v, f u v = 0 ∨ f u v = 1) (a01 : ∀ v, α v = 0 ∨ α v = 1)
    (fs : ∀ u v, f u v = f v u) (hs : ∀ u v, h u v = h v u) (h0 : ∀ u v, 0 ≤ h u v) (hf : ∀ u v, h u v ≤ f u v)
    (hside : ∀ u v, h u v ≠ 0 → α u = α v) (ho : ∀ u, β ≤ ∑ w, (α u * (1 - α w) + α w * (1 - α u))) (hd : ∀ v, ∑ w, h v w ≤ D) :
    β * (∑ u, ∑ v, h u v) / (2 * D) ≤ ∑ u, ∑ v, α u * (1 - α v) * (1 - f u v) + ((∑ u, ∑ v, h u v) / D) ^ 2 / 4 +
      (∑ u, ∑ v, ∑ w, f u v * (f u w * f v w)) / (2 * D) := by
  obtain ⟨x, hx⟩ : ∃ x : V → ℝ, x = fun v => (∑ w, h v w) / D := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : V → ℝ, m = fun v => ∑ w, (α v * (1 - α w) + α w * (1 - α v)) * (1 - f v w) := ⟨_, rfl⟩
  have x0 : ∀ v, 0 ≤ x v := fun v => by rw [hx]; exact div_nonneg (sum_nonneg fun w _ => h0 v w) hD.le
  have x1 : ∀ v, x v ≤ 1 := fun v => by rw [hx]; exact (div_le_one hD).2 (hd v)
  have xD : ∀ v, D * x v = ∑ w, h v w := fun v => by rw [hx]; field_simp
  have hS : ∑ v, x v = (∑ u, ∑ v, h u v) / D := by rw [hx, sum_div]
  -- upper bound
  have up : ∑ v, x v * m v ≤ ∑ u, ∑ v, α u * (1 - α v) * (1 - f u v) + (∑ v, x v) ^ 2 / 4 := by
    have e1 : ∑ v, x v * m v = ∑ v, ∑ w, α v * (1 - α w) * (1 - f v w) * (x v + x w) := by
      have a1 : ∑ v, x v * m v = ∑ v, ∑ w, α v * (1 - α w) * (1 - f v w) * x v + ∑ v, ∑ w, α w * (1 - α v) * (1 - f w v) * x v := by
        rw [← sum_add_distrib, hm]
        refine sum_congr rfl fun v _ => ?_
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun w _ => by rw [fs w v]; ring
      rw [a1, sum_comm (f := fun v w => α w * (1 - α v) * (1 - f w v) * x v), ← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun w _ => by ring
    have e2 : ∀ v w, α v * (1 - α w) * (1 - f v w) * (x v + x w) ≤ α v * (1 - α w) * (1 - f v w) + α v * x v * ((1 - α w) * x w) := by
      intro v w
      have k1 := mul_nonneg (sub_nonneg.2 (x1 v)) (sub_nonneg.2 (x1 w))
      have k2 := mul_nonneg (x0 v) (x0 w)
      rcases a01 v with e | e <;> rcases a01 w with e' | e' <;> rcases f01 v w with e'' | e'' <;> rw [e, e', e''] <;> nlinarith
    have e3 : ∑ v, ∑ w, α v * x v * ((1 - α w) * x w) ≤ (∑ v, x v) ^ 2 / 4 := by
      rw [← sum_mul_sum]
      have : ∑ v, x v = ∑ v, α v * x v + ∑ v, (1 - α v) * x v := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
      rw [this]
      nlinarith [sq_nonneg (∑ v, α v * x v - ∑ v, (1 - α v) * x v)]
    rw [e1]
    refine (sum_le_sum fun v _ => sum_le_sum fun w _ => e2 v w).trans ?_
    simp only [sum_add_distrib]
    linarith
  -- lower bound
  have low : β * (∑ u, ∑ v, h u v) - ∑ u, ∑ v, ∑ w, f u v * (f u w * f v w) ≤ 2 * (D * ∑ v, x v * m v) := by
    have e1 : D * ∑ v, x v * m v = ∑ v, ∑ a, h v a * m v := by
      rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
      rw [← mul_assoc, xD, sum_mul]
    have e2 : D * ∑ v, x v * m v = ∑ v, ∑ a, h v a * m a := by
      rw [e1, sum_comm]; exact sum_congr rfl fun v _ => sum_congr rfl fun a _ => by rw [hs]
    have e3 : ∀ v a, h v a * β - ∑ w, f v a * (f v w * f a w) ≤ h v a * m v + h v a * m a := by
      intro v a
      have p : 0 ≤ ∑ w, f v w * f a w := sum_nonneg fun w _ => by
        rcases f01 v w with e | e <;> rcases f01 a w with e' | e' <;> rw [e, e'] <;> norm_num
      by_cases h1 : h v a = 0
      · rw [h1, ← mul_sum]
        have : 0 ≤ f v a := (h0 v a).trans (hf v a)
        nlinarith [mul_nonneg this p]
      · have h2 : β ≤ m v + m a + ∑ w, f v w * f a w := by
          refine (ho v).trans ?_
          rw [hm]; dsimp only
          rw [← sum_add_distrib, ← sum_add_distrib]
          refine sum_le_sum fun w _ => ?_
          rw [← hside v a h1]
          rcases a01 v with e | e <;> rcases a01 w with e' | e' <;> rcases f01 v w with e'' | e'' <;> rcases f01 a w with e3 | e3 <;>
            rw [e, e', e'', e3] <;> norm_num
        have h3 := mul_le_mul_of_nonneg_left h2 (h0 v a)
        have h4 := mul_le_mul_of_nonneg_right (hf v a) p
        rw [← mul_sum]; linarith
    have e4 : 2 * (D * ∑ v, x v * m v) = ∑ v, ∑ a, (h v a * m v + h v a * m a) := by
      simp only [sum_add_distrib]; rw [← e1, ← e2]; ring
    rw [e4]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => sum_le_sum fun a _ => e3 v a)
    simp only [sum_sub_distrib, mul_comm (h _ _) β, ← mul_sum]
  rw [← hS]
  have g1 : β * (∑ u, ∑ v, h u v) / (2 * D) - (∑ u, ∑ v, ∑ w, f u v * (f u w * f v w)) / (2 * D) ≤ ∑ v, x v * m v := by
    rw [← sub_div, div_le_iff₀ (by positivity)]; linarith
  linarith

end frac

variable {n : ℕ}

def sm (A : Finset (Fin n)) (u v : Fin n) : ℝ := if (u ∈ A ↔ v ∈ A) then 1 else 0
def fa (G : SimpleGraph (Fin n)) (u v : Fin n) : ℝ := if G.Adj u v then 1 else 0
def al (A : Finset (Fin n)) (v : Fin n) : ℝ := if v ∈ A then 1 else 0
/-- Ordered pairs inside the parts. -/
def inn (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℝ := ∑ u, ∑ v, fa G u v * sm A u v

theorem fa_symm (G : SimpleGraph (Fin n)) (u v : Fin n) : fa G u v = fa G v u := by unfold fa; simp only [G.adj_comm]
theorem fa01 (G : SimpleGraph (Fin n)) (u v : Fin n) : fa G u v = 0 ∨ fa G u v = 1 := by unfold fa; split_ifs <;> simp
theorem al01 (A : Finset (Fin n)) (v : Fin n) : al A v = 0 ∨ al A v = 1 := by unfold al; split_ifs <;> simp
theorem sm_eq (A : Finset (Fin n)) (u v : Fin n) : 1 - sm A u v = al A u * (1 - al A v) + al A v * (1 - al A u) := by
  unfold sm al; by_cases a1 : u ∈ A <;> by_cases a2 : v ∈ A <;> simp [a1, a2]

theorem flip_sum (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    inn G (symmDiff A {x}) = inn G A + 2 * ∑ w, fa G x w * (1 - 2 * sm A x w) := by
  have key : ∀ u v, fa G u v * sm (symmDiff A {x}) u v = fa G u v * sm A u v +
      ((if u = x then fa G x v * (1 - 2 * sm A x v) else 0) + if v = x then fa G x u * (1 - 2 * sm A x u) else 0) := by
    intro u v
    have m1 : ∀ w, w ≠ x → (w ∈ symmDiff A {x} ↔ w ∈ A) := fun w hw => by simp [mem_symmDiff, hw]
    have m2 : x ∈ symmDiff A {x} ↔ x ∉ A := by simp [mem_symmDiff]
    by_cases h1 : u = x <;> by_cases h2 : v = x
    · rw [h1, h2]; simp [fa]
    · rw [if_pos h1, if_neg h2, h1]; unfold sm; simp only [m2, m1 v h2]
      by_cases a1 : x ∈ A <;> by_cases a2 : v ∈ A <;> simp [a1, a2] <;> ring
    · rw [if_neg h1, if_pos h2, h2, fa_symm G u x]; unfold sm; simp only [m2, m1 u h1]
      by_cases a1 : x ∈ A <;> by_cases a2 : u ∈ A <;> simp [a1, a2] <;> ring
    · rw [if_neg h1, if_neg h2]; unfold sm; simp only [m1 u h1, m1 v h2]; ring
  unfold inn
  rw [sum_congr rfl fun u _ => sum_congr rfl fun v _ => key u v]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun u v => if u = x then fa G x v * (1 - 2 * sm A x v) else 0)]
  simp only [sum_ite_eq', mem_univ, if_true]
  ring

/-- Missing pairs. -/
def mis (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℝ := ∑ u, ∑ v, al A u * (1 - al A v) * (1 - fa G u v)

theorem sum_al (A : Finset (Fin n)) : ∑ v, al A v = A.card := by unfold al; simp
theorem sum_al' (A : Finset (Fin n)) : ∑ v, (1 - al A v) = (Aᶜ.card : ℝ) := by
  rw [← sum_al]; refine sum_congr rfl fun v _ => ?_
  unfold al; by_cases h : v ∈ A <;> simp [h]

theorem mis_eq (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    mis G A = (A.card : ℝ) * Aᶜ.card - (∑ u, ∑ v, fa G u v) / 2 + inn G A / 2 := by
  have h1 : ∑ u, ∑ v, al A u * (1 - al A v) = (A.card : ℝ) * Aᶜ.card := by rw [← sum_mul_sum, sum_al, sum_al']
  have h2 : ∑ u, ∑ v, al A v * (1 - al A u) * fa G u v = ∑ u, ∑ v, al A u * (1 - al A v) * fa G u v := by
    rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [fa_symm]
  have h3 : ∑ u, ∑ v, fa G u v - inn G A = 2 * ∑ u, ∑ v, al A u * (1 - al A v) * fa G u v := by
    unfold inn
    rw [two_mul]; nth_rw 1 [← h2]
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have := sm_eq A u v
    linear_combination fa G u v * this
  have h4 : mis G A = ∑ u, ∑ v, al A u * (1 - al A v) - ∑ u, ∑ v, al A u * (1 - al A v) * fa G u v := by
    unfold mis; simp only [← sum_sub_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [h4, h1]; linarith

/-- Ordered pairs of adjacent neighbours of `v`. -/
def tr (G : SimpleGraph (Fin n)) (v : Fin n) : ℝ := ∑ a, ∑ b, fa G v a * (fa G v b * fa G a b)

/-- Inner degree squared: missing pairs and triangles. -/
theorem deg_sq (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) (h : ∑ w, fa G v w * sm A v w ≤ ∑ w, fa G v w * (1 - sm A v w)) :
    (∑ w, fa G v w * sm A v w) ^ 2 ≤ mis G A + tr G v := by
  have h0 : 0 ≤ ∑ w, fa G v w * sm A v w := sum_nonneg fun w _ => mul_nonneg (by unfold fa; split_ifs <;> norm_num) (by unfold sm; split_ifs <;> norm_num)
  refine (show _ ≤ (∑ w, fa G v w * sm A v w) * ∑ w, fa G v w * (1 - sm A v w) by nlinarith).trans ?_
  rw [sum_mul_sum]
  have h1 : ∀ a b, fa G v a * sm A v a * (fa G v b * (1 - sm A v b)) ≤
      (al A v * (al A a * (1 - al A b) * (1 - fa G a b)) + (1 - al A v) * (al A b * (1 - al A a) * (1 - fa G a b))) + fa G v a * (fa G v b * fa G a b) := by
    intro a b
    rw [sm_eq, show sm A v a = 1 - (al A v * (1 - al A a) + al A a * (1 - al A v)) by linarith [sm_eq A v a]]
    rcases al01 A v with e | e <;> rcases al01 A a with e1 | e1 <;> rcases al01 A b with e2 | e2 <;> rcases fa01 G v a with e3 | e3 <;>
      rcases fa01 G v b with e4 | e4 <;> rcases fa01 G a b with e5 | e5 <;> rw [e, e1, e2, e3, e4, e5] <;> norm_num
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => h1 a b).trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← mul_sum]
  have h2 : ∑ a, ∑ b, al A b * (1 - al A a) * (1 - fa G a b) = mis G A := by
    unfold mis; rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [fa_symm]
  have h3 : mis G A = ∑ a, ∑ b, al A a * (1 - al A b) * (1 - fa G a b) := rfl
  have h4 : tr G v = ∑ a, fa G v a * ∑ b, fa G v b * fa G a b := by unfold tr; simp only [mul_sum]
  rw [h2, h4, ← h3]; ring

theorem inn_card (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : (((adjP G).filter fun p => (p.1 ∈ A ↔ p.2 ∈ A)).card : ℝ) = inn G A := by
  unfold inn; rw [adjP, filter_filter, card_filter]; push_cast; rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold fa sm; by_cases h1 : G.Adj u v <;> by_cases h2 : (u ∈ A ↔ v ∈ A) <;> simp [h1, h2]
theorem adj_card (G : SimpleGraph (Fin n)) : ((adjP G).card : ℝ) = ∑ u, ∑ v, fa G u v := by
  rw [adjP, card_filter]; push_cast; rw [Fintype.sum_prod_type]; rfl
theorem tr_sum (G : SimpleGraph (Fin n)) : ∑ v, tr G v ≤ 27 * ((G.cliqueSet 3).ncard : ℝ) := by
  have h1 := card_triples_le G
  have h2 : (((univ : Finset (Fin n × Fin n × Fin n)).filter fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2).card : ℝ) = ∑ v, tr G v := by
    rw [card_filter]; push_cast; rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    unfold tr; rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    unfold fa; by_cases a1 : G.Adj x u <;> by_cases a2 : G.Adj x v <;> by_cases a3 : G.Adj u v <;> simp [a1, a2, a3]
  rw [← h2]; exact_mod_cast h1

end
end QGCR
#print axioms QGCR.frac
#print axioms QGCR.deg_sq
