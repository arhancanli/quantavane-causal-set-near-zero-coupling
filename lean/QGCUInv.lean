import QGCEStatements

/-! # Isomorphism classes, step 1: diagrams fixed by a permutation, and the orbit formula

`Inv α H`: the permutation `α` of the points maps `H` to itself. `orbit_sum`: `n!` times a sum over the isomorphism classes is the sum over
all permutations `α` of the sum over the labelled orders fixed by `α`. -/

namespace QGCU
open Finset QGCW QGCF Relation
open scoped Classical
noncomputable section
variable {n : ℕ}

def Inv (α : Equiv.Perm (Fin n)) (H : Finset (Fin n × Fin n)) : Prop := ∀ a b, (a, b) ∈ H ↔ (α a, α b) ∈ H

theorem sup_fix {α : Equiv.Perm (Fin n)} {v : Fin n} (h : v ∉ α.support) : α v = v := Equiv.Perm.notMem_support.1 h

theorem mem_sup_iff {α : Equiv.Perm (Fin n)} {M : Finset (Fin n)} (hM : α.support ⊆ M) (a : Fin n) : α a ∈ M ↔ a ∈ M := by
  by_cases h : a ∈ α.support
  · exact ⟨fun _ => hM h, fun _ => hM (Equiv.Perm.apply_mem_support.2 h)⟩
  · rw [sup_fix h]

/-- Invariance is a condition on the edges at the moved points only. -/
theorem Inv_touch {α : Equiv.Perm (Fin n)} {H : Finset (Fin n × Fin n)} {M : Finset (Fin n)} (hM : α.support ⊆ M) :
    Inv α (touch H M) ↔ Inv α H := by
  constructor
  · intro h a b
    by_cases hab : a ∈ M ∨ b ∈ M
    · have := h a b
      rw [mem_touch, mem_touch, mem_sup_iff hM, mem_sup_iff hM] at this
      tauto
    · rw [not_or] at hab
      rw [sup_fix fun k => hab.1 (hM k), sup_fix fun k => hab.2 (hM k)]
  · intro h a b
    rw [mem_touch, mem_touch, mem_sup_iff hM, mem_sup_iff hM, h a b]

theorem ais (σ : Equiv.Perm (Fin n)) (a : Fin n) : σ (σ⁻¹ a) = a := σ.apply_symm_apply a

theorem Inv_one (H : Finset (Fin n × Fin n)) : Inv 1 H := fun _ _ => Iff.rfl

/-! ## Orders and diagrams have the same automorphisms -/

theorem Inv_links {α : Equiv.Perm (Fin n)} {r : Rel n} (h : Inv α r) : Inv α (links r) := by
  intro a b
  rw [mem_links, mem_links, ← h a b]
  refine and_congr_right fun _ => ⟨fun k m => ?_, fun k m => ?_⟩
  · have := k (α.symm m)
    rw [h a, h _ b, α.apply_symm_apply] at this; exact this
  · rw [h a m, h m b]; exact k (α m)

theorem Inv_symm {α : Equiv.Perm (Fin n)} {r : Rel n} (h : Inv α r) : Inv α.symm r := fun a b => by
  rw [h (α.symm a) (α.symm b), α.apply_symm_apply, α.apply_symm_apply]

theorem Rp_inv {α : Equiv.Perm (Fin n)} {H : Rel n} (h : Inv α H) {a b : Fin n} (p : Rp H a b) : Rp H (α a) (α b) := by
  induction p with
  | single e => exact .single ((h _ _).1 e)
  | tail _ e ih => exact ih.tail ((h _ _).1 e)

theorem Inv_cl {α : Equiv.Perm (Fin n)} {H : Rel n} (h : Inv α H) : Inv α (cl H) := by
  intro a b
  rw [mem_cl, mem_cl]
  refine ⟨Rp_inv h, fun p => ?_⟩
  have := Rp_inv (Inv_symm h) p
  rwa [α.symm_apply_apply, α.symm_apply_apply] at this

/-- The sum over the diagrams fixed by `α`. -/
def Zi (α : Equiv.Perm (Fin n)) (z : ℂ) (w : ℕ → ℂ) : ℂ := ∑ H ∈ (diags n).filter (Inv α), z ^ H.card * om w H

theorem Zi_eq (α : Equiv.Perm (Fin n)) (K : ℕ) (z : ℂ) (w : ℕ → ℂ) :
    ∑ r ∈ (orders n).filter (Inv α), z ^ Nj r 0 * ∏ j ∈ Ico 1 K, w j ^ Nj r j = Zi α z (cut K w) := by
  unfold Zi
  refine sum_bij (fun r _ => links r) (fun r hr => ?_) (fun r hr r' hr' h => ?_) (fun H hH => ?_) (fun r hr => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hr
    exact mem_filter.2 ⟨mem_diags.2 (isDiag_links (mem_orders.1 h1)), Inv_links h2⟩
  · exact links_inj (mem_orders.1 (mem_filter.1 hr).1) (mem_orders.1 (mem_filter.1 hr').1) h
  · obtain ⟨h1, h2⟩ := mem_filter.1 hH
    exact ⟨cl H, mem_filter.2 ⟨mem_orders.2 (isOrd_cl (mem_diags.1 h1)), Inv_cl h2⟩, links_cl (mem_diags.1 h1)⟩
  · rw [Nj_zero, om_links w (mem_orders.1 (mem_filter.1 hr).1)]

theorem Zi_one (z : ℂ) (w : ℕ → ℂ) : Zi (1 : Equiv.Perm (Fin n)) z w = ∑ H ∈ diags n, z ^ H.card * om w H := by
  unfold Zi; rw [filter_true_of_mem fun H _ => Inv_one H]

/-! ## The orbit formula -/
section orbit
open LinkPhase (StrictOrd)

/-- The order relabelled by `σ`. -/
def relab (σ : Equiv.Perm (Fin n)) (s : {r : Finset (Fin n × Fin n) // StrictOrd r}) : {r : Finset (Fin n × Fin n) // StrictOrd r} :=
  ⟨univ.filter fun p => (σ.symm p.1, σ.symm p.2) ∈ s.1, fun a h => s.2.1 _ (mem_filter.1 h).2, fun a b c h1 h2 =>
    mem_filter.2 ⟨mem_univ _, s.2.2 _ _ _ (mem_filter.1 h1).2 (mem_filter.1 h2).2⟩⟩

theorem relab_iff {σ : Equiv.Perm (Fin n)} {s x : {r : Finset (Fin n × Fin n) // StrictOrd r}} :
    relab σ s = x ↔ ∀ a b, (a, b) ∈ s.1 ↔ (σ a, σ b) ∈ x.1 := by
  constructor
  · rintro rfl a b; simp [relab]
  · intro h
    refine Subtype.ext (Finset.ext fun ⟨a, b⟩ => ?_)
    have := h (σ.symm a) (σ.symm b)
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at this
    rw [← this]; simp [relab]

theorem orbit_sum (S : Setoid {r : Finset (Fin n × Fin n) // StrictOrd r})
    (hS : ∀ x y, S.r x y ↔ ∃ σ : Equiv.Perm (Fin n), ∀ a b, (a, b) ∈ x.1 ↔ (σ a, σ b) ∈ y.1) [Fintype (Quotient S)] (f : Quotient S → ℂ) :
    (n.factorial : ℂ) * ∑ c, f c = ∑ α : Equiv.Perm (Fin n), ∑ x : {r : Finset (Fin n × Fin n) // StrictOrd r},
      if Inv α x.1 then f (Quotient.mk S x) else 0 := by
  rw [sum_comm, ← sum_fiberwise univ (fun x => Quotient.mk S x), mul_sum]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨s, rfl⟩ := Quotient.exists_rep c
  have h1 : ∀ x ∈ univ.filter (fun x => Quotient.mk S x = Quotient.mk S s), (∑ α : Equiv.Perm (Fin n), if Inv α x.1 then f (Quotient.mk S x) else 0) =
      ((univ.filter fun β : Equiv.Perm (Fin n) => relab β s = x).card : ℂ) * f (Quotient.mk S s) := by
    intro x hx
    have hx := (mem_filter.1 hx).2
    obtain ⟨τ, hτ⟩ := (hS s x).1 (Quotient.exact hx.symm)
    rw [hx, ← sum_filter, sum_const, nsmul_eq_mul]
    congr 2
    refine card_bij (fun α _ => α * τ) (fun α hα => ?_) (fun α _ β _ h => mul_right_cancel h) (fun β hβ => ⟨β * τ⁻¹, ?_, by simp⟩)
    · refine mem_filter.2 ⟨mem_univ _, relab_iff.2 fun a b => ?_⟩
      rw [hτ a b, (mem_filter.1 hα).2 (τ a) (τ b)]; rfl
    · refine mem_filter.2 ⟨mem_univ _, fun a b => ?_⟩
      have k := relab_iff.1 (mem_filter.1 hβ).2 (τ⁻¹ a) (τ⁻¹ b)
      rw [hτ, ais, ais] at k
      exact k
  rw [sum_congr rfl h1, ← sum_mul]
  congr 1
  have h2 := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin n)))) (f := fun β => relab β s)
    (t := univ.filter fun x => Quotient.mk S x = Quotient.mk S s) (fun β _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, Quotient.sound
      ((hS _ _).2 ⟨β⁻¹, fun a b => by
        have := relab_iff.1 (rfl : relab β s = relab β s) (β⁻¹ a) (β⁻¹ b)
        rw [ais, ais] at this; exact this.symm⟩)⟩))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h2
  rw [h2]; push_cast; rfl
end orbit

end
end QGCU
#print axioms QGCU.orbit_sum
#print axioms QGCU.Zi_eq
