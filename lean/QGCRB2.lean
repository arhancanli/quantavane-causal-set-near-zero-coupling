import QGCRFrame
import QGCRCost
import QGCREnt
import QGCDDens
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Range |b| <= 3/25: the costs of rows and of pairs add in one frame

`U` = elements with few neighbours in a set `T u` of the other part, `Z` = first elements of pairs `u, g u` without a common neighbour in `T u`;
no `T u` meets `U ∪ Z ∪ g Z`. `cst m d` is the exact cost of "at most `d` of `m`". -/

namespace QGCR
open Finset Filter QGCF QGCW QGCD
open scoped Classical
noncomputable section

/-- Number of subsets with at most `d` elements of a set of `m` elements. -/
def nsm (m d : ℕ) : ℕ := ∑ j ∈ range (d + 1), m.choose j

theorem nsm_eq {α : Type*} [DecidableEq α] (Q : Finset α) (d : ℕ) : (Q.powerset.filter fun S => S.card ≤ d).card = nsm Q.card d := by
  have e : (Q.powerset.filter fun S => S.card ≤ d) = (range (d + 1)).biUnion fun j => Q.powersetCard j := by
    ext S
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨fun h => ⟨_, Nat.lt_succ_of_le h.2, h.1, rfl⟩, fun ⟨j, h1, h2, h3⟩ => ⟨h2, by omega⟩⟩
  rw [e, card_biUnion fun i _ j _ h => Finset.pairwise_disjoint_powersetCard Q h]
  exact sum_congr rfl fun j _ => card_powersetCard j Q

theorem nsm_pos (m d : ℕ) : 0 < nsm m d := by
  have h : m.choose 0 ≤ nsm m d := single_le_sum (f := fun j => m.choose j) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.succ_pos d))
  rw [Nat.choose_zero_right] at h; omega

def cst (m d : ℕ) : ℝ := m - Real.logb 2 (nsm m d)

theorem cst_eq (m d : ℕ) : (2 : ℝ) ^ ((m : ℝ) - cst m d) = nsm m d := by
  unfold cst; rw [sub_sub_cancel, Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast nsm_pos m d)]

theorem cst_ge {y A B e t : ℝ} (h : Tri y A B) (hA1 : A ≤ 1) {m d : ℕ} (hd : (d : ℝ) ≤ e) (ht : t ≤ m) :
    (1 - A) * t - B * e ≤ cst m d := by
  have k := small_cost (e := e) (t := t) h hA1 (range m) hd (by rw [card_range]; exact ht)
  rw [nsm_eq, card_range, ← cst_eq m d] at k
  have := (Real.rpow_le_rpow_left_iff one_lt_two).1 k
  linarith

variable {n : ℕ}

theorem ed_inj2 {σ : Equiv.Perm (Fin n)} {u t u' t' : Fin n} (h : ed σ u t = ed σ u' t') (h1 : u ≠ t') : u = u' ∧ t = t' := by
  unfold ed at h
  split_ifs at h <;> obtain ⟨a, b⟩ := Prod.mk.inj h
  · exact ⟨a, b⟩
  · exact absurd a h1
  · exact absurd b h1
  · exact ⟨b, a⟩

theorem ed_cross {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {u t : Fin n} (h : ¬ (u ∈ A ↔ t ∈ A)) : ed σ u t ∈ cross σ A :=
  ed_mem (S := {u}) (O := {t}) (fun x hx y hy => by rw [mem_singleton.1 hx, mem_singleton.1 hy]; exact h) (mem_singleton_self u) (mem_singleton_self t)

structure Dat (A U Z : Finset (Fin n)) (g : Fin n → Fin n) (T : Fin n → Finset (Fin n)) : Prop where
  uz : ∀ u ∈ U, u ∉ Z
  gi : ∀ u ∈ Z, ∀ v ∈ Z, g u = g v → u = v
  gu : ∀ u ∈ Z, g u ∉ U ∧ g u ∉ Z ∧ (g u ∈ A ↔ u ∈ A)
  opp : ∀ u, u ∈ U ∨ u ∈ Z → ∀ t ∈ T u, ¬ (u ∈ A ↔ t ∈ A)
  out : ∀ u, u ∈ U ∨ u ∈ Z → ∀ t ∈ T u, t ∉ U ∧ t ∉ Z ∧ ∀ z ∈ Z, g z ≠ t

def hds (g : Fin n → Fin n) : Fin n ⊕ Fin n → Finset (Fin n) := Sum.elim (fun u => {u}) fun u => {u, g u}
def ix : Fin n ⊕ Fin n → Fin n := Sum.elim id id
def bB (σ : Equiv.Perm (Fin n)) (g : Fin n → Fin n) (T : Fin n → Finset (Fin n)) (i : Fin n ⊕ Fin n) : Rel n :=
  (hds g i).biUnion fun x => (T (ix i)).image (ed σ x)

theorem mem_bB {σ : Equiv.Perm (Fin n)} {g : Fin n → Fin n} {T : Fin n → Finset (Fin n)} {i : Fin n ⊕ Fin n} {p : Fin n × Fin n} :
    p ∈ bB σ g T i ↔ ∃ x ∈ hds g i, ∃ t ∈ T (ix i), ed σ x t = p := by simp only [bB, mem_biUnion, mem_image]

theorem hds_l {g : Fin n → Fin n} {u x : Fin n} (h : x ∈ hds g (Sum.inl u)) : x = u := mem_singleton.1 h
theorem hds_r {g : Fin n → Fin n} {u x : Fin n} (h : x ∈ hds g (Sum.inr u)) : x = u ∨ x = g u :=
  (mem_insert.1 h).imp id fun k => mem_singleton.1 k

variable {σ : Equiv.Perm (Fin n)} {A U Z : Finset (Fin n)} {g : Fin n → Fin n} {T : Fin n → Finset (Fin n)}

theorem Dat.heads (h : Dat A U Z g T) : ∀ i ∈ U.disjSum Z, ∀ x ∈ hds g i, (x ∈ U ∨ x ∈ Z ∨ ∃ z ∈ Z, g z = x) ∧
    ∀ t ∈ T (ix i), ¬ (x ∈ A ↔ t ∈ A) ∧ (t ∉ U ∧ t ∉ Z ∧ ∀ z ∈ Z, g z ≠ t) := by
  rintro (u | u) hi x hx
  · have hu := Finset.inl_mem_disjSum.1 hi
    rw [hds_l hx]
    exact ⟨Or.inl hu, fun t ht => ⟨h.opp u (Or.inl hu) t ht, h.out u (Or.inl hu) t ht⟩⟩
  · have hu := Finset.inr_mem_disjSum.1 hi
    have hT : ∀ t ∈ T u, _ := fun t ht => And.intro (h.opp u (Or.inr hu) t ht) (h.out u (Or.inr hu) t ht)
    rcases hds_r hx with e | e
    · rw [e]; exact ⟨Or.inr (Or.inl hu), hT⟩
    · rw [e]
      exact ⟨Or.inr (Or.inr ⟨u, hu, rfl⟩), fun t ht => ⟨by rw [(h.gu u hu).2.2]; exact (hT t ht).1, (hT t ht).2⟩⟩

theorem Dat.sep (h : Dat A U Z g T) : ∀ i ∈ U.disjSum Z, ∀ j ∈ U.disjSum Z, ∀ x ∈ hds g i, ∀ y ∈ hds g j, ∀ t ∈ T (ix i), ∀ t' ∈ T (ix j),
    ed σ x t = ed σ y t' → x = y ∧ t = t' := by
  intro i hi j hj x hx y hy t ht t' ht' e
  refine ed_inj2 e fun k => ?_
  obtain ⟨-, a1, a2, a3⟩ := (h.heads j hj y hy).2 t' ht'
  rcases (h.heads i hi x hx).1 with b | b | ⟨z, b, c⟩
  · exact a1 (k ▸ b)
  · exact a2 (k ▸ b)
  · exact a3 z b (c.trans k)

theorem Dat.hdj (h : Dat A U Z g T) : ∀ i ∈ U.disjSum Z, ∀ j ∈ U.disjSum Z, ∀ x, x ∈ hds g i → x ∈ hds g j → i = j := by
  rintro (u | u) hu (v | v) hv x hx hy
  · rw [← hds_l hx, ← hds_l hy]
  · have hu := Finset.inl_mem_disjSum.1 hu; have hv := Finset.inr_mem_disjSum.1 hv
    have e := hds_l hx
    rcases hds_r hy with k | k
    · exact absurd hv (h.uz v (by rw [← k, e]; exact hu))
    · exact absurd hu (by rw [← e, k]; exact (h.gu v hv).1)
  · have hu := Finset.inr_mem_disjSum.1 hu; have hv := Finset.inl_mem_disjSum.1 hv
    have e := hds_l hy
    rcases hds_r hx with k | k
    · exact absurd hu (h.uz u (by rw [← k, e]; exact hv))
    · exact absurd hv (by rw [← e, k]; exact (h.gu u hu).1)
  · have hu := Finset.inr_mem_disjSum.1 hu; have hv := Finset.inr_mem_disjSum.1 hv
    rcases hds_r hx with k | k <;> rcases hds_r hy with l | l
    · rw [← k, ← l]
    · exact absurd hu (by rw [← k, l]; exact (h.gu v hv).2.1)
    · exact absurd hv (by rw [← l, k]; exact (h.gu u hu).2.1)
    · rw [h.gi u hu v hv (k.symm.trans l)]

/-- Admissible traces on a block, and their cost. -/
def QL (σ : Equiv.Perm (Fin n)) (g : Fin n → Fin n) (T : Fin n → Finset (Fin n)) (d : Fin n → ℕ) (u : Fin n) : Finset (Rel n) :=
  (bB σ g T (Sum.inl u)).powerset.filter fun S => S.card ≤ d u
def QR' (σ : Equiv.Perm (Fin n)) (g : Fin n → Fin n) (T : Fin n → Finset (Fin n)) (u : Fin n) : Finset (Rel n) :=
  (bB σ g T (Sum.inr u)).powerset.filter fun R => ∀ t ∈ T u, ¬ (ed σ u t ∈ R ∧ ed σ (g u) t ∈ R)

theorem QL_card (h : Dat A U Z g T) (d : Fin n → ℕ) {u : Fin n} (hu : u ∈ U) :
    ((QL σ g T d u).card : ℝ) ≤ (2 : ℝ) ^ (((bB σ g T (Sum.inl u)).card : ℝ) - cst (T u).card (d u)) := by
  have hi := Finset.inl_mem_disjSum (t := Z).2 hu
  have e : (bB σ g T (Sum.inl u)).card = (T u).card := by
    have : bB σ g T (Sum.inl u) = (T u).image (ed σ u) := singleton_biUnion
    rw [this]
    exact card_image_of_injOn fun t ht t' ht' e =>
      (h.sep _ hi _ hi u (mem_singleton_self u) u (mem_singleton_self u) t ht t' ht' e).2
  unfold QL
  rw [nsm_eq, e, cst_eq]

theorem QR_card (h : Dat A U Z g T) {u : Fin n} (hu : u ∈ Z) :
    ((QR' σ g T u).card : ℝ) ≤ (2 : ℝ) ^ (((bB σ g T (Sum.inr u)).card : ℝ) - 83 / 200 * ((T u).card : ℝ)) := by
  have hi := Finset.inr_mem_disjSum (s := U).2 hu
  have m1 : u ∈ hds g (Sum.inr u) := mem_insert_self _ _
  have m2 : g u ∈ hds g (Sum.inr u) := mem_insert_of_mem (mem_singleton_self _)
  have p := h.sep (σ := σ) _ hi _ hi
  unfold QR'
  refine le_trans (le_of_eq ?_) (pair_cost (C := bB σ g T (Sum.inr u)) (T := T u) (f := ed σ u) (g := ed σ (g u)) (fun t ht => mem_bB.2 ⟨u, m1, t, ht, rfl⟩) (fun t ht => mem_bB.2 ⟨g u, m2, t, ht, rfl⟩)
    (fun s hs t ht hst => ⟨fun e => hst (p u m1 u m1 s hs t ht e).2, fun e => hst (p _ m2 _ m2 s hs t ht e).2⟩)
    fun s hs t ht e => (h.gu u hu).2.1 ((p u m1 _ m2 s hs t ht e).1 ▸ hu))
  refine congrArg (fun S : Finset (Rel n) => (S.card : ℝ)) ?_
  ext R; simp only [mem_filter]

/-- **Costs add**, rows and pairs. -/
theorem blocks_count (h : Dat A U Z g T) (d : Fin n → ℕ) :
    (((cross σ A).powerset.filter fun R => (∀ u ∈ U, ((T u).filter fun t => Aj R u t).card ≤ d u) ∧
      ∀ u ∈ Z, ∀ t ∈ T u, ¬ (Aj R u t ∧ Aj R (g u) t)).card : ℝ) ≤
      (2 : ℝ) ^ (((cross σ A).card : ℝ) - (∑ u ∈ U, cst (T u).card (d u) + ∑ u ∈ Z, 83 / 200 * ((T u).card : ℝ))) := by
  have k := add_cost (bB σ g T) (Sum.elim (QL σ g T d) (QR' σ g T))
    (Sum.elim (fun u => cst (T u).card (d u)) fun u => 83 / 200 * ((T u).card : ℝ)) (U.disjSum Z) (cross σ A)
    (fun i hi p hp => by
      obtain ⟨x, hx, t, ht, rfl⟩ := mem_bB.1 hp
      exact ed_cross ((h.heads i hi x hx).2 t ht).1)
    (fun i hi j hj hij => disjoint_left.2 fun p hp hq => by
      obtain ⟨x, hx, t, ht, e⟩ := mem_bB.1 hp
      obtain ⟨y, hy, t', ht', e'⟩ := mem_bB.1 hq
      have := (h.sep i hi j hj x hx y hy t ht t' ht' (e.trans e'.symm)).1
      exact hij (h.hdj i hi j hj x hx (this ▸ hy)))
    (by
      rintro (u | u) hi
      · exact QL_card h d (Finset.inl_mem_disjSum.1 hi)
      · exact QR_card h (Finset.inr_mem_disjSum.1 hi))
  rw [sum_disjSum] at k
  refine (Nat.cast_le.2 (card_le_card fun R hR => ?_)).trans k
  obtain ⟨a1, a2, a3⟩ := mem_filter.1 hR
  simp only [mem_filter]
  refine ⟨a1, ?_⟩
  rintro (u | u) hi
  · refine mem_filter.2 ⟨mem_powerset.2 inter_subset_right, ?_⟩
    have b0 : R ∩ bB σ g T (Sum.inl u) ⊆ ((T u).filter fun t => Aj R u t).image (ed σ u) := fun p hp => by
      obtain ⟨b1, b2⟩ := mem_inter.1 hp
      obtain ⟨x, hx, t, ht, e⟩ := mem_bB.1 b2
      rw [hds_l hx] at e
      exact mem_image.2 ⟨t, mem_filter.2 ⟨ht, aj_of_ed (σ := σ) (by rw [e]; exact b1)⟩, e⟩
    exact ((card_le_card b0).trans card_image_le).trans (a2 u (Finset.inl_mem_disjSum.1 hi))
  · exact mem_filter.2 ⟨mem_powerset.2 inter_subset_right, fun t ht q =>
      a3 u (Finset.inr_mem_disjSum.1 hi) t ht ⟨aj_of_ed (mem_inter.1 q.1).1, aj_of_ed (mem_inter.1 q.2).1⟩⟩

end
end QGCR
#print axioms QGCR.blocks_count
