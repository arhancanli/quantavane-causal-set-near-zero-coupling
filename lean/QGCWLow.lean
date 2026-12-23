import QGCWM

/-! # Expansion of the degree condition, and the complete exact formula

`low_expand`: "no element of `O` is low" becomes a signed sum over sets `D` of low elements; the elements of a set `Y`
(the partners) keep their condition. After that the links outside `X ∪ Y ∪ D` are free. `Z_total` is the whole
expansion: main term, terms with at least one exceptional element, exceptional diagrams. -/

namespace QGCW
open Finset
open scoped Classical
noncomputable section
section gen
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem free_sum (F1 F2 : Finset (V × V)) (hd : Disjoint F1 F2) (c : Finset (V × V) → Prop) (z : ℂ) :
    ∑ S ∈ (F1 ∪ F2).powerset.filter (fun S => c (S ∩ F1)), z ^ S.card =
      ∑ S ∈ F1.powerset.filter c, z ^ S.card * (1 + z) ^ F2.card := by
  have h1 : (1 + z) ^ F2.card = ∑ S ∈ F2.powerset, z ^ S.card := by
    rw [add_comm, ← Finset.sum_pow_mul_eq_add_pow]; simp
  simp only [h1, mul_sum]
  rw [← sum_product' (F1.powerset.filter c) F2.powerset (fun S S' => z ^ S.card * z ^ S'.card)]
  have hsp : ∀ S ⊆ F1 ∪ F2, (S ∩ F1) ∪ (S ∩ F2) = S := fun S hS => by
    rw [← inter_union_distrib_left]; exact inter_eq_left.2 hS
  have hdj : ∀ A ⊆ F1, ∀ B ⊆ F2, Disjoint A B := fun A hA B hB => disjoint_of_subset_left hA (disjoint_of_subset_right hB hd)
  have i1 : ∀ A ⊆ F1, ∀ B ⊆ F2, (A ∪ B) ∩ F1 = A := fun A hA B hB => by
    rw [union_inter_distrib_right, inter_eq_left.2 hA, disjoint_iff_inter_eq_empty.1 ((hdj F1 subset_rfl B hB).symm), union_empty]
  have i2 : ∀ A ⊆ F1, ∀ B ⊆ F2, (A ∪ B) ∩ F2 = B := fun A hA B hB => by
    rw [union_inter_distrib_right, inter_eq_left.2 hB, disjoint_iff_inter_eq_empty.1 (hdj A hA F2 subset_rfl), empty_union]
  refine sum_nbij' (fun S => (S ∩ F1, S ∩ F2)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h2, h3⟩ := mem_filter.1 hS
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 inter_subset_right, h3⟩, mem_powerset.2 inter_subset_right⟩
  · rintro ⟨A, B⟩ h
    obtain ⟨h2, h3⟩ := mem_product.1 h
    obtain ⟨h4, h5⟩ := mem_filter.1 h2
    have h4' := mem_powerset.1 h4; have h3' := mem_powerset.1 h3
    refine mem_filter.2 ⟨mem_powerset.2 (union_subset_union h4' h3'), ?_⟩
    show c ((A ∪ B) ∩ F1)
    rw [i1 A h4' B h3']; exact h5
  · intro S hS; exact hsp S (mem_powerset.1 (mem_filter.1 hS).1)
  · rintro ⟨A, B⟩ h
    obtain ⟨h2, h3⟩ := mem_product.1 h
    have h4' := mem_powerset.1 (mem_filter.1 h2).1; have h3' := mem_powerset.1 h3
    exact Prod.ext (i1 A h4' B h3') (i2 A h4' B h3')
  · intro S hS
    have h2 := mem_powerset.1 (mem_filter.1 hS).1
    rw [← pow_add, ← card_union_of_disjoint (hdj _ inter_subset_right _ inter_subset_right), hsp S h2]

theorem nb_union_touch {J S : Finset (V × V)} {B : Finset V} {u : V} (hu : u ∈ B) :
    nb (J ∪ S) u = nb (J ∪ touch S B) u := by
  ext w; simp only [mem_nb, mem_union, mem_touch]; tauto

/-- Low / kept conditions on the exposed set. -/
def LowC (d : ℕ) (J : Finset (V × V)) (Y D : Finset V) (S : Finset (V × V)) : Prop :=
  (∀ u ∈ D, (nb (J ∪ S) u).card < d) ∧ ∀ u ∈ Y, d ≤ (nb (J ∪ S) u).card

theorem low_expand (F J : Finset (V × V)) {O Y : Finset V} (hY : Y ⊆ O) (d : ℕ) (z : ℂ) :
    ∑ S ∈ F.powerset.filter (fun S => ∀ u ∈ O, d ≤ (nb (J ∪ S) u).card), z ^ S.card =
    ∑ D ∈ (O \ Y).powerset, (-1) ^ D.card * ∑ S ∈ (touch F (Y ∪ D)).powerset.filter (LowC d J Y D),
      z ^ S.card * (1 + z) ^ (F \ touch F (Y ∪ D)).card := by
  -- the sum over `S` for one `D`
  have h1 : ∀ D ∈ (O \ Y).powerset, ∑ S ∈ (touch F (Y ∪ D)).powerset.filter (LowC d J Y D),
      z ^ S.card * (1 + z) ^ (F \ touch F (Y ∪ D)).card = ∑ S ∈ F.powerset.filter (LowC d J Y D), z ^ S.card := by
    intro D _
    rw [← free_sum _ _ disjoint_sdiff, union_sdiff_of_subset (touch_sub _ _)]
    refine sum_congr (filter_congr fun S hS => ?_) fun _ _ => rfl
    have h2 : S ∩ touch F (Y ∪ D) = touch S (Y ∪ D) := by
      ext ⟨a, b⟩; rw [mem_inter, mem_touch, mem_touch]
      have h3 : (a, b) ∈ S → (a, b) ∈ F := fun h => mem_powerset.1 hS h
      tauto
    rw [h2]; unfold LowC
    have h3 : ∀ u ∈ Y ∪ D, nb (J ∪ S) u = nb (J ∪ touch S (Y ∪ D)) u := fun u hu => nb_union_touch hu
    constructor
    · rintro ⟨h4, h5⟩
      exact ⟨fun u hu => by rw [h3 u (mem_union_right _ hu)]; exact h4 u hu,
        fun u hu => by rw [h3 u (mem_union_left _ hu)]; exact h5 u hu⟩
    · rintro ⟨h4, h5⟩
      exact ⟨fun u hu => by rw [← h3 u (mem_union_right _ hu)]; exact h4 u hu,
        fun u hu => by rw [← h3 u (mem_union_left _ hu)]; exact h5 u hu⟩
  have h1' : ∑ D ∈ (O \ Y).powerset, (-1 : ℂ) ^ D.card * ∑ S ∈ (touch F (Y ∪ D)).powerset.filter (LowC d J Y D),
      z ^ S.card * (1 + z) ^ (F \ touch F (Y ∪ D)).card =
      ∑ D ∈ (O \ Y).powerset, ∑ S ∈ F.powerset, (-1 : ℂ) ^ D.card * (if LowC d J Y D S then z ^ S.card else 0) :=
    sum_congr rfl fun D hD => by rw [h1 D hD, sum_filter, mul_sum]
  rw [h1', sum_comm, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  obtain ⟨L, hL⟩ : ∃ L, L = (O \ Y).filter fun u => (nb (J ∪ S) u).card < d := ⟨_, rfl⟩
  have h2 : ∑ D ∈ (O \ Y).powerset, (-1 : ℂ) ^ D.card * (if LowC d J Y D S then z ^ S.card else 0) =
      ∑ D ∈ L.powerset, (-1 : ℂ) ^ D.card * (if ∀ u ∈ Y, d ≤ (nb (J ∪ S) u).card then z ^ S.card else 0) := by
    symm
    refine (sum_congr rfl fun D hD => ?_).trans (sum_subset (powerset_mono.2 (hL ▸ filter_subset _ _)) fun D hD hn => ?_)
    · have h3 : ∀ u ∈ D, (nb (J ∪ S) u).card < d := fun u hu => by
        have := mem_powerset.1 hD hu; rw [hL] at this; exact (mem_filter.1 this).2
      have h4 : LowC d J Y D S ↔ ∀ u ∈ Y, d ≤ (nb (J ∪ S) u).card := ⟨fun h => h.2, fun h => ⟨h3, h⟩⟩
      simp only [h4]
    · rw [if_neg, mul_zero]
      intro h
      exact hn (mem_powerset.2 fun u hu => by rw [hL]; exact mem_filter.2 ⟨mem_powerset.1 hD hu, h.1 u hu⟩)
  have h3 : ∑ D ∈ L.powerset, (-1 : ℂ) ^ D.card = if L = ∅ then 1 else 0 := by
    have := Finset.sum_powerset_neg_one_pow_card (x := L)
    have h4 : ((∑ m ∈ L.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℂ) = ((if L = ∅ then 1 else 0 : ℤ) : ℂ) := by rw [this]
    push_cast at h4; exact h4
  rw [h2, ← sum_mul, h3]
  by_cases h4 : ∀ u ∈ O, d ≤ (nb (J ∪ S) u).card
  · have h5 : L = ∅ := by
      rw [hL]; exact filter_eq_empty_iff.2 fun u hu => not_lt.2 (h4 u (mem_sdiff.1 hu).1)
    rw [if_pos h4, if_pos h5, if_pos fun u hu => h4 u (hY hu), one_mul]
  · rw [if_neg h4]
    by_cases h5 : L = ∅
    · rw [if_pos h5, one_mul, if_neg]
      intro h6
      refine h4 fun u hu => ?_
      by_cases h7 : u ∈ Y
      · exact h6 u h7
      · rw [hL] at h5
        exact not_lt.1 (filter_eq_empty_iff.1 h5 (mem_sdiff.2 ⟨hu, h7⟩))
    · rw [if_neg h5, zero_mul]

/-- One term of the expansion. `J`: edges touching `X`; `S`: free edges touching `Y ∪ D`. -/
def term (d k0 : ℕ) (Y : Finset V → (V → ℤ) → Finset (V × V) → Finset V) (z : ℂ) (X : Finset V) (t : V → ℤ)
    (J : Finset (V × V)) (D : Finset V) : ℂ :=
  (psiJ d k0 X t J : ℂ) * z ^ J.card * ((-1) ^ D.card *
    ∑ S ∈ (touch (Fr J t Xᶜ) (Y X t J ∪ D)).powerset.filter (LowC d J (Y X t J) D),
      z ^ S.card * (1 + z) ^ (Fr J t Xᶜ \ touch (Fr J t Xᶜ) (Y X t J ∪ D)).card)

theorem term_sum (d k0 : ℕ) (Y : Finset V → (V → ℤ) → Finset (V × V) → Finset V) (hY : ∀ X t J, Y X t J ⊆ Xᶜ)
    (z : ℂ) (X : Finset V) (t : V → ℤ) (J : Finset (V × V)) : (psiJ d k0 X t J : ℂ) * z ^ J.card *
      ∑ S ∈ (Fr J t Xᶜ).powerset.filter (fun S => ∀ u, u ∉ X → d ≤ (nb (J ∪ S) u).card), z ^ S.card =
      ∑ D ∈ (Xᶜ \ Y X t J).powerset, term d k0 Y z X t J D := by
  have h2 := low_expand (Fr J t Xᶜ) J (hY X t J) d z
  have h3 : (Fr J t Xᶜ).powerset.filter (fun S => ∀ u, u ∉ X → d ≤ (nb (J ∪ S) u).card) =
      (Fr J t Xᶜ).powerset.filter (fun S => ∀ u ∈ Xᶜ, d ≤ (nb (J ∪ S) u).card) := by
    ext S; simp only [mem_filter, mem_compl]
  rw [h3, h2, mul_sum]; rfl

theorem psiJ_empty (d k0 : ℕ) {t : V → ℤ} (ht : ∀ v, 0 ≤ t v ∧ t v ≤ 3) : psiJ d k0 (∅ : Finset V) t ∅ = 1 := by
  have h0 : ∀ {a b : V}, ¬ Rp (∅ : Finset (V × V)) a b := fun h => by
    obtain ⟨m, h1, -⟩ := Relation.TransGen.head'_iff.1 h; exact absurd h1 (notMem_empty _)
  unfold psiJ alt
  rw [powerset_empty, sum_singleton, if_pos]
  · simp
  · refine ⟨t, univ, ⟨by simp, ⟨0, fun v _ => by have := ht v; omega⟩, fun u _ h => absurd h (notMem_empty _),
      ⟨fun u v e => absurd e (notMem_empty _), ⟨fun x _ y _ p => ?_, fun x _ y _ p q e => absurd (touch_sub _ _ e) (notMem_empty _)⟩⟩⟩,
      by simp, 0, fun v _ => by ring⟩
    exact absurd (Rp_mono (touch_sub _ _) p) h0

theorem Fr_empty (t : V → ℤ) (W : Finset V) : Fr (∅ : Finset (V × V)) t W = Es t W := by
  have h0 : ∀ {a b : V}, ¬ Rp (∅ : Finset (V × V)) a b := fun h => by
    obtain ⟨m, h1, -⟩ := Relation.TransGen.head'_iff.1 h; exact absurd h1 (notMem_empty _)
  exact filter_true_of_mem fun e _ => ⟨h0, fun p q h => absurd h (notMem_empty _)⟩

end gen

variable {n : ℕ}

/-- **The complete exact expansion.** For every choice of a set `Y X t J ⊆ Xᶜ` of partners (empty for `X = ∅`):
main term + terms with `X ∪ D ≠ ∅` + exceptional diagrams. -/
theorem Z_total (d k0 n : ℕ) (Y : Finset (Fin n) → (Fin n → ℤ) → Finset (Fin n × Fin n) → Finset (Fin n))
    (hY : ∀ X t J, Y X t J ⊆ Xᶜ) (hY0 : ∀ t J, Y ∅ t J = ∅) (z : ℂ) : Z n z = M n z +
    ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
      ∑ D ∈ (Xᶜ \ Y X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term d k0 Y z X t J D +
    ∑ H ∈ (diags n).filter (fun H => ¬ Good d k0 H),
      (1 - ∑ X : Finset (Fin n), ∑ t ∈ Lev Xᶜ, (psi d k0 X t H : ℂ)) * z ^ H.card := by
  rw [Z_expand d k0]
  congr 1
  have h1 : ∀ (X : Finset (Fin n)) (t : Fin n → ℤ), ∑ H ∈ diags n, (psi d k0 X t H : ℂ) * z ^ H.card =
      ∑ J ∈ univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J X = J),
        ∑ D ∈ (Xᶜ \ Y X t J).powerset, term d k0 Y z X t J D := by
    intro X t
    unfold diags
    rw [sum_psi]
    refine sum_congr rfl fun J _ => ?_
    convert term_sum d k0 Y hY z X t J using 3
  have h3 : ∀ (X : Finset (Fin n)) (t : Fin n → ℤ) (J : Finset (Fin n × Fin n)),
      ∑ D ∈ (Xᶜ \ Y X t J).powerset, term d k0 Y z X t J D =
      (if X = ∅ then term d k0 Y z X t J ∅ else 0) +
      ∑ D ∈ (Xᶜ \ Y X t J).powerset.filter (fun D => ¬ (X = ∅ ∧ D = ∅)), term d k0 Y z X t J D := by
    intro X t J
    rw [← sum_filter_add_sum_filter_not _ (fun D => X = ∅ ∧ D = ∅)]
    congr 1
    by_cases hX : X = ∅
    · rw [if_pos hX, sum_filter]
      simp only [hX, true_and]
      rw [sum_ite_eq', if_pos (empty_mem_powerset _)]
    · rw [if_neg hX]
      exact sum_eq_zero fun D hD => absurd (mem_filter.1 hD).2.1 hX
  simp only [h1, h3, sum_add_distrib]
  congr 1
  rw [sum_eq_single (∅ : Finset (Fin n)) (fun X _ hX => by simp [hX]) (fun h => absurd (mem_univ _) h), compl_empty]
  unfold M
  refine sum_congr rfl fun t ht => ?_
  have h4 : univ.filter (fun J : Finset (Fin n × Fin n) => IsDiag J ∧ touch J ∅ = J) = {∅} := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; rw [← h]; simp [touch]
    · rintro rfl
      refine ⟨⟨fun a h => ?_, fun p q h => absurd h (notMem_empty _)⟩, by simp [touch]⟩
      obtain ⟨m, h1, -⟩ := Relation.TransGen.head'_iff.1 h; exact absurd h1 (notMem_empty _)
  rw [h4, sum_singleton, if_pos rfl]
  unfold term
  rw [hY0, psiJ_empty d k0 (mem_Lev.1 ht).1, compl_empty, Fr_empty]
  have h5 : touch (Es t univ) (∅ ∪ ∅) = ∅ := by simp [touch]
  rw [h5, sdiff_empty]
  have h6 : (∅ : Finset (Finset (Fin n × Fin n))) = ∅ := rfl
  rw [powerset_empty, filter_true_of_mem (fun S _ => ⟨fun u h => absurd h (notMem_empty _), fun u h => absurd h (notMem_empty _)⟩)]
  simp

end
end QGCW
#print axioms QGCW.low_expand
#print axioms QGCW.Z_total
