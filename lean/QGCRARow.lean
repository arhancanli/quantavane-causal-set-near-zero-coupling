import QGCRAWrong
import QGCREnt
import QGCDAdm
import QGCWsNum

/-! # Wrong neighbours, part 2 (paper, Lemma "M" (b)): number of rows of an element with fewer than `0.095 n` standard neighbours

Six ranges of `p`, tangent lines; gain `0.056` (the constant `G_a` of the paper). `rowT`: rows whose wrong neighbours lie in a given set. -/

namespace QGCR
open Finset QGCW QGCD
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Wrong neighbours in a row. -/
def NsS (t : V → ℤ) (Th : Finset V) (i : ℤ) (r : Finset V × Finset V) : Finset V :=
  Th.filter fun w => (w ∈ r.1 ∧ t w ≠ i + 1) ∨ (w ∈ r.2 ∧ t w ≠ i - 1)

theorem key1 {t : V → ℤ} {Th : Finset V} {i : ℤ} {r : Finset V × Finset V} (h : r.1 ⊆ Th) (w : V) :
    w ∈ r.1 ↔ (w ∈ StS t Th i r ∧ t w = i + 1) ∨ w ∈ r.1 ∩ NsS t Th i r := by
  rw [StS, NsS, mem_inter, mem_filter, mem_filter, StdR]
  constructor
  · intro hw
    by_cases k : t w = i + 1
    · exact Or.inl ⟨⟨h hw, Or.inl ⟨hw, k⟩⟩, k⟩
    · exact Or.inr ⟨hw, h hw, Or.inl ⟨hw, k⟩⟩
  · rintro (⟨⟨-, ⟨a, -⟩ | ⟨-, b⟩⟩, c⟩ | ⟨a, -⟩)
    · exact a
    · omega
    · exact a

theorem key2 {t : V → ℤ} {Th : Finset V} {i : ℤ} {r : Finset V × Finset V} (h : r.2 ⊆ Th) (hd : Disjoint r.1 r.2) (w : V) :
    w ∈ r.2 ↔ (w ∈ StS t Th i r ∧ t w = i - 1) ∨ (w ∈ NsS t Th i r ∧ w ∉ r.1 ∩ NsS t Th i r) := by
  rw [StS, NsS, mem_inter, mem_filter, mem_filter, StdR]
  constructor
  · intro hw
    have hn : w ∉ r.1 := fun k => disjoint_left.1 hd k hw
    by_cases k : t w = i - 1
    · exact Or.inl ⟨⟨h hw, Or.inr ⟨hw, k⟩⟩, k⟩
    · exact Or.inr ⟨⟨h hw, Or.inr ⟨hw, k⟩⟩, fun a => hn a.1⟩
  · rintro (⟨⟨-, ⟨-, b⟩ | ⟨a, -⟩⟩, c⟩ | ⟨⟨a1, a2⟩, b⟩)
    · omega
    · exact a
    · rcases a2 with a2 | a2
      · exact absurd ⟨a2.1, a1, Or.inl a2⟩ b
      · exact a2.1

/-- A row is determined by the standard part, the wrong part and the upper wrong part. -/
def code (t : V → ℤ) (Th : Finset V) (i : ℤ) (r : Finset V × Finset V) : Finset V × ((_ : Finset V) × Finset V) :=
  (StS t Th i r, ⟨NsS t Th i r, r.1 ∩ NsS t Th i r⟩)

theorem code_inj {t : V → ℤ} {Th : Finset V} {i : ℤ} {r r' : Finset V × Finset V} (h : r ∈ Th.powerset ×ˢ Th.powerset) (hd : Disjoint r.1 r.2)
    (h' : r' ∈ Th.powerset ×ˢ Th.powerset) (hd' : Disjoint r'.1 r'.2) (e : code t Th i r = code t Th i r') : r = r' := by
  simp only [code, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at e
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨a, b⟩ := mem_product.1 h; obtain ⟨a', b'⟩ := mem_product.1 h'
  refine Prod.ext (Finset.ext fun w => ?_) (Finset.ext fun w => ?_)
  · rw [key1 (t := t) (i := i) (mem_powerset.1 a) w, key1 (t := t) (i := i) (mem_powerset.1 a') w, e1, e3]
  · rw [key2 (t := t) (i := i) (mem_powerset.1 b) hd w, key2 (t := t) (i := i) (mem_powerset.1 b') hd' w, e1, e3, e2]

theorem StS_side (t : V → ℤ) (Th : Finset V) (i : ℤ) (r : Finset V × Finset V) : StS t Th i r ⊆ side t Th i := fun w hw => by
  obtain ⟨a, b⟩ := mem_filter.1 hw
  refine mem_filter.2 ⟨a, ?_⟩
  rw [Int.odd_iff]; rcases b with ⟨-, b⟩ | ⟨-, b⟩ <;> omega

/-- Rows with at most `s` standard and at most `M` wrong neighbours, the latter in the other side. -/
def rowW (t : V → ℤ) (Th : Finset V) (i : ℤ) (M s : ℕ) : Finset (Finset V × Finset V) :=
  (Th.powerset ×ˢ Th.powerset).filter fun r => Disjoint r.1 r.2 ∧ (StS t Th i r).card ≤ s ∧ (NsS t Th i r).card ≤ M ∧ ∀ w ∈ NsS t Th i r, Even (t w - i)

/-- Rows whose wrong neighbours lie in `W'`. -/
def rowT (t : V → ℤ) (Th : Finset V) (i : ℤ) (W' : Finset V) : Finset (Finset V × Finset V) :=
  (Th.powerset ×ˢ Th.powerset).filter fun r => Disjoint r.1 r.2 ∧ NsS t Th i r ⊆ W'

theorem mem_rowW {t : V → ℤ} {Th : Finset V} {i : ℤ} {M s : ℕ} {r : Finset V × Finset V} : r ∈ rowW t Th i M s ↔ r ∈ Th.powerset ×ˢ Th.powerset ∧
    Disjoint r.1 r.2 ∧ (StS t Th i r).card ≤ s ∧ (NsS t Th i r).card ≤ M ∧ ∀ w ∈ NsS t Th i r, Even (t w - i) := mem_filter

theorem rowW_card (t : V → ℤ) (Th : Finset V) (i : ℤ) (M s : ℕ) : (rowW t Th i M s).card ≤
    ((side t Th i).powerset.filter fun A => A.card ≤ s).card * (((side t Th (i + 1)).powerset.filter fun A => A.card ≤ M).card * 2 ^ M) := by
  have h1 : (rowW t Th i M s).card ≤ (((side t Th i).powerset.filter fun A => A.card ≤ s) ×ˢ
      (((side t Th (i + 1)).powerset.filter fun A => A.card ≤ M).sigma fun A => A.powerset)).card := by
    refine card_le_card_of_injOn (code t Th i) (fun r hr => ?_) fun r hr r' hr' e => ?_
    · obtain ⟨-, -, h3, h4, h5⟩ := mem_filter.1 (mem_coe.1 hr)
      refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 (StS_side t Th i r), h3⟩, mem_sigma.2 ⟨mem_filter.2
        ⟨mem_powerset.2 fun w hw => mem_filter.2 ⟨(mem_filter.1 hw).1, ?_⟩, h4⟩, mem_powerset.2 inter_subset_right⟩⟩)
      have := h5 w hw; rw [Int.even_iff] at this; rw [Int.odd_iff]; omega
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 (mem_coe.1 hr)
      obtain ⟨h1', h2', -⟩ := mem_filter.1 (mem_coe.1 hr')
      exact code_inj h1 h2 h1' h2' e
  refine h1.trans ?_
  rw [card_product, card_sigma]
  refine Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (2 ^ M) fun A hA => ?_).trans (le_of_eq (smul_eq_mul _ _)))
  rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) (mem_filter.1 hA).2

theorem rowT_card (t : V → ℤ) (Th : Finset V) (i : ℤ) (W' : Finset V) : (rowT t Th i W').card ≤ 2 ^ (side t Th i).card * 3 ^ W'.card := by
  have h1 : (rowT t Th i W').card ≤ ((side t Th i).powerset ×ˢ (W'.powerset.sigma fun A => A.powerset)).card := by
    refine card_le_card_of_injOn (code t Th i) (fun r hr => ?_) fun r hr r' hr' e => ?_
    · obtain ⟨-, -, h3⟩ := mem_filter.1 (mem_coe.1 hr)
      exact mem_coe.2 (mem_product.2 ⟨mem_powerset.2 (StS_side t Th i r), mem_sigma.2 ⟨mem_powerset.2 h3, mem_powerset.2 inter_subset_right⟩⟩)
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 (mem_coe.1 hr)
      obtain ⟨h1', h2', -⟩ := mem_filter.1 (mem_coe.1 hr')
      exact code_inj h1 h2 h1' h2' e
  refine h1.trans (le_of_eq ?_)
  rw [card_product, card_sigma, card_powerset]
  congr 1
  have h2 := sum_pow_card W' (2 : ℝ)
  simp only [card_powerset]
  have h3 : (((∑ A ∈ W'.powerset, 2 ^ A.card : ℕ)) : ℝ) = ((3 ^ W'.card : ℕ) : ℝ) := by push_cast; rw [h2]; norm_num
  exact_mod_cast h3

theorem rowW_le {t : V → ℤ} {Th : Finset V} {i : ℤ} {M s : ℕ} {y1 A1 B1 y2 A2 B2 p r N μ g : ℝ} (h1 : Tri y1 A1 B1) (h2 : Tri y2 A2 B2)
    (hi : ∀ j, ((side t Th j).card : ℝ) ≤ μ) (hs : (s : ℝ) ≤ p * N) (hM : (M : ℝ) ≤ r * N) (a1 : 0 ≤ A1) (a2 : 0 ≤ A2) (ha : A1 + A2 ≤ 1)
    (hμ : 478 / 1000 * N ≤ μ) (N0 : 0 ≤ N) (hg : g ≤ (1 - A1 - A2) * (478 / 1000) - B1 * p - (B2 + 1) * r) :
    ((rowW t Th i M s).card : ℝ) ≤ (2 : ℝ) ^ (μ - g * N) := by
  have k0 : ((rowW t Th i M s).card : ℝ) ≤ (((side t Th i).powerset.filter fun A => A.card ≤ s).card : ℝ) *
      ((((side t Th (i + 1)).powerset.filter fun A => A.card ≤ M).card : ℝ) * 2 ^ M) := by exact_mod_cast rowW_card t Th i M s
  have k1 := small_lin h1 (side t Th i) hs
  have k2 := small_lin h2 (side t Th (i + 1)) hM
  have k3 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (r * N) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two hM
  refine (k0.trans (mm k1 (mm k2 k3 (by positivity)) (by positivity))).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have l1 := mul_le_mul_of_nonneg_left (hi i) a1
  have l2 := mul_le_mul_of_nonneg_left (hi (i + 1)) a2
  have l3 := mul_le_mul_of_nonneg_right hg N0
  have l4 := mul_le_mul_of_nonneg_left hμ (show 0 ≤ 1 - A1 - A2 by linarith)
  linarith

theorem u1 : Tri (1 / 19) (1 / 13) (17 / 4) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 19) (p := 1) (q := 13) (p' := 17) (q' := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u1' : Tri (1 / 9) (2 / 13) (16 / 5) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 9) (p := 2) (q := 13) (p' := 16) (q' := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u2 : Tri (1 / 11) (2 / 15) (7 / 2) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 11) (p := 2) (q := 15) (p' := 7) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u2' : Tri (1 / 14) (1 / 10) (23 / 6) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 14) (p := 1) (q := 10) (p' := 23) (q' := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u3 : Tri (1 / 7) (1 / 5) (17 / 6) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 7) (p := 1) (q := 5) (p' := 17) (q' := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u3' : Tri (1 / 23) (1 / 16) (32 / 7) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 23) (p := 1) (q := 16) (p' := 32) (q' := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u4' : Tri (1 / 34) (1 / 23) (56 / 11) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 34) (p := 1) (q := 23) (p' := 56) (q' := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u5 : Tri (3 / 13) (3 / 10) (36 / 17) := by
  exact_mod_cast Tri.mk' (u := 3) (v := 13) (p := 3) (q := 10) (p' := 36) (q' := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u5' : Tri (1 / 43) (1 / 30) (38 / 7) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 43) (p := 1) (q := 30) (p' := 38) (q' := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u6 : Tri (1 / 4) (19 / 59) (4 / 2) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 4) (p := 19) (q := 59) (p' := 4) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
theorem u6' : Tri (1 / 49) (4 / 137) (73 / 13) := by
  exact_mod_cast Tri.mk' (u := 1) (v := 49) (p := 4) (q := 137) (p' := 73) (q' := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl

/-- One range of `p`: at most `p n` standard and at most `r n` wrong neighbours. -/
def rw1 (t : V → ℤ) (Th : Finset V) (N : ℝ) (i : ℤ) (p r : ℝ) : Finset (Finset V × Finset V) := rowW t Th i ⌊r * N⌋₊ ⌊p * N⌋₊

/-- The rows of the elements with fewer than `0.095 N` standard neighbours for every index. -/
def RWi (t : V → ℤ) (Th : Finset V) (N : ℝ) (i : ℤ) : Finset (Finset V × Finset V) :=
  rw1 t Th N i (24 / 1000) (48 / 1000) ∪ (rw1 t Th N i (40 / 1000) (326 / 10 ^ 4) ∪ (rw1 t Th N i (60 / 1000) (197 / 10 ^ 4) ∪
    (rw1 t Th N i (78 / 1000) (135 / 10 ^ 4) ∪ (rw1 t Th N i (895 / 10 ^ 4) (108 / 10 ^ 4) ∪ rw1 t Th N i (95 / 1000) (96 / 10 ^ 4)))))

def RW (t : V → ℤ) (Th : Finset V) (N : ℝ) : Finset (Finset V × Finset V) := (Icc (-1 : ℤ) 4).biUnion (RWi t Th N)

/-- **Lemma "M" (b): number of rows**, gain `0.056 N`. -/
theorem row12 {t : V → ℤ} {Th : Finset V} {N μ : ℝ} (N0 : 0 ≤ N) (hi : ∀ j, ((side t Th j).card : ℝ) ≤ μ) (hμ : 478 / 1000 * N ≤ μ) :
    ((RW t Th N).card : ℝ) ≤ (2 : ℝ) ^ (μ - 56 / 1000 * N + 6) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ (μ - 56 / 1000 * N) := ⟨_, rfl⟩
  have fl : ∀ p : ℝ, 0 ≤ p → ((⌊p * N⌋₊ : ℕ) : ℝ) ≤ p * N := fun p hp => Nat.floor_le (mul_nonneg hp N0)
  have g : ∀ i, ((RWi t Th N i).card : ℝ) ≤ 6 * R := by
    intro i
    have r1 : ((rw1 t Th N i (24 / 1000) (48 / 1000)).card : ℝ) ≤ R := hR ▸ rowW_le u1 u1' hi (fl _ (by norm_num)) (fl _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) hμ N0 (by norm_num)
    have r2 : ((rw1 t Th N i (40 / 1000) (326 / 10 ^ 4)).card : ℝ) ≤ R := hR ▸ rowW_le u2 u2' hi (fl _ (by norm_num)) (fl _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) hμ N0 (by norm_num)
    have r3 : ((rw1 t Th N i (60 / 1000) (197 / 10 ^ 4)).card : ℝ) ≤ R := hR ▸ rowW_le u3 u3' hi (fl _ (by norm_num)) (fl _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) hμ N0 (by norm_num)
    have r4 : ((rw1 t Th N i (78 / 1000) (135 / 10 ^ 4)).card : ℝ) ≤ R := hR ▸ rowW_le c13_1 u4' hi (fl _ (by norm_num)) (fl _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) hμ N0 (by norm_num)
    have r5 : ((rw1 t Th N i (895 / 10 ^ 4) (108 / 10 ^ 4)).card : ℝ) ≤ R := hR ▸ rowW_le u5 u5' hi (fl _ (by norm_num)) (fl _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) hμ N0 (by norm_num)
    have r6 : ((rw1 t Th N i (95 / 1000) (96 / 10 ^ 4)).card : ℝ) ≤ R := hR ▸ rowW_le u6 u6' hi (fl _ (by norm_num)) (fl _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) hμ N0 (by norm_num)
    have un : ∀ {A B : Finset (Finset V × Finset V)} {a b : ℝ}, (A.card : ℝ) ≤ a → (B.card : ℝ) ≤ b → ((A ∪ B).card : ℝ) ≤ a + b := fun h h' =>
      le_trans (by exact_mod_cast card_union_le _ _) (add_le_add h h')
    exact (un r1 (un r2 (un r3 (un r4 (un r5 r6))))).trans (le_of_eq (by ring))
  have h1 : ((RW t Th N).card : ℝ) ≤ ∑ _i ∈ Icc (-1 : ℤ) 4, 6 * R := 
    le_trans (Nat.cast_le.2 card_biUnion_le) (by rw [Nat.cast_sum]; exact sum_le_sum fun i _ => g i)
  have h2 : (Icc (-1 : ℤ) 4).card = 6 := by simp
  rw [sum_const, h2, nsmul_eq_mul] at h1
  have h3 : 0 ≤ R := by rw [hR]; positivity
  rw [Real.rpow_add two_pos, ← hR, show (2 : ℝ) ^ (6 : ℝ) = 2 ^ (6 : ℕ) by exact_mod_cast Real.rpow_natCast 2 6]
  push_cast at h1; linarith

/-! ## The rows of a diagram -/

theorem rowf_St {H : Finset (V × V)} {s : V → ℤ} {Th : Finset V} {x : V} (hx : x ∉ Th) (i : ℤ) :
    StS s Th i (rowf H Th x) = St H s Th x i ∧ NsS s Th i (rowf H Th x) = Ns H s Th x i := by
  rw [rowf_out hx]
  constructor <;> ext w
  · rw [mem_St, StS, mem_filter, StdR, mem_filter, mem_filter]; tauto
  · rw [mem_Ns, NsS, mem_filter, mem_filter, mem_filter]; tauto

theorem rowf_ok {H : Finset (V × V)} (hD : IsDiag H) {Th : Finset V} {x : V} (hx : x ∉ Th) :
    rowf H Th x ∈ Th.powerset ×ˢ Th.powerset ∧ Disjoint (rowf H Th x).1 (rowf H Th x).2 := by
  rw [rowf_out hx]
  exact ⟨mem_product.2 ⟨mem_powerset.2 (filter_subset _ _), mem_powerset.2 (filter_subset _ _)⟩,
    disjoint_left.2 fun w a b => hD.1 x (.head (mem_filter.1 a).2 (.single (mem_filter.1 b).2))⟩

theorem rowf_T {H : Finset (V × V)} (hD : IsDiag H) {s : V → ℤ} {Th : Finset V} {x : V} (hx : x ∉ Th) {i : ℤ} {W' : Finset V} (h : Ns H s Th x i ⊆ W') :
    rowf H Th x ∈ rowT s Th i W' := mem_filter.2 ⟨(rowf_ok hD hx).1, (rowf_ok hD hx).2, by rw [(rowf_St hx i).2]; exact h⟩

variable {n : ℕ}

/-- **The two kinds of elements outside the core**: low rows, or an index with `>= 0.095 n` standard and `<= 0.0091 n` wrong neighbours. -/
theorem row_dich {H : Finset (Fin n × Fin n)} {s : Fin n → ℤ} {W Th : Finset (Fin n)} (hD : IsDiag H) (hL : Lay H s W)
    (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3) (hs : Th ⊆ W) (hT : TT H s Th) {x : Fin n} (hx : x ∉ W) : ∃ i ∈ Icc (-1 : ℤ) 4,
      (((St H s Th x i).card : ℝ) < 95 / 1000 * n ∧ rowf H Th x ∈ RW s Th n) ∨
      (95 / 1000 * (n : ℝ) ≤ (St H s Th x i).card ∧ ((Ns H s Th x i).card : ℝ) ≤ 91 / 10 ^ 4 * n) := by
  have hx' : x ∉ Th := fun h => hx (hs h)
  obtain ⟨i, hi, -, h2, h3⟩ := wrong_low hD hL hr hs hx
  have h2' : ((Ns H s Th x i).card : ℝ) ≤ 2 * (St H s Th x i).card := by exact_mod_cast h2
  refine ⟨i, hi, ?_⟩
  rcases lt_or_ge ((St H s Th x i).card : ℝ) (95 / 1000 * n) with k6 | k6
  swap
  · exact Or.inr ⟨k6, wrong_few hD hL hr hs hT hx k6⟩
  have mk : ∀ p r : ℝ, ((St H s Th x i).card : ℝ) ≤ p * n → ((Ns H s Th x i).card : ℝ) ≤ r * n → rowf H Th x ∈ rw1 s Th n i p r := fun p r a b => by
    obtain ⟨e1, e2⟩ := rowf_St (H := H) (s := s) hx' i
    refine mem_rowW.2 ⟨(rowf_ok hD hx').1, (rowf_ok hD hx').2, ?_, ?_, ?_⟩
    · rw [e1]; exact Nat.le_floor a
    · rw [e2]; exact Nat.le_floor b
    · rw [e2]; exact h3
  have wl := fun (p r : ℝ) (a : 165 / 10 ^ 5 < p) (b : 165 / 10 ^ 5 < r) (c : 691 / 10 ^ 6 ≤ (p - 165 / 10 ^ 5) * (r - 165 / 10 ^ 5))
    (d : p * (n : ℝ) ≤ (St H s Th x i).card) => wrong_le hD hL hr hs hT hx (i := i) a b c d
  refine Or.inl ⟨k6, mem_biUnion.2 ⟨i, hi, ?_⟩⟩
  simp only [RWi, mem_union]
  rcases lt_or_ge ((St H s Th x i).card : ℝ) (24 / 1000 * n) with k1 | k1
  · exact Or.inl (mk _ _ k1.le (by linarith))
  rcases lt_or_ge ((St H s Th x i).card : ℝ) (40 / 1000 * n) with k2 | k2
  · exact Or.inr (Or.inl (mk _ _ k2.le (wl _ _ (by norm_num) (by norm_num) (by norm_num) k1)))
  rcases lt_or_ge ((St H s Th x i).card : ℝ) (60 / 1000 * n) with k3 | k3
  · exact Or.inr (Or.inr (Or.inl (mk _ _ k3.le (wl _ _ (by norm_num) (by norm_num) (by norm_num) k2))))
  rcases lt_or_ge ((St H s Th x i).card : ℝ) (78 / 1000 * n) with k4 | k4
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mk _ _ k4.le (wl _ _ (by norm_num) (by norm_num) (by norm_num) k3)))))
  rcases lt_or_ge ((St H s Th x i).card : ℝ) (895 / 10 ^ 4 * n) with k5 | k5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk _ _ k5.le (wl _ _ (by norm_num) (by norm_num) (by norm_num) k4))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mk _ _ k6.le (wl _ _ (by norm_num) (by norm_num) (by norm_num) k5))))))

end
end QGCR
#print axioms QGCR.row12
#print axioms QGCR.row_dich
#print axioms QGCR.rowT_card
