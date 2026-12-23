import QGCRAStage1
import QGCRAReason2

/-! # Lemma "stage2" of the paper: many elements of `X ∪ D`, second stage (`|X| <= 0.0278 n`, `|X| + |D| >= 0.0188 n`) -/

namespace QGCR
open Finset Filter QGCW QGCD
open scoped Classical
noncomputable section
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- (T) gives the scale `0.043 n` of the conflict lemmas on any base with sides `>= 0.44 n`. -/
theorem TT_bal2 {H : Finset (Fin n × Fin n)} {s : Fin n → ℤ} {W : Finset (Fin n)} (hn : 10 ^ 6 ≤ n) (hr : ∀ v ∈ W, 0 ≤ s v ∧ s v ≤ 3)
    (hstd : ∀ u v, (u, v) ∈ H → u ∈ W → v ∈ W → s v = s u + 1) (hT : TT H s W) (h1 : 44 / 100 * (n : ℝ) ≤ (Pev s W).card)
    (h2 : 44 / 100 * (n : ℝ) ≤ (Pod s W).card) : QR H s W (43 * n / 1000) ∧ Bal s W (43 * n / 1000) := by
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = 43 * n / 1000 := ⟨_, rfl⟩
  have m1 : 43 / 1000 * (n : ℝ) - 1 ≤ m := by
    have : 43 * n ≤ 1000 * m + 1000 := by omega
    have : 43 * (n : ℝ) ≤ 1000 * m + 1000 := by exact_mod_cast this
    linarith
  have m2 : (m : ℝ) ≤ 43 / 1000 * n := by
    have : 1000 * m ≤ 43 * n := by omega
    have : 1000 * (m : ℝ) ≤ 43 * n := by exact_mod_cast this
    linarith
  rw [← hm]
  constructor
  · intro l A hA B hB a1 b1
    have a1' : (m : ℝ) ≤ A.card := by exact_mod_cast a1
    have b1' : (m : ℝ) ≤ B.card := by exact_mod_cast b1
    have g3 : 691 / 10 ^ 6 * (n : ℝ) ^ 2 ≤ ((A.card : ℝ) - 165 / 10 ^ 5 * n) * (B.card - 165 / 10 ^ 5 * n) := by
      have : 40 / 1000 * (n : ℝ) * (40 / 1000 * n) ≤ ((A.card : ℝ) - 165 / 10 ^ 5 * n) * (B.card - 165 / 10 ^ 5 * n) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      linarith [sq_nonneg (n : ℝ)]
    have la : ∀ a ∈ A, a ∈ W ∧ s a = l := fun a ha => mem_Lv.1 (hA ha)
    have lb : ∀ b ∈ B, b ∈ W ∧ s b = l + 1 := fun b hb => mem_Lv.1 (hB hb)
    rcases Int.even_or_odd l with hl | hl
    · rw [Int.even_iff] at hl
      obtain ⟨a, ha, b, hb, e | e⟩ := hT A (fun a ha => mem_filter.2 ⟨(la a ha).1, by have := (la a ha).2; rw [Int.even_iff]; omega⟩)
        B (fun b hb => mem_filter.2 ⟨(lb b hb).1, by have := (lb b hb).2; rw [Int.even_iff]; omega⟩) (by linarith) (by linarith) g3
      · exact ⟨a, ha, b, hb, e⟩
      · have := hstd b a e (lb b hb).1 (la a ha).1; have := (la a ha).2; have := (lb b hb).2; omega
    · rw [Int.odd_iff] at hl
      obtain ⟨b, hb, a, ha, e | e⟩ := hT B (fun b hb => mem_filter.2 ⟨(lb b hb).1, by have := (lb b hb).2; rw [Int.even_iff]; omega⟩)
        A (fun a ha => mem_filter.2 ⟨(la a ha).1, by have := (la a ha).2; rw [Int.even_iff]; omega⟩) (by linarith) (by linarith) (g3.trans (le_of_eq (mul_comm _ _)))
      · have := hstd b a e (lb b hb).1 (la a ha).1; have := (la a ha).2; have := (lb b hb).2; omega
      · exact ⟨a, ha, b, hb, e⟩
  · obtain ⟨p1, p2⟩ := Pev_card hr
    have p1' : ((Pev s W).card : ℝ) ≤ (Lv s W 0).card + (Lv s W 2).card := by exact_mod_cast p1
    have p2' : ((Pod s W).card : ℝ) ≤ (Lv s W 1).card + (Lv s W 3).card := by exact_mod_cast p2
    refine ⟨hr, ?_, ?_, ?_⟩
    · have : ((4 * m : ℕ) : ℝ) ≤ ((Lv s W 0).card + (Lv s W 2).card : ℕ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((4 * m : ℕ) : ℝ) ≤ ((Lv s W 1).card + (Lv s W 3).card : ℕ) := by push_cast; linarith
      exact_mod_cast this
    · have sm : ((Pev s W).card : ℝ) + (Pod s W).card ≤ n := by
        have h3 : (Pev s W).card + (Pod s W).card = W.card := card_filter_add_card_filter_not _
        have h4 := card_le_univ W; rw [Fintype.card_fin] at h4
        exact_mod_cast h3.le.trans h4
      have x1 : ((Lv s W 0).card : ℝ) ≤ (Pev s W).card := by
        exact_mod_cast card_le_card fun v hv => mem_filter.2 ⟨(mem_Lv.1 hv).1, by rw [(mem_Lv.1 hv).2]; decide⟩
      have y1 : ((Lv s W 3).card : ℝ) ≤ (Pod s W).card := by
        exact_mod_cast card_le_card fun v hv => mem_filter.2 ⟨(mem_Lv.1 hv).1, by rw [(mem_Lv.1 hv).2]; decide⟩
      obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (Lv s W 0).card := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (Lv s W 3).card := ⟨_, rfl⟩
      rw [← hx] at x1; rw [← hy] at y1
      have x0 : 0 ≤ x := by rw [hx]; positivity
      have y0 : 0 ≤ y := by rw [hy]; positivity
      have x2 : x ≤ 56 / 100 * n := by linarith
      have y2 : y ≤ 56 / 100 * n := by linarith
      have key : x * y ≤ 17 / 10 ^ 4 * (n : ℝ) ^ 2 := by
        rcases le_or_gt x (165 / 10 ^ 5 * n) with k1 | k1
        · have := mul_le_mul k1 y2 y0 (by positivity); linarith [sq_nonneg (n : ℝ)]
        rcases le_or_gt y (165 / 10 ^ 5 * n) with k2 | k2
        · have := mul_le_mul x2 k2 y0 (by positivity); linarith [sq_nonneg (n : ℝ)]
        have k3 : (x - 165 / 10 ^ 5 * n) * (y - 165 / 10 ^ 5 * n) < 691 / 10 ^ 6 * (n : ℝ) ^ 2 := by
          by_contra hc
          rw [not_lt, hx, hy] at hc
          obtain ⟨a, ha, b, hb, e⟩ := hT (Lv s W 0) (fun v hv => mem_filter.2 ⟨(mem_Lv.1 hv).1, by rw [(mem_Lv.1 hv).2]; decide⟩)
            (Lv s W 3) (fun v hv => mem_filter.2 ⟨(mem_Lv.1 hv).1, by rw [(mem_Lv.1 hv).2]; decide⟩) (hx ▸ k1) (hy ▸ k2) hc
          obtain ⟨a1, a2⟩ := mem_Lv.1 ha; obtain ⟨b1, b2⟩ := mem_Lv.1 hb
          rcases e with e | e
          · have := hstd a b e a1 b1; omega
          · have := hstd b a e b1 a1; omega
        have xy : x + y ≤ 59 / 100 * n := by
          by_contra hc
          rw [not_le] at hc
          have := mul_le_mul (show 28 / 1000 * (n : ℝ) ≤ x - 165 / 10 ^ 5 * n by linarith) (show 28 / 1000 * (n : ℝ) ≤ y - 165 / 10 ^ 5 * n by linarith)
            (by positivity) (by linarith)
          linarith [mul_pos n0 n0]
        have k4 := mul_le_mul_of_nonneg_left xy n0.le
        linarith [sq_nonneg (n : ℝ)]
      have k5 : 17 / 10 ^ 4 * (n : ℝ) ^ 2 < (m : ℝ) * m := by
        have : (43 / 1000 * (n : ℝ) - 1) * (43 / 1000 * n - 1) ≤ (m : ℝ) * m := mul_le_mul m1 m1 (by linarith) (by linarith)
        have q1 := mul_le_mul_of_nonneg_right hnR n0.le
        linarith
      have k6 : ((Lv s W 0).card : ℝ) * (Lv s W 3).card < (m : ℝ) * m := by rw [← hx, ← hy]; exact key.trans_lt k5
      exact_mod_cast k6

/-- Known columns: neighbours of the partner off `X` and off `R`. -/
def K2 (J : Finset (Fin n × Fin n)) (t : Fin n → ℤ) (W R X : Finset (Fin n)) (x y : Fin n) : Finset (Fin n) := (nb J y \ X) ∩ (side t W (t x) \ R)

/-- One case of stage 2. -/
structure C2 (d : ℕ) (X : Finset (Fin n)) (t : Fin n → ℤ) (W R : Finset (Fin n)) (y : Fin n → Fin n) (H : Finset (Fin n × Fin n)) : Prop where
  diag : IsDiag H
  lay : Lay H t W
  tt : TT H t W
  ev : 46 / 100 * (n : ℝ) ≤ (Pev t W).card
  od : 46 / 100 * (n : ℝ) ≤ (Pod t W).card
  low : ∀ x ∈ R, x ∉ X → (nb H x).card ≤ d
  part : ∀ x ∈ R, x ∈ X → d ≤ (K2 (touch H Wᶜ) t W R X x (y x)).card + X.card + R.card ∧ nb H x ∩ K2 (touch H Wᶜ) t W R X x (y x) = ∅

theorem case2_few : ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (X : Finset (Fin n)) (t : Fin n → ℤ) (W R : Finset (Fin n)) (y : Fin n → Fin n), 114 / 1000 * (n : ℝ) ≤ d →
    (d : ℝ) ≤ 115 / 1000 * n → (X.card : ℝ) ≤ 278 / 10 ^ 4 * n → (∀ v, 0 ≤ t v ∧ t v ≤ 3) → (Wᶜ.card : ℝ) ≤ 77 / 10 ^ 4 * n → R ⊆ W → (R.card : ℝ) ≤ 11 / 1000 * n →
    11 / 1000 * (n : ℝ) - 1 ≤ R.card → ((univ.filter fun H => C2 d X t W R y H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 651 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [rowsR, eventually_ge_atTop (10 ^ 6)] with n h hn d X t W R y hd hd' hXc hr hW hRW hR1 hR2
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  refine h t W _ (R.card * (752 / 10 ^ 4 * n)) (fun v _ => hr v) hW (fun H hH => ?_) (fun J => ?_) (by nlinarith)
  · have := (mem_filter.1 hH).2; exact ⟨this.diag, this.lay, this.tt⟩
  refine QGCW.bd _ (by positivity) fun ⟨H0, h0⟩ => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 h0
  have q0 := (mem_filter.1 h1).2
  have p0 := q0.part
  rw [h2] at p0
  have hsum : ∑ _x ∈ R, 752 / 10 ^ 4 * (n : ℝ) = (R.card : ℝ) * (752 / 10 ^ 4 * n) := by rw [sum_const, nsmul_eq_mul]
  rw [← hsum]
  refine block_count hRW (fun x => if x ∈ X then K2 J t W R X x (y x) else side t W (t x) \ R) (fun x _ => ?_) (fun x => if x ∈ X then 0 else d)
    (fun _ => 752 / 10 ^ 4 * n) (fun x hx => ?_) _ J fun H hH => ?_
  · split_ifs
    · exact inter_subset_right
    · exact subset_rfl
  · by_cases k : x ∈ X
    · simp only [if_pos k]
      have hK : 752 / 10 ^ 4 * (n : ℝ) ≤ (Bk t x (K2 J t W R X x (y x))).card := by
        rw [Bk_card]
        have : (d : ℝ) ≤ (K2 J t W R X x (y x)).card + X.card + R.card := by exact_mod_cast (p0 x hx k).1
        linarith
      have e1 : ((Bk t x (K2 J t W R X x (y x))).powerset.filter fun S => S.card ≤ 0).card ≤ 1 := card_le_one.2 fun a ha b hb => by
        have ha := (mem_filter.1 ha).2; have hb := (mem_filter.1 hb).2
        rw [Nat.le_zero, card_eq_zero] at ha hb; rw [ha, hb]
      refine (Nat.cast_le.2 e1).trans ?_
      rw [Nat.cast_one]; exact Real.one_le_rpow one_le_two (by linarith)
    · simp only [if_neg k]
      have hK : 449 / 1000 * (n : ℝ) ≤ (Bk t x (side t W (t x) \ R)).card := by
        rw [Bk_card]
        have e1 : 46 / 100 * (n : ℝ) ≤ (side t W (t x)).card := by
          rcases Int.even_or_odd (t x) with k | k
          · refine q0.od.trans (Nat.cast_le.2 (card_le_card fun v hv => ?_))
            obtain ⟨a, b⟩ := mem_filter.1 hv
            rw [Int.even_iff] at k b; exact mem_filter.2 ⟨a, by rw [Int.odd_iff]; omega⟩
          · refine q0.ev.trans (Nat.cast_le.2 (card_le_card fun v hv => ?_))
            obtain ⟨a, b⟩ := mem_filter.1 hv
            rw [Int.odd_iff] at k; rw [Int.even_iff] at b; exact mem_filter.2 ⟨a, by rw [Int.odd_iff]; omega⟩
        have e2 : ((side t W (t x)).card : ℝ) ≤ (side t W (t x) \ R).card + R.card := by
          have := card_le_card_sdiff_add_card (s := side t W (t x)) (t := R); exact_mod_cast this
        linarith
      refine (small_cost c13_5 (by norm_num) (Bk t x (side t W (t x) \ R)) hd' hK).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      linarith
  · obtain ⟨a1, a2⟩ := mem_filter.1 hH
    have a := (mem_filter.1 a1).2
    refine ⟨fun ⟨u, v⟩ e => ?_, a2, fun x hx => ?_⟩
    · obtain ⟨e1, e2, e3⟩ := QGCW.mem_inn.1 e; exact mem_Es.2 ⟨⟨e2, e3⟩, a.lay.std u v e1 e2 e3⟩
    · by_cases k : x ∈ X
      · have := (a.part x hx k).2; rw [a2] at this
        rw [if_pos k, if_pos k, this, card_empty]
      · rw [if_neg k, if_neg k]; exact (card_le_card inter_subset_left).trans (a.low x hx k)

set_option maxHeartbeats 800000 in
theorem cover2 {d k0 g : ℕ} {X D Y : Finset (Fin n)} {t : Fin n → ℤ} {H : Finset (Fin n × Fin n)} (hn : 10 ^ 6 ≤ n) (hd : 114 / 1000 * (n : ℝ) ≤ d)
    (hk : (k0 : ℝ) ≤ 77 / 10 ^ 4 * n) (hr : ∀ v, 0 ≤ t v ∧ t v ≤ 3) (hDX : Disjoint D X) (hA : AdmD d k0 X D Y t H) (hF : NoH12 H)
    (hX : (X.card : ℝ) ≤ 278 / 10 ^ 4 * n) (hXD : 188 / 10 ^ 4 * (n : ℝ) ≤ X.card + D.card) (hg : (g : ℝ) ≤ 11 / 1000 * n) :
    ∃ (t' : Fin n → ℤ) (W R : Finset (Fin n)) (y : Fin n → Fin n), (∀ v, 0 ≤ t' v ∧ t' v ≤ 3) ∧ Wᶜ.card ≤ k0 ∧ R ⊆ W ∧ R.card = g ∧ C2 d X t' W R y H := by
  have hnR : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨s, W, hJ, hWX, hst, hL⟩ := jcore_ex hA.std hA.coef
  obtain ⟨c, hc⟩ := hJ.lev
  obtain ⟨t', ht'⟩ : ∃ t' : Fin n → ℤ, t' = fun v => if v ∈ W then s v - c else 0 := ⟨_, rfl⟩
  have hsW : ∀ v ∈ W, t' v = s v + -c := fun v hv => by rw [ht']; simp only [hv, if_true]; ring
  have hr' : ∀ v, 0 ≤ t' v ∧ t' v ≤ 3 := fun v => by
    by_cases hv : v ∈ W
    · have := hc v hv; rw [hsW v hv]; omega
    · rw [ht']; simp only [hv, if_false]; omega
  have hL' : Lay H t' W := ⟨fun u v e hu hv => by rw [hsW u hu, hsW v hv, hL.std u v e hu hv]; ring,
    noConf_eqv ⟨c, fun v hv => by rw [hsW v hv]; ring⟩ hL.conf⟩
  have hWc : (Wᶜ.card : ℝ) ≤ 77 / 10 ^ 4 * n := le_trans (by exact_mod_cast hJ.size) hk
  obtain ⟨hT, e1, e2⟩ := TT_of n0 hF (hWc.trans (by linarith)) hL'.std
  have hXcc : (Xᶜᶜ.card : ℝ) ≤ 278 / 10 ^ 4 * n := by rw [compl_compl]; exact hX
  have hO : ∀ u v, (u, v) ∈ H → u ∈ Xᶜ → v ∈ Xᶜ → t v = t u + 1 := fun u v e hu hv => hA.std u v e (mem_compl.1 hu) (mem_compl.1 hv)
  obtain ⟨hT2, f1, f2⟩ := TT_of n0 hF (hXcc.trans (by linarith)) hO
  obtain ⟨hQ, hB⟩ := TT_bal2 hn (fun v _ => hr v) hO hT2 (by linarith) (by linarith)
  have hdm : X.card + 2 * (43 * n / 1000) ≤ d := by
    have : ((43 * n / 1000 : ℕ) : ℝ) ≤ 43 / 1000 * n := by
      have : 1000 * (43 * n / 1000) ≤ 43 * n := by omega
      have : 1000 * ((43 * n / 1000 : ℕ) : ℝ) ≤ 43 * n := by exact_mod_cast this
      linarith
    have : ((X.card + 2 * (43 * n / 1000) : ℕ) : ℝ) ≤ d := by push_cast at this ⊢; linarith
    exact_mod_cast this
  have inW : ∀ w, w ∉ X → w ∈ W := fun w hw => by by_contra k; exact hw (hWX (mem_compl.2 k))
  have c3 : g ≤ ((X ∩ W) ∪ D).card := by
    have h0 : ((X ∩ W) ∪ D).card = (X ∩ W).card + D.card := card_union_of_disjoint (hDX.symm.mono_left inter_subset_left)
    have h1 := card_sdiff_add_card_inter X W
    have h2 : (X \ W).card ≤ Wᶜ.card := card_le_card fun v hv => mem_compl.2 (Finset.mem_sdiff.1 hv).2
    have h3 : (X.card : ℝ) + D.card ≤ ((X ∩ W) ∪ D).card + Wᶜ.card := by exact_mod_cast (show X.card + D.card ≤ ((X ∩ W) ∪ D).card + Wᶜ.card by omega)
    have : (g : ℝ) ≤ ((X ∩ W) ∪ D).card := by linarith
    exact_mod_cast this
  obtain ⟨R, hR, hRg⟩ := exists_subset_card_eq c3
  have hRW : R ⊆ W := hR.trans (union_subset inter_subset_right fun v hv => inW v fun k => disjoint_left.1 hDX hv k)
  have py : ∀ x, ∃ y, x ∈ R → x ∈ X → y ∈ X ∧ y ∉ W ∧ d ≤ (nb H y).card ∧ ∀ w ∈ nb H y, w ∉ X → Odd (t w - s x) ∧ w ∉ nb H x := fun x => by
    by_cases hx : x ∈ R ∧ x ∈ X
    · have dx : d ≤ (nb H x).card := by have := hJ.deg x (hRW hx.1) hx.2; rwa [nb_touch hx.2] at this
      obtain ⟨y, a, b⟩ := reason2 hA.diag hA.coef hWX hL hst ⟨c, hc⟩ hB hQ hdm hx.2 (hRW hx.1) dx
      exact ⟨y, fun _ _ => ⟨a, b⟩⟩
    · exact ⟨x, fun a b => absurd ⟨a, b⟩ hx⟩
  choose y hy using py
  refine ⟨t', W, R, y, hr', hJ.size, hRW, hRg, ⟨hA.diag, hL', hT, by linarith, by linarith, fun x hx hxX => ?_, fun x hx hxX => ?_⟩⟩
  · have : x ∈ D := (mem_union.1 (hR hx)).resolve_left fun k => hxX (mem_inter.1 k).1
    exact (hA.low x this).le
  · obtain ⟨-, h1, h2, h3⟩ := hy x hx hxX
    have mk : ∀ w, w ∈ K2 (touch H Wᶜ) t' W R X x (y x) ↔ (w ∈ nb H (y x) ∧ w ∉ X) ∧ (w ∈ W ∧ Odd (t' w - t' x)) ∧ w ∉ R := fun w => by
      rw [K2, nb_touch (mem_compl.2 h1), mem_inter, Finset.mem_sdiff, Finset.mem_sdiff, side, mem_filter]
    constructor
    · refine h2.trans (le_trans (card_le_card (t := (K2 (touch H Wᶜ) t' W R X x (y x) ∪ X) ∪ R) fun w hw => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
      rw [mem_union, mem_union]
      by_cases q1 : w ∈ X
      · exact Or.inl (Or.inr q1)
      by_cases q2 : w ∈ R
      · exact Or.inr q2
      · refine Or.inl (Or.inl ((mk w).2 ⟨⟨hw, q1⟩, ⟨inW w q1, ?_⟩, q2⟩))
        have := (h3 w hw q1).1
        rw [hsW w (inW w q1), hsW x (hRW hx), hst w q1]
        rw [Int.odd_iff] at this ⊢; omega
    · refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
      obtain ⟨a1, a2⟩ := mem_inter.1 hw
      obtain ⟨⟨b1, b2⟩, -⟩ := (mk w).1 a2
      exact (h3 w b1 b2).2 a1

/-- **Stage 2.** -/
theorem stage2 : ∀ᶠ n : ℕ in atTop, ∀ (d k0 : ℕ) (X D Y : Finset (Fin n)) (t : Fin n → ℤ), 114 / 1000 * (n : ℝ) ≤ d → (d : ℝ) ≤ 115 / 1000 * n →
    (k0 : ℝ) ≤ 77 / 10 ^ 4 * n → (∀ v, 0 ≤ t v ∧ t v ≤ 3) → Disjoint D X → (X.card : ℝ) ≤ 278 / 10 ^ 4 * n → 188 / 10 ^ 4 * (n : ℝ) ≤ X.card + D.card →
    ((univ.filter fun H => AdmD d k0 X D Y t H ∧ NoH12 H).card : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 - 650 / 10 ^ 6) * (n : ℝ) ^ 2) := by
  filter_upwards [case2_few, lin_exp 1 (ε := 1 / 10 ^ 7) (by norm_num), eventually_ge_atTop (10 ^ 8)] with n h1 hln hn d k0 X D Y t hd hd' hk hr hDX hX hXD
  have hn' : (10 : ℝ) ^ 8 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  rw [one_mul] at hln
  obtain ⟨g, hg⟩ : ∃ g, g = ⌊11 / 1000 * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  have hg1 : (g : ℝ) ≤ 11 / 1000 * n := by rw [hg]; exact Nat.floor_le (by positivity)
  have hg2 : 11 / 1000 * (n : ℝ) - 1 ≤ g := by have := Nat.lt_floor_add_one (11 / 1000 * (n : ℝ)); rw [← hg] at this; linarith
  obtain ⟨r, hr'⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ ((1 / 4 - 651 / 10 ^ 6) * (n : ℝ) ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr']; positivity
  obtain ⟨Ps, hPs⟩ : ∃ Ps : Finset (((Fin n → ℤ) × Finset (Fin n)) × (Finset (Fin n) × (Fin n → Fin n))),
    Ps = (F4 n ×ˢ univ) ×ˢ (univ ×ˢ univ) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (((Fin n → ℤ) × Finset (Fin n)) × (Finset (Fin n) × (Fin n → Fin n))) → Finset (Finset (Fin n × Fin n)), f = fun q =>
    if q.1.2ᶜ.card ≤ k0 ∧ q.2.1 ⊆ q.1.2 ∧ q.2.1.card = g then univ.filter fun H => C2 d X q.1.1 q.1.2 q.2.1 q.2.2 H else ∅ := ⟨_, rfl⟩
  have hsub : (univ.filter fun H => AdmD d k0 X D Y t H ∧ NoH12 H) ⊆ Ps.biUnion f := fun H hH => by
    obtain ⟨-, a1, a2⟩ := mem_filter.1 hH
    obtain ⟨t', W, R, y, b1, b2, b3, b4, b5⟩ := cover2 (by omega) hd hk hr hDX a1 a2 hX hXD hg1
    refine mem_biUnion.2 ⟨((t', W), (R, y)), ?_, ?_⟩
    · rw [hPs]
      exact mem_product.2 ⟨mem_product.2 ⟨Fintype.mem_piFinset.2 fun v => mem_Icc.2 (b1 v), mem_univ _⟩, mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩
    · rw [hf]; dsimp only; rw [if_pos ⟨b2, b3, b4⟩]; exact mem_filter.2 ⟨mem_univ _, b5⟩
  have hone : ∀ q ∈ Ps, ((f q).card : ℝ) ≤ r := fun q hq => by
    rw [hPs] at hq
    have ht : ∀ v, 0 ≤ q.1.1 v ∧ q.1.1 v ≤ 3 := fun v => mem_Icc.1 (Fintype.mem_piFinset.1 (mem_product.1 (mem_product.1 hq).1).1 v)
    rw [hf]; dsimp only
    split_ifs with k
    · rw [hr']
      exact h1 d X q.1.1 q.1.2 q.2.1 q.2.2 hd hd' hX ht (le_trans (by exact_mod_cast k.1) hk) k.2.1 (by rw [k.2.2]; exact hg1) (by rw [k.2.2]; exact hg2)
    · simpa using hr0
  have h2 : ((univ.filter fun H => AdmD d k0 X D Y t H ∧ NoH12 H).card : ℝ) ≤ ∑ q ∈ Ps, ((f q).card : ℝ) := by
    rw [← Nat.cast_sum]; exact Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)
  refine h2.trans ((sum_le_card_nsmul _ _ _ hone).trans ?_)
  have hF : (F4 n).card = 4 ^ n := by unfold F4; simp [Fintype.card_piFinset]
  rw [nsmul_eq_mul, hPs, card_product, card_product, card_product, hF, card_univ, card_univ, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have e8 : ∀ {a : ℝ}, 0 ≤ a → a ≤ 8 → a ^ n ≤ (2 : ℝ) ^ (3 * (n : ℝ)) := fun h0 h => pw h0 (e := 3)
    (h.trans (le_of_eq (by rw [show (2 : ℝ) ^ (3 : ℝ) = 2 ^ (3 : ℕ) by exact_mod_cast Real.rpow_natCast 2 3]; norm_num))) le_rfl
  refine (mm (mm (mm (e8 (by norm_num) (by norm_num)) (e8 (by norm_num) (by norm_num)) (by positivity))
    (mm (e8 (by norm_num) (by norm_num)) (pw (E := 1 / 10 ^ 7 * ((n : ℝ) * n)) hn0 hln (le_of_eq (by ring))) (by positivity)) (by positivity))
    hr'.le hr0).trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have e4 : (10 : ℝ) ^ 8 * n ≤ n * n := mul_le_mul_of_nonneg_right hn' hn0
  rw [sq]; linarith

end
end QGCR
#print axioms QGCR.stage2
