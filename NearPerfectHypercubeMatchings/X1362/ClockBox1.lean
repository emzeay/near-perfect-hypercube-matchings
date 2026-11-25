import X1362.ClockMoment
import X1362.ClockSelect

/-!
# The clock opening in the box: the filter hypotheses

The box `Q_d □ Q_m` with erased rows `U` and reserve rows `Rv`
(`clock-opening.md` l. 1–30). The input `ClockIn` records the path forest,
the arc weights `w` of the mixture assignment, and the reserve degree. This
file derives the filter hypotheses `FilterHyp` with `κ = 2^m η`.
-/

namespace X1362

open Finset SimpleGraph

variable {d m : ℕ}

/-- The input of the clock opening. -/
structure ClockIn (Fp P : SimpleGraph (Cube d × Cube m)) (W : Finset (Cube d × Cube m))
    (U Rv : Finset (Cube d)) (J : Finset (Fin m)) (w : Cube d × Cube m → Cube d × Cube m → ℝ)
    (η ε₀ : ℝ) (g : ℕ) : Prop where
  path : PathData Fp P W
  fle : Fp ≤ boxHost d m
  disjUR : Disjoint U Rv
  surv : ∀ q : Cube d × Cube m, q.1 ∉ U → q ∈ W
  bal : ∀ k, KeptMom J k → ∑ q ∈ Wᶜ, moment q.1 q.2 k = 0
  w0 : ∀ a b, 0 ≤ w a b
  wη : ∀ a b, w a b ≤ η
  wsupp : ∀ a b, w a b ≠ 0 → a ∈ W ∧ a.1 ∈ U ∧ (boxHost d m).Adj a b ∧ ¬ P.Adj a b ∧ b ∈ W ∧
    b.1 ∉ Rv ∧ Transv J a b
  out1 : ∀ a ∈ W, a.1 ∈ U → ∑ b, w a b = 1
  incap : ∀ b, ∑ a, w a b ≤ 1 - ε₀
  row1 : ∀ y, y ∉ U → y ∉ Rv → ∑ q ∈ arcsTo w Prod.fst y, w q.1 q.2 ≤ 1
  resv : ∀ x, x ∉ Rv → g ≤ (univ.filter fun i : Fin d => flip i x ∈ Rv).card

section Lemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma rep_eq_imp {P : SimpleGraph V} (hP : IsMatchingGraph P) {b i : V} (h : rep P b = i) :
    b = i ∨ P.Adj b i := by
  by_cases hy : ∃ y, P.Adj b y
  · obtain ⟨y, hy⟩ := hy
    rcases rep_pair hP hy with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1] at h; subst h; exact Or.inr hy
    · rw [h1] at h; exact Or.inl h
  · have : rep P b = b := by
      classical
      unfold rep; rw [dif_neg]; rintro ⟨y, hy', -⟩; exact hy ⟨y, hy'⟩
    rw [this] at h; exact Or.inl h

lemma rep_ne_of {P : SimpleGraph V} (hP : IsMatchingGraph P) {a b : V} (hab : a ≠ b)
    (hn : ¬ P.Adj a b) : rep P a ≠ rep P b := by
  intro he
  rcases rep_eq_imp hP he with h1 | h1 <;> rcases rep_eq_imp hP (rfl : rep P b = rep P b) with h2 | h2
  · exact hab (h1.trans h2.symm)
  · rw [← h1] at h2; exact hn h2.symm
  · rw [← h2] at h1; exact hn h1
  · exact hab (hP _ _ _ h1.symm h2.symm)

end Lemmas

lemma box_adj_cases {a b : Cube d × Cube m} (h : (boxHost d m).Adj a b) :
    (∃ i, b.1 = flip i a.1 ∧ b.2 = a.2) ∨ (∃ i, b.1 = a.1 ∧ b.2 = flip i a.2) := by
  rcases boxProd_adj.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, hi⟩ := cubeGraph_adj_iff_flip.mp h1
    exact Or.inl ⟨i, hi, h2.symm⟩
  · obtain ⟨i, hi⟩ := cubeGraph_adj_iff_flip.mp h1
    exact Or.inr ⟨i, h2.symm, hi⟩

open Classical in
lemma card_box_nbrs_le (a : Cube d × Cube m) :
    (univ.filter fun b => (boxHost d m).Adj a b).card ≤ d + m := by
  have hsub : (univ.filter fun b => (boxHost d m).Adj a b) ⊆
      ((univ : Finset (Fin d)).image fun i => (flip i a.1, a.2)) ∪
      ((univ : Finset (Fin m)).image fun i => (a.1, flip i a.2)) := by
    intro b hb
    rcases box_adj_cases (mem_filter.mp hb).2 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, Prod.ext h1.symm h2.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, Prod.ext h1.symm h2.symm⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 := card_image_le (s := (univ : Finset (Fin d))) (f := fun i => (flip i a.1, a.2))
  have h2 := card_image_le (s := (univ : Finset (Fin m))) (f := fun i => (a.1, flip i a.2))
  simp only [card_univ, Fintype.card_fin] at h1 h2
  omega

open Classical in
lemma card_row_labels (y : Cube d) : (univ.filter fun b : Cube d × Cube m => b.1 = y).card = 2 ^ m := by
  have : (univ.filter fun b : Cube d × Cube m => b.1 = y) = (univ : Finset (Cube m)).map ⟨fun w => (y, w),
      fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
    ext b; simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨b.2, rfl⟩
    · rintro ⟨w, rfl⟩; rfl
  rw [this, card_map, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

variable {Fp P : SimpleGraph (Cube d × Cube m)} {W : Finset (Cube d × Cube m)} {U Rv : Finset (Cube d)}
  {J : Finset (Fin m)} {w : Cube d × Cube m → Cube d × Cube m → ℝ} {η ε₀ : ℝ} {g : ℕ}

/-- An arc into a row other than the source row is aligned. -/
lemma arc_aligned (h : ClockIn Fp P W U Rv J w η ε₀ g) {a b : Cube d × Cube m} (hw : w a b ≠ 0)
    (hb : b.1 ∉ U) : b.2 = a.2 := by
  obtain ⟨-, haU, hadj, -⟩ := h.wsupp a b hw
  rcases box_adj_cases hadj with ⟨i, -, h2⟩ | ⟨i, h1, -⟩
  · exact h2
  · exact absurd (h1 ▸ haU) hb

open Classical in
/-- **The filter hypotheses.** -/
theorem filterHyp_of (h : ClockIn Fp P W U Rv J w η ε₀ g) (hε : 0 ≤ ε₀) :
    FilterHyp P (W.filter fun q => q.1 ∈ U) (univ.filter fun y => y ∉ U ∧ y ∉ Rv) Prod.fst w η
      (2 ^ m * η) := by
  have hPm := h.path.pairing.isMatchingGraph
  refine ⟨hPm, h.w0, h.wη, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hw
    obtain ⟨-, -, hadj, hn, -⟩ := h.wsupp a b hw
    exact rep_ne_of hPm hadj.ne hn
  · intro a ha
    obtain ⟨haW, haU⟩ := mem_filter.mp ha
    exact h.out1 a haW haU
  · intro b; linarith [h.incap b]
  · intro y hy
    obtain ⟨hyU, hyR⟩ := (mem_filter.mp hy).2
    exact h.row1 y hyU hyR
  · intro a y hy
    obtain ⟨hyU, -⟩ := (mem_filter.mp hy).2
    rw [card_le_one]
    intro b hb b' hb'
    obtain ⟨hb1, hbw⟩ := (mem_filter.mp hb).2
    obtain ⟨hb1', hbw'⟩ := (mem_filter.mp hb').2
    exact Prod.ext (hb1.trans hb1'.symm) ((arc_aligned h hbw (hb1 ▸ hyU)).trans
      (arc_aligned h hbw' (hb1' ▸ hyU)).symm)
  · intro y hy
    obtain ⟨hyU, -⟩ := (mem_filter.mp hy).2
    set T := (arcsTo w Prod.fst y).filter fun q => rep P q.1 ∈ rowVars P Prod.fst y
    have hsub : T ⊆ (univ.filter fun b : Cube d × Cube m => b.1 = y).biUnion fun b' =>
        (univ.filter fun a => P.Adj b' a).biUnion fun a =>
          (univ.filter fun b => b.1 = y ∧ w a b ≠ 0).image (Prod.mk a) := by
      intro q hq
      obtain ⟨hqA, hqV⟩ := mem_filter.mp hq
      obtain ⟨-, hq1, hq2⟩ := mem_filter.mp hqA
      obtain ⟨b', hb', hrep⟩ := mem_image.mp hqV
      have hb'y := (mem_filter.mp hb').2
      obtain ⟨-, haU, -⟩ := h.wsupp q.1 q.2 hq2
      have hne : q.1 ≠ b' := by rintro rfl; exact hyU (hb'y ▸ haU)
      have hadj : P.Adj b' q.1 := by
        generalize hc : rep P q.1 = c at hrep
        rcases rep_eq_imp hPm hrep with h1 | h1 <;> rcases rep_eq_imp hPm hc with h2 | h2
        · exact absurd (h2.trans h1.symm) hne
        · rw [← h1] at h2; exact h2.symm
        · rw [← h2] at h1; exact h1
        · exact absurd (hPm _ _ _ h2.symm h1.symm) hne
      exact mem_biUnion.mpr ⟨b', hb', mem_biUnion.mpr ⟨q.1, mem_filter.mpr ⟨mem_univ _, hadj⟩,
        mem_image.mpr ⟨q.2, mem_filter.mpr ⟨mem_univ _, hq1, hq2⟩, rfl⟩⟩⟩
    have hcard : T.card ≤ 2 ^ m := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ b' ∈ univ.filter (fun b : Cube d × Cube m => b.1 = y), ((univ.filter fun a => P.Adj b' a).biUnion
            fun a => (univ.filter fun b => b.1 = y ∧ w a b ≠ 0).image (Prod.mk a)).card
          ≤ ∑ _b' ∈ univ.filter (fun b : Cube d × Cube m => b.1 = y), 1 := by
            apply sum_le_sum; intro b' _
            refine card_biUnion_le.trans ?_
            calc ∑ a ∈ univ.filter (fun a => P.Adj b' a),
                  ((univ.filter fun b => b.1 = y ∧ w a b ≠ 0).image (Prod.mk a)).card
                ≤ ∑ _a ∈ univ.filter (fun a => P.Adj b' a), 1 := by
                  apply sum_le_sum; intro a _
                  refine card_image_le.trans ?_
                  rw [card_le_one]
                  intro b hb b'' hb''
                  obtain ⟨hb1, hbw⟩ := (mem_filter.mp hb).2
                  obtain ⟨hb1', hbw'⟩ := (mem_filter.mp hb'').2
                  exact Prod.ext (hb1.trans hb1'.symm) ((arc_aligned h hbw (hb1 ▸ hyU)).trans
                    (arc_aligned h hbw' (hb1' ▸ hyU)).symm)
              _ ≤ 1 := by
                  rw [sum_const, smul_eq_mul, mul_one, card_le_one]
                  intro x hx z hz; exact hPm _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hz).2
        _ = 2 ^ m := by rw [sum_const, smul_eq_mul, mul_one, card_row_labels]
    calc ∑ q ∈ T, w q.1 q.2 ≤ ∑ _q ∈ T, η := sum_le_sum fun q _ => h.wη _ _
      _ = T.card * η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ m * η := by
          have hη : 0 ≤ η := (h.w0 (fun _ => false, fun _ => false) (fun _ => false, fun _ => false)).trans
            (h.wη _ _)
          apply mul_le_mul_of_nonneg_right _ hη
          exact_mod_cast hcard

end X1362
