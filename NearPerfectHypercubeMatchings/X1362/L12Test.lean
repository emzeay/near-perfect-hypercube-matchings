import X1362.L12Loc

/-!
# Sampler tests: concentration and the local lemma

`X1362-proof.md` l. 2634–2692. A linear test of the exposure flags,
`T(ω) = Σ_{y ∈ N} a_y [y exposed]` with `|a_y| ≤ A`, reads only the seeds
`vbl = ⋃_{y ∈ N} ({y} ∪ ancK (4L+3) y)` (`test_detBy`), and one seed changes
it by at most `A (8L + 8)` (`test_bdiff`, from `expo_influence`). McDiarmid
gives the two-sided tail `2 exp(-2 t²/(A²(8L+8)²|vbl|))` (`test_tail`), and
the local lemma gives an outcome passing a family of such tests at once
(**`sampler_tests`**), given the asymmetric local-lemma inequalities.
-/

namespace X1362

open Finset Real

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

/-- The seeds read by a test. -/
noncomputable def vbl (L : ℕ) (N : Finset V) : Finset V := N.biUnion fun y => insert y (F.ancK (4 * L + 3) y)

open Classical in
/-- A linear test of the exposure flags. -/
noncomputable def test (L : ℕ) (N : Finset V) (a : V → ℝ) (ω : V → Option V) : ℝ :=
  ∑ y ∈ N, a y * if F.expo L ω y then 1 else 0

lemma test_depOn (hI : F.Indep) (L : ℕ) (N : Finset V) (a : V → ℝ) :
    DependsOn (F.vbl L N) (F.test L N a) := by
  classical
  intro ω z o hz
  unfold test
  refine sum_congr rfl fun y hy => ?_
  have hz' : z ∉ insert y (F.ancK (4 * L + 3) y) := fun h => hz (mem_biUnion.mpr ⟨y, hy, h⟩)
  have := F.expo_detBy hI L y ω z o hz'
  simp only [this]

lemma test_bdiff (hI : F.Indep) (L : ℕ) (N : Finset V) (a : V → ℝ) {A : ℝ} (hA : ∀ y, |a y| ≤ A) :
    BDiff (fun z => if z ∈ F.vbl L N then A * (8 * L + 8) else 0) (F.test L N a) := by
  classical
  intro ω z o
  dsimp only
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA z)
  by_cases hz : z ∈ F.vbl L N
  · rw [if_pos hz]
    unfold test
    rw [← sum_sub_distrib]
    set Ch := univ.filter fun y => ¬ (F.expo L ω y ↔ F.expo L (Function.update ω z o) y)
    have hpt : ∀ y ∈ N, |a y * (if F.expo L (Function.update ω z o) y then 1 else 0) -
        a y * (if F.expo L ω y then 1 else 0)| ≤ if y ∈ Ch then A else 0 := by
      intro y _
      by_cases hy : y ∈ Ch
      · rw [if_pos hy, ← mul_sub, abs_mul]
        have : |(if F.expo L (Function.update ω z o) y then (1 : ℝ) else 0) -
            (if F.expo L ω y then 1 else 0)| ≤ 1 := by split_ifs <;> norm_num
        calc _ ≤ A * 1 := mul_le_mul (hA y) this (abs_nonneg _) hA0
          _ = A := mul_one A
      · rw [if_neg hy]
        have : F.expo L ω y ↔ F.expo L (Function.update ω z o) y := by
          by_contra h; exact hy (mem_filter.mpr ⟨mem_univ _, h⟩)
        simp only [this, sub_self, abs_zero, le_refl]
    calc |∑ y ∈ N, (a y * (if F.expo L (Function.update ω z o) y then 1 else 0) -
          a y * (if F.expo L ω y then 1 else 0))|
        ≤ ∑ y ∈ N, |a y * (if F.expo L (Function.update ω z o) y then 1 else 0) -
          a y * (if F.expo L ω y then 1 else 0)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ N, (if y ∈ Ch then A else 0) := sum_le_sum hpt
      _ ≤ ∑ y, (if y ∈ Ch then A else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => by split_ifs <;> linarith
      _ = A * Ch.card := by rw [← sum_filter]; simp [Ch, mul_comm]
      _ ≤ A * (8 * L + 8) := by
          apply mul_le_mul_of_nonneg_left _ hA0
          have := F.expo_influence hI L ω z o
          have : (Ch.card : ℝ) ≤ ((2 * (4 * L + 4) : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
  · rw [if_neg hz, F.test_depOn hI L N a ω z o hz, sub_self, abs_zero]

lemma pE_neg {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [DecidableEq ι]
    (p : ∀ i, Ω i → ℝ) (Z : (∀ i, Ω i) → ℝ) : pE p (fun ω => - Z ω) = - pE p Z := by
  unfold pE; rw [← sum_neg_distrib]; exact sum_congr rfl fun ω _ => by ring

/-- **The two-sided tail of a test.** -/
theorem test_tail (hI : F.Indep) {x : V → ℝ} {c : ℝ} (hx : F.Params x c) (L : ℕ) (N : Finset V)
    (a : V → ℝ) {A : ℝ} (hA : ∀ y, |a y| ≤ A) (hA0 : 0 < A) (hN : N.Nonempty) {t : ℝ} (ht : 0 < t) :
    pPr (F.plaw x) (fun ω => t < |F.test L N a ω - pE (F.plaw x) (F.test L N a)|) ≤
      2 * exp (-2 * t ^ 2 / (A ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L N).card)) := by
  classical
  have hp0 : ∀ i o, 0 ≤ F.plaw x i o := fun i o => plaw_nonneg hx i o
  have hp1 : ∀ i, ∑ o, F.plaw x i o = 1 := fun i => plaw_sum i
  set cf : V → ℝ := fun z => if z ∈ F.vbl L N then A * (8 * L + 8) else 0
  have hC : ∑ z, cf z ^ 2 = A ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L N).card := by
    simp only [cf]
    have : ∀ z, (if z ∈ F.vbl L N then A * (8 * (L : ℝ) + 8) else 0) ^ 2 =
        if z ∈ F.vbl L N then A ^ 2 * (8 * L + 8) ^ 2 else 0 := fun z => by split_ifs <;> ring
    simp only [this]; rw [← sum_filter]; simp [mul_comm]
  have hvne : (F.vbl L N).Nonempty := by
    obtain ⟨y, hy⟩ := hN; exact ⟨y, mem_biUnion.mpr ⟨y, hy, mem_insert_self _ _⟩⟩
  have hCpos : 0 < ∑ z, cf z ^ 2 := by
    rw [hC]; have : (0 : ℝ) < (F.vbl L N).card := by exact_mod_cast hvne.card_pos
    positivity
  set Z := F.test L N a
  have hbd := F.test_bdiff hI L N a hA
  have hbd' : BDiff cf (fun ω => - Z ω) := by
    intro ω z o
    have := hbd ω z o
    rw [show -Z (Function.update ω z o) - -Z ω = -(Z (Function.update ω z o) - Z ω) by ring, abs_neg]
    exact this
  have h1 := mcdiarmid hp0 hp1 hbd ht hCpos
  have h2 := mcdiarmid hp0 hp1 hbd' ht hCpos
  rw [pE_neg] at h2
  set m := pE (F.plaw x) Z with hm
  have hsplit : pPr (F.plaw x) (fun ω => t < |Z ω - m|) ≤
      pE (F.plaw x) (fun ω => if t ≤ Z ω - m then 1 else 0) +
      pE (F.plaw x) (fun ω => if t ≤ -Z ω - -m then 1 else 0) := by
    unfold pPr pE
    rw [← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    dsimp only
    have hw := pw_nonneg hp0 ω
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hw
    by_cases h : t < |Z ω - m|
    · rcases lt_abs.mp h with h' | h'
      · rw [if_pos h, if_pos h'.le]; split_ifs <;> norm_num
      · rw [if_pos h, if_pos (show t ≤ -Z ω - -m by linarith)]; split_ifs <;> norm_num
    · rw [if_neg h]; split_ifs <;> norm_num
  rw [hC] at h1 h2
  linarith

open Classical in
/-- **All tests at once**, by the local lemma. -/
theorem sampler_tests (hI : F.Indep) {x : V → ℝ} {c : ℝ} (hx : F.Params x c) (L : ℕ)
    {I : Type} [Fintype I] [DecidableEq I] (N : I → Finset V) (a : I → V → ℝ) (A : I → ℝ)
    (hA : ∀ k y, |a k y| ≤ A k) (hA0 : ∀ k, 0 < A k) (hN : ∀ k, (N k).Nonempty)
    (tol : I → ℝ) (htol : ∀ k, 0 < tol k) (xw : I → ℝ) (hxw : ∀ k, 0 ≤ xw k ∧ xw k ≤ 1)
    (hb : ∀ k, 2 * exp (-2 * tol k ^ 2 / (A k ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (N k)).card)) ≤
      xw k * ∏ j ∈ depNbr (fun k => F.vbl L (N k)) k, (1 - xw j))
    (hpos : 0 < ∏ k, (1 - xw k)) :
    ∃ ω : V → Option V, ∀ k, |F.test L (N k) (a k) ω - pE (F.plaw x) (F.test L (N k) (a k))| ≤ tol k := by
  have hp0 : ∀ i o, 0 ≤ F.plaw x i o := fun i o => plaw_nonneg hx i o
  have hp1 : ∀ i, ∑ o, F.plaw x i o = 1 := fun i => plaw_sum i
  set E : I → (V → Option V) → Prop := fun k ω =>
    tol k < |F.test L (N k) (a k) ω - pE (F.plaw x) (F.test L (N k) (a k))|
  have hdet : ∀ k, DetBy (F.vbl L (N k)) (E k) := by
    intro k ω z o hz
    simp only [E, F.test_depOn hI L (N k) (a k) ω z o hz]
  have hll := lll (p := F.plaw x) (E := E) (vbl := fun k => F.vbl L (N k)) hp0 hp1 hdet xw hxw
    (fun k => (F.test_tail hI hx L (N k) (a k) (hA k) (hA0 k) (hN k) (htol k)).trans (hb k))
  obtain ⟨ω, hω⟩ := exists_of_pPr_pos (lt_of_lt_of_le hpos hll)
  exact ⟨ω, fun k => not_lt.mp (hω k (mem_univ k))⟩

end RForest

end X1362
