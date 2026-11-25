import X1362.L12Dep

/-!
# Sampler tests, I: local tests and one global test

`X1362-proof.md` l. 3108–3112 ("The concentration and local-lemma
calculation of the sampler gives all these tests together"), with the
asymmetric local lemma of l. 2673–2687. The tests are indexed by
`Option I`: `some k` are the local tests, `none` is the single global test.
Assign local-lemma weight `2p` to every local test and an arbitrary weight
`xg` to the global one. If

* every nonempty local test fails with probability at most `p`
  (McDiarmid bound `2 exp(-2 t²/(A²(8L+8)²|vbl|)) ≤ p`),
* the global test (if nonempty) fails with probability at most `pg`,
* every local test meets at most `Dl` local tests, the global test meets at
  most `Dg` tests,
* `0 ≤ p`, `4p ≤ 1`, `0 ≤ xg`, `2p Dl + xg ≤ 1/2` and `pg ≤ xg (1 - 2p Dg)`,

then one outcome passes all tests (**`sampler_tests_two`**). With
`xg = √pg` the last two conditions follow from `2p Dl + √pg ≤ 1/2` and
`√pg + 2p Dg ≤ 1` (**`sampler_tests_two_sqrt`**). Empty tests are allowed
(they pass trivially).
-/

namespace X1362

open Finset Real

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

/-- Weierstrass product inequality. -/
lemma prod_one_sub_ge {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have haj0 := h0 j (mem_insert_self j s)
    have haj1 := h1 j (mem_insert_self j s)
    have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have : (1 - x j) * (1 - ∑ i ∈ s, x i) ≤ (1 - x j) * ∏ i ∈ s, (1 - x i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

open Classical in
/-- The failure probability of a test: zero for an empty test, the McDiarmid bound otherwise. -/
lemma test_fail_le (hI : F.Indep) {x : V → ℝ} {c : ℝ} (hx : F.Params x c) (L : ℕ) (N : Finset V)
    (a : V → ℝ) {A : ℝ} (hA : ∀ y, |a y| ≤ A) (hA0 : 0 < A) {t : ℝ} (ht : 0 < t) {pb : ℝ}
    (hpb0 : 0 ≤ pb)
    (hpb : N.Nonempty → 2 * exp (-2 * t ^ 2 / (A ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L N).card)) ≤ pb) :
    pPr (F.plaw x) (fun ω => t < |F.test L N a ω - pE (F.plaw x) (F.test L N a)|) ≤ pb := by
  rcases N.eq_empty_or_nonempty with hN | hN
  · have hp0 : ∀ i o, 0 ≤ F.plaw x i o := fun i o => plaw_nonneg hx i o
    have : (fun ω => t < |F.test L N a ω - pE (F.plaw x) (F.test L N a)|) = fun _ => False := by
      funext ω
      simp only [test, hN, sum_empty, pE_test, sub_zero, abs_zero, eq_iff_iff, iff_false, not_lt]
      exact ht.le
    rw [this]
    unfold pPr pE; simpa using hpb0
  · exact (F.test_tail hI hx L N a hA hA0 hN ht).trans (hpb hN)

set_option maxHeartbeats 1000000 in

/-- A positive-probability event holds at an outcome of positive weight. -/
lemma exists_pw_pos_of_pPr_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {p : ∀ i, Ω i → ℝ} {E : (∀ i, Ω i) → Prop}
    (h : 0 < pPr p E) : ∃ ω, E ω ∧ 0 < pw p ω := by
  classical
  by_contra hno
  push Not at hno
  unfold pPr pE at h
  have : ∑ ω, pw p ω * (if E ω then (1 : ℝ) else 0) ≤ 0 := by
    apply Finset.sum_nonpos; intro ω _
    by_cases hE : E ω
    · simp only [hE, ↓reduceIte, mul_one]; exact hno ω hE
    · simp [hE]
  linarith

open Classical in
/-- **Local tests and one global test** (asymmetric local lemma). -/
theorem sampler_tests_two (hI : F.Indep) {x : V → ℝ} {c : ℝ} (hx : F.Params x c) (L : ℕ)
    {I : Type} [Fintype I] [DecidableEq I] (N : Option I → Finset V) (a : Option I → V → ℝ)
    (A : Option I → ℝ) (hA : ∀ k y, |a k y| ≤ A k) (hA0 : ∀ k, 0 < A k)
    (tol : Option I → ℝ) (htol : ∀ k, 0 < tol k) {p pg xg : ℝ} {Dl Dg : ℕ}
    (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (hxg : 0 ≤ xg)
    (hloc : ∀ k : I, (N (some k)).Nonempty → 2 * exp (-2 * tol (some k) ^ 2 /
      (A (some k) ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (N (some k))).card)) ≤ p)
    (hglob : (N none).Nonempty →
      2 * exp (-2 * tol none ^ 2 / (A none ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (N none)).card)) ≤ pg)
    (hDl : ∀ k : I, ((depNbr (fun k => F.vbl L (N k)) (some k)).filter fun j => j.isSome).card ≤ Dl)
    (hDg : (depNbr (fun k => F.vbl L (N k)) none).card ≤ Dg)
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p * Dg)) :
    ∃ ω : V → Option V, 0 < pw (F.plaw x) ω ∧
      ∀ k, |F.test L (N k) (a k) ω - pE (F.plaw x) (F.test L (N k) (a k))| ≤ tol k := by
  have hpp0 : ∀ i o, 0 ≤ F.plaw x i o := fun i o => plaw_nonneg hx i o
  have hpp1 : ∀ i, ∑ o, F.plaw x i o = 1 := fun i => plaw_sum i
  set vb : Option I → Finset V := fun k => F.vbl L (N k)
  set E : Option I → (V → Option V) → Prop := fun k ω =>
    tol k < |F.test L (N k) (a k) ω - pE (F.plaw x) (F.test L (N k) (a k))|
  have hdet : ∀ k, DetBy (vb k) (E k) := by
    intro k ω z o hz
    simp only [E, F.test_depOn hI L (N k) (a k) ω z o hz]
  set xw : Option I → ℝ := fun k => match k with | none => xg | some _ => 2 * p
  have hDl0 : (0 : ℝ) ≤ 2 * p * Dl := by positivity
  have hxg2 : xg ≤ 1 / 2 := by linarith
  have hxw : ∀ k, 0 ≤ xw k ∧ xw k ≤ 1 / 2 := by
    intro k; cases k with
    | none => exact ⟨hxg, hxg2⟩
    | some _ => exact ⟨by simp only [xw]; linarith, by simp only [xw]; linarith⟩
  have hxw' : ∀ k, 0 ≤ xw k ∧ xw k ≤ 1 := fun k => ⟨(hxw k).1, by linarith [(hxw k).2]⟩
  -- sums of weights over a set of tests
  have hsum : ∀ S : Finset (Option I), ∑ j ∈ S, xw j ≤
      2 * p * (S.filter fun j => j.isSome).card + (if none ∈ S then xg else 0) := by
    intro S
    rw [← sum_filter_add_sum_filter_not S (fun j => j.isSome)]
    have e1 : ∑ j ∈ S.filter (fun j => j.isSome), xw j = 2 * p * (S.filter fun j => j.isSome).card := by
      rw [sum_congr rfl (g := fun _ => 2 * p), sum_const, nsmul_eq_mul]; · ring
      intro j hj
      obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hj).2
      rfl
    have e2 : ∑ j ∈ S.filter (fun j => ¬ j.isSome), xw j ≤ if none ∈ S then xg else 0 := by
      have hsub : S.filter (fun j => ¬ j.isSome) ⊆ if none ∈ S then {none} else ∅ := by
        intro j hj
        obtain ⟨hjS, hjn⟩ := mem_filter.mp hj
        have : j = none := by simpa using hjn
        subst this; simp [hjS]
      by_cases hn : none ∈ S
      · rw [if_pos hn]; rw [if_pos hn] at hsub
        calc ∑ j ∈ S.filter (fun j => ¬ j.isSome), xw j ≤ ∑ j ∈ ({none} : Finset (Option I)), xw j :=
              sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hxw j).1
          _ = xg := by simp [xw]
      · rw [if_neg hn]; rw [if_neg hn] at hsub
        rw [subset_empty.mp hsub, sum_empty]
    rw [e1]; linarith
  have hb : ∀ k, pPr (F.plaw x) (E k) ≤ xw k * ∏ j ∈ depNbr vb k, (1 - xw j) := by
    intro k
    have hW := prod_one_sub_ge (depNbr vb k) xw (fun j _ => (hxw' j).1) (fun j _ => (hxw' j).2)
    have hs := hsum (depNbr vb k)
    cases k with
    | none =>
      have hnn : none ∉ depNbr vb none := by simp [depNbr]
      rw [if_neg hnn] at hs
      have hc : ((depNbr vb none).filter fun j => j.isSome).card ≤ Dg :=
        (card_le_card (filter_subset _ _)).trans hDg
      have hc' : ((((depNbr vb none).filter fun j => j.isSome).card : ℕ) : ℝ) ≤ Dg := by exact_mod_cast hc
      have hprod0 : 0 ≤ ∏ j ∈ depNbr vb none, (1 - xw j) :=
        prod_nonneg fun j _ => by linarith [(hxw' j).2]
      refine F.test_fail_le hI hx L _ _ (hA none) (hA0 none) (htol none) (mul_nonneg hxg hprod0) ?_
      intro hne
      refine (hglob hne).trans (h2.trans (mul_le_mul_of_nonneg_left ?_ hxg))
      have : 2 * p * (((depNbr vb none).filter fun j => j.isSome).card : ℝ) ≤ 2 * p * Dg :=
        mul_le_mul_of_nonneg_left hc' (by linarith)
      linarith
    | some k =>
      have hc : ((((depNbr vb (some k)).filter fun j => j.isSome).card : ℕ) : ℝ) ≤ Dl := by
        exact_mod_cast hDl k
      have hg : (if none ∈ depNbr vb (some k) then xg else 0) ≤ xg := by split_ifs <;> linarith
      have : 2 * p * (((depNbr vb (some k)).filter fun j => j.isSome).card : ℝ) ≤ 2 * p * Dl :=
        mul_le_mul_of_nonneg_left hc (by linarith)
      have hhalf : 1 / 2 ≤ ∏ j ∈ depNbr vb (some k), (1 - xw j) := by linarith
      have hx2 : xw (some k) = 2 * p := rfl
      refine F.test_fail_le hI hx L _ _ (hA (some k)) (hA0 (some k)) (htol (some k))
        (mul_nonneg (hxw (some k)).1 (by linarith)) ?_
      intro hne
      refine (hloc k hne).trans ?_
      rw [hx2]; nlinarith
  have hpos : 0 < ∏ k, (1 - xw k) := prod_pos fun k _ => by linarith [(hxw k).2]
  have hll := lll (p := F.plaw x) (E := E) (vbl := vb) hpp0 hpp1 hdet xw hxw' hb
  obtain ⟨ω, hω, hωp⟩ := exists_pw_pos_of_pPr_pos (lt_of_lt_of_le hpos hll)
  exact ⟨ω, hωp, fun k => not_lt.mp (hω k (mem_univ k))⟩

open Classical in
/-- **Local tests and one global test**, with global weight `√pg`. -/
theorem sampler_tests_two_sqrt (hI : F.Indep) {x : V → ℝ} {c : ℝ} (hx : F.Params x c) (L : ℕ)
    {I : Type} [Fintype I] [DecidableEq I] (N : Option I → Finset V) (a : Option I → V → ℝ)
    (A : Option I → ℝ) (hA : ∀ k y, |a k y| ≤ A k) (hA0 : ∀ k, 0 < A k)
    (tol : Option I → ℝ) (htol : ∀ k, 0 < tol k) {p pg : ℝ} {Dl Dg : ℕ}
    (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (hpg0 : 0 ≤ pg)
    (hloc : ∀ k : I, (N (some k)).Nonempty → 2 * exp (-2 * tol (some k) ^ 2 /
      (A (some k) ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (N (some k))).card)) ≤ p)
    (hglob : (N none).Nonempty →
      2 * exp (-2 * tol none ^ 2 / (A none ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (N none)).card)) ≤ pg)
    (hDl : ∀ k : I, ((depNbr (fun k => F.vbl L (N k)) (some k)).filter fun j => j.isSome).card ≤ Dl)
    (hDg : (depNbr (fun k => F.vbl L (N k)) none).card ≤ Dg)
    (h1 : 2 * p * Dl + √pg ≤ 1 / 2) (h2 : √pg + 2 * p * Dg ≤ 1) :
    ∃ ω : V → Option V, 0 < pw (F.plaw x) ω ∧
      ∀ k, |F.test L (N k) (a k) ω - pE (F.plaw x) (F.test L (N k) (a k))| ≤ tol k := by
  refine F.sampler_tests_two hI hx L N a A hA hA0 tol htol hp0 hp4 (Real.sqrt_nonneg pg) hloc hglob
    hDl hDg h1 ?_
  have hs := Real.mul_self_sqrt hpg0
  have : 0 ≤ √pg := Real.sqrt_nonneg pg
  nlinarith

end RForest

end X1362
