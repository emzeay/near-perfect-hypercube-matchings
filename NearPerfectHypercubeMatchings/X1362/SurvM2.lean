import X1362.SurvM1

/-!
# Survivor assembly: the receiver pools and their count tests

`X1362-proof.md` l. 3097–3103. The pool of an old hole `h` is the set of its
active covered neighbours off the projected old mates (`poolC`). Its count
test reads the exposed copies of the pool (`poolN`). The test value counts
the pool labels unmatched by the sampled `J` (`test_poolN`), and its mean is
at least `|P h| (β - 1/q)` (`mean_poolN_ge`); together with the test
tolerance this gives the lower bound `L0` of `forest_stage`
(**`pool_unmatched_ge`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

open Classical in
/-- The receiver pool of an old hole. -/
noncomputable def poolC {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
    (Om : Finset (Cube d)) (h : Cube (d + 1)) : Finset (Cube (d + 1)) :=
  if h ∈ holes M then univ.filter fun c => (cubeGraph (d + 1)).Adj h c ∧
    (chartOf M hM j Om).Act (labEquiv j c) ∧ (chartOf M hM j Om).Cov (labEquiv j c) ∧
    (labEquiv j c).2 ∉ (chartOf M hM j Om).PO
  else ∅

/-- The count-test set of a pool. -/
noncomputable def poolN {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
    (Om : Finset (Cube d)) (h : Cube (d + 1)) : Finset (Lab d ⊕ Lab d) :=
  (poolC hM j Om h).image fun c => ErasedChart.cp (labEquiv j c)

variable {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1)) (Om : Finset (Cube d))

open Classical in
lemma poolC_props (h : Cube (d + 1)) (hh : h ∈ holes M) (c : Cube (d + 1)) (hc : c ∈ poolC hM j Om h) :
    (cubeGraph (d + 1)).Adj h c ∧ c ∉ holes M ∧ (labEquiv j c).2 ∉ Om := by
  unfold poolC at hc; rw [if_pos hh] at hc
  obtain ⟨h1, h2, h3, -⟩ := (Finset.mem_filter.mp hc).2
  exact ⟨h1, fun h' => (chartOf_not_cov_iff hM j Om c).mpr h' h3, h2⟩

open Classical in
lemma card_poolC_le (h : Cube (d + 1)) : (poolC hM j Om h).card ≤ d + 1 := by
  unfold poolC; split_ifs
  · refine le_trans (card_le_card ?_) (card_nbrS h)
    intro c hc; exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hc).2.1⟩
  · simp

open Classical in
lemma card_poolN_le (h : Cube (d + 1)) : (poolN hM j Om h).card ≤ d + 1 := by
  unfold poolN; exact card_image_le.trans (card_poolC_le hM j Om h)

open Classical in
/-- Every copy lies in the count sets of at most `d + 1` holes. -/
lemma card_poolN_mult_le (z : Lab d ⊕ Lab d) :
    (univ.filter fun h => z ∈ poolN hM j Om h).card ≤ d + 1 := by
  rcases (Finset.univ : Finset (Cube (d + 1))).eq_empty_or_nonempty with he | _
  · simp [he]
  by_cases hz : ∃ c, ErasedChart.cp (labEquiv j c) = z
  · obtain ⟨c, rfl⟩ := hz
    refine le_trans (card_le_card ?_) (card_nbrS c)
    intro h hh
    obtain ⟨c', hc', he'⟩ := mem_image.mp (Finset.mem_filter.mp hh).2
    have : c' = c := (labEquiv j).injective (ErasedChart.cp_injective he')
    subst this
    unfold poolC at hc'
    split_ifs at hc' with hhol
    · exact Finset.mem_filter.mpr ⟨mem_univ _, ((Finset.mem_filter.mp hc').2.1).symm⟩
    · simp at hc'
  · have : (univ.filter fun h => z ∈ poolN hM j Om h) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro h _ hh
      obtain ⟨c, -, he⟩ := mem_image.mp hh
      exact hz ⟨c, he⟩
    rw [this]; simp

variable {β : ℝ} {pp : Lab d → ℝ} (W : (chartOf M hM j Om).PWit β pp) {q : ℕ} (hq : 0 < q)
  (w' : Lab d → Lab d → ℝ) (hw0 : ∀ a b, 0 ≤ w' a b)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hroot : ∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
  (hws : ∀ a b, 0 < w' a b → 0 < W.p a b)
  (H : Finset (Lab d ⊕ Lab d)) {x : Lab d ⊕ Lab d → ℝ} {c : ℝ} (hx : (rfOf par dep hdep H).Params x c) (L : ℕ)
  (hm : ∀ v, ((rfOf par dep hdep H).par v).isSome →
    pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).sel L ω v = true) = X1362.ewt w' par v)
  (hrow : ∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊)
  (hcol : ∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊)

open Classical in
include hq hw0 hpp hroot hws hx hm hrow hcol in
/-- **Unmatched labels in a pool.** -/
theorem pool_unmatched_ge {arm : Lab d → Lab d}
    (harm : ∀ u ∈ (chartOf M hM j Om).fixedH Om,
      (arm u = ErasedChart.cap u ∨ arm u = (chartOf M hM j Om).rrcv u) ∧ (arm u).2 ∈ Om ∧
        (chartOf M hM j Om).Cov (arm u))
    (hβ1 : β ≤ 1) (ω) {th : ℝ} (h : Cube (d + 1)) (hh : h ∈ holes M)
    (hT : |(rfOf par dep hdep H).test L (poolN hM j Om h) (fun _ => 1) ω -
      ∑ v ∈ poolN hM j Om h, pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ th) :
    ((poolC hM j Om h).card : ℝ) * (β - 1 / q) - th ≤
      (((poolC hM j Om h).filter fun c => ¬ ∃ u, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj c u).card : ℝ) := by
  have hmem : ∀ c ∈ poolC hM j Om h, (chartOf M hM j Om).Act (labEquiv j c) ∧ (chartOf M hM j Om).Cov (labEquiv j c) := by
    intro c hc
    unfold poolC at hc; rw [if_pos hh] at hc
    exact ⟨(Finset.mem_filter.mp hc).2.2.1, (Finset.mem_filter.mp hc).2.2.2.1⟩
  have htest : (rfOf par dep hdep H).test L (poolN hM j Om h) (fun _ => 1) ω =
      (((poolC hM j Om h).filter fun c => ¬ ∃ u, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj c u).card : ℝ) := by
    unfold RForest.test poolN
    rw [sum_image (fun a _ b _ hab => (labEquiv j).injective (ErasedChart.cp_injective hab)), card_filter]
    push_cast
    apply sum_congr rfl; intro c hc
    have hiff := ErasedChart.selJ_iff_not_expo hM j Om W w' par dep hdep hpp hws H L ω arm harm (hmem c hc).1
    simp only [one_mul]
    by_cases hE : (rfOf par dep hdep H).expo L ω (ErasedChart.cp (labEquiv j c))
    · have : ¬ ∃ u, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj c u := fun h' => hiff.mp h' hE
      simp only [Function.Embedding.coeFn_mk, hE, this, ↓reduceIte, not_true_eq_false, not_false_eq_true, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
    · have : ∃ u, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj c u := hiff.mpr hE
      simp only [Function.Embedding.coeFn_mk, hE, this, ↓reduceIte, not_true_eq_false, not_false_eq_true, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
  have hmean : ((poolC hM j Om h).card : ℝ) * (β - 1 / q) ≤
      ∑ v ∈ poolN hM j Om h, pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v) := by
    unfold poolN; rw [sum_image (fun a _ b _ hab => (labEquiv j).injective (ErasedChart.cp_injective hab))]
    rw [show ((poolC hM j Om h).card : ℝ) * (β - 1 / q) = ∑ _c ∈ poolC hM j Om h, (β - 1 / q) by
      rw [sum_const, nsmul_eq_mul]]
    apply sum_le_sum; intro c hc
    obtain ⟨ha, hcv⟩ := hmem c hc
    have hnh : ¬ (chartOf M hM j Om).Hole (labEquiv j c) := fun h' => h'.2 hcv
    have h1 := ErasedChart.mexF_close W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol ha
    have h2 := ErasedChart.nomb_ge W hβ1 ha
    unfold ErasedChart.mexF at h1
    rw [if_neg hnh] at h1
    have := (abs_le.mp h1).1
    linarith
  rw [htest] at hT
  linarith [(abs_le.mp hT).1]

end X1362
