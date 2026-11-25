import X1362.DirectedFinish

/-!
# Probability tools on finite spaces

`X1362-proof.md` l. 219–291 (probability estimates). A finite probability
distribution is a weight function `q` with nonnegative values summing to one.
* `hoeffding_fin`: Hoeffding's lemma, `E e^{sV} ≤ e^{(b-a)²s²/8}` for
  mean-zero `V ∈ [a, b]`, obtained from Mathlib's
  `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` on the discrete measure.
-/

namespace X1362

open MeasureTheory ProbabilityTheory Finset

/-- **Hoeffding's lemma on a finite space.** -/
theorem hoeffding_fin {X : Type*} [Fintype X] [DecidableEq X] (q : X → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) (v : X → ℝ) {a b : ℝ} (hv : ∀ x, a ≤ v x ∧ v x ≤ b)
    (hm : ∑ x, q x * v x = 0) (s : ℝ) :
    ∑ x, q x * Real.exp (s * v x) ≤ Real.exp ((b - a) ^ 2 * s ^ 2 / 8) := by
  classical
  letI : MeasurableSpace X := ⊤
  haveI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  set μ : Measure X := ∑ x, ENNReal.ofReal (q x) • Measure.dirac x with hμ
  have hμx : ∀ x, μ {x} = ENNReal.ofReal (q x) := by
    intro x
    rw [hμ, FunLike.coe_sum, Finset.sum_apply]
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp [Measure.dirac_apply_of_mem]
    · intro y _ hy
      rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
      simp [Ne.symm hy]
    · simp
  have hμr : ∀ x, μ.real {x} = q x := by
    intro x; rw [Measure.real, hμx, ENNReal.toReal_ofReal (hq0 x)]
  haveI : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, FunLike.coe_sum, Finset.sum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hq0 x), hq1, ENNReal.ofReal_one]
  have hint : ∀ f : X → ℝ, ∫ x, f x ∂μ = ∑ x, q x * f x := by
    intro f
    rw [integral_fintype (Integrable.of_finite)]
    simp_rw [hμr, smul_eq_mul]
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := v) (a := a) (b := b)
    (Measurable.of_discrete.aemeasurable) (Filter.Eventually.of_forall fun x => hv x)
    (by rw [hint]; exact hm)
  have h := hsg.mgf_le s
  have hab : a ≤ b := by
    rcases isEmpty_or_nonempty X with h0 | ⟨⟨x⟩⟩
    · exfalso; simp at hq1
    · exact (hv x).1.trans (hv x).2
  unfold mgf at h
  rw [hint] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  push_cast
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; ring

/-! ## Product spaces -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)]

/-- The product weight. -/
def pw (p : ∀ i, Ω i → ℝ) (ω : ∀ i, Ω i) : ℝ := ∏ i, p i (ω i)

/-- The expectation under the product distribution. -/
def pE (p : ∀ i, Ω i → ℝ) (Z : (∀ i, Ω i) → ℝ) : ℝ := ∑ ω, pw p ω * Z ω

/-- Averaging out the coordinate `a`. -/
def avgAt (p : ∀ i, Ω i → ℝ) (a : ι) (Z : (∀ i, Ω i) → ℝ) : (∀ i, Ω i) → ℝ :=
  fun ω => ∑ x, p a x * Z (Function.update ω a x)

lemma pw_nonneg {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (ω : ∀ i, Ω i) : 0 ≤ pw p ω :=
  prod_nonneg fun i _ => hp0 i _

lemma update_piSplitAt (a : ι) (x y : Ω a) (r : ∀ j : {j // j ≠ a}, Ω j) :
    Function.update ((Equiv.piSplitAt a Ω).symm (x, r)) a y = (Equiv.piSplitAt a Ω).symm (y, r) := by
  funext j
  by_cases h : j = a
  · subst h; simp [Equiv.piSplitAt_symm_apply]
  · rw [Function.update_of_ne h, Equiv.piSplitAt_symm_apply, Equiv.piSplitAt_symm_apply,
      dif_neg h, dif_neg h]

lemma pw_piSplitAt (p : ∀ i, Ω i → ℝ) (a : ι) (x : Ω a) (r : ∀ j : {j // j ≠ a}, Ω j) :
    pw p ((Equiv.piSplitAt a Ω).symm (x, r)) = p a x * ∏ j : {j // j ≠ a}, p j (r j) := by
  unfold pw
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]
  congr 1
  · simp [Equiv.piSplitAt_symm_apply]
  · apply prod_congr rfl; intro j _
    rw [Equiv.piSplitAt_symm_apply, dif_neg j.2]

lemma sum_piSplitAt {β : Type*} [AddCommMonoid β] (a : ι) (F : (∀ i, Ω i) → β) :
    ∑ ω, F ω = ∑ x : Ω a, ∑ r : (∀ j : {j // j ≠ a}, Ω j), F ((Equiv.piSplitAt a Ω).symm (x, r)) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Equiv.piSplitAt a Ω).symm]

/-- **Averaging out a coordinate preserves expectations.** -/
theorem pE_avgAt {p : ∀ i, Ω i → ℝ} (hp1 : ∀ i, ∑ x, p i x = 1) (a : ι) (Z : (∀ i, Ω i) → ℝ) :
    pE p (avgAt p a Z) = pE p Z := by
  unfold pE avgAt
  rw [sum_piSplitAt a, sum_piSplitAt a (fun ω => pw p ω * Z ω)]
  simp_rw [update_piSplitAt, pw_piSplitAt]
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro r _
  rw [← sum_mul, ← sum_mul, hp1, one_mul, mul_sum]
  apply sum_congr rfl; intro y _; ring

/-- `Z` depends only on the coordinates in `S`. -/
def DependsOn (S : Finset ι) (Z : (∀ i, Ω i) → ℝ) : Prop :=
  ∀ ω a x, a ∉ S → Z (Function.update ω a x) = Z ω

/-- Bounded differences. -/
def BDiff (c : ι → ℝ) (Z : (∀ i, Ω i) → ℝ) : Prop :=
  ∀ ω a x, |Z (Function.update ω a x) - Z ω| ≤ c a

lemma sum_pw_eq_one {p : ∀ i, Ω i → ℝ} (hp1 : ∀ i, ∑ x, p i x = 1) : ∑ ω, pw p ω = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun i x => p i x)]
  simp [hp1]

lemma pE_mono {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) {F G : (∀ i, Ω i) → ℝ}
    (h : ∀ ω, F ω ≤ G ω) : pE p F ≤ pE p G :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (pw_nonneg hp0 ω)

lemma pE_const {p : ∀ i, Ω i → ℝ} (hp1 : ∀ i, ∑ x, p i x = 1) (k : ℝ) : pE p (fun _ => k) = k := by
  unfold pE; rw [← sum_mul, sum_pw_eq_one hp1, one_mul]

lemma pE_mul_const {p : ∀ i, Ω i → ℝ} (k : ℝ) (F : (∀ i, Ω i) → ℝ) :
    pE p (fun ω => k * F ω) = k * pE p F := by
  unfold pE; rw [mul_sum]; apply sum_congr rfl; intro ω _; ring

lemma const_of_dependsOn_empty {Z : (∀ i, Ω i) → ℝ} (h : DependsOn ∅ Z) (ω ω' : ∀ i, Ω i) :
    Z ω = Z ω' := by
  classical
  have key : ∀ T : Finset ι, ∀ ω ω' : ∀ i, Ω i, (∀ i ∉ T, ω i = ω' i) → Z ω = Z ω' := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro ω ω' h'; rw [show ω = ω' from funext fun i => h' i (notMem_empty i)]
    | insert a T _ ih =>
      intro ω ω' h'
      rw [← h (ω) a (ω' a) (notMem_empty a)]
      apply ih
      intro i hi
      by_cases hia : i = a
      · subst hia; simp
      · rw [Function.update_of_ne hia]; exact h' i (by simp [hia, hi])
  exact key univ ω ω' (fun i hi => absurd (mem_univ i) hi)

lemma avgAt_update_self (p : ∀ i, Ω i → ℝ) (a : ι) (Z : (∀ i, Ω i) → ℝ) (ω : ∀ i, Ω i) (y : Ω a) :
    avgAt p a Z (Function.update ω a y) = avgAt p a Z ω := by
  unfold avgAt; simp only [Function.update_idem]

lemma avgAt_dependsOn {p : ∀ i, Ω i → ℝ} {a : ι} {S : Finset ι} {Z : (∀ i, Ω i) → ℝ}
    (h : DependsOn (insert a S) Z) : DependsOn S (avgAt p a Z) := by
  intro ω b y hb
  by_cases hba : b = a
  · subst hba; exact avgAt_update_self p b Z ω y
  · unfold avgAt
    apply sum_congr rfl; intro x _
    rw [Function.update_comm hba]
    rw [h _ b y (by simp [hba, hb])]

lemma avgAt_bdiff {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1) {a : ι}
    {c : ι → ℝ} {Z : (∀ i, Ω i) → ℝ} (h : BDiff c Z) : BDiff c (avgAt p a Z) := by
  intro ω b y
  by_cases hba : b = a
  · subst hba
    rw [avgAt_update_self, sub_self, abs_zero]
    exact (abs_nonneg _).trans (h ω b y)
  · unfold avgAt
    rw [← sum_sub_distrib]
    calc |∑ x, (p a x * Z (Function.update (Function.update ω b y) a x) - p a x * Z (Function.update ω a x))|
        ≤ ∑ x, |p a x * Z (Function.update (Function.update ω b y) a x) - p a x * Z (Function.update ω a x)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, p a x * c b := by
          apply sum_le_sum; intro x _
          rw [← mul_sub, abs_mul, abs_of_nonneg (hp0 a x), Function.update_comm hba]
          exact mul_le_mul_of_nonneg_left (h _ b y) (hp0 a x)
      _ = c b := by rw [← sum_mul, hp1, one_mul]

/-- One coordinate: Hoeffding's lemma at a fixed point. -/
lemma avgAt_exp_le {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1) {a : ι}
    {c : ι → ℝ} {Z : (∀ i, Ω i) → ℝ} (h : BDiff c Z) (s : ℝ) (ω : ∀ i, Ω i) :
    ∑ x, p a x * Real.exp (s * (Z (Function.update ω a x) - avgAt p a Z ω)) ≤
      Real.exp ((c a) ^ 2 * s ^ 2 / 8) := by
  classical
  have hne : (univ : Finset (Ω a)).Nonempty := by
    by_contra h0; rw [not_nonempty_iff_eq_empty] at h0; have := hp1 a; rw [h0] at this; simp at this
  set vals := (univ : Finset (Ω a)).image fun x => Z (Function.update ω a x)
  set mn := vals.min' (hne.image _)
  obtain ⟨x₀, -, hx₀⟩ := mem_image.mp (vals.min'_mem (hne.image _))
  have hlo : ∀ x, mn ≤ Z (Function.update ω a x) := fun x => vals.min'_le _ (mem_image_of_mem _ (mem_univ x))
  have hhi : ∀ x, Z (Function.update ω a x) ≤ mn + c a := by
    intro x
    have := h (Function.update ω a x₀) a x
    simp only [Function.update_idem] at this
    have hx0 : Z (Function.update ω a x₀) = mn := hx₀
    rw [hx0] at this
    linarith [le_abs_self (Z (Function.update ω a x) - mn)]
  have hmean : ∑ x, p a x * (Z (Function.update ω a x) - avgAt p a Z ω) = 0 := by
    simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul]; unfold avgAt; ring
  have := hoeffding_fin (p a) (hp0 a) (hp1 a) (fun x => Z (Function.update ω a x) - avgAt p a Z ω)
    (a := mn - avgAt p a Z ω) (b := mn + c a - avgAt p a Z ω)
    (fun x => ⟨by linarith [hlo x], by linarith [hhi x]⟩) hmean s
  refine this.trans (le_of_eq ?_)
  congr 1; ring

/-- **Bounded differences: the moment generating function.** -/
theorem mcdiarmid_mgf {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    {c : ι → ℝ} (s : ℝ) :
    ∀ (S : Finset ι) (Z : (∀ i, Ω i) → ℝ), DependsOn S Z → BDiff c Z →
      pE p (fun ω => Real.exp (s * (Z ω - pE p Z))) ≤ Real.exp (s ^ 2 * (∑ i ∈ S, c i ^ 2) / 8) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro Z hdep _
    rcases isEmpty_or_nonempty (∀ i, Ω i) with he | ⟨⟨ω₀⟩⟩
    · unfold pE; simp
    · have hc : ∀ ω, Z ω = Z ω₀ := fun ω => const_of_dependsOn_empty hdep ω ω₀
      have hEZ : pE p Z = Z ω₀ := by
        rw [show Z = fun _ => Z ω₀ from funext hc, pE_const hp1]
      have : (fun ω => Real.exp (s * (Z ω - pE p Z))) = fun _ => 1 := by
        funext ω; rw [hc, hEZ]; simp
      rw [this, pE_const hp1]; simp
  | insert a S haS ih =>
    intro Z hdep hbd
    set Y := avgAt p a Z
    have hY1 : DependsOn S Y := avgAt_dependsOn hdep
    have hY2 : BDiff c Y := avgAt_bdiff hp0 hp1 hbd
    have hEY : pE p Y = pE p Z := pE_avgAt hp1 a Z
    rw [← pE_avgAt hp1 a]
    have hpt : ∀ ω, avgAt p a (fun ω => Real.exp (s * (Z ω - pE p Z))) ω ≤
        Real.exp ((c a) ^ 2 * s ^ 2 / 8) * Real.exp (s * (Y ω - pE p Y)) := by
      intro ω
      unfold avgAt
      have e : ∀ x, Real.exp (s * (Z (Function.update ω a x) - pE p Z)) =
          Real.exp (s * (Y ω - pE p Y)) * Real.exp (s * (Z (Function.update ω a x) - Y ω)) := by
        intro x; rw [← Real.exp_add, hEY]; ring_nf
      simp_rw [e]
      have : ∑ x, p a x * (Real.exp (s * (Y ω - pE p Y)) * Real.exp (s * (Z (Function.update ω a x) - Y ω))) =
          Real.exp (s * (Y ω - pE p Y)) * ∑ x, p a x * Real.exp (s * (Z (Function.update ω a x) - Y ω)) := by
        rw [mul_sum]; apply sum_congr rfl; intro x _; ring
      rw [this, mul_comm (Real.exp ((c a) ^ 2 * s ^ 2 / 8))]
      exact mul_le_mul_of_nonneg_left (avgAt_exp_le hp0 hp1 hbd s ω) (Real.exp_pos _).le
    refine (pE_mono hp0 hpt).trans ?_
    rw [pE_mul_const]
    have := ih Y hY1 hY2
    calc Real.exp ((c a) ^ 2 * s ^ 2 / 8) * pE p (fun ω => Real.exp (s * (Y ω - pE p Y)))
        ≤ Real.exp ((c a) ^ 2 * s ^ 2 / 8) * Real.exp (s ^ 2 * (∑ i ∈ S, c i ^ 2) / 8) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 * (∑ i ∈ insert a S, c i ^ 2) / 8) := by
          rw [← Real.exp_add, sum_insert haS]; ring_nf

/-- **McDiarmid's inequality** (upper tail). -/
theorem mcdiarmid {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    {c : ι → ℝ} {Z : (∀ i, Ω i) → ℝ} (hbd : BDiff c Z) {t : ℝ} (ht : 0 < t)
    (hC : 0 < ∑ i, c i ^ 2) :
    pE p (fun ω => if t ≤ Z ω - pE p Z then 1 else 0) ≤ Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  classical
  set C := ∑ i, c i ^ 2
  set s := 4 * t / C
  have hs : 0 ≤ s := by positivity
  have hind : ∀ ω, (if t ≤ Z ω - pE p Z then (1 : ℝ) else 0) ≤
      Real.exp (-(s * t)) * Real.exp (s * (Z ω - pE p Z)) := by
    intro ω
    rw [← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp; nlinarith
    · exact (Real.exp_pos _).le
  refine (pE_mono hp0 hind).trans ?_
  rw [pE_mul_const]
  have hm := mcdiarmid_mgf hp0 hp1 s univ Z (fun ω a x ha => absurd (mem_univ a) ha) hbd
  calc Real.exp (-(s * t)) * pE p (fun ω => Real.exp (s * (Z ω - pE p Z)))
      ≤ Real.exp (-(s * t)) * Real.exp (s ^ 2 * C / 8) := mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / C) := by
        rw [← Real.exp_add]; congr 1; simp only [s]; field_simp; ring

end Product

end X1362
