import X1362.ClockPhase
import X1362.ProbCond

/-!
# The filter on open paths: probability estimates

`clock-opening.md` l. 31–68.
* `mcdiarmid_le`: McDiarmid with a variance bound `Σ c² ≤ σ²`, allowing
  `Σ c² = 0`.
* `tail_ind_sum`: both tails of a weighted sum of events, each event
  depending on one coordinate, at most two events per coordinate, weights
  at most `η` and total weight at most one: `exp (-t² / η)`.
* `sum_elig_update`: given the path of `a`, the path of `b` makes `{a, b}`
  eligible with probability exactly `1 / (2L)`.
-/

namespace X1362

open Finset

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)]

lemma pE_sum {p : ∀ i, Ω i → ℝ} {β : Type*} (T : Finset β) (F : β → (∀ i, Ω i) → ℝ) :
    pE p (fun ω => ∑ b ∈ T, F b ω) = ∑ b ∈ T, pE p (F b) := by
  unfold pE; simp_rw [mul_sum]; rw [sum_comm]

lemma pE_neg {p : ∀ i, Ω i → ℝ} (Z : (∀ i, Ω i) → ℝ) : pE p (fun ω => -Z ω) = -pE p Z := by
  unfold pE; rw [← sum_neg_distrib]; apply sum_congr rfl; intro ω _; ring

/-- **McDiarmid with a variance bound.** -/
theorem mcdiarmid_le {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    {c : ι → ℝ} {Z : (∀ i, Ω i) → ℝ} (hbd : BDiff c Z) {t σ2 : ℝ} (ht : 0 < t) (hσ : 0 < σ2)
    (hC : ∑ i, c i ^ 2 ≤ σ2) :
    pPr p (fun ω => t ≤ Z ω - pE p Z) ≤ Real.exp (-2 * t ^ 2 / σ2) := by
  classical
  by_cases h0 : ∑ i, c i ^ 2 = 0
  · have hc0 : ∀ i, c i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).mp h0 i (mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hdep : DependsOn ∅ Z := by
      intro ω a x _
      have := hbd ω a x
      rw [hc0 a] at this
      exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
    rcases isEmpty_or_nonempty (∀ i, Ω i) with he | ⟨⟨ω₀⟩⟩
    · unfold pPr pE; simp only [univ_eq_empty, sum_empty]; positivity
    · have hcst : ∀ ω, Z ω = Z ω₀ := fun ω => const_of_dependsOn_empty hdep ω ω₀
      have hEZ : pE p Z = Z ω₀ := by rw [show Z = fun _ => Z ω₀ from funext hcst, pE_const hp1]
      have : pPr p (fun ω => t ≤ Z ω - pE p Z) = 0 := by
        unfold pPr
        rw [show (fun ω => if t ≤ Z ω - pE p Z then (1 : ℝ) else 0) = fun _ => 0 from by
          funext ω; rw [if_neg]; rw [hcst ω, hEZ]; linarith]
        exact pE_const hp1 0
      rw [this]; positivity
  · have hpos : 0 < ∑ i, c i ^ 2 := lt_of_le_of_ne (sum_nonneg fun i _ => sq_nonneg _) (Ne.symm h0)
    have h1 := mcdiarmid hp0 hp1 hbd ht hpos
    have h2 : Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) ≤ Real.exp (-2 * t ^ 2 / σ2) := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hpos hC
    refine le_trans ?_ (h1.trans h2)
    unfold pPr; exact le_of_eq (by congr)

/-- **Both tails of a weighted sum of one-coordinate events.** -/
theorem tail_ind_sum {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    {β : Type*} [DecidableEq β] {T : Finset β} {g : β → ℝ} {η : ℝ} (hη : 0 < η)
    (hg0 : ∀ b ∈ T, 0 ≤ g b) (hgη : ∀ b ∈ T, g b ≤ η) (κ : β → ι)
    (hκ : ∀ i, (T.filter fun b => κ b = i).card ≤ 2) (hsum : ∑ b ∈ T, g b ≤ 1)
    (E : β → (∀ i, Ω i) → Prop) [∀ b, DecidablePred (E b)]
    (hdep : ∀ b ∈ T, ∀ ω j x, j ≠ κ b → (E b (Function.update ω j x) ↔ E b ω))
    {Z : (∀ i, Ω i) → ℝ} (hZ : ∀ ω, Z ω = ∑ b ∈ T, g b * if E b ω then 1 else 0) {t : ℝ} (ht : 0 < t) :
    pPr p (fun ω => t ≤ Z ω - pE p Z) ≤ Real.exp (-t ^ 2 / η) ∧
      pPr p (fun ω => t ≤ pE p Z - Z ω) ≤ Real.exp (-t ^ 2 / η) := by
  classical
  set c : ι → ℝ := fun i => ∑ b ∈ T.filter (fun b => κ b = i), g b
  have hbd : BDiff c Z := by
    intro ω i x
    rw [hZ, hZ, ← sum_sub_distrib]
    calc |∑ b ∈ T, (g b * (if E b (Function.update ω i x) then 1 else 0) - g b * if E b ω then 1 else 0)|
        ≤ ∑ b ∈ T, |g b * (if E b (Function.update ω i x) then 1 else 0) - g b * if E b ω then 1 else 0| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ T, if κ b = i then g b else 0 := by
          apply sum_le_sum; intro b hb
          rw [← mul_sub, abs_mul, abs_of_nonneg (hg0 b hb)]
          split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all
          all_goals first
            | (exact absurd ((hdep b hb ω i x (Ne.symm ‹_›)).mp ‹_›) ‹_›)
            | (exact absurd ((hdep b hb ω i x (Ne.symm ‹_›)).mpr ‹_›) ‹_›)
            | skip
      _ = c i := (sum_filter _ _).symm
  have hc0 : ∀ i, 0 ≤ c i := fun i => sum_nonneg fun b hb => hg0 b (mem_filter.mp hb).1
  have hc2 : ∀ i, c i ≤ 2 * η := by
    intro i
    calc c i ≤ ∑ _b ∈ T.filter (fun b => κ b = i), η := sum_le_sum fun b hb => hgη b (mem_filter.mp hb).1
      _ = (T.filter fun b => κ b = i).card * η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * η := by
          apply mul_le_mul_of_nonneg_right _ hη.le
          exact_mod_cast hκ i
  have hsumc : ∑ i, c i = ∑ b ∈ T, g b := sum_fiberwise T κ g
  have hC : ∑ i, c i ^ 2 ≤ 2 * η := by
    calc ∑ i, c i ^ 2 ≤ ∑ i, 2 * η * c i := by
          apply sum_le_sum; intro i _
          rw [sq]; exact mul_le_mul_of_nonneg_right (hc2 i) (hc0 i)
      _ = 2 * η * ∑ b ∈ T, g b := by rw [← mul_sum, hsumc]
      _ ≤ 2 * η * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * η := mul_one _
  have he : -2 * t ^ 2 / (2 * η) = -t ^ 2 / η := by field_simp
  constructor
  · have := mcdiarmid_le hp0 hp1 hbd ht (by positivity) hC
    rwa [he] at this
  · have hbd' : BDiff c (fun ω => -Z ω) := by
      intro ω i x
      have := hbd ω i x
      rw [show -Z (Function.update ω i x) - -Z ω = -(Z (Function.update ω i x) - Z ω) by ring, abs_neg]
      exact this
    have := mcdiarmid_le hp0 hp1 hbd' ht (by positivity) hC
    rw [he, pE_neg] at this
    refine le_trans (le_of_eq ?_) this
    unfold pPr; congr 1; funext ω; congr 1; apply propext; constructor <;> intro h <;> linarith

end Gen

/-! ## The uniform phase measure and eligibility -/

section Elig

variable {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}

/-- The uniform weight on `Z/L × Bool`. -/
noncomputable def unifP (V : Type*) (L : ℕ) : V → Fin L × Bool → ℝ := fun _ _ => 1 / (2 * L)

lemma unifP_nonneg (i : V) (x : Fin L × Bool) : 0 ≤ unifP V L i x := by
  unfold unifP; positivity

lemma unifP_sum [NeZero L] (i : V) : ∑ x, unifP V L i x = 1 := by
  unfold unifP
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  push_cast; field_simp

lemma exitF_update_ne {P : SimpleGraph V} {ω : V → Fin L × Bool} {v i : V} (x : Fin L × Bool)
    (h : rep P v ≠ i) : exitF P (Function.update ω i x) v = exitF P ω v := by
  unfold exitF; rw [Function.update_of_ne h]

lemma phase_update_ne {P : SimpleGraph V} {ω : V → Fin L × Bool} {v i : V} (x : Fin L × Bool)
    (h : rep P v ≠ i) : phase P (Function.update ω i x) v = phase P ω v := by
  unfold phase; rw [Function.update_of_ne h]

lemma exitF_update_self {P : SimpleGraph V} {ω : V → Fin L × Bool} {v : V} (x : Fin L × Bool) :
    exitF P (Function.update ω (rep P v) x) v = xor (decide (rep P v = v)) x.2 := by
  unfold exitF; rw [Function.update_self]

lemma phase_update_self {P : SimpleGraph V} {ω : V → Fin L × Bool} {v : V} (x : Fin L × Bool) :
    phase P (Function.update ω (rep P v) x) v = x.1 := by
  unfold phase; rw [Function.update_self]

/-- Eligibility depends only on the two path variables. -/
lemma elig_congr [NeZero L] {P : SimpleGraph V} {ω₁ ω₂ : V → Fin L × Bool} {a b : V}
    (ha : ω₁ (rep P a) = ω₂ (rep P a)) (hb : ω₁ (rep P b) = ω₂ (rep P b)) :
    Elig P ω₁ a b ↔ Elig P ω₂ a b := by
  unfold Elig exitF phase; rw [ha, hb]

lemma fin_eq_add_one_iff [NeZero L] (a b : Fin L) : a = b + 1 ↔ b = a - 1 :=
  ⟨fun h => by rw [h]; simp, fun h => by rw [h]; simp⟩

open Classical in
/-- **Exact eligibility probability.** -/
theorem sum_elig_update [NeZero L] {P : SimpleGraph V} {a b : V} (hab : rep P a ≠ rep P b)
    (ω : V → Fin L × Bool) :
    ∑ x, unifP V L (rep P b) x * (if Elig P (Function.update ω (rep P b) x) a b then 1 else 0) =
      1 / (2 * L) := by
  classical
  set xs : Fin L × Bool := if exitF P ω a then (phase P ω a + 1, decide (rep P b = b))
    else (phase P ω a - 1, !decide (rep P b = b)) with hxs
  have key : ∀ x, Elig P (Function.update ω (rep P b) x) a b ↔ x = xs := by
    intro x
    unfold Elig
    rw [exitF_update_ne x hab, phase_update_ne x hab, exitF_update_self, phase_update_self, hxs]
    obtain ⟨φ, o⟩ := x
    by_cases hrb : rep P b = b
    · have hab' : rep P a ≠ b := fun h => hab (h.trans hrb.symm)
      cases hea : exitF P ω a <;> cases o <;> simp [hab, hab', hrb, Prod.ext_iff, fin_eq_add_one_iff]
    · cases hea : exitF P ω a <;> cases o <;> simp [hab, hrb, Prod.ext_iff, fin_eq_add_one_iff]
  simp_rw [key]
  simp [mul_ite, unifP]

open Classical in
/-- The same, varying the path of `a`. -/
theorem sum_elig_update' [NeZero L] {P : SimpleGraph V} {a b : V} (hab : rep P a ≠ rep P b)
    (ω : V → Fin L × Bool) :
    ∑ x, unifP V L (rep P a) x * (if Elig P (Function.update ω (rep P a) x) a b then 1 else 0) =
      1 / (2 * L) := by
  classical
  have e : ∀ x, (Elig P (Function.update ω (rep P a) x) a b ↔ Elig P (Function.update ω (rep P a) x) b a) :=
    fun x => ⟨Elig.symm, Elig.symm⟩
  simp_rw [e]
  exact sum_elig_update (Ne.symm hab) ω

end Elig

end X1362
