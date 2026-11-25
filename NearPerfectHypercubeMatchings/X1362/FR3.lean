import X1362.FR2

/-!
# Flat reserve, part 3: selecting the flags

`X1362-proof.md` l. 2723–2775 ("Selecting the flags"). Each background
address of `Q_D` is flagged independently with probability `ρ`. The tests:
* degree: every address has between `ρD/2` and `2ρD` flagged neighbours;
* helpers: for every address `a` and word `w` of 2 or 3 directions, at least
  `H = (D-3)ρ⁴/2` helpers `h ∉ w` have all their route interiors flagged
  (`HelperProp`, consumed by `reserve_expansion`);
* tag tests, abstractly: for every `v` in a finite type `τ`, the number of
  flagged addresses in a given set `A v` of at most `aMax` addresses is below
  a threshold `kt ≥ ρ aMax + tt`. (The manuscript's full-tag test
  `|N(v) ∩ K| ≤ μ(n-1)` reduces to this by `tag_count_le` below.)

Tail bounds: McDiarmid (`mcdiarmid_le`); helper interiors of distinct helpers
are disjoint, so each flag changes the helper count by at most one.
The local lemma with conditional bounds (`lll_avg`) then gives an outcome
passing all tests on which every given counting functional (reserve volume,
`J` edges meeting the reserve, guard groups meeting it, ...) is at most
`m e ρ` times its total potential-flag weight.

Compared with the manuscript, the Chernoff exponents `ρ^4 n` and `μ n` are
replaced by the McDiarmid exponents `ρ⁸ (D-3)²/(8D)`, `ρ² D/2` and
`2 tt²/aMax`; all conditions are explicit hypotheses of `select_flags`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace X1362

open Finset Real

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma detBy_of_agree {T : Finset ι} {E : (ι → Bool) → Prop}
    (h : ∀ ω ω' : ι → Bool, (∀ z ∈ T, ω z = ω' z) → (E ω ↔ E ω')) : DetBy T E := by
  intro ω a x ha
  apply h
  intro z hz
  have hza : z ≠ a := fun h' => ha (by rw [← h']; exact hz)
  rw [Function.update_of_ne hza]

lemma pPr_or_le {p : ι → Bool → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (A B : (ι → Bool) → Prop) :
    pPr p (fun ω => A ω ∨ B ω) ≤ pPr p A + pPr p B := by
  rw [pPr_split (fun ω => A ω ∨ B ω) A]
  have h1 := pPr_mono hp0 (F := fun ω => (A ω ∨ B ω) ∧ A ω) (G := A) (fun ω h => h.2)
  have h2 := pPr_mono hp0 (F := fun ω => (A ω ∨ B ω) ∧ ¬ A ω) (G := B)
    (fun ω h => h.1.resolve_left h.2)
  linarith

/-- Bounded differences for a sum of indicators of determined events. -/
lemma bdiff_sum_events {β : Type*} (Hc : Finset β) (P : β → (ι → Bool) → Prop)
    [∀ b, DecidablePred (P b)] (T : β → Finset ι) (hP : ∀ b, DetBy (T b) (P b)) :
    BDiff (Ω := fun _ => Bool) (fun a => ((Hc.filter fun b => a ∈ T b).card : ℝ))
      (fun ω => ∑ b ∈ Hc, if P b ω then (1 : ℝ) else 0) := by
  intro ω a x
  simp only
  rw [← sum_sub_distrib, natCast_card_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  by_cases ha : a ∈ T b
  · rw [if_pos ha]
    split_ifs <;> norm_num
  · rw [if_neg ha]
    have := hP b ω a x ha
    simp only [this, sub_self, abs_zero, le_refl]

lemma pPr_congr {p : ι → Bool → ℝ} {A B : (ι → Bool) → Prop} (h : ∀ ω, A ω ↔ B ω) :
    pPr p A = pPr p B := by
  have : A = B := funext fun ω => propext (h ω)
  rw [this]

lemma pE_ind_flag {ρ : ℝ} (z : ι) :
    pE (bernF ρ) (fun ω : ι → Bool => if ω z = true then (1 : ℝ) else 0) = ρ := by
  have := pE_coord (Ω := fun _ => Bool) (p := bernF ρ) (bernF_sum ρ) z
    (fun b => if b = true then (1 : ℝ) else 0)
  rw [this]; simp [bernF]

lemma pE_ind_sum {ρ : ℝ} (T : Finset ι) :
    pE (bernF ρ) (fun ω : ι → Bool => ∑ z ∈ T, if ω z = true then (1 : ℝ) else 0) = ρ * T.card := by
  rw [pE_sum]; simp_rw [pE_ind_flag]; rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Both tails of a sum of flags.** -/
lemma flag_tails {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (T : Finset ι) {σ2 t : ℝ} (ht : 0 < t)
    (hσ : 0 < σ2) (hT : (T.card : ℝ) ≤ σ2) :
    pPr (bernF ρ) (fun ω => t ≤ ((T.filter fun z => ω z = true).card : ℝ) - ρ * T.card) ≤
        Real.exp (-2 * t ^ 2 / σ2) ∧
      pPr (bernF ρ) (fun ω => t ≤ ρ * T.card - ((T.filter fun z => ω z = true).card : ℝ)) ≤
        Real.exp (-2 * t ^ 2 / σ2) := by
  have hp0 := bernF_nonneg (ι := ι) hρ0 hρ1
  have hp1 := bernF_sum (ι := ι) ρ
  have hZ : ∀ ω : ι → Bool, ((T.filter fun z => ω z = true).card : ℝ) =
      ∑ z ∈ T, if ω z = true then (1 : ℝ) else 0 := fun ω => natCast_card_filter _ _
  have hEZ : pE (bernF ρ) (fun ω : ι → Bool => ∑ z ∈ T, if ω z = true then (1 : ℝ) else 0) =
      ρ * T.card := pE_ind_sum T
  have hbd := bdiff_sum_events T (fun z ω => ω z = true) (fun z => {z}) (fun z => detBy_flag z)
  simp only [mem_singleton] at hbd
  set c : ι → ℝ := fun a => ((T.filter fun b => a = b).card : ℝ)
  have hc : ∀ a, c a = if a ∈ T then 1 else 0 := by
    intro a; simp only [c]
    rw [filter_eq]; split_ifs <;> simp
  have hC : ∑ a, c a ^ 2 ≤ σ2 := by
    simp_rw [hc]
    rw [show (∑ a : ι, (if a ∈ T then (1 : ℝ) else 0) ^ 2) = ∑ a : ι, if a ∈ T then (1 : ℝ) else 0
      from sum_congr rfl fun a _ => by split_ifs <;> norm_num]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]; exact hT
  constructor
  · have h := mcdiarmid_le hp0 hp1 hbd ht hσ hC
    refine le_trans (le_of_eq (pPr_congr fun ω => ?_)) h
    constructor <;> intro h <;> linarith [hZ ω, hEZ]
  · have hbd' : BDiff (Ω := fun _ => Bool) c
        (fun ω => -∑ z ∈ T, if ω z = true then (1 : ℝ) else 0) := by
      intro ω i x
      have := hbd ω i x
      simp only at this ⊢
      rw [show ∀ u v : ℝ, -u - -v = -(u - v) from fun u v => by ring, abs_neg]
      exact this
    have h := mcdiarmid_le hp0 hp1 hbd' ht hσ hC
    rw [pE_neg] at h
    refine le_trans (le_of_eq (pPr_congr fun ω => ?_)) h
    constructor <;> intro h <;> linarith [hZ ω, hEZ]

/-- The probability that all flags of `T` are set. -/
lemma pE_all_flags {ρ : ℝ} (T : Finset ι) :
    pE (bernF ρ) (fun ω : ι → Bool => if ∀ z ∈ T, ω z = true then (1 : ℝ) else 0) = ρ ^ T.card := by
  have hpt : ∀ ω : ι → Bool, (if ∀ z ∈ T, ω z = true then (1 : ℝ) else 0) =
      ∏ z, (if z ∈ T then (if ω z = true then (1 : ℝ) else 0) else 1) := by
    intro ω
    rw [prod_ite_mem, univ_inter, prod_boole]
    by_cases hh : ∀ z ∈ T, ω z = true
    · rw [if_pos hh, if_pos hh]
    · rw [if_neg hh, if_neg hh]
  simp_rw [hpt]
  unfold pE pw
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun z (b : Bool) => bernF ρ z b *
    (if z ∈ T then (if b = true then (1 : ℝ) else 0) else 1))]
  have : ∀ z : ι, ∑ b : Bool, bernF ρ z b * (if z ∈ T then (if b = true then (1 : ℝ) else 0) else 1) =
      if z ∈ T then ρ else 1 := by
    intro z; by_cases hz : z ∈ T <;> simp [hz, bernF]
  simp_rw [this]
  rw [prod_ite_mem, univ_inter, prod_const]

open Classical in
/-- **Averaging over the good event.** If the good event `G` has positive
probability and every flag is set jointly with `G` with probability at most
`c ρ Pr(G)`, some outcome in `G` has every counting functional at most
`m c ρ` times its weight. -/
theorem avg_select {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c) {I : Type*} [Fintype I]
    [DecidableEq I] {E : I → (ι → Bool) → Prop}
    (hpos : 0 < pPr (bernF ρ) (avoidAll E univ))
    (hflag : ∀ z : ι, pPr (bernF ρ) (fun ω => ω z = true ∧ avoidAll E univ ω) ≤
      c * ρ * pPr (bernF ρ) (avoidAll E univ))
    {m : ℕ} {β : Type*} (items : Fin m → Finset β) (B : β → Finset ι) :
    ∃ ω : ι → Bool, (∀ k, ¬ E k ω) ∧ ∀ j,
      (((items j).filter fun b => ∃ z ∈ B b, ω z = true).card : ℝ) ≤
        m * c * ρ * ∑ b ∈ items j, ((B b).card : ℝ) := by
  have hp0 := bernF_nonneg (ι := ι) hρ0 hρ1
  set P := pPr (bernF ρ) (avoidAll E univ)
  set W : Fin m → ℝ := fun j => ∑ b ∈ items j, ((B b).card : ℝ)
  set Z : Fin m → (ι → Bool) → ℝ := fun j ω =>
    (((items j).filter fun b => ∃ z ∈ B b, ω z = true).card : ℝ)
  have hW0 : ∀ j, 0 ≤ W j := fun j => sum_nonneg fun b _ => by positivity
  -- `Z_j ≤ Σ_b Σ_{z ∈ B b} [ω z]`
  have hZle : ∀ j ω, Z j ω ≤ ∑ b ∈ items j, ∑ z ∈ B b, (if ω z = true then (1 : ℝ) else 0) := by
    intro j ω
    simp only [Z]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_le_sum; intro b _
    split_ifs with h
    · obtain ⟨z, hz, hzω⟩ := h
      push_cast
      calc (1 : ℝ) = if ω z = true then 1 else 0 := by simp [hzω]
        _ ≤ _ := single_le_sum (f := fun z => if ω z = true then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hz
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  set J := univ.filter fun j : Fin m => 0 < W j
  set Y : (ι → Bool) → ℝ := fun ω => ∑ j ∈ J, Z j ω / W j
  -- the expectation of `Y` on the good event
  set ind : (ι → Bool) → ℝ := fun ω => if avoidAll E univ ω then 1 else 0
  have hEY : pE (bernF ρ) (fun ω => Y ω * ind ω) ≤ m * (c * ρ * P) := by
    have hZW : ∀ j ∈ J, pE (bernF ρ) (fun ω => Z j ω / W j * ind ω) ≤ c * ρ * P := by
      intro j hj
      have hWj : 0 < W j := (mem_filter.mp hj).2
      have h1 : pE (bernF ρ) (fun ω => Z j ω / W j * ind ω) ≤
          pE (bernF ρ) (fun ω => (∑ b ∈ items j, ∑ z ∈ B b,
            (if ω z = true ∧ avoidAll E univ ω then (1 : ℝ) else 0)) / W j) := by
        apply pE_mono hp0; intro ω
        simp only [ind]
        split_ifs with hav
        · rw [mul_one]
          apply div_le_div_of_nonneg_right _ hWj.le
          refine (hZle j ω).trans (le_of_eq ?_)
          apply sum_congr rfl; intro b _; apply sum_congr rfl; intro z _
          by_cases hz : ω z = true <;> simp [hz, hav]
        · rw [mul_zero]
          apply div_nonneg _ hWj.le
          exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
      refine h1.trans ?_
      have e : pE (bernF ρ) (fun ω => (∑ b ∈ items j, ∑ z ∈ B b,
            (if ω z = true ∧ avoidAll E univ ω then (1 : ℝ) else 0)) / W j) =
          (∑ b ∈ items j, ∑ z ∈ B b,
            pPr (bernF ρ) (fun ω => ω z = true ∧ avoidAll E univ ω)) / W j := by
        rw [show (fun ω => (∑ b ∈ items j, ∑ z ∈ B b,
            (if ω z = true ∧ avoidAll E univ ω then (1 : ℝ) else 0)) / W j) =
            fun ω => (1 / W j) * ∑ b ∈ items j, ∑ z ∈ B b,
            (if ω z = true ∧ avoidAll E univ ω then (1 : ℝ) else 0) from by
          funext ω; ring]
        rw [pE_mul_const, pE_sum]
        simp_rw [pE_sum]
        unfold pPr
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        congr 1; apply sum_congr rfl; intro b _; apply sum_congr rfl; intro z _
        congr 1; funext ω; by_cases h : ω z = true ∧ avoidAll E univ ω <;> simp only [h, ite_true, ite_false]
      rw [e, div_le_iff₀ hWj]
      calc ∑ b ∈ items j, ∑ z ∈ B b, pPr (bernF ρ) (fun ω => ω z = true ∧ avoidAll E univ ω)
          ≤ ∑ b ∈ items j, ∑ z ∈ B b, c * ρ * P :=
            sum_le_sum fun b _ => sum_le_sum fun z _ => hflag z
        _ = c * ρ * P * W j := by
            simp only [sum_const, nsmul_eq_mul, W]; rw [mul_sum]
            apply sum_congr rfl; intro b _; ring
    have e : pE (bernF ρ) (fun ω => Y ω * ind ω) =
        ∑ j ∈ J, pE (bernF ρ) (fun ω => Z j ω / W j * ind ω) := by
      rw [← pE_sum]; congr 1; funext ω; simp only [Y]; rw [sum_mul]
    rw [e]
    calc ∑ j ∈ J, pE (bernF ρ) (fun ω => Z j ω / W j * ind ω) ≤ ∑ j ∈ J, c * ρ * P :=
          sum_le_sum hZW
      _ = J.card * (c * ρ * P) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ m * (c * ρ * P) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hc hρ0) hpos.le)
          have : J.card ≤ m := (card_filter_le _ _).trans (by simp)
          exact_mod_cast this
  -- some good outcome has `Y ≤ m e ρ`
  have hex : ∃ ω, avoidAll E univ ω ∧ Y ω ≤ m * (c * ρ) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ ω, (m * (c * ρ)) * ind ω ≤ Y ω * ind ω := by
      intro ω; simp only [ind]; split_ifs with h
      · rw [mul_one, mul_one]; exact (hno ω h).le
      · simp
    -- strictness on some outcome of positive weight
    have hP : P = pE (bernF ρ) ind := rfl
    have : ∃ ω, avoidAll E univ ω ∧ 0 < pw (bernF ρ) ω := by
      by_contra h2
      push Not at h2
      have : P = 0 := by
        rw [hP]; unfold pE
        apply sum_eq_zero; intro ω _
        simp only [ind]; split_ifs with h
        · rw [le_antisymm (h2 ω h) (pw_nonneg hp0 ω)]; ring
        · ring
      linarith
    obtain ⟨ω₀, hω₀, hw₀⟩ := this
    have hstrict : pE (bernF ρ) (fun ω => (m * (c * ρ)) * ind ω) <
        pE (bernF ρ) (fun ω => Y ω * ind ω) := by
      unfold pE
      apply sum_lt_sum
      · intro ω _; exact mul_le_mul_of_nonneg_left (hlt ω) (pw_nonneg hp0 ω)
      · refine ⟨ω₀, mem_univ _, ?_⟩
        apply mul_lt_mul_of_pos_left _ hw₀
        simp only [ind, if_pos hω₀, mul_one]; exact hno ω₀ hω₀
    rw [pE_mul_const, ← hP] at hstrict
    linarith
  obtain ⟨ω, hav, hY⟩ := hex
  refine ⟨ω, fun k => hav k (mem_univ k), fun j => ?_⟩
  by_cases hj : j ∈ J
  · have hWj : 0 < W j := (mem_filter.mp hj).2
    have hZ0 : ∀ j, 0 ≤ Z j ω := fun j => by positivity
    have h1 : Z j ω / W j ≤ Y ω :=
      single_le_sum (f := fun j => Z j ω / W j) (fun j' hj' =>
        div_nonneg (hZ0 j') (mem_filter.mp hj').2.le) hj
    have h2 : Z j ω ≤ m * (c * ρ) * W j := by
      rw [div_le_iff₀ hWj] at h1; nlinarith
    show Z j ω ≤ _
    calc Z j ω ≤ m * (c * ρ) * W j := h2
      _ = _ := by simp only [W]; ring
  · have hW : W j = 0 := by
      have := hW0 j
      simp only [J, mem_filter, mem_univ, true_and, not_lt] at hj
      linarith
    have hB : ∀ b ∈ items j, B b = ∅ := by
      intro b hb
      have := (sum_eq_zero_iff_of_nonneg (fun b _ => by positivity)).mp hW b hb
      exact card_eq_zero.mp (by exact_mod_cast this)
    have : Z j ω = 0 := by
      simp only [Z, Nat.cast_eq_zero, card_eq_zero]
      apply filter_eq_empty_iff.mpr
      intro b hb ⟨z, hz, _⟩
      rw [hB b hb] at hz; exact absurd hz (notMem_empty z)
    show Z j ω ≤ _
    rw [this]
    have := hW0 j
    have : 0 ≤ (m : ℝ) * c * ρ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc) hρ0
    simp only [W] at hW
    rw [hW]; simp


/-- Weierstrass product inequality. -/
lemma one_sub_sum_le_prod {α : Type*} [DecidableEq α] (s : Finset α) (a : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have haj0 := h0 j (mem_insert_self j s)
    have haj1 := h1 j (mem_insert_self j s)
    have hS : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have : (1 - a j) * (1 - ∑ i ∈ s, a i) ≤ (1 - a j) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

/-- The union bound. -/
lemma pPr_exists_le {p : ι → Bool → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) {γ : Type*} [DecidableEq γ]
    (s : Finset γ) (A : γ → (ι → Bool) → Prop) :
    pPr p (fun ω => ∃ g ∈ s, A g ω) ≤ ∑ g ∈ s, pPr p (A g) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, false_and, exists_false, sum_empty]
    unfold pPr pE; simp
  | insert j s hj ih =>
    rw [sum_insert hj]
    calc pPr p (fun ω => ∃ g ∈ insert j s, A g ω) ≤ pPr p (fun ω => A j ω ∨ ∃ g ∈ s, A g ω) :=
          pPr_mono hp0 fun ω ⟨g, hg, hA⟩ => by
            rcases mem_insert.mp hg with rfl | hg
            · exact Or.inl hA
            · exact Or.inr ⟨g, hg, hA⟩
      _ ≤ pPr p (A j) + pPr p (fun ω => ∃ g ∈ s, A g ω) := pPr_or_le hp0 _ _
      _ ≤ _ := by linarith

/-- **The binomial tail for flags**: at least `k` flags in `T` with
probability at most `C(|T|, k) ρ^k`. -/
lemma flag_count_tail {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (T : Finset ι) (k : ℕ) :
    pPr (bernF ρ) (fun ω => k ≤ (T.filter fun z => ω z = true).card) ≤ (T.card.choose k) * ρ ^ k := by
  have hp0 := bernF_nonneg (ι := ι) hρ0 hρ1
  calc pPr (bernF ρ) (fun ω => k ≤ (T.filter fun z => ω z = true).card)
      ≤ pPr (bernF ρ) (fun ω => ∃ K ∈ T.powersetCard k, ∀ z ∈ K, ω z = true) := by
        apply pPr_mono hp0
        intro ω hω
        obtain ⟨K, hKs, hKc⟩ := exists_subset_card_eq hω
        refine ⟨K, mem_powersetCard.mpr ⟨hKs.trans (filter_subset _ _), hKc⟩, fun z hz => ?_⟩
        exact (mem_filter.mp (hKs hz)).2
    _ ≤ ∑ K ∈ T.powersetCard k, pPr (bernF ρ) (fun ω => ∀ z ∈ K, ω z = true) := pPr_exists_le hp0 _ _
    _ = ∑ K ∈ T.powersetCard k, ρ ^ k := by
        apply sum_congr rfl; intro K hK
        rw [← (mem_powersetCard.mp hK).2, ← pE_all_flags K]
        unfold pPr; congr 1; funext ω
        by_cases h : ∀ z ∈ K, ω z = true
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h]
    _ = (T.card.choose k) * ρ ^ k := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

open Classical in
/-- **The local lemma with two classes of events, and averaging.** Events of
class `false` have probability at most `q₁`, those of class `true` at most
`q₂`; every event has at most `N₁` neighbours of class `false` and `N₂` of
class `true`, every flag lies in at most `N₁` events of class `false` and `N₂`
of class `true`, and `2 q₁ N₁ + 2 q₂ N₂ ≤ 1/2`. Then some outcome avoids all
events and every counting functional is at most `2 m ρ` times its weight. -/
theorem lll_avg2 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {I : Type*} [Fintype I] [DecidableEq I]
    {E : I → (ι → Bool) → Prop} {vbl : I → Finset ι}
    (hdet : ∀ k, DetBy (vbl k) (E k)) (cls : I → Bool) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hq₁1 : 2 * q₁ < 1) (hq₂1 : 2 * q₂ < 1)
    (hq : ∀ k, pPr (bernF ρ) (E k) ≤ if cls k then q₂ else q₁) {N₁ N₂ : ℕ}
    (hN : ∀ k, ((depNbr vbl k).filter fun j => cls j = false).card ≤ N₁ ∧
      ((depNbr vbl k).filter fun j => cls j = true).card ≤ N₂)
    (hvar : ∀ z : ι, ((univ.filter fun k => z ∈ vbl k).filter fun j => cls j = false).card ≤ N₁ ∧
      ((univ.filter fun k => z ∈ vbl k).filter fun j => cls j = true).card ≤ N₂)
    (hsmall : 2 * q₁ * N₁ + 2 * q₂ * N₂ ≤ 1 / 2)
    {m : ℕ} {β : Type*} (items : Fin m → Finset β) (B : β → Finset ι) :
    ∃ ω : ι → Bool, (∀ k, ¬ E k ω) ∧ ∀ j,
      (((items j).filter fun b => ∃ z ∈ B b, ω z = true).card : ℝ) ≤
        m * 2 * ρ * ∑ b ∈ items j, ((B b).card : ℝ) := by
  have hp0 := bernF_nonneg (ι := ι) hρ0 hρ1
  have hp1 := bernF_sum (ι := ι) ρ
  set x : I → ℝ := fun k => if cls k then 2 * q₂ else 2 * q₁
  have hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1 := fun k => by
    simp only [x]; split_ifs <;> constructor <;> linarith
  have hx1 : ∀ k, x k < 1 := fun k => by simp only [x]; split_ifs <;> linarith
  -- products over sets with few events of each class
  have hprod : ∀ S : Finset I, (S.filter fun j => cls j = false).card ≤ N₁ →
      (S.filter fun j => cls j = true).card ≤ N₂ → (1 : ℝ) / 2 ≤ ∏ j ∈ S, (1 - x j) := by
    intro S h1 h2
    have hsum : ∑ j ∈ S, x j ≤ 2 * q₁ * N₁ + 2 * q₂ * N₂ := by
      rw [← sum_filter_add_sum_filter_not S (fun j => cls j = true)]
      have e1 : ∑ j ∈ S.filter (fun j => cls j = true), x j =
          (S.filter fun j => cls j = true).card * (2 * q₂) := by
        rw [← nsmul_eq_mul, ← sum_const]; apply sum_congr rfl; intro j hj
        simp only [x, (mem_filter.mp hj).2, if_true]
      have e2 : ∑ j ∈ S.filter (fun j => ¬ cls j = true), x j =
          (S.filter fun j => cls j = false).card * (2 * q₁) := by
        have : S.filter (fun j => ¬ cls j = true) = S.filter fun j => cls j = false := by
          congr 1; ext j; simp
        rw [this, ← nsmul_eq_mul, ← sum_const]; apply sum_congr rfl; intro j hj
        simp only [x, (mem_filter.mp hj).2]; simp
      rw [e1, e2]
      have h1' : ((S.filter fun j => cls j = false).card : ℝ) ≤ N₁ := by exact_mod_cast h1
      have h2' : ((S.filter fun j => cls j = true).card : ℝ) ≤ N₂ := by exact_mod_cast h2
      nlinarith
    have := one_sub_sum_le_prod S x (fun j _ => (hx j).1) (fun j _ => (hx j).2)
    linarith
  have hb : ∀ k, pPr (bernF ρ) (E k) ≤ x k * ∏ j ∈ depNbr vbl k, (1 - x j) := by
    intro k
    have hP := hprod _ (hN k).1 (hN k).2
    have hxk : 0 ≤ x k := (hx k).1
    have h1 : pPr (bernF ρ) (E k) ≤ x k * (1 / 2) := by
      refine (hq k).trans (le_of_eq ?_); simp only [x]; split_ifs <;> ring
    exact h1.trans (mul_le_mul_of_nonneg_left hP hxk)
  have hpos : 0 < pPr (bernF ρ) (avoidAll E univ) := by
    have h := lll hp0 hp1 hdet x hx hb
    have : 0 < ∏ k : I, (1 - x k) := prod_pos fun k _ => by linarith [hx1 k]
    linarith
  have hflag : ∀ z : ι, pPr (bernF ρ) (fun ω => ω z = true ∧ avoidAll E univ ω) ≤
      2 * ρ * pPr (bernF ρ) (avoidAll E univ) := by
    intro z
    have h := lll_cond hp0 hp1 hdet x hx hb (detBy_flag z)
    rw [pPr_flag] at h
    have hN' : (univ.filter fun k => ¬ Disjoint (vbl k) {z}) = univ.filter fun k => z ∈ vbl k := by
      ext k; simp
    rw [hN'] at h
    have hP := hprod _ (hvar z).1 (hvar z).2
    have hL0 := pPr_nonneg hp0 (fun ω => ω z = true ∧ avoidAll E univ ω)
    have : pPr (bernF ρ) (fun ω => ω z = true ∧ avoidAll E univ ω) * (1 / 2) ≤
        ρ * pPr (bernF ρ) (avoidAll E univ) :=
      le_trans (mul_le_mul_of_nonneg_left hP hL0) h
    linarith
  exact avg_select hρ0 hρ1 (by norm_num) hpos hflag items B

end Gen

/-! ## The concrete tests on `Q_D` -/

variable {D : ℕ}

lemma flipLw_apply_of_notMem (l : List (Fin D)) (y : Cube D) {k : Fin D} (hk : k ∉ l) :
    flipLw l y k = y k := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    rw [flipLw_cons, ih _ (fun h => hk (List.mem_cons_of_mem _ h))]
    have : k ≠ i := fun h => hk (h ▸ List.mem_cons_self)
    exact flip_apply_ne this y

/-- The flagged set of an outcome. -/
def flagSet (ω : Cube D → Bool) : Finset (Cube D) := univ.filter fun z => ω z = true

@[simp] lemma mem_flagSet {ω : Cube D → Bool} {z : Cube D} : z ∈ flagSet ω ↔ ω z = true := by
  simp [flagSet]

/-- The neighbours of `x`. -/
def nbrs (x : Cube D) : Finset (Cube D) := univ.image fun i => flip i x

lemma card_nbrs (x : Cube D) : (nbrs x).card = D := by
  unfold nbrs; rw [card_image_of_injective _ (fun i j h => flip_eq_flip_iff.mp h)]; simp

lemma flagD_card_eq (ω : Cube D → Bool) (x : Cube D) :
    (flagD (flagSet ω) x).card = ((nbrs x).filter fun z => ω z = true).card := by
  unfold flagD nbrs
  rw [filter_image, card_image_of_injective _ (fun i j h => flip_eq_flip_iff.mp h)]
  simp

/-- The interiors of the helper `h` for `a` and the word `w`. -/
def hintSet (a : Cube D) (l : List (Fin D)) (h : Fin D) : Finset (Cube D) :=
  (range (l.length + 1)).image fun j => hint a l h j

/-- The variables of the helper test. -/
def vblH (a : Cube D) (l : List (Fin D)) : Finset (Cube D) := univ.biUnion (hintSet a l)

lemma card_hintSet (a : Cube D) (l : List (Fin D)) (h : Fin D) :
    (hintSet a l h).card ≤ l.length + 1 :=
  (card_image_le).trans (by simp)

lemma card_vblH (a : Cube D) (l : List (Fin D)) : (vblH a l).card ≤ D * (l.length + 1) := by
  unfold vblH
  refine (card_biUnion_le).trans ?_
  calc ∑ h, (hintSet a l h).card ≤ ∑ _h : Fin D, (l.length + 1) := sum_le_sum fun h _ => card_hintSet a l h
    _ = D * (l.length + 1) := by simp

lemma hintSet_disjoint {a : Cube D} {l : List (Fin D)} {h h' : Fin D} (hh : h ∉ l) (hh' : h' ∉ l)
    (hne : h ≠ h') : Disjoint (hintSet a l h) (hintSet a l h') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [hintSet, mem_image, mem_range] at hz hz'
  obtain ⟨j, -, rfl⟩ := hz
  obtain ⟨j', -, he⟩ := hz'
  have h1 : hint a l h j h = !(a h) := by
    unfold hint
    rw [flipLw_apply_of_notMem _ _ (fun hm => hh (List.mem_of_mem_take hm))]
    simp
  have h2 : hint a l h' j' h = a h := by
    unfold hint
    rw [flipLw_apply_of_notMem _ _ (fun hm => hh (List.mem_of_mem_take hm))]
    exact flip_apply_ne hne a
  rw [he] at h2; rw [h2] at h1
  cases a h <;> simp at h1

lemma helpers_card_eq (ω : Cube D → Bool) (a : Cube D) (l : List (Fin D)) :
    ((helpers (flagSet ω) a l).card : ℝ) =
      ∑ h ∈ univ.filter (fun h => h ∉ l), if ∀ z ∈ hintSet a l h, ω z = true then (1 : ℝ) else 0 := by
  rw [← natCast_card_filter, filter_filter]
  congr 2
  unfold helpers
  ext h
  simp only [mem_filter, mem_univ, true_and, hintSet, mem_image, mem_range, mem_flagSet]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro z ⟨j, hj, rfl⟩; exact h2 j (by omega)
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => h2 _ ⟨j, by omega, rfl⟩⟩

lemma detBy_hintAll (a : Cube D) (l : List (Fin D)) (h : Fin D) :
    DetBy (hintSet a l h) (fun ω : Cube D → Bool => ∀ z ∈ hintSet a l h, ω z = true) :=
  detBy_of_agree fun ω ω' hag => by
    constructor
    · intro H z hz; rw [← hag z hz]; exact H z hz
    · intro H z hz; rw [hag z hz]; exact H z hz

/-- **The helper test fails rarely.** -/
lemma helper_tail {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : 3 < D) (a : Cube D)
    (l : List (Fin D)) (hl : l.length ≤ 3) :
    pPr (bernF ρ) (fun ω => ((helpers (flagSet ω) a l).card : ℝ) < ((D : ℝ) - 3) * ρ ^ 4 / 2) ≤
      Real.exp (-((((D : ℝ) - 3) * ρ ^ 4 / 2) ^ 2) / (2 * D)) := by
  have hp0 := bernF_nonneg (ι := Cube D) hρ0.le hρ1
  have hp1 := bernF_sum (ι := Cube D) ρ
  set Hc := univ.filter (fun h : Fin D => h ∉ l)
  set Z : (Cube D → Bool) → ℝ := fun ω =>
    ∑ h ∈ Hc, if ∀ z ∈ hintSet a l h, ω z = true then (1 : ℝ) else 0
  have hZ : ∀ ω, ((helpers (flagSet ω) a l).card : ℝ) = Z ω := fun ω => helpers_card_eq ω a l
  have hDr : (3 : ℝ) < D := by exact_mod_cast hD
  -- expectation
  have hHc : (D : ℝ) - 3 ≤ Hc.card := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin D)))
      (fun h => h ∈ l)
    have h2 : (univ.filter fun h : Fin D => h ∈ l).card ≤ 3 := by
      calc (univ.filter fun h : Fin D => h ∈ l).card ≤ l.toFinset.card :=
            card_le_card fun h hh => List.mem_toFinset.mpr (mem_filter.mp hh).2
        _ ≤ l.length := List.toFinset_card_le l
        _ ≤ 3 := hl
    simp only [card_univ, Fintype.card_fin] at h1
    have : (D : ℝ) = (univ.filter fun h : Fin D => h ∈ l).card + Hc.card := by exact_mod_cast h1.symm
    have h2' : ((univ.filter fun h : Fin D => h ∈ l).card : ℝ) ≤ 3 := by exact_mod_cast h2
    linarith
  have hEZ : ((D : ℝ) - 3) * ρ ^ 4 ≤ pE (bernF ρ) Z := by
    simp only [Z]; rw [pE_sum]
    simp_rw [pE_all_flags]
    calc ((D : ℝ) - 3) * ρ ^ 4 ≤ Hc.card * ρ ^ 4 :=
          mul_le_mul_of_nonneg_right hHc (by positivity)
      _ = ∑ _h ∈ Hc, ρ ^ 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ Hc, ρ ^ (hintSet a l h).card := sum_le_sum fun h _ =>
          pow_le_pow_of_le_one hρ0.le hρ1 ((card_hintSet a l h).trans (by omega))
  -- bounded differences
  have hbd := bdiff_sum_events Hc (fun h ω => ∀ z ∈ hintSet a l h, ω z = true) (hintSet a l)
    (fun h => detBy_hintAll a l h)
  set c : Cube D → ℝ := fun z => ((Hc.filter fun h => z ∈ hintSet a l h).card : ℝ)
  have hc1 : ∀ z, c z ≤ 1 := by
    intro z
    have : (Hc.filter fun h => z ∈ hintSet a l h).card ≤ 1 := by
      rw [card_le_one]
      intro h hh h' hh'
      obtain ⟨hm, hz⟩ := mem_filter.mp hh
      obtain ⟨hm', hz'⟩ := mem_filter.mp hh'
      by_contra hne
      exact Finset.disjoint_left.mp (hintSet_disjoint (mem_filter.mp hm).2 (mem_filter.mp hm').2 hne)
        hz hz'
    simp only [c]; exact_mod_cast this
  have hc0 : ∀ z, 0 ≤ c z := fun z => Nat.cast_nonneg _
  have hcsum : ∑ z, c z ≤ 4 * D := by
    have e : ∑ z, c z = ∑ h ∈ Hc, ((hintSet a l h).card : ℝ) := by
      simp only [c]
      simp_rw [natCast_card_filter]
      rw [sum_comm]
      apply sum_congr rfl; intro h _
      rw [← natCast_card_filter, filter_mem_eq_inter, univ_inter]
    rw [e]
    calc ∑ h ∈ Hc, ((hintSet a l h).card : ℝ) ≤ ∑ _h ∈ Hc, (4 : ℝ) :=
          sum_le_sum fun h _ => by
            have := card_hintSet a l h
            have : (hintSet a l h).card ≤ 4 := by omega
            exact_mod_cast this
      _ = 4 * Hc.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 4 * D := by
          have : (Hc.card : ℝ) ≤ D := by
            have := card_le_univ Hc; simp only [Fintype.card_fin] at this; exact_mod_cast this
          linarith
  have hC : ∑ z, c z ^ 2 ≤ 4 * D :=
    le_trans (sum_le_sum fun z _ => by nlinarith [hc1 z, hc0 z]) hcsum
  have hbd' : BDiff (Ω := fun _ => Bool) c (fun ω => -Z ω) := by
    intro ω i x
    have := hbd ω i x
    rw [show -Z (Function.update ω i x) - -Z ω = -(Z (Function.update ω i x) - Z ω) by ring, abs_neg]
    exact this
  set t := ((D : ℝ) - 3) * ρ ^ 4 / 2
  have ht : 0 < t := by simp only [t]; have : (0 : ℝ) < (D : ℝ) - 3 := by linarith
                        positivity
  have h := mcdiarmid_le hp0 hp1 hbd' ht (by positivity : (0 : ℝ) < 4 * D) hC
  rw [pE_neg] at h
  have he : -2 * t ^ 2 / (4 * D) = -(t ^ 2) / (2 * D) := by
    have : (D : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [he] at h
  refine le_trans (pPr_mono hp0 fun ω hω => ?_) h
  rw [hZ] at hω
  show t ≤ -Z ω - -pE (bernF ρ) Z
  simp only [t] at hω ⊢
  linarith

/-- Helper events containing a given variable. -/
lemma card_helper_events (r : ℕ) (z : Cube D) :
    (univ.filter fun p : Cube D × (Fin r → Fin D) => z ∈ vblH p.1 (List.ofFn p.2)).card ≤
      D ^ r * (D * (r + 1)) := by
  have hsub : (univ.filter fun p : Cube D × (Fin r → Fin D) => z ∈ vblH p.1 (List.ofFn p.2)) ⊆
      (univ : Finset ((Fin r → Fin D) × Fin D × Fin (r + 1))).image
        (fun q => (flip q.2.1 (flipLw ((List.ofFn q.1).take q.2.2) z), q.1)) := by
    rintro ⟨a, w⟩ hp
    have hp' : z ∈ vblH a (List.ofFn w) := (mem_filter.mp hp).2
    obtain ⟨h, -, hz⟩ := mem_biUnion.mp hp'
    obtain ⟨j, hj, hz⟩ := mem_image.mp hz
    rw [mem_range, List.length_ofFn] at hj
    rw [mem_image]; refine ⟨(w, h, ⟨j, hj⟩), mem_univ _, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    unfold hint at hz
    rw [← hz, flipLw_flipL, flip_flip]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp [Fintype.card_fun, Fintype.card_prod]

end X1362
