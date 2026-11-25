import X1362.ClockFilter2

/-!
# The filter on open paths: tail bounds for the three tests

`clock-opening.md` l. 42–68.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Fintype R] [DecidableEq R] {L : ℕ}

section Defs

variable (P : SimpleGraph V) (w : V → V → ℝ) (row : V → R) [NeZero L]

open Classical in
/-- Surviving outweight. -/
noncomputable def sOut (ω : V → Fin L × Bool) (a : V) : ℝ :=
  ∑ b, w a b * if Elig P ω a b then 1 else 0

open Classical in
/-- Surviving inweight. -/
noncomputable def sIn (ω : V → Fin L × Bool) (b : V) : ℝ :=
  ∑ a, w a b * if Elig P ω a b then 1 else 0

open Classical in
/-- The arcs into row `y`. -/
noncomputable def arcsTo (y : R) : Finset (V × V) := univ.filter fun q => row q.2 = y ∧ w q.1 q.2 ≠ 0

open Classical in
/-- Surviving row inweight. -/
noncomputable def sRow (ω : V → Fin L × Bool) (y : R) : ℝ :=
  ∑ q ∈ arcsTo w row y, w q.1 q.2 * if Elig P ω q.1 q.2 then 1 else 0

open Classical in
/-- The path variables with an end in row `y`. -/
noncomputable def rowVars (y : R) : Finset V := (univ.filter fun b => row b = y).image (rep P)

end Defs

/-- Hypotheses on the arc weights. -/
structure FilterHyp (P : SimpleGraph V) (Asrc : Finset V) (Rext : Finset R) (row : V → R)
    (w : V → V → ℝ) (η κ : ℝ) : Prop where
  pm : IsMatchingGraph P
  w0 : ∀ a b, 0 ≤ w a b
  wη : ∀ a b, w a b ≤ η
  wrep : ∀ a b, w a b ≠ 0 → rep P a ≠ rep P b
  out1 : ∀ a ∈ Asrc, ∑ b, w a b = 1
  in1 : ∀ b, ∑ a, w a b ≤ 1
  row1 : ∀ y ∈ Rext, ∑ q ∈ arcsTo w row y, w q.1 q.2 ≤ 1
  rowone : ∀ a, ∀ y ∈ Rext, (univ.filter fun b => row b = y ∧ w a b ≠ 0).card ≤ 1
  kap : ∀ y ∈ Rext, ∑ q ∈ (arcsTo w row y).filter (fun q => rep P q.1 ∈ rowVars P row y), w q.1 q.2 ≤ κ

variable [NeZero L] {P : SimpleGraph V} {Asrc : Finset V} {Rext : Finset R} {row : V → R}
  {w : V → V → ℝ} {η κ : ℝ}

omit [NeZero L] in
open Classical in
lemma sum_ind_filter (g : V → ℝ) (F : V → Prop) :
    ∑ b, g b * (if F b then (1 : ℝ) else 0) = ∑ b ∈ univ.filter (fun b => g b ≠ 0), g b * if F b then 1 else 0 := by
  symm
  apply sum_subset (subset_univ _)
  intro b _ hb
  have : g b = 0 := by simpa using hb
  rw [this, zero_mul]

open Classical in
/-- **The source test.** -/
theorem prob_out (h : FilterHyp P Asrc Rext row w η κ) (hη : 0 < η) {τ : ℝ} (hτ : 0 < τ)
    {a : V} (ha : a ∈ Asrc) :
    pPr (unifP V L) (fun ω => sOut P w ω a < 1 / (2 * L) - τ) ≤ Real.exp (-τ ^ 2 / η) := by
  apply pPr_le_of_slices (Ω := fun _ : V => Fin L × Bool) unifP_nonneg unifP_sum {rep P a}
  intro ω₀
  set Q : Finset V := {rep P a}
  set T := univ.filter fun b => w a b ≠ 0
  set Z : (V → Fin L × Bool) → ℝ := fun ω => sOut P w (merge ω₀ ω Q) a
  have hZ : ∀ ω, Z ω = ∑ b ∈ T, w a b * if Elig P (merge ω₀ ω Q) a b then 1 else 0 := by
    intro ω; simp only [Z, sOut]; exact sum_ind_filter (w a) _
  have hdep : ∀ b ∈ T, ∀ (ω : V → Fin L × Bool) j x, j ≠ rep P b →
      (Elig P (merge ω₀ (Function.update ω j x) Q) a b ↔ Elig P (merge ω₀ ω Q) a b) := by
    intro b hb ω j x hj
    have hab := h.wrep a b (mem_filter.mp hb).2
    have hbQ : rep P b ∉ Q := by simpa [Q] using hab.symm
    apply elig_congr
    · rw [merge_of_mem (mem_singleton_self _), merge_of_mem (mem_singleton_self _)]
    · rw [merge_of_notMem hbQ, merge_of_notMem hbQ, Function.update_of_ne (Ne.symm hj)]
  have hκ : ∀ i, (T.filter fun b => rep P b = i).card ≤ 2 := by
    intro i
    exact (card_le_card (fun b hb => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩)).trans
      (card_rep_fiber_le h.pm i)
  have hsum : ∑ b ∈ T, w a b ≤ 1 := by
    rw [sum_filter_ne_zero, h.out1 a ha]
  have htail := tail_ind_sum (Ω := fun _ : V => Fin L × Bool) unifP_nonneg unifP_sum hη
    (fun b _ => h.w0 a b) (fun b _ => h.wη a b) (rep P) hκ hsum
    (fun b ω => Elig P (merge ω₀ ω Q) a b) hdep hZ hτ
  have hEZ : pE (unifP V L) Z = 1 / (2 * L) := by
    rw [show Z = fun ω => ∑ b ∈ T, w a b * if Elig P (merge ω₀ ω Q) a b then 1 else 0 from funext hZ,
      pE_sum]
    have : ∀ b ∈ T, pE (unifP V L) (fun ω => w a b * if Elig P (merge ω₀ ω Q) a b then (1 : ℝ) else 0) =
        w a b * (1 / (2 * L)) := by
      intro b hb
      have hab := h.wrep a b (mem_filter.mp hb).2
      rw [pE_mul_const, pE_ind_slice1 hab (mem_singleton_self _) (by simpa [Q] using hab.symm)]
    rw [sum_congr rfl this, ← sum_mul, sum_filter_ne_zero, h.out1 a ha, one_mul]
  refine le_trans (pPr_mono unifP_nonneg ?_) htail.2
  intro ω hω
  show τ ≤ pE (unifP V L) Z - Z ω
  rw [hEZ]; simp only [Z]; linarith

open Classical in
/-- **The target test.** -/
theorem prob_in (h : FilterHyp P Asrc Rext row w η κ) (hη : 0 < η) {τ : ℝ} (hτ : 0 < τ) (b : V) :
    pPr (unifP V L) (fun ω => 1 / (2 * L) * (∑ a, w a b) + τ < sIn P w ω b) ≤ Real.exp (-τ ^ 2 / η) := by
  apply pPr_le_of_slices (Ω := fun _ : V => Fin L × Bool) unifP_nonneg unifP_sum {rep P b}
  intro ω₀
  set Q : Finset V := {rep P b}
  set T := univ.filter fun a => w a b ≠ 0
  set Z : (V → Fin L × Bool) → ℝ := fun ω => sIn P w (merge ω₀ ω Q) b
  have hZ : ∀ ω, Z ω = ∑ a ∈ T, w a b * if Elig P (merge ω₀ ω Q) a b then 1 else 0 := by
    intro ω; simp only [Z, sIn]; exact sum_ind_filter (fun a => w a b) _
  have hdep : ∀ a ∈ T, ∀ (ω : V → Fin L × Bool) j x, j ≠ rep P a →
      (Elig P (merge ω₀ (Function.update ω j x) Q) a b ↔ Elig P (merge ω₀ ω Q) a b) := by
    intro a ha ω j x hj
    have hab := h.wrep a b (mem_filter.mp ha).2
    have haQ : rep P a ∉ Q := by simpa [Q] using hab
    apply elig_congr
    · rw [merge_of_notMem haQ, merge_of_notMem haQ, Function.update_of_ne (Ne.symm hj)]
    · rw [merge_of_mem (mem_singleton_self _), merge_of_mem (mem_singleton_self _)]
  have hκ : ∀ i, (T.filter fun a => rep P a = i).card ≤ 2 := by
    intro i
    exact (card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)).trans
      (card_rep_fiber_le h.pm i)
  have hsum : ∑ a ∈ T, w a b ≤ 1 := by
    rw [sum_filter_ne_zero]; exact h.in1 b
  have htail := tail_ind_sum (Ω := fun _ : V => Fin L × Bool) unifP_nonneg unifP_sum hη
    (fun a _ => h.w0 a b) (fun a _ => h.wη a b) (rep P) hκ hsum
    (fun a ω => Elig P (merge ω₀ ω Q) a b) hdep hZ hτ
  have hEZ : pE (unifP V L) Z = 1 / (2 * L) * ∑ a, w a b := by
    rw [show Z = fun ω => ∑ a ∈ T, w a b * if Elig P (merge ω₀ ω Q) a b then 1 else 0 from funext hZ,
      pE_sum]
    have : ∀ a ∈ T, pE (unifP V L) (fun ω => w a b * if Elig P (merge ω₀ ω Q) a b then (1 : ℝ) else 0) =
        w a b * (1 / (2 * L)) := by
      intro a ha
      have hab := h.wrep a b (mem_filter.mp ha).2
      rw [pE_mul_const, pE_ind_slice2 hab (by simpa [Q] using hab) (mem_singleton_self _)]
    rw [sum_congr rfl this, ← sum_mul, sum_filter_ne_zero, mul_comm]
  refine le_trans (pPr_mono unifP_nonneg ?_) htail.1
  intro ω hω
  show τ ≤ Z ω - pE (unifP V L) Z
  rw [hEZ]; simp only [Z]; linarith

open Classical in
/-- **The row test.** -/
theorem prob_row (h : FilterHyp P Asrc Rext row w η κ) (hη : 0 < η) {τ : ℝ} (hκ0 : 0 ≤ κ) (hτκ : κ < τ)
    {y : R} (hy : y ∈ Rext) :
    pPr (unifP V L) (fun ω => 1 / (2 * L) * (∑ q ∈ arcsTo w row y, w q.1 q.2) + τ < sRow P w row ω y) ≤
      Real.exp (-(τ - κ) ^ 2 / η) := by
  apply pPr_le_of_slices (Ω := fun _ : V => Fin L × Bool) unifP_nonneg unifP_sum (rowVars P row y)
  intro ω₀
  set Q := rowVars P row y
  set T := arcsTo w row y
  set Tn := T.filter fun q => rep P q.1 ∉ Q
  set Tq := T.filter fun q => rep P q.1 ∈ Q
  set F : (V → Fin L × Bool) → V × V → ℝ := fun ω q => w q.1 q.2 * if Elig P (merge ω₀ ω Q) q.1 q.2 then 1 else 0
  have hsplit : ∀ ω, sRow P w row (merge ω₀ ω Q) y = ∑ q ∈ Tq, F ω q + ∑ q ∈ Tn, F ω q := by
    intro ω; unfold sRow; exact (sum_filter_add_sum_filter_not T _ _).symm
  have hq2 : ∀ q ∈ T, rep P q.2 ∈ Q := by
    intro q hq
    exact mem_image.mpr ⟨q.2, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2.1⟩, rfl⟩
  have hZq : ∀ ω, ∑ q ∈ Tq, F ω q ≤ κ := by
    intro ω
    refine le_trans (sum_le_sum fun q _ => ?_) (h.kap y hy)
    simp only [F]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact h.w0 _ _
  set Zn : (V → Fin L × Bool) → ℝ := fun ω => ∑ q ∈ Tn, F ω q
  have hdep : ∀ q ∈ Tn, ∀ (ω : V → Fin L × Bool) j x, j ≠ rep P q.1 →
      (Elig P (merge ω₀ (Function.update ω j x) Q) q.1 q.2 ↔ Elig P (merge ω₀ ω Q) q.1 q.2) := by
    intro q hq ω j x hj
    obtain ⟨hqT, hqn⟩ := mem_filter.mp hq
    apply elig_congr
    · rw [merge_of_notMem hqn, merge_of_notMem hqn, Function.update_of_ne (Ne.symm hj)]
    · rw [merge_of_mem (hq2 q hqT), merge_of_mem (hq2 q hqT)]
  have hκ : ∀ i, (Tn.filter fun q => rep P q.1 = i).card ≤ 2 := by
    intro i
    set Fi := univ.filter fun v => rep P v = i
    have hsub : (Tn.filter fun q => rep P q.1 = i) ⊆
        Fi.biUnion (fun a => (univ.filter fun b => row b = y ∧ w a b ≠ 0).image (Prod.mk a)) := by
      intro q hq
      obtain ⟨hqn, hqi⟩ := mem_filter.mp hq
      have hqT := (mem_filter.mp hqn).1
      refine mem_biUnion.mpr ⟨q.1, mem_filter.mpr ⟨mem_univ _, hqi⟩, mem_image.mpr ⟨q.2, ?_, rfl⟩⟩
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hqT).2⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ a ∈ Fi, ((univ.filter fun b => row b = y ∧ w a b ≠ 0).image (Prod.mk a)).card
        ≤ ∑ _a ∈ Fi, 1 := sum_le_sum fun a _ => card_image_le.trans (h.rowone a y hy)
      _ ≤ 2 := by rw [sum_const, smul_eq_mul, mul_one]; exact card_rep_fiber_le h.pm i
  have hsum : ∑ q ∈ Tn, w q.1 q.2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => h.w0 _ _).trans (h.row1 y hy)
  have hτ' : 0 < τ - κ := by linarith
  have htail := tail_ind_sum (Ω := fun _ : V => Fin L × Bool) unifP_nonneg unifP_sum hη
    (fun q _ => h.w0 q.1 q.2) (fun q _ => h.wη q.1 q.2) (fun q => rep P q.1) hκ hsum
    (fun q ω => Elig P (merge ω₀ ω Q) q.1 q.2) hdep (Z := Zn) (fun ω => rfl) hτ'
  have hEZ : pE (unifP V L) Zn ≤ 1 / (2 * L) * ∑ q ∈ T, w q.1 q.2 := by
    simp only [Zn, F]
    rw [pE_sum]
    have : ∀ q ∈ Tn, pE (unifP V L) (fun ω => w q.1 q.2 * if Elig P (merge ω₀ ω Q) q.1 q.2 then (1 : ℝ) else 0) =
        w q.1 q.2 * (1 / (2 * L)) := by
      intro q hq
      obtain ⟨hqT, hqn⟩ := mem_filter.mp hq
      have hab := h.wrep q.1 q.2 (mem_filter.mp hqT).2.2
      rw [pE_mul_const, pE_ind_slice2 hab hqn (hq2 q hqT)]
    rw [sum_congr rfl this, ← sum_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => h.w0 _ _
  refine le_trans (pPr_mono unifP_nonneg ?_) htail.1
  intro ω hω
  show τ - κ ≤ Zn ω - pE (unifP V L) Zn
  have h1 := hsplit ω
  have h2 := hZq ω
  linarith

end X1362
