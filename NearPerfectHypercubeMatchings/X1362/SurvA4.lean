import X1362.SurvA3

/-!
# Survivor assembly, part 4: the test weights and their consequences

`X1362-proof.md` l. 3069–3096. The test weights `Gt` are the normalized
nominal weights `g/(b_x b_y)` on active sources of `Z` and the uniform rows
`fixedRow` on its fixed sources. Given the concentration of the outbound and
inbound tests (from `survivor_tests_gen`), the sampled exposure satisfies
the outbound lower bounds (**`test_out_act`**, **`test_out_fix`**) and the
inbound upper bound (**`test_in`**) used by `class_assign`.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

open Classical in
/-- The active transverse neighbours. -/
noncomputable def actN (C : ErasedChart d) (x : Lab d) : Finset (Lab d) :=
  univ.filter fun y => adjT x y ∧ C.Act y

open Classical in
/-- The test weights. -/
noncomputable def Gt (C : ErasedChart d) (W : C.PWit β pp) (g : Lab d → Lab d → ℝ) (Z : Finset (Lab d))
    (c : ℝ) (x y : Lab d) : ℝ :=
  if C.Act x then W.gn g x y else if x ∈ Z then fixedRow (C.actN x) W.nomb c y else 0

lemma mexF_le_one (F : RForest (Lab d ⊕ Lab d)) {x : Lab d ⊕ Lab d → ℝ} {c' : ℝ} (hx : F.Params x c') (L : ℕ)
    (v : Lab d) : C.mexF F x L v ≤ 1 := by
  classical
  unfold mexF
  split_ifs
  · exact le_rfl
  · unfold pPr pE
    calc ∑ ω, pw (F.plaw x) ω * (if F.expo L ω (cp v) then (1 : ℝ) else 0)
        ≤ ∑ ω, pw (F.plaw x) ω := sum_le_sum fun ω _ => by
          have := pw_nonneg (fun i o => F.plaw_nonneg hx i o) ω
          split_ifs <;> linarith
      _ = 1 := sum_pw_eq_one (fun i => F.plaw_sum i)

lemma fixedRow_nonneg' {A : Type*} [Fintype A] [DecidableEq A] (N : Finset A) (b : A → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ y ∈ N, 0 ≤ b y) (y : A) : 0 ≤ fixedRow N b c y := by
  unfold fixedRow; split_ifs with h
  · exact div_nonneg hc (mul_nonneg (Nat.cast_nonneg _) (hb y h))
  · exact le_rfl

lemma exF_le_one (F : RForest (Lab d ⊕ Lab d)) (L : ℕ) (ω) (v : Lab d) : C.exF F L ω v ≤ 1 := by
  unfold exF; split_ifs <;> norm_num

lemma exF_nonneg (F : RForest (Lab d ⊕ Lab d)) (L : ℕ) (ω) (v : Lab d) : 0 ≤ C.exF F L ω v := by
  unfold exF; split_ifs <;> norm_num

variable (W : C.PWit β pp) {q : ℕ} (hq : 0 < q) (w' : Lab d → Lab d → ℝ) (hw0 : ∀ a b, 0 ≤ w' a b)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hroot : ∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
  (H : Finset (Lab d ⊕ Lab d)) {x : Lab d ⊕ Lab d → ℝ} {c : ℝ} (hx : (rfOf par dep hdep H).Params x c) (L : ℕ)
  (hm : ∀ v, ((rfOf par dep hdep H).par v).isSome →
    pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).sel L ω v = true) = X1362.ewt w' par v)
  (hrow : ∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊)
  (hcol : ∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊)

open Classical in
include hq hw0 hpp hroot hx hm hrow hcol in
/-- **Outbound bound at an active source.** -/
theorem test_out_act {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {Z : Finset (Lab d)} {e cf tw : ℝ}
    (hsupp : ∀ x y, g x y ≠ 0 → x ∈ Z.filter C.Act ∧ C.Act y)
    (hrs : ∀ x ∈ Z.filter C.Act, ∑ y, g x y = (1 + 16 * e) * W.nomb x) (ω)
    (hT : ∀ x0, |∑ y, C.Gt W g Z cf x0 y * C.exF (rfOf par dep hdep H) L ω y -
      ∑ y, C.Gt W g Z cf x0 y * C.mexF (rfOf par dep hdep H) x L y| ≤ tw)
    {x0 : Lab d} (hx0 : x0 ∈ Z) (ha : C.Act x0) :
    1 + 16 * e - tw - 1 / q * ∑ y, W.gn g x0 y ≤
      ∑ y, C.Gt W g Z cf x0 y * C.exF (rfOf par dep hdep H) L ω y := by
  have hG : ∀ y, C.Gt W g Z cf x0 y = W.gn g x0 y := fun y => by simp [Gt, ha]
  have h1 := hT x0
  simp only [hG] at h1
  have h2 := out_mean W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hg0 hβ0 hβ1
    (fun x hx => (Finset.mem_filter.mp hx).2) hsupp hrs (Finset.mem_filter.mpr ⟨hx0, ha⟩)
  simp only [hG]
  rw [abs_le] at h1 h2
  linarith [h1.1, h2.1]

open Classical in
include hq hw0 hpp hroot hx hm hrow hcol in
/-- **Outbound bound at a fixed source.** -/
theorem test_out_fix {g : Lab d → Lab d → ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {Z : Finset (Lab d)} {cf tw : ℝ} (hcf : 0 ≤ cf) (ω)
    (hT : ∀ x0, |∑ y, C.Gt W g Z cf x0 y * C.exF (rfOf par dep hdep H) L ω y -
      ∑ y, C.Gt W g Z cf x0 y * C.mexF (rfOf par dep hdep H) x L y| ≤ tw)
    {x0 : Lab d} (hx0 : x0 ∈ Z) (ha : ¬ C.Act x0) (hN : (C.actN x0).Nonempty) :
    cf * (1 - 1 / (q * β)) - tw ≤ ∑ y, C.Gt W g Z cf x0 y * C.exF (rfOf par dep hdep H) L ω y := by
  have hG : ∀ y, C.Gt W g Z cf x0 y = fixedRow (C.actN x0) W.nomb cf y := fun y => by simp [Gt, ha, hx0]
  have h1 := hT x0
  simp only [hG] at h1 ⊢
  have hact : ∀ y ∈ C.actN x0, C.Act y := fun y hy => by
    classical exact (Finset.mem_filter.mp hy).2.2
  obtain ⟨-, -, h2, -⟩ := fixed_row (C.actN x0) hN W.nomb (C.mexF (rfOf par dep hdep H) x L) hq hcf hβ0
    (fun y hy => nomb_ge W hβ1 (hact y hy))
    (fun y hy => mexF_close W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol (hact y hy))
  rw [abs_le] at h1
  linarith [h1.1]

open Classical in
include hq hw0 hpp hroot hx hm hrow hcol in
/-- **Inbound bound at an active target.** -/
theorem test_in {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {Z : Finset (Lab d)} {e cf tw : ℝ} (hcf : 0 ≤ cf)
    (hsupp : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y)
    (hcs : ∀ y, ∑ x, g x y ≤ (1 - 16 * e) * W.nomb y) (ω)
    (hT : ∀ y0, |∑ x', C.Gt W g Z cf x' y0 * C.exF (rfOf par dep hdep H) L ω x' -
      ∑ x', C.Gt W g Z cf x' y0 * C.mexF (rfOf par dep hdep H) x L x'| ≤ tw)
    {y0 : Lab d} (hy0 : C.Act y0) :
    ∑ x', C.Gt W g Z cf x' y0 * C.exF (rfOf par dep hdep H) L ω x' ≤
      1 - 16 * e + tw + 1 / q * ∑ x', W.gn g x' y0 +
        ∑ x' ∈ Z.filter (fun x => ¬ C.Act x), fixedRow (C.actN x') W.nomb cf y0 := by
  classical
  have h1 := (abs_le.mp (hT y0)).2
  have hsplit : ∀ x', C.Gt W g Z cf x' y0 * C.mexF (rfOf par dep hdep H) x L x' ≤
      W.gn g x' y0 * C.mexF (rfOf par dep hdep H) x L x' +
        (if x' ∈ Z.filter (fun x => ¬ C.Act x) then fixedRow (C.actN x') W.nomb cf y0 else 0) := by
    intro x'
    unfold Gt
    by_cases ha : C.Act x'
    · simp only [ha, ↓reduceIte, not_true_eq_false, and_false, Finset.mem_filter, add_zero, le_refl]
    · have hgz : W.gn g x' y0 = 0 := by
        unfold PWit.gn
        have : g x' y0 = 0 := by by_contra h; exact ha (hsupp x' y0 h).1
        rw [this, zero_div]
      have hm1 := mexF_le_one (C := C) (rfOf par dep hdep H) hx L x'
      have hm0 : 0 ≤ C.mexF (rfOf par dep hdep H) x L x' := by
        unfold mexF; split_ifs
        · norm_num
        · exact pPr_nonneg (fun i o => (rfOf par dep hdep H).plaw_nonneg hx i o) _
      simp only [ha, ↓reduceIte, hgz, zero_mul, zero_add, Finset.mem_filter, not_false_eq_true, and_true]
      by_cases hz : x' ∈ Z
      · simp only [hz, ↓reduceIte]
        have := fixedRow_nonneg' (C.actN x') W.nomb hcf (fun y hy => (hβ0.le.trans (nomb_ge W hβ1
          ((Finset.mem_filter.mp hy).2.2)))) y0
        nlinarith
      · simp [hz]
  have hmean : ∑ x', C.Gt W g Z cf x' y0 * C.mexF (rfOf par dep hdep H) x L x' ≤
      1 - 16 * e + 1 / q * ∑ x', W.gn g x' y0 +
        ∑ x' ∈ Z.filter (fun x => ¬ C.Act x), fixedRow (C.actN x') W.nomb cf y0 := by
    calc _ ≤ ∑ x', (W.gn g x' y0 * C.mexF (rfOf par dep hdep H) x L x' +
          (if x' ∈ Z.filter (fun x => ¬ C.Act x) then fixedRow (C.actN x') W.nomb cf y0 else 0)) :=
          sum_le_sum fun x' _ => hsplit x'
      _ = ∑ x', W.gn g x' y0 * C.mexF (rfOf par dep hdep H) x L x' +
          ∑ x' ∈ Z.filter (fun x => ¬ C.Act x), fixedRow (C.actN x') W.nomb cf y0 := by
          rw [sum_add_distrib, ← sum_filter, Finset.filter_mem_eq_inter, univ_inter]
      _ ≤ _ := by
          have := in_mean W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hg0 hβ0 hβ1 hsupp hcs hy0
          linarith
  linarith

end ErasedChart

end X1362
