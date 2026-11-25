import X1362.ST1
import X1362.SurvMean

/-!
# Sampler tests, II: normalized weights and the means of the weight tests

`X1362-proof.md` l. 3068–3092 ("Divide each arc weight by `b_x b_y` ...",
"The outbound means are `1+16e+o(e)`, the inbound means at most
`1-16e+o(e)`, by the one-label marginals and the degree rounding error
`1/q`").

* `cp v`: the copy of a label in the sampler forest on `Lab d ⊕ Lab d`
  (`Sum.inl` for even labels, `Sum.inr` for odd labels).
* `exF`: the exposed flag of a label: `1` at an (old) hole, which is an
  exposed endpoint automatically once joined by its mandatory arm
  (l. 3080–3081), and the sampler's exposure flag of its copy otherwise;
  `mexF` is its mean.
* `gn`: the normalized weight `g x y / (b_x b_y)`, `b = W.nomb`.
* `nomb_ge`: `β ≤ b_v` at every active label; `nomb_hole`: `b_v = 1` at a hole.
* **`mexF_close`**: `|mexF v - b_v| ≤ 1/q` at every active label.
* **`out_mean`**: outbound mean within `(1/q) Σ_y gn x y` of `1 + 16e`.
* **`in_mean`**: inbound mean at most `1 - 16e + (1/q) Σ_x gn x y`.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

/-- The copy of a label in the sampler forest. -/
def cp (v : Lab d) : Lab d ⊕ Lab d := if lpar v = 0 then Sum.inl v else Sum.inr v

/-- The label of a copy. -/
def labOf : Lab d ⊕ Lab d → Lab d := Sum.elim id id

@[simp] lemma labOf_cp (v : Lab d) : labOf (cp v) = v := by
  unfold cp; split_ifs <;> rfl

lemma cp_injective : Function.Injective (cp (d := d)) := fun a b h => by
  have := congrArg labOf h; simpa using this

/-- The copy embedding. -/
def cpE : Lab d ↪ Lab d ⊕ Lab d := ⟨cp, cp_injective⟩

lemma lpar_one_of_ne {v : Lab d} (h : lpar v ≠ 0) : lpar v = 1 := by
  revert h; generalize lpar v = a; revert a; decide

/-- The normalized weight. -/
noncomputable def PWit.gn (W : C.PWit β pp) (g : Lab d → Lab d → ℝ) (x y : Lab d) : ℝ :=
  g x y / (W.nomb x * W.nomb y)

open Classical in
/-- The exposed flag of a label. -/
noncomputable def exF (C : ErasedChart d) (F : RForest (Lab d ⊕ Lab d)) (L : ℕ)
    (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (v : Lab d) : ℝ :=
  if C.Hole v then 1 else if F.expo L ω (cp v) then 1 else 0

open Classical in
/-- The mean of the exposed flag. -/
noncomputable def mexF (C : ErasedChart d) (F : RForest (Lab d ⊕ Lab d)) (x : Lab d ⊕ Lab d → ℝ) (L : ℕ)
    (v : Lab d) : ℝ :=
  if C.Hole v then 1 else pPr (F.plaw x) (fun ω => F.expo L ω (cp v))

lemma cov_of_act {v : Lab d} (ha : C.Act v) (hh : ¬ C.Hole v) : C.Cov v := by
  by_contra hc; exact hh ⟨ha, hc⟩

lemma nomb_hole (W : C.PWit β pp) {v : Lab d} (hh : C.Hole v) : W.nomb v = 1 := by
  unfold PWit.nomb
  by_cases h0 : lpar v = 0
  · rw [if_pos h0]
    have h1 := W.deg0 v hh.1 h0
    have h2 := W.phole0 v hh h0
    rw [if_pos hh] at h1; linarith
  · rw [if_neg h0]
    have h1' := lpar_one_of_ne h0
    have h1 := W.deg1 v hh.1 h1'
    have h2 := W.phole1 v hh h1'
    rw [if_pos hh] at h1; linarith

/-- **The nominal exposure is at least `β` at an active label.** -/
lemma nomb_ge (W : C.PWit β pp) (hβ1 : β ≤ 1) {v : Lab d} (ha : C.Act v) : β ≤ W.nomb v := by
  by_cases hh : C.Hole v
  · rw [nomb_hole W hh]; exact hβ1
  have hc := cov_of_act ha hh
  by_cases h0 : lpar v = 0
  · rw [nomb_even W ha hc h0]; linarith [W.pcov0 v ha hc h0]
  · have h1 := lpar_one_of_ne h0
    rw [nomb_odd W ha hc h1]; linarith [W.pcov1 v ha hc h1]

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

include hq hw0 hpp hroot hx hm hrow hcol in
/-- **The mean exposed flag is within `1/q` of the nominal exposure.** -/
theorem mexF_close {v : Lab d} (ha : C.Act v) :
    |C.mexF (rfOf par dep hdep H) x L v - W.nomb v| ≤ 1 / q := by
  unfold mexF
  by_cases hh : C.Hole v
  · rw [if_pos hh, nomb_hole W hh, sub_self, abs_zero]; exact div_nonneg zero_le_one (Nat.cast_nonneg q)
  rw [if_neg hh]
  have hc := cov_of_act ha hh
  by_cases h0 : lpar v = 0
  · have : cp v = Sum.inl v := by simp [cp, h0]
    rw [this]
    exact expo_mean_even W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow ha hc h0
  · have h1 := lpar_one_of_ne h0
    have : cp v = Sum.inr v := by simp [cp, h0]
    rw [this]
    exact expo_mean_odd W hq w' hw0 par dep hdep hpp hroot H hx L hm hcol ha hc h1

lemma gn_nonneg {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsupp : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y) (x y : Lab d) : 0 ≤ W.gn g x y := by
  unfold PWit.gn
  by_cases h : g x y = 0
  · rw [h, zero_div]
  · obtain ⟨hx, hy⟩ := hsupp x y h
    have h1 := nomb_ge W hβ1 hx; have h2 := nomb_ge W hβ1 hy
    exact div_nonneg (hg0 x y) (mul_nonneg (by linarith) (by linarith))

/-- The normalized weights are at most `gmax / β²`. -/
lemma gn_le {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) {gmax : ℝ} (hgm : ∀ x y, g x y ≤ gmax)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsupp : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y) (x y : Lab d) :
    W.gn g x y ≤ gmax / β ^ 2 := by
  unfold PWit.gn
  by_cases h : g x y = 0
  · rw [h, zero_div]; exact div_nonneg ((hg0 x y).trans (hgm x y)) (by positivity)
  · obtain ⟨hx, hy⟩ := hsupp x y h
    have h1 := nomb_ge W hβ1 hx; have h2 := nomb_ge W hβ1 hy
    have hb : β ^ 2 ≤ W.nomb x * W.nomb y := by
      rw [sq]; exact mul_le_mul h1 h2 hβ0.le (by linarith)
    calc g x y / (W.nomb x * W.nomb y) ≤ g x y / β ^ 2 :=
          div_le_div_of_nonneg_left (hg0 x y) (by positivity) hb
      _ ≤ gmax / β ^ 2 := div_le_div_of_nonneg_right (hgm x y) (by positivity)

/-- Weighted comparison of means. -/
lemma wsum_close {s : Finset (Lab d)} {a m b : Lab d → ℝ} {ε : ℝ} (ha : ∀ y ∈ s, 0 ≤ a y)
    (hm : ∀ y ∈ s, a y ≠ 0 → |m y - b y| ≤ ε) :
    |∑ y ∈ s, a y * m y - ∑ y ∈ s, a y * b y| ≤ ε * ∑ y ∈ s, a y := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (ha y hy)]
  by_cases h : a y = 0
  · rw [h]; simp
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hm y hy h) (ha y hy)

include hq hw0 hpp hroot hx hm hrow hcol in
/-- **The outbound mean.** -/
theorem out_mean {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {Z : Finset (Lab d)} (hZ : ∀ x ∈ Z, C.Act x) (hsupp : ∀ x y, g x y ≠ 0 → x ∈ Z ∧ C.Act y)
    {e : ℝ} (hrs : ∀ x ∈ Z, ∑ y, g x y = (1 + 16 * e) * W.nomb x) {x0 : Lab d} (hx0 : x0 ∈ Z) :
    |∑ y, W.gn g x0 y * C.mexF (rfOf par dep hdep H) x L y - (1 + 16 * e)| ≤
      1 / q * ∑ y, W.gn g x0 y := by
  have hsupp' : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y := fun x y h =>
    ⟨hZ x (hsupp x y h).1, (hsupp x y h).2⟩
  have hbx := nomb_ge W hβ1 (hZ x0 hx0)
  have hmain : ∑ y, W.gn g x0 y * W.nomb y = 1 + 16 * e := by
    have : ∀ y, W.gn g x0 y * W.nomb y = g x0 y / W.nomb x0 := by
      intro y; unfold PWit.gn
      by_cases h : g x0 y = 0
      · rw [h]; simp
      · have := nomb_ge W hβ1 (hsupp x0 y h).2
        have h1 : W.nomb y ≠ 0 := by linarith
        have h2 : W.nomb x0 ≠ 0 := by linarith
        field_simp
    have h2 : W.nomb x0 ≠ 0 := by linarith
    rw [sum_congr rfl fun y _ => this y, ← sum_div, hrs x0 hx0]
    field_simp
  rw [← hmain]
  refine wsum_close (fun y _ => gn_nonneg W hg0 hβ0 hβ1 hsupp' x0 y) fun y _ hy => ?_
  have hg : g x0 y ≠ 0 := fun h => hy (by unfold PWit.gn; rw [h, zero_div])
  exact mexF_close W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol (hsupp x0 y hg).2

include hq hw0 hpp hroot hx hm hrow hcol in
/-- **The inbound mean.** -/
theorem in_mean {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsupp : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y)
    {e : ℝ} (hcs : ∀ y, ∑ x, g x y ≤ (1 - 16 * e) * W.nomb y) {y0 : Lab d} (hy0 : C.Act y0) :
    ∑ x', W.gn g x' y0 * C.mexF (rfOf par dep hdep H) x L x' ≤
      (1 - 16 * e) + 1 / q * ∑ x', W.gn g x' y0 := by
  have hby := nomb_ge W hβ1 hy0
  have hmain : ∑ x', W.gn g x' y0 * W.nomb x' ≤ 1 - 16 * e := by
    have : ∀ x', W.gn g x' y0 * W.nomb x' = g x' y0 / W.nomb y0 := by
      intro x'; unfold PWit.gn
      by_cases h : g x' y0 = 0
      · rw [h]; simp
      · have := nomb_ge W hβ1 (hsupp x' y0 h).1
        have h1 : W.nomb x' ≠ 0 := by linarith
        have h2 : W.nomb y0 ≠ 0 := by linarith
        field_simp
    rw [sum_congr rfl fun x' _ => this x', ← sum_div, div_le_iff₀ (by linarith)]
    exact hcs y0
  have := wsum_close (s := univ) (a := fun x' => W.gn g x' y0)
    (m := C.mexF (rfOf par dep hdep H) x L) (b := W.nomb) (ε := 1 / q)
    (fun x' _ => gn_nonneg W hg0 hβ0 hβ1 hsupp x' y0) fun x' _ hx' => by
      have hg : g x' y0 ≠ 0 := fun h => hx' (by unfold PWit.gn; rw [h, zero_div])
      exact mexF_close W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol (hsupp x' y0 hg).1
  have := (abs_le.mp this).2
  linarith

end ErasedChart

end X1362
