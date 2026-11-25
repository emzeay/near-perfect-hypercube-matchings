import X1362.SB2
import X1362.L12Dep
import X1362.NA3

/-!
# Exposure means on the witness forest

`X1362-proof.md` l. 3087–3092. In the sampler forest of a rounded witness
(`pwit_forest`) with exact marginals, an active covered label is exposed
with probability within `1/q` of its nominal exposure `b_v = deg_f(v)`
(**`expo_mean_even`**, **`expo_mean_odd`**): the exposure probability is one
minus the rounded preparatory degree, and rounding moves the degree by at
most `1/q`.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

lemma suppAdj_of_pair {A B : Type} {w : A → B → ℝ} {v u : A ⊕ B} (h : 0 < pairW w v u) : GR.SuppAdj w u v := by
  rcases v with a | b <;> rcases u with a' | b' <;> simp_all [pairW, GR.SuppAdj]

lemma round_close {q : ℕ} (hq : 0 < q) {s s' : ℝ} (hs : 0 ≤ s) (h1 : (⌊(q : ℝ) * s⌋₊ : ℝ) ≤ q * s')
    (h2 : (q : ℝ) * s' ≤ ⌈(q : ℝ) * s⌉₊) : |s' - s| ≤ 1 / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hqs : 0 ≤ (q : ℝ) * s := mul_nonneg hqr.le hs
  have a1 := Nat.lt_floor_add_one ((q : ℝ) * s)
  have a2 := Nat.ceil_lt_add_one hqs
  rw [abs_le]; constructor
  · rw [neg_le, neg_sub, ← mul_le_mul_iff_of_pos_left hqr]
    rw [show (q : ℝ) * (1 / q) = 1 by field_simp]; nlinarith
  · rw [← mul_le_mul_iff_of_pos_left hqr]
    rw [show (q : ℝ) * (1 / q) = 1 by field_simp]; nlinarith

lemma nomb_even (W : C.PWit β pp) {y : Lab d} (hy : C.Act y) (hc : C.Cov y) (h0 : lpar y = 0) :
    W.nomb y = 1 - ∑ b, W.p y b := by
  have := W.deg0 y hy h0
  rw [if_neg (fun h => h.2 hc), add_zero] at this
  unfold PWit.nomb; rw [if_pos h0]; linarith

lemma nomb_odd (W : C.PWit β pp) {y : Lab d} (hy : C.Act y) (hc : C.Cov y) (h1 : lpar y = 1) :
    W.nomb y = 1 - ∑ a, W.p a y := by
  have := W.deg1 y hy h1
  rw [if_neg (fun h => h.2 hc), add_zero] at this
  unfold PWit.nomb; rw [if_neg (by rw [h1]; decide)]; linarith

variable (W : C.PWit β pp) {q : ℕ} (hq : 0 < q) (w' : Lab d → Lab d → ℝ) (hw0 : ∀ a b, 0 ≤ w' a b)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hroot : ∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
  (H : Finset (Lab d ⊕ Lab d)) {x : Lab d ⊕ Lab d → ℝ} {c : ℝ} (hx : (rfOf par dep hdep H).Params x c) (L : ℕ)
  (hm : ∀ v, ((rfOf par dep hdep H).par v).isSome →
    pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).sel L ω v = true) = X1362.ewt w' par v)

include hq hw0 hpp hroot hx hm in
/-- **The exposure mean at an even covered label.** -/
theorem expo_mean_even
    (hrow : ∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊)
    {y : Lab d} (hy : C.Act y) (hc : C.Cov y) (h0 : lpar y = 0) :
    |pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω (Sum.inl y)) - W.nomb y| ≤ 1 / q := by
  have hpar : ∀ v u, par v = some u → dep u < dep v ∧ GR.SuppAdj w' u v :=
    fun v u h => ⟨hdep v u h, suppAdj_of_pair (hpp v u h)⟩
  have h1 := (rfOf par dep hdep H).pr_expo hx L hm (Sum.inl y)
  have h2 := deg_inl w' hw0 par dep hpar hroot H y
  rw [h1, h2, nomb_even W hy hc h0]
  have := round_close hq (sum_nonneg fun b _ => W.p_nonneg y b) (hrow y).1 (hrow y).2
  rw [show 1 - ∑ b, w' y b - (1 - ∑ b, W.p y b) = -(∑ b, w' y b - ∑ b, W.p y b) by ring, abs_neg]
  exact this

include hq hw0 hpp hroot hx hm in
/-- **The exposure mean at an odd covered label.** -/
theorem expo_mean_odd
    (hcol : ∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊)
    {y : Lab d} (hy : C.Act y) (hc : C.Cov y) (h1 : lpar y = 1) :
    |pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω (Sum.inr y)) - W.nomb y| ≤ 1 / q := by
  have hpar : ∀ v u, par v = some u → dep u < dep v ∧ GR.SuppAdj w' u v :=
    fun v u h => ⟨hdep v u h, suppAdj_of_pair (hpp v u h)⟩
  have e1 := (rfOf par dep hdep H).pr_expo hx L hm (Sum.inr y)
  have e2 := deg_inr w' hw0 par dep hpar hroot H y
  rw [e1, e2, nomb_odd W hy hc h1]
  have := round_close hq (sum_nonneg fun a _ => W.p_nonneg a y) (hcol y).1 (hcol y).2
  rw [show 1 - ∑ a, w' a y - (1 - ∑ a, W.p a y) = -(∑ a, w' a y - ∑ a, W.p a y) by ring, abs_neg]
  exact this

end ErasedChart

end X1362
