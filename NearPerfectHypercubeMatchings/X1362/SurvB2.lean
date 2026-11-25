import X1362.SurvB1

/-!
# Survivor assembly, stage P2: running the tests

`X1362-proof.md` l. 3087–3108. With the test weights `Gt` of the nominal
assignment on `Z`, hole-candidate count tests `Nh` and one global test, the
sampler has an outcome `ω` of positive weight at which the outbound and
inbound bounds of the weight tests hold (**`run_tests`**), together with the
concentration of the count tests and of the global test.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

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
lemma Gt_le {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hgm : ∀ x y, g x y ≤ 8 / d)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hsupp : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y)
    {Z : Finset (Lab d)} {cf : ℝ} (hcf : 0 ≤ cf) {Nmin : ℝ} (hN0 : 0 < Nmin)
    (hN : ∀ x ∈ Z, ¬ C.Act x → (C.actN x).Nonempty → Nmin ≤ (C.actN x).card) (x0 y : Lab d) :
    C.Gt W g Z cf x0 y ≤ max (8 / d / β ^ 2) (cf / (Nmin * β)) := by
  unfold Gt
  split_ifs with ha hz
  · exact (gn_le W hg0 hgm hβ0 hβ1 hsupp x0 y).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    unfold fixedRow; split_ifs with hy
    · have hne : (C.actN x0).Nonempty := ⟨y, hy⟩
      have hNc := hN x0 hz ha hne
      have hby : β ≤ W.nomb y := nomb_ge W hβ1 ((Finset.mem_filter.mp hy).2.2)
      apply div_le_div_of_nonneg_left hcf (by positivity)
      exact mul_le_mul hNc hby hβ0.le (by linarith)
    · positivity
  · exact le_trans (by positivity) (le_max_right _ _)

open Classical in
lemma Gt_nonneg {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsupp : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y) {Z : Finset (Lab d)} {cf : ℝ} (hcf : 0 ≤ cf)
    (x0 y : Lab d) : 0 ≤ C.Gt W g Z cf x0 y := by
  unfold Gt
  split_ifs
  · exact gn_nonneg W hg0 hβ0 hβ1 hsupp x0 y
  · exact fixedRow_nonneg' _ _ hcf (fun y hy => hβ0.le.trans (nomb_ge W hβ1 (Finset.mem_filter.mp hy).2.2)) y
  · exact le_rfl

open Classical in
lemma Gt_supp {g : Lab d → Lab d → ℝ} (hsupp : ∀ x y, g x y ≠ 0 → ∃ i, y = flipL (some i) x)
    {Z : Finset (Lab d)} {cf : ℝ} (x0 y : Lab d) (h : C.Gt W g Z cf x0 y ≠ 0) :
    ∃ i, y = flipL (some i) x0 := by
  unfold Gt at h
  split_ifs at h with ha hz
  · have : g x0 y ≠ 0 := fun h0 => h (by unfold PWit.gn; rw [h0, zero_div])
    exact hsupp x0 y this
  · unfold fixedRow at h
    split_ifs at h with hy
    · exact (Finset.mem_filter.mp hy).2.1
    · exact absurd rfl h
  · exact absurd rfl h

set_option maxHeartbeats 2000000 in
open Classical in
include hq hw0 hpp hroot hx hm hrow hcol in
/-- **Running the tests.** -/
theorem run_tests (hd : 0 < d) (hI : (rfOf par dep hdep H).Indep) {cmax : ℕ}
    (hch : ∀ u, ((rfOf par dep hdep H).ch u).card ≤ cmax)
    {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hgm : ∀ x y, g x y ≤ 8 / d)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {Z : Finset (Lab d)}
    (hgs : ∀ x y, g x y ≠ 0 → x ∈ Z.filter C.Act ∧ C.Act y ∧ ∃ i, y = flipL (some i) x)
    {e : ℝ} (hrs : ∀ x ∈ Z.filter C.Act, ∑ y, g x y = (1 + 16 * e) * W.nomb x)
    (hcs : ∀ y, ∑ x, g x y ≤ (1 - 16 * e) * W.nomb y)
    {cf : ℝ} (hcf : 0 ≤ cf) {Nmin : ℝ} (hN0 : 0 < Nmin)
    (hN : ∀ x ∈ Z, ¬ C.Act x → (C.actN x).Nonempty → Nmin ≤ (C.actN x).card)
    {K : Type} [Fintype K] [DecidableEq K] (Nh : K → Finset (Lab d ⊕ Lab d)) {nh τh : ℕ}
    (hnh : ∀ k, (Nh k).card ≤ nh) (hτh : ∀ v, (univ.filter fun k => v ∈ Nh k).card ≤ τh)
    (Ng : Finset (Lab d ⊕ Lab d)) (ag : Lab d ⊕ Lab d → ℝ) {Ag : ℝ} (hAg : ∀ v, |ag v| ≤ Ag)
    (hAg0 : 0 < Ag) {ng : ℕ} (hng : Ng.card ≤ ng)
    {tw th tg : ℝ} (htw : 0 < tw) (hth : 0 < th) (htg : 0 < tg)
    {p pg xg : ℝ} {Dl Dg : ℕ} (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (hxg : 0 ≤ xg)
    (hT1 : 2 * exp (-2 * tw ^ 2 / ((max (8 / d / β ^ 2) (cf / (Nmin * β))) ^ 2 * (8 * L + 8) ^ 2 *
      ((d : ℝ) * (4 * L + 4)))) ≤ p)
    (hT2 : 2 * exp (-2 * th ^ 2 / ((8 * L + 8) ^ 2 * ((nh : ℝ) * (4 * L + 4)))) ≤ p)
    (hT3 : 2 * exp (-2 * tg ^ 2 / (Ag ^ 2 * (8 * L + 8) ^ 2 * ((ng : ℝ) * (4 * L + 4)))) ≤ pg)
    (hDl : max d nh * (4 * L + 4) * ((cmax + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dl)
    (hDg : ng * (4 * L + 4) * ((cmax + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dg)
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p * Dg)) :
    ∃ ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d), 0 < pw ((rfOf par dep hdep H).plaw x) ω ∧
      (∀ x0 ∈ Z, C.Act x0 → 1 + 16 * e - tw - 1 / q * ∑ y, W.gn g x0 y ≤
        ∑ y, C.Gt W g Z cf x0 y * C.exF (rfOf par dep hdep H) L ω y) ∧
      (∀ x0 ∈ Z, ¬ C.Act x0 → (C.actN x0).Nonempty → cf * (1 - 1 / (q * β)) - tw ≤
        ∑ y, C.Gt W g Z cf x0 y * C.exF (rfOf par dep hdep H) L ω y) ∧
      (∀ y0, C.Act y0 → ∑ x', C.Gt W g Z cf x' y0 * C.exF (rfOf par dep hdep H) L ω x' ≤
        1 - 16 * e + tw + 1 / q * ∑ x', W.gn g x' y0 +
          ∑ x' ∈ Z.filter (fun x => ¬ C.Act x), fixedRow (C.actN x') W.nomb cf y0) ∧
      (∀ k, |(rfOf par dep hdep H).test L (Nh k) (fun _ => 1) ω -
          ∑ v ∈ Nh k, pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ th) ∧
      |(rfOf par dep hdep H).test L Ng ag ω -
          ∑ v ∈ Ng, ag v * pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ tg := by
  have hsA : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y := fun x y h =>
    ⟨(Finset.mem_filter.mp (hgs x y h).1).2, (hgs x y h).2.1⟩
  have hAw0 : 0 < max (8 / d / β ^ 2) (cf / (Nmin * β)) := lt_max_of_lt_left (by positivity)
  obtain ⟨ω, hωp, hout, hin, hcnt, hglob⟩ := survivor_tests_gen W hq w' hw0 par dep hdep hpp hroot H hx L hm
    hrow hcol hI hch (C.Gt W g Z cf) hAw0 (Gt_nonneg W hg0 hβ0 hβ1 hsA hcf)
    (Gt_le W hg0 hgm hβ0 hβ1 hsA hcf hN0 hN) (Gt_supp W (fun x y h => (hgs x y h).2.2))
    Nh hnh hτh Ng ag hAg hAg0 hng htw hth htg hp0 hp4 hxg hT1 hT2 hT3 hDl hDg h1 h2
  refine ⟨ω, hωp, fun x0 hx0 ha => ?_, fun x0 hx0 ha hne => ?_, fun y0 hy0 => ?_, hcnt, hglob⟩
  · exact test_out_act W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hg0 hβ0 hβ1
      (fun x y h => ⟨(hgs x y h).1, (hgs x y h).2.1⟩) hrs ω hout hx0 ha
  · exact test_out_fix W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hβ0 hβ1 hcf ω hout hx0 ha hne
  · exact test_in W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hg0 hβ0 hβ1 hcf hsA hcs ω hin hy0

end ErasedChart

end X1362
