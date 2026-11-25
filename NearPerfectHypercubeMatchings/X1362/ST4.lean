import X1362.ST3

/-!
# Sampler tests, IV: the survivor tests for the nominal assignment

`X1362-proof.md` l. 3068–3112. The assignment `g` of `survivor_tests` is
taken from `nominal_assign` (per-arc capacity `8/d`, row sums
`(1+16e) b_x` on `Z`, column sums `≤ (1-16e) b_y`), and the forest
conditions are read off the sampler `Target` with degree bound `q + 1`
(as produced by `pwit_forest`): independence of the mandatory set and at
most `q` children per vertex (**`survivor_tests_nominal`**).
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

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 400000 in
include hq hw0 hpp hroot hx hm hrow hcol in
/-- **The survivor tests for the nominal assignment.** -/
theorem survivor_tests_nominal {pT : Lab d ⊕ Lab d → ℝ} {bT psT : ℝ}
    (hT : (rfOf par dep hdep H).Target pT bT psT (q + 1))
    (hd : 0 < d) {e δ ξ : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 32) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 ≤ ξ) (hξδ : ξ ≤ δ / 8)
    (heβ : 2560 * e ≤ β * δ) (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ ξ * d)
    (s : Bool) (p0 : ZMod 2) (Z : Finset (Lab d)) (hZ : ∀ x ∈ Z, C.Act x ∧ x.1 = s ∧ lpar x = p0)
    (hlog : logb 2 (3 * Z.card) ≤ d - δ * d / 2)
    {K : Type} [Fintype K] [DecidableEq K] (Nh : K → Finset (Lab d ⊕ Lab d)) {nh τh : ℕ}
    (hnh : ∀ k, (Nh k).card ≤ nh) (hτh : ∀ v, (univ.filter fun k => v ∈ Nh k).card ≤ τh)
    (Ng : Finset (Lab d ⊕ Lab d)) (ag : Lab d ⊕ Lab d → ℝ) {Ag : ℝ} (hAg : ∀ v, |ag v| ≤ Ag)
    (hAg0 : 0 < Ag) {ng : ℕ} (hng : Ng.card ≤ ng)
    {tw th tg : ℝ} (htw : 0 < tw) (hth : 0 < th) (htg : 0 < tg)
    {p pg xg : ℝ} {Dl Dg : ℕ} (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (hxg : 0 ≤ xg)
    (hT1 : 2 * exp (-2 * tw ^ 2 / (((8 : ℝ) / d / β ^ 2) ^ 2 * (8 * L + 8) ^ 2 * ((d : ℝ) * (4 * L + 4)))) ≤ p)
    (hT2 : 2 * exp (-2 * th ^ 2 / ((8 * L + 8) ^ 2 * ((nh : ℝ) * (4 * L + 4)))) ≤ p)
    (hT3 : 2 * exp (-2 * tg ^ 2 / (Ag ^ 2 * (8 * L + 8) ^ 2 * ((ng : ℝ) * (4 * L + 4)))) ≤ pg)
    (hDl : max d nh * (4 * L + 4) * ((q + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dl)
    (hDg : ng * (4 * L + 4) * ((q + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dg)
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p * Dg)) :
    ∃ g : Lab d → Lab d → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ (8 : ℝ) / d) ∧
      (∀ x y, g x y ≠ 0 → x ∈ Z ∧ C.Act y ∧ ∃ i, y = flipL (some i) x) ∧
      (∀ x ∈ Z, ∑ y, g x y = (1 + 16 * e) * W.nomb x) ∧
      (∀ y, ∑ x, g x y ≤ (1 - 16 * e) * W.nomb y) ∧
    ∃ ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d), 0 < pw ((rfOf par dep hdep H).plaw x) ω ∧
      (∀ x0, |∑ y, W.gn g x0 y * C.exF (rfOf par dep hdep H) L ω y -
          ∑ y, W.gn g x0 y * C.mexF (rfOf par dep hdep H) x L y| ≤ tw) ∧
      (∀ y0, |∑ x', W.gn g x' y0 * C.exF (rfOf par dep hdep H) L ω x' -
          ∑ x', W.gn g x' y0 * C.mexF (rfOf par dep hdep H) x L x'| ≤ tw) ∧
      (∀ x0 ∈ Z, |∑ y, W.gn g x0 y * C.exF (rfOf par dep hdep H) L ω y - (1 + 16 * e)| ≤
          tw + 1 / q * ∑ y, W.gn g x0 y) ∧
      (∀ y0, C.Act y0 → ∑ x', W.gn g x' y0 * C.exF (rfOf par dep hdep H) L ω x' ≤
          1 - 16 * e + tw + 1 / q * ∑ x', W.gn g x' y0) ∧
      (∀ k, |(rfOf par dep hdep H).test L (Nh k) (fun _ => 1) ω -
          ∑ v ∈ Nh k, pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ th) ∧
      |(rfOf par dep hdep H).test L Ng ag ω -
          ∑ v ∈ Ng, ag v * pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ tg := by
  obtain ⟨g, hg0, hgm, hsupp, hrs, hcs⟩ := nominal_assign W hd he he1 hβ0.le hβ1 hδ hδ1 hξ hξδ heβ hρ s p0 Z hZ hlog
  have hch : ∀ u, ((rfOf par dep hdep H).ch u).card ≤ q := fun u => by have := hT.degq u; omega
  have hI : (rfOf par dep hdep H).Indep := hT.indep
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨g, hg0, hgm, hsupp, hrs, hcs, ?_⟩
  exact survivor_tests W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hI hch hg0
    (by positivity) hgm hβ0 hβ1 (fun x hx => (hZ x hx).1) hsupp hrs hcs Nh hnh hτh Ng ag hAg hAg0 hng
    htw hth htg hp0 hp4 hxg hT1 hT2 hT3 hDl hDg h1 h2

end ErasedChart

end X1362
