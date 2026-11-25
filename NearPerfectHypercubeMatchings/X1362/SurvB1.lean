import X1362.SurvA5
import X1362.WitStage
import X1362.SB2
import X1362.L12Cal

/-!
# Survivor assembly, stage P1: witness, rounded forest, calibrated sampler

`X1362-proof.md` l. 2886–2916, 3005–3030, 2545–2633. From a maximal matching:
the erased witness with its mass bound (`witness_stage`), its rounded
concentrated layer as a sampler forest with slab groups (`pwit_forest`), and
the exact calibration of the sampler (`calibrate`) (**`presample`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

open Classical in
/-- **The witness, the forest and the calibrated sampler.** -/
theorem presample (hBC : BrouwerConvex) (hd : 1 ≤ d) {M : (cubeGraph (d + 1)).Subgraph}
    (hM : IsMaximalMatching M) (j : Fin (d + 1)) (k : ℕ) (hk : 0 < k)
    (hk0 : ((holes M).filter fun x => parity x = 0).card = k)
    (hk1 : ((holes M).filter fun x => parity x = 1).card = k)
    {lam ξ β D : ℝ} (hlam : 0 < lam) (hlam1 : 200 * lam ≤ 1) (hlξ : 384 * lam ≤ ξ) (hξ1 : ξ ≤ 1)
    (hξd : 36 ≤ ξ * d) (hexp : 18 * d * exp (-(ξ ^ 2 * d / 54)) ≤ 1) (hlk : 1 ≤ lam * k)
    (hpad : 40 * ⌈lam * k⌉₊ * (9 * d ^ 2 + 1) + 2 * k + 10 * ⌈lam * k⌉₊ ≤ 2 ^ (d - 1))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθs : 3 * ξ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hRA : 2000 * d * ErasedChart.R0 d + 200 * d ≤ D ^ 2) (hRB : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (hlog : logb 2 (64 * d * k) ≤ d - D / 2)
    (q : ℕ) (hq : 0 < q) (hqβ : 2 ≤ β * q) {η : ℝ} (hη : 0 ≤ η) (hηp : η ≤ 1 / q / 2)
    (hηb : η ≤ β / 2 / (4 * (q + 1))) {L : ℕ} (hL : (1 - β / 2 / 2) ^ L ≤ η) :
    ∃ (Om : Finset (Cube d)) (arm : Lab d → Lab d) (Sw : Finset (Lab d)),
      (chartOf M hM j ∅).FixedPart ⌈lam * k⌉₊ (3 * ξ * d) Om arm Sw ∧
      (Om.card : ℝ) ≤ 100 * lam * k ∧ lam * k ≤ ⌈lam * k⌉₊ ∧
      ∃ ka : ℕ, (k : ℝ) / 2 ≤ ka ∧ ka ≤ k ∧
        (univ.filter fun v => (chartOf M hM j Om).Hole v ∧ lpar v = 0).card = ka ∧
        (univ.filter fun v => (chartOf M hM j Om).Hole v ∧ lpar v = 1).card = ka ∧
        ∃ pp : Lab d → ℝ, (∀ v, (chartOf M hM j Om).Act v → (chartOf M hM j Om).Cov v →
            (chartOf M hM j Om).Act ((chartOf M hM j Om).mate v) →
            pp ((chartOf M hM j Om).mate v) = pp v) ∧
        ∃ W : (chartOf M hM j Om).PWit β pp,
          ∑ x, ∑ y, ErasedChart.optP W x y ≤
            8 * (2 * (d * (3 * ka + 7 * Om.card)) / D) + 2 * ErasedChart.K1 (C := chartOf M hM j Om) ∧
          ∃ (w' : Lab d → Lab d → ℝ) (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d))
            (dep : Lab d ⊕ Lab d → ℕ) (hdep : ∀ v u, par v = some u → dep u < dep v),
            (∀ a b, ∃ k : ℕ, (q : ℝ) * w' a b = k) ∧ (∀ a b, 0 ≤ w' a b) ∧
            (∀ a b, 0 < w' a b → 0 < W.p a b) ∧
            (∀ g : Bool, (⌊(q : ℝ) * ∑ a ∈ univ.filter (fun a : Lab d => a.1 = g), ∑ b, W.p a b⌋₊ : ℝ) ≤
                q * ∑ a ∈ univ.filter (fun a : Lab d => a.1 = g), ∑ b, w' a b ∧
              (q : ℝ) * ∑ a ∈ univ.filter (fun a : Lab d => a.1 = g), ∑ b, w' a b ≤
                ⌈(q : ℝ) * ∑ a ∈ univ.filter (fun a : Lab d => a.1 = g), ∑ b, W.p a b⌉₊) ∧
            (∀ g : Bool, (⌊(q : ℝ) * ∑ b ∈ univ.filter (fun b : Lab d => b.1 = g), ∑ a, W.p a b⌋₊ : ℝ) ≤
                q * ∑ b ∈ univ.filter (fun b : Lab d => b.1 = g), ∑ a, w' a b ∧
              (q : ℝ) * ∑ b ∈ univ.filter (fun b : Lab d => b.1 = g), ∑ a, w' a b ≤
                ⌈(q : ℝ) * ∑ b ∈ univ.filter (fun b : Lab d => b.1 = g), ∑ a, W.p a b⌉₊) ∧
            ((q : ℝ) * ∑ a, ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ a, ∑ b, W.p a b⌉₊) ∧
            (∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
              (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊) ∧
            (∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
              (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊) ∧
            (∀ v u, par v = some u → 0 < pairW w' v u) ∧
            (∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a)) ∧
            (rfOf par dep hdep (chartOf M hM j Om).holeSet).Target (X1362.ewt w' par) (β / 2) (1 / q) (q + 1) ∧
            (rfOf par dep hdep (chartOf M hM j Om).holeSet).Indep ∧
            ∃ x : Lab d ⊕ Lab d → ℝ,
              (rfOf par dep hdep (chartOf M hM j Om).holeSet).Params x (1 - β / 2 / 2) ∧
              ∀ v, ((rfOf par dep hdep (chartOf M hM j Om).holeSet).par v).isSome →
                pPr ((rfOf par dep hdep (chartOf M hM j Om).holeSet).plaw x)
                  (fun ω => (rfOf par dep hdep (chartOf M hM j Om).holeSet).sel (L + 1) ω v = true) =
                  X1362.ewt w' par v := by
  obtain ⟨Om, arm, Sw, hF, hOm, hlk', ka, hk2, hkak, hka0, hka1, hθl, pp, hpp, W, hmass⟩ :=
    witness_stage (brouwer_cube hBC) hd hM j k hk hk0 hk1 hlam hlam1 hlξ hξ1 hξd hexp hlk hpad hβ0 hβ1
      hD0 hDd hθs hβs hRA hRB hlog
  obtain ⟨w', par, dep, hdep, hgrid, hw0, hws, hgA, hgB, htot, hrow, hcol, hppos, hroot, hT, hI⟩ :=
    ErasedChart.pwit_forest W hβ0 hβ1 q hq hqβ (fun a : Lab d => a.1)
  obtain ⟨x, hx, hm⟩ := RForest.calibrate hBC hT hη hηp (by push_cast; exact hηb) hL
  exact ⟨Om, arm, Sw, hF, hOm, hlk', ka, hk2, hkak, hka0, hka1, pp, hpp, W, hmass, w', par, dep, hdep,
    hgrid, hw0, hws, hgA, hgB, htot, hrow, hcol, hppos, hroot, hT, hI, x, hx, hm⟩

end X1362
