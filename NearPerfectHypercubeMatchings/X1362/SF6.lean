import X1362.SF5

/-!
# Survivor forest, part 6: the survivor forest from the sampled outcome

`X1362-proof.md` l. 3077–3128. **`survivor_forest`**: `survivor_forest_of`
for the selected matching `J = selJ` (sampled edges plus fixed arms) at an
outcome `ω` of positive weight of the forest sampler. The six
`rearm_reserve` hypotheses on `J` come from `selJ_props`, the fixed-arm
structure from `selJ_fix`, and the active signed exposure of slab `false`
is written through the forest coverage (`act_eq` with the seventh conjunct of
`selJ_props`): a hole counts `cs`, an active covered label counts `cs` iff
its copy is not covered in the forest. This sampled quantity is to be bounded
by the caller (`phase_mean` and the global test of `survivor_tests`).
-/

set_option linter.unusedSectionVars false

namespace X1362

open Finset SimpleGraph ErasedChart

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The actual survivor forest after the reserve** (`X1362-proof.md` l. 3108–3128). -/
theorem survivor_forest {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M)
    (j : Fin (d + 1)) {Om : Finset (Cube d)} {β : ℝ} {pp : Lab d → ℝ}
    (W : (chartOf M hM j Om).PWit β pp) (w' : Lab d → Lab d → ℝ)
    (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
    (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
    (hws : ∀ a b, 0 < w' a b → 0 < W.p a b) (H : Finset (Lab d ⊕ Lab d))
    (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) {arm : Lab d → Lab d}
    {q : ℕ} (hq : 0 < q) (hw0 : ∀ a b, 0 ≤ w' a b)
    (hroot : ∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
    {x : Lab d ⊕ Lab d → ℝ} {c : ℝ} (hx : (rfOf par dep hdep H).Params x c)
    (hm : ∀ v, ((rfOf par dep hdep H).par v).isSome →
      pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).sel L ω v = true) = X1362.ewt w' par v)
    (hrow : ∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊)
    (hcol : ∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊)
    (hppc : ∀ v, (chartOf M hM j Om).Act v → (chartOf M hM j Om).Cov v →
      (chartOf M hM j Om).Act ((chartOf M hM j Om).mate v) → pp ((chartOf M hM j Om).mate v) = pp v)
    (hω : 0 < pw ((rfOf par dep hdep H).plaw x) ω)
    {m : ℕ} {θd : ℝ} {Sw : Finset (Lab d)} (hF : (chartOf M hM j ∅).FixedPart m θd Om arm Sw)
    (hbal : ((holes M).filter fun x => parity x = 0).card = ((holes M).filter fun x => parity x = 1).card)
    (Rs : Finset (Cube (d + 1))) (Cand : Cube (d + 1) → Finset (Cube (d + 1)))
    (hcand : ∀ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs, ∀ c ∈ Cand h,
      (cubeGraph (d + 1)).Adj h c ∧ c ∉ holes M ∧
        (∀ u, ¬ (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj c u) ∧ c ∉ Rs)
    (ℓ D : ℕ) (hℓ : 0 < ℓ) (hD0 : 0 < D)
    (hCc : ∀ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs,
      ℓ * D ≤ (Cand h).card)
    (hCd : ∀ c, ((SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs).filter
      fun h => c ∈ Cand h).card ≤ D)
    (Tn : Cube (d + 1) → Finset (Cube (d + 1))) (n1 : ℕ) (hn1 : 0 < n1)
    (hTn : ∀ y, (Tn y).card ≤ n1) (Γr : ℕ)
    (hΓr : ∀ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs,
      (univ.filter fun y => ∃ c ∈ Cand h, c ∈ Tn y).card ≤ Γr)
    {ξ t : ℝ} (ht : 0 < t) (hξ : (n1 : ℝ) / ℓ + t ≤ ξ * n1)
    (hL : Real.exp 1 * Real.exp (-2 * t ^ 2 / n1) * ((n1 * Γr : ℕ) + 2) ≤ 1)
    (Sp : Finset (Lab d))
    (hSp : ∀ u ∈ Sw, u ∉ Sp → (labEquiv j).symm u ∉ Rs ∧ (labEquiv j).symm (arm u) ∉ Rs ∧
      (labEquiv j).symm ((chartOf M hM j ∅).oth arm u) ∉ Rs ∧
      ∀ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs,
        (labEquiv j).symm ((chartOf M hM j ∅).oth arm u) ∉ Cand h)
    (hbud : |∑ x ∈ aslab j Om false, (if x ∈ holes M then cs j x else
        if (rfOf par dep hdep H).covered L ω (cp (labEquiv j x)) then 0 else cs j x)| +
      ((((chg (selJ hM j Om (rfOf par dep hdep H) L ω arm) Rs).filter fun x => x j = false).card +
        (SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs).card : ℕ) : ℤ) +
      (Sp.card : ℤ) ≤ (m : ℤ)) :
    ∃ r : Cube (d + 1) → Cube (d + 1),
      (∀ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs, r h ∈ Cand h) ∧
      (∀ y, (((SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs).filter
        fun h => r h ∈ Tn y).card : ℝ) < ξ * n1) ∧
      ∃ A ⊆ Sw \ Sp,
        let J'' := swG (SFR.rearmG (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs r)
          (A.image (labEquiv j).symm) (armC j arm) (armC j ((chartOf M hM j ∅).oth arm))
        IsMatchingGraph J'' ∧ J'' ≤ cubeGraph (d + 1) ∧
        (∀ x y, J''.Adj x y → ¬ M.spanningCoe.Adj x y) ∧ (M.spanningCoe ⊔ J'').IsAcyclic ∧
        (∀ h ∈ holes M, ∃ u, J''.Adj h u) ∧
        (∀ v ∈ Rs, v ∉ holes M → ∀ u, ¬ J''.Adj v u) ∧
        (∀ h ∈ holes M, h ∈ Rs → J''.Adj h (r h) ∧ r h ∉ Rs) ∧
        (∀ s, ∑ x ∈ slabC j s, cs j x * exI M.spanningCoe J'' x = 0) ∧
        (∀ v, ((∃ y, J''.Adj v y) ↔ (∃ y, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj v y)) ∨
          v ∈ chg (selJ hM j Om (rfOf par dep hdep H) L ω arm) Rs ∨
          (∃ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) Rs, r h = v) ∨
          ∃ u ∈ A, v = (labEquiv j).symm (arm u) ∨
            v = (labEquiv j).symm ((chartOf M hM j ∅).oth arm u)) := by
  obtain ⟨hJ, hJG, hMJ, hacyc, -, hsat, hcv⟩ :=
    selJ_props hM j Om W w' par dep hdep hpp hws H L ω arm hF.arm_mem hF.arm_inj hq hw0 hroot hx hm
      hrow hcol hppc hω
  have hfix := selJ_fix hM j Om arm W w' par dep hdep hpp hws H L ω
    (fun u hu => ⟨(hF.arm_mem u hu).2.1, (hF.arm_mem u hu).2.2⟩)
  have hact := act_eq hM j Om (selJ hM j Om (rfOf par dep hdep H) L ω arm) hsat
    (fun x => (rfOf par dep hdep H).covered L ω (cp (labEquiv j x))) hcv false
  rw [← hact] at hbud
  exact survivor_forest_of hM j hF hbal _ hJ hJG hMJ hacyc hsat hfix Rs Cand hcand ℓ D hℓ hD0 hCc hCd
    Tn n1 hn1 hTn Γr hΓr ht hξ hL Sp hSp hbud

end X1362
