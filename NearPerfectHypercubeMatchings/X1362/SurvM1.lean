import X1362.SurvF0
import X1362.SZ3

/-!
# Survivor assembly, the forest stage

`X1362-proof.md` l. 3108–3128. From the sampled selected matching `J = selJ …`
(fixed arms included): select the reserve on the actual `J` (`reserve_stage`
with the tag sets `tagA`, the matched labels and the switchable guards as
functionals), take the receiver candidates in the given pools
(`cand_props`), and rearm and switch (`survivor_forest`). The output
(**`forest_stage`**) is the reserve with its properties and the final
selected matching `J''` with all forest properties, the changed-set
description, and the counts used by the switching budget.
-/

namespace X1362

open Finset

variable {d : ℕ}

open Classical in
/-- **The forest stage.** -/
theorem forest_stage {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M)
    (j : Fin (d + 1)) {Om : Finset (Cube d)} {β : ℝ} {pp : Lab d → ℝ}
    (W : (chartOf M hM j Om).PWit β pp) (w' : Lab d → Lab d → ℝ)
    (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
    (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
    (hws : ∀ a b, 0 < w' a b → 0 < W.p a b)
    (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) {arm : Lab d → Lab d}
    {q : ℕ} (hq : 0 < q) (hw0 : ∀ a b, 0 ≤ w' a b)
    (hroot : ∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
    {x : Lab d ⊕ Lab d → ℝ} {c : ℝ}
    (hx : (rfOf par dep hdep (chartOf M hM j Om).holeSet).Params x c)
    (hm : ∀ v, ((rfOf par dep hdep (chartOf M hM j Om).holeSet).par v).isSome →
      pPr ((rfOf par dep hdep (chartOf M hM j Om).holeSet).plaw x)
        (fun ω => (rfOf par dep hdep (chartOf M hM j Om).holeSet).sel L ω v = true) = X1362.ewt w' par v)
    (hrow : ∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊)
    (hcol : ∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊)
    (hppc : ∀ v, (chartOf M hM j Om).Act v → (chartOf M hM j Om).Cov v →
      (chartOf M hM j Om).Act ((chartOf M hM j Om).mate v) → pp ((chartOf M hM j Om).mate v) = pp v)
    (hω : 0 < pw ((rfOf par dep hdep (chartOf M hM j Om).holeSet).plaw x) ω)
    {m : ℕ} {θd : ℝ} {Sw : Finset (Lab d)} (hF : (chartOf M hM j ∅).FixedPart m θd Om arm Sw)
    (hbal : ((holes M).filter fun x => parity x = 0).card = ((holes M).filter fun x => parity x = 1).card)
    -- the reserve
    (Ob : Finset (Fin (d + 1))) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : 6 ≤ Ob.card)
    (hR : 0 < d + 1 - Ob.card) (kt : ℕ) {q₁ q₂ : ℝ}
    (hq1 : 2 * Real.exp (-(ρ ^ 2 * Ob.card / 2)) ≤ q₁)
    (hq2 : Real.exp (-((((Ob.card : ℝ) - 3) * ρ ^ 4 / 2) ^ 2) / (2 * Ob.card)) ≤ q₁)
    (hq3 : (((2 * (d + 1 + 1)).choose kt : ℕ) : ℝ) * ρ ^ kt ≤ q₂) (hq₁1 : 2 * q₁ < 1) (hq₂1 : 2 * q₂ < 1)
    (hsmall : 2 * q₁ * (((4 * Ob.card + 2 * (d + 1 + 1)) *
        (Ob.card + 3 * Ob.card ^ 3 + 4 * Ob.card ^ 4) : ℕ) : ℝ) +
      2 * q₂ * (((4 * Ob.card + 2 * (d + 1 + 1)) *
        (2 ^ (d + 1 - Ob.card) * ((d + 1 + 1) * (d + 1 + 1))) : ℕ) : ℝ) ≤ 1 / 2)
    -- the receiver pools
    (P : Cube (d + 1) → Finset (Cube (d + 1)))
    (hP : ∀ h ∈ holes M, ∀ c ∈ P h, (cubeGraph (d + 1)).Adj h c ∧ c ∉ holes M ∧
      ((labEquiv j) c).2 ∉ Om)
    {L0 : ℕ} (hL0 : ∀ h ∈ holes M, L0 ≤ ((P h).filter fun c =>
      ¬ ∃ u, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) L ω arm).Adj c u).card)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (hD0 : 0 < (d + 1 - Ob.card) + 2 * kt)
    (hCc : ℓ * ((d + 1 - Ob.card) + 2 * kt) ≤ L0 - ((d + 1 - Ob.card) + ⌊2 * ρ * Ob.card⌋₊))
    {ξ t : ℝ} (ht : 0 < t) (hξ : ((d + 1 : ℕ) : ℝ) / ℓ + t ≤ ξ * (d + 1 : ℕ))
    (hL : Real.exp 1 * Real.exp (-2 * t ^ 2 / (d + 1 : ℕ)) * (((d + 1) * ((d + 1 + 1) * (d + 1 + 1)) : ℕ) + 2) ≤ 1)
    -- the switching budget
    {B0 : ℝ}
    (hact : ((|∑ x ∈ aslab j Om false, (if x ∈ holes M then cs j x else
        if (rfOf par dep hdep (chartOf M hM j Om).holeSet).covered L ω (ErasedChart.cp (labEquiv j x))
        then 0 else cs j x)| : ℤ) : ℝ) ≤ B0)
    (hbud : B0 + 4 * (3 * 2 * ρ * (univ.filter fun u : Cube (d + 1) =>
        ∃ w, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) L ω arm).Adj u w).card) +
      3 * 2 * ρ * (3 * Sw.card) + 1 ≤ m) :
    ∃ F : Finset (Cube Ob.card),
      (∀ x, ρ * Ob.card / 2 ≤ ((flagD F x).card : ℝ) ∧ (flagD F x).card ≤ ⌊2 * ρ * Ob.card⌋₊) ∧
      (((univ.filter fun q : Cube Ob.card × Cube (d + 1 - Ob.card) => q.1 ∈ F).card : ℝ) ≤
        3 * 2 * ρ * 2 ^ (Ob.card + (d + 1 - Ob.card))) ∧
      (∀ b sc : ℕ, (b : ℝ) * 580 ≤ ρ ^ 6 * (Ob.card - Real.logb 2 (6 * sc / ρ)) →
        ∀ S ⊆ F, S.card ≤ sc → b * S.card ≤ bdryTo S (F \ S)) ∧
      (∀ v, ((tagA Ob (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) L ω arm) v).filter
        fun z => z ∈ F).card < kt) ∧
      ∃ r : Cube (d + 1) → Cube (d + 1),
        let J := selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) L ω arm
        let Rs := univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F
        (∀ y, (((SFR.retarg J (holes M) Rs).filter fun h => r h ∈ nbrS y).card : ℝ) < ξ * (d + 1 : ℕ)) ∧
        ∃ A ⊆ Sw,
          let J'' := swG (SFR.rearmG J (holes M) Rs r)
            (A.image (labEquiv j).symm) (armC j arm) (armC j ((chartOf M hM j ∅).oth arm))
          IsMatchingGraph J'' ∧ J'' ≤ cubeGraph (d + 1) ∧
          (∀ x y, J''.Adj x y → ¬ M.spanningCoe.Adj x y) ∧ (M.spanningCoe ⊔ J'').IsAcyclic ∧
          (∀ h ∈ holes M, ∃ u, J''.Adj h u) ∧
          (∀ v ∈ Rs, v ∉ holes M → ∀ u, ¬ J''.Adj v u) ∧
          (∀ s, ∑ x ∈ slabC j s, cs j x * exI M.spanningCoe J'' x = 0) ∧
          (SFR.retarg J (holes M) Rs).card ≤ 2 * (Rs.filter fun v => ∃ u, J.Adj v u).card ∧
          (∀ v, ((∃ y, J''.Adj v y) ↔ (∃ y, J.Adj v y)) ∨ v ∈ chg J Rs ∨
            (∃ h ∈ SFR.retarg J (holes M) Rs, r h = v) ∨
            ∃ u ∈ A, v = (labEquiv j).symm (arm u) ∨ v = (labEquiv j).symm ((chartOf M hM j ∅).oth arm u)) := by
  set F_ := rfOf par dep hdep (chartOf M hM j Om).holeSet
  set J := selJ hM j Om F_ L ω arm
  set e := labEquiv j
  obtain ⟨hJ, hJG, hMJ, hacyc, hHM, hsat, -⟩ := ErasedChart.selJ_props hM j Om W w' par dep hdep hpp hws (chartOf M hM j Om).holeSet L ω arm
    hF.arm_mem hF.arm_inj hq hw0 hroot hx hm hrow hcol hppc hω
  -- the reserve
  set G3 := Sw.image e.symm
  set a1 := armC j arm
  set a2 := armC j ((chartOf M hM j ∅).oth arm)
  obtain ⟨F, hdeg, hmass, hexp, htag, hmatF, hguard, -⟩ := reserve_stage Ob J G3 a1 a2 hρ0 hρ1 hD
    (2 * (d + 1 + 1)) (2 ^ (d + 1 - Ob.card) * ((d + 1 + 1) * (d + 1 + 1))) kt
    (fun v => card_tagA_le Ob hJ v) (fun z => card_tagA_mult_le Ob hJG z) hq1 hq2 hq3 hq₁1 hq₂1 hsmall
    (univ : Finset (Fin (d + 1 - Ob.card))) (by rw [card_univ, Fintype.card_fin]; exact hR)
  set Rs := univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F
  have hsF : ∀ x, (flagD F x).card ≤ ⌊2 * ρ * Ob.card⌋₊ := fun x => (hdeg x).2
  -- the candidates
  obtain ⟨hcand, hcard, hmult, hΓ⟩ := cand_props Ob hJ hJG (holes M) F hsF htag P
    (fun h hh c hc => ⟨(hP h hh c hc).1, (hP h hh c hc).2.1⟩) hL0
  -- the spoiled guards
  set Sp := Sw.filter fun u => (splitO Ob (e.symm u)).1 ∈ F ∨ (splitO Ob (a1 (e.symm u))).1 ∈ F ∨
    (splitO Ob (a2 (e.symm u))).1 ∈ F
  have hSp : ∀ u ∈ Sw, u ∉ Sp → e.symm u ∉ Rs ∧ e.symm (arm u) ∉ Rs ∧
      e.symm ((chartOf M hM j ∅).oth arm u) ∉ Rs ∧
      ∀ h ∈ SFR.retarg J (holes M) Rs, e.symm ((chartOf M hM j ∅).oth arm u) ∉ candS Ob J F P h := by
    intro u hu hnu
    simp only [Sp, Finset.mem_filter, not_and, not_or] at hnu
    obtain ⟨h1, h2, h3⟩ := hnu hu
    have ea1 : a1 (e.symm u) = e.symm (arm u) := by simp [a1, armC, e]
    have ea2 : a2 (e.symm u) = e.symm ((chartOf M hM j ∅).oth arm u) := by simp [a2, armC, e]
    refine ⟨fun h => h1 (Finset.mem_filter.mp h).2, fun h => h2 (by rw [ea1]; exact (Finset.mem_filter.mp h).2),
      fun h => h3 (by rw [ea2]; exact (Finset.mem_filter.mp h).2), fun h hh hc => ?_⟩
    -- an other arm is an inactive label, but candidates are active
    have hcP := (Finset.mem_filter.mp hc).1
    have hhol := (SFR.mem_retarg.mp hh).1
    have hact := (hP h hhol _ hcP).2.2
    have hoth : ((chartOf M hM j ∅).oth arm u).2 ∈ Om := by
      rcases ErasedChart.oth_cases (C := chartOf M hM j ∅) u with h' | h'
      · rw [h']; exact (hF.sw_mem u hu).1
      · rw [h']; exact (hF.sw_mem u hu).2
    apply hact; simpa [e] using hoth
  -- the budget
  have hSpc : (Sp.card : ℝ) ≤ 3 * 2 * ρ * (3 * Sw.card) := by
    have hinj : Sp.card = (G3.filter fun u => (splitO Ob u).1 ∈ F ∨ (splitO Ob (a1 u)).1 ∈ F ∨
        (splitO Ob (a2 u)).1 ∈ F).card := by
      rw [show G3.filter (fun u => (splitO Ob u).1 ∈ F ∨ (splitO Ob (a1 u)).1 ∈ F ∨ (splitO Ob (a2 u)).1 ∈ F) =
        Sp.image e.symm from by
          ext v; simp only [G3, Sp, Finset.mem_filter, mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hP'⟩; exact ⟨u, ⟨hu, hP'⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hP'⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, hP'⟩]
      rw [card_image_of_injective _ e.symm.injective]
    have hG3 : G3.card = Sw.card := card_image_of_injective _ e.symm.injective
    rw [hinj]; rw [hG3] at hguard; exact hguard
  have hRm : ((Rs.filter fun v => ∃ u, J.Adj v u).card : ℝ) ≤ 3 * 2 * ρ * (univ.filter fun u => ∃ w, J.Adj u w).card := by
    have : (Rs.filter fun v => ∃ u, J.Adj v u) = (univ.filter fun u : Cube (d + 1) => ∃ w, J.Adj u w).filter
        fun u => (splitO Ob u).1 ∈ F := by
      ext v; simp [Rs, and_comm]
    rw [this]; exact hmatF
  have hchgc := card_chg_le hJ Rs
  have hretc := card_retarg_le hJ (holes M) Rs hsat
  have hbud' : |∑ x ∈ aslab j Om false, (if x ∈ holes M then cs j x else
        if F_.covered L ω (ErasedChart.cp (labEquiv j x)) then 0 else cs j x)| +
      ((((chg J Rs).filter fun x => x j = false).card + (SFR.retarg J (holes M) Rs).card : ℕ) : ℤ) +
      (Sp.card : ℤ) ≤ (m : ℤ) := by
    have h1 : (((chg J Rs).filter fun x => x j = false).card : ℝ) ≤ 2 * (Rs.filter fun v => ∃ u, J.Adj v u).card := by
      have := (card_filter_le (chg J Rs) (fun x => x j = false)).trans hchgc
      exact_mod_cast this
    have h2 : ((SFR.retarg J (holes M) Rs).card : ℝ) ≤ 2 * (Rs.filter fun v => ∃ u, J.Adj v u).card := by
      exact_mod_cast hretc
    have key : ((|∑ x ∈ aslab j Om false, (if x ∈ holes M then cs j x else
        if F_.covered L ω (ErasedChart.cp (labEquiv j x)) then 0 else cs j x)| : ℤ) : ℝ) +
        ((((chg J Rs).filter fun x => x j = false).card + (SFR.retarg J (holes M) Rs).card : ℕ) : ℝ) +
        (Sp.card : ℝ) < (m : ℝ) + 1 := by
      have hc : ((((chg J Rs).filter fun x => x j = false).card + (SFR.retarg J (holes M) Rs).card : ℕ) : ℝ) =
          (((chg J Rs).filter fun x => x j = false).card : ℝ) + ((SFR.retarg J (holes M) Rs).card : ℝ) :=
        Nat.cast_add _ _
      rw [hc]
      linarith [hact, h1, h2, hRm, hSpc, hbud]
    have key' : ((|∑ x ∈ aslab j Om false, (if x ∈ holes M then cs j x else
        if F_.covered L ω (ErasedChart.cp (labEquiv j x)) then 0 else cs j x)| +
        ((((chg J Rs).filter fun x => x j = false).card + (SFR.retarg J (holes M) Rs).card : ℕ) : ℤ) +
        (Sp.card : ℤ) : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by
      push_cast; push_cast at key; linarith
    have := Int.cast_lt.mp key'
    omega
  obtain ⟨r, hrC, hload, A, hA, hJ''m, hJ''G, hJ''M, hJ''a, hJ''s, hJ''R, -, hJ''b, hJ''c⟩ :=
    survivor_forest hM j W w' par dep hdep hpp hws (chartOf M hM j Om).holeSet L ω hq hw0 hroot hx hm hrow hcol hppc hω hF
      hbal Rs (candS Ob J F P) (fun h hh c hc => hcand h (SFR.mem_retarg.mp hh).1 c hc) ℓ
      ((d + 1 - Ob.card) + 2 * kt) hℓ hD0
      (fun h hh => le_trans hCc (hcard h (SFR.mem_retarg.mp hh).1)) hmult nbrS (d + 1) (by omega)
      card_nbrS ((d + 1 + 1) * (d + 1 + 1))
      (fun h hh => le_trans (by exact le_of_eq rfl) (hΓ h (SFR.mem_retarg.mp hh).1)) ht hξ hL Sp hSp hbud'
  refine ⟨F, hdeg, hmass, hexp, htag, r, hload, A, hA.trans sdiff_subset, hJ''m, hJ''G, hJ''M, hJ''a, hJ''s,
    hJ''R, hJ''b, hretc, hJ''c⟩

end X1362
