import X1362.SF4

/-!
# Survivor forest, part 5: the actual survivor forest after the reserve

`X1362-proof.md` l. 3108–3128. Start from the selected matching `J` (fixed
arms plus sampled edges, `selJ_props`), the fixed part `(Om, arm, Sw, m)`
(`FixedPart`), and a reserve `Rs` with the hypotheses of `rearm_reserve`.

1. Rearm on the reserve (`SFR.rearm_reserve`, the copy of `FR7`'s
   `rearm_reserve` in `SF1`): `J' = rearmG J holes Rs r`.
2. The signed exposure of slab `false` of `J` is its active part (the fixed
   part is `imb Om arm false = 0`, `fix_eq_imb`, `bal0`); rearming moves it by
   at most the number of changed labels of the slab, which lie among the
   reserve labels, their `J` mates (`chg J Rs`) and the receivers.
3. Switch intact guards (`Sw \ Sp`, `switch_balance`, `sw_eff`) to cancel
   slab `false` exactly (`sum_exI_swC`); slab `true` follows
   (`slab_balance_compl`).

**Extra hypothesis (`hSp`).** The manuscript's accounting "a reserve hit can
spoil at most two controls per group" (l. 2955) and "the guard switches do
not touch the reserve or the new receivers" (l. 3120) is made explicit: every
guard `u ∈ Sw \ Sp` has its hole, its current arm and its other arm outside
the reserve, and its other arm is not a receiver candidate of any
retargeted hole. The caller bounds `|Sp|`.

**`survivor_forest_of`** is the statement for an abstract `J` with the six
`rearm_reserve` hypotheses and the fixed-arm structure (`hfix`);
**`survivor_forest`** instantiates it with `selJ` at a sampled outcome of
positive weight (`selJ_props`, `selJ_fix`), with the active signed exposure
written through the forest coverage (`act_eq`).
-/

set_option linter.unusedSectionVars false

namespace X1362

open Finset SimpleGraph

open Classical in
/-- The ends of the removed edges: the `J`-matched reserve labels and the `J` mates of
reserve labels (an unmatched reserve label keeps its exposure). -/
noncomputable def chg {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) (Rs : Finset V) :
    Finset V :=
  univ.filter fun v => (v ∈ Rs ∧ ∃ u, J.Adj v u) ∨ ∃ u ∈ Rs, J.Adj v u

lemma mem_chg {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} {Rs : Finset V} {v : V} :
    v ∈ chg J Rs ↔ (v ∈ Rs ∧ ∃ u, J.Adj v u) ∨ ∃ u ∈ Rs, J.Adj v u := by
  classical
  unfold chg
  simp

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The actual survivor forest** for an abstract selected matching `J`. -/
theorem survivor_forest_of {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M)
    (j : Fin (d + 1)) {m : ℕ} {θd : ℝ} {Om : Finset (Cube d)} {arm : Lab d → Lab d}
    {Sw : Finset (Lab d)} (hF : (chartOf M hM j ∅).FixedPart m θd Om arm Sw)
    (hbal : ((holes M).filter fun x => parity x = 0).card = ((holes M).filter fun x => parity x = 1).card)
    (J : SimpleGraph (Cube (d + 1)))
    (hJ : IsMatchingGraph J) (hJG : J ≤ cubeGraph (d + 1))
    (hMJ : ∀ x y, J.Adj x y → ¬ M.spanningCoe.Adj x y)
    (hacyc : (M.spanningCoe ⊔ J).IsAcyclic) (hsat : ∀ h ∈ holes M, ∃ u, J.Adj h u)
    (hfix : ∀ x y, (labEquiv j x).2 ∈ Om → (J.Adj x y ↔
      (labEquiv j x ∈ (chartOf M hM j ∅).fixedH Om ∧ labEquiv j y = arm (labEquiv j x)) ∨
      (labEquiv j y ∈ (chartOf M hM j ∅).fixedH Om ∧ labEquiv j x = arm (labEquiv j y))))
    (Rs : Finset (Cube (d + 1))) (Cand : Cube (d + 1) → Finset (Cube (d + 1)))
    (hcand : ∀ h ∈ SFR.retarg J (holes M) Rs, ∀ c ∈ Cand h,
      (cubeGraph (d + 1)).Adj h c ∧ c ∉ holes M ∧ (∀ u, ¬ J.Adj c u) ∧ c ∉ Rs)
    (ℓ D : ℕ) (hℓ : 0 < ℓ) (hD0 : 0 < D)
    (hCc : ∀ h ∈ SFR.retarg J (holes M) Rs, ℓ * D ≤ (Cand h).card)
    (hCd : ∀ c, ((SFR.retarg J (holes M) Rs).filter fun h => c ∈ Cand h).card ≤ D)
    (Tn : Cube (d + 1) → Finset (Cube (d + 1))) (n1 : ℕ) (hn1 : 0 < n1)
    (hTn : ∀ y, (Tn y).card ≤ n1) (Γr : ℕ)
    (hΓr : ∀ h ∈ SFR.retarg J (holes M) Rs, (univ.filter fun y => ∃ c ∈ Cand h, c ∈ Tn y).card ≤ Γr)
    {ξ t : ℝ} (ht : 0 < t) (hξ : (n1 : ℝ) / ℓ + t ≤ ξ * n1)
    (hL : Real.exp 1 * Real.exp (-2 * t ^ 2 / n1) * ((n1 * Γr : ℕ) + 2) ≤ 1)
    (Sp : Finset (Lab d))
    (hSp : ∀ u ∈ Sw, u ∉ Sp → (labEquiv j).symm u ∉ Rs ∧ (labEquiv j).symm (arm u) ∉ Rs ∧
      (labEquiv j).symm ((chartOf M hM j ∅).oth arm u) ∉ Rs ∧
      ∀ h ∈ SFR.retarg J (holes M) Rs, (labEquiv j).symm ((chartOf M hM j ∅).oth arm u) ∉ Cand h)
    (hbud : |∑ x ∈ aslab j Om false, cs j x * exI M.spanningCoe J x| +
      ((((chg J Rs).filter fun x => x j = false).card + (SFR.retarg J (holes M) Rs).card : ℕ) : ℤ) +
      (Sp.card : ℤ) ≤ (m : ℤ)) :
    ∃ r : Cube (d + 1) → Cube (d + 1),
      (∀ h ∈ SFR.retarg J (holes M) Rs, r h ∈ Cand h) ∧
      (∀ y, (((SFR.retarg J (holes M) Rs).filter fun h => r h ∈ Tn y).card : ℝ) < ξ * n1) ∧
      ∃ A ⊆ Sw \ Sp,
        let J'' := swG (SFR.rearmG J (holes M) Rs r) (A.image (labEquiv j).symm) (armC j arm)
          (armC j ((chartOf M hM j ∅).oth arm))
        IsMatchingGraph J'' ∧ J'' ≤ cubeGraph (d + 1) ∧
        (∀ x y, J''.Adj x y → ¬ M.spanningCoe.Adj x y) ∧ (M.spanningCoe ⊔ J'').IsAcyclic ∧
        (∀ h ∈ holes M, ∃ u, J''.Adj h u) ∧
        (∀ v ∈ Rs, v ∉ holes M → ∀ u, ¬ J''.Adj v u) ∧
        (∀ h ∈ holes M, h ∈ Rs → J''.Adj h (r h) ∧ r h ∉ Rs) ∧
        (∀ s, ∑ x ∈ slabC j s, cs j x * exI M.spanningCoe J'' x = 0) ∧
        (∀ v, ((∃ y, J''.Adj v y) ↔ (∃ y, J.Adj v y)) ∨ v ∈ chg J Rs ∨
          (∃ h ∈ SFR.retarg J (holes M) Rs, r h = v) ∨
          ∃ u ∈ A, v = (labEquiv j).symm (arm u) ∨
            v = (labEquiv j).symm ((chartOf M hM j ∅).oth arm u)) := by
  set C := chartOf M hM j ∅ with hC
  set e := labEquiv j with he
  set Rt := SFR.retarg J (holes M) Rs with hRt
  have hHM : ∀ h ∈ holes M, ∀ u, ¬ M.spanningCoe.Adj h u := fun h hh u => ErasedChart.holes_notM hh u
  obtain ⟨r, hrC, hload, hJ'm, hJ'G, hJ'sat, hJ'M, hJ'acyc, hJ'Rs, hJ'Rh, hJ'un⟩ :=
    SFR.rearm_reserve (cubeGraph (d + 1)) M.spanningCoe J (holes M) Rs hJ hJG hMJ hacyc hHM hsat
      Cand hcand ℓ D hℓ hD0 hCc hCd Tn n1 hn1 hTn Γr hΓr ht hξ hL
  refine ⟨r, hrC, hload, ?_⟩
  set J' := SFR.rearmG J (holes M) Rs r with hJ'
  have hJ'adj : ∀ x y, J'.Adj x y ↔ (J.Adj x y ∧ x ∉ Rs ∧ y ∉ Rs) ∨
      (x ≠ y ∧ ((x ∈ Rt ∧ y = r x) ∨ (y ∈ Rt ∧ x = r y))) := fun x y => Iff.rfl
  have hRth : ∀ h ∈ Rt, h ∈ holes M := fun h hh => (SFR.mem_retarg.mp hh).1
  have hhole : ∀ v : Lab d, ¬ C.Cov v ↔ e.symm v ∈ holes M := fun v => by
    rw [← chartOf_not_cov_iff hM j ∅, Equiv.apply_symm_apply]
  -- 1. matchedness changes under rearming
  have hT1 : ∀ v, v ∉ chg J Rs ∪ Rt.image r → ((∃ y, J'.Adj v y) ↔ (∃ y, J.Adj v y)) := by
    intro v hv
    rw [mem_union, not_or, mem_chg, not_or] at hv
    obtain ⟨⟨hvRm, hvJ⟩, hvr⟩ := hv
    by_cases hvh : v ∈ holes M
    · exact ⟨fun _ => hsat v hvh, fun _ => hJ'sat v hvh⟩
    by_cases hvR : v ∈ Rs
    · -- an unmatched reserve label stays unmatched
      have hn : ¬ ∃ u, J.Adj v u := fun h => hvRm ⟨hvR, h⟩
      exact ⟨fun ⟨u, hu⟩ => absurd hu (hJ'Rs v hvR hvh u), fun h => absurd h hn⟩
    · refine exists_congr (hJ'un v hvh hvR (fun u hu huR => hvJ ⟨u, huR, hu⟩) ?_)
      intro h hh he'
      exact hvr (mem_image.mpr ⟨h, hh, he'⟩)
  -- 2. the signed exposure of slab `false`
  set E : SimpleGraph (Cube (d + 1)) → ℤ := fun K => ∑ x ∈ slabC j false, cs j x * exI M.spanningCoe K x
    with hE
  have hEJ : E J = ∑ x ∈ aslab j Om false, cs j x * exI M.spanningCoe J x := by
    simp only [hE]
    rw [slab_split j Om false, fix_eq_imb hM j Om arm J hsat
      (fun u hu => ⟨(hF.arm_mem u hu).2.1, (hF.arm_mem u hu).2.2⟩) hF.arm_inj hfix false, hF.bal0,
      zero_add]
  have hEJ' : |E J' - E J| ≤ ((((chg J Rs).filter fun x => x j = false).card + Rt.card : ℕ) : ℤ) := by
    have h := sum_exI_change_le M.spanningCoe J J' (cs j) (cs_cases j) (slabC j false)
      (chg J Rs ∪ Rt.image r) hT1
    refine h.trans ?_
    have hsub : (slabC j false).filter (· ∈ chg J Rs ∪ Rt.image r) ⊆
        ((chg J Rs).filter fun x => x j = false) ∪ Rt.image r := by
      intro x hx
      obtain ⟨hxS, hxT⟩ := mem_filter.mp hx
      rcases mem_union.mp hxT with h1 | h1
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, mem_slabC.mp hxS⟩)
      · exact mem_union_right _ h1
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    exact_mod_cast this
  set Δ : ℤ := - E J' with hΔ
  have hΔb : |Δ| + Sp.card ≤ m := by
    have h1 : |Δ| ≤ |E J| + |E J' - E J| := by
      rw [hΔ, abs_neg]
      have := abs_add_le (E J) (E J' - E J)
      rwa [add_sub_cancel] at this
    rw [← hEJ] at hbud
    linarith
  obtain ⟨A, hA, hA0, -⟩ := C.switch_balance hF Sp Δ hΔb
  have hAS : A ⊆ Sw := hA.trans sdiff_subset
  have hsum : ∑ u ∈ A, C.swEff arm u = Δ := by rw [← (hF.sw_eff A hAS).1, hA0]
  have hAp : ∀ u ∈ A, u ∈ Sw ∧ u ∉ Sp := fun u hu => mem_sdiff.mp (hA hu)
  refine ⟨A, hA, ?_⟩
  -- 3. the switch hypotheses
  have hAf : ∀ u ∈ A, u ∈ C.fixedH Om := fun u hu => hF.sw_sub (hAS hu)
  have hAc : ∀ u ∈ A, ¬ C.Cov u := fun u hu => ((C.mem_fixedH).mp (hAf u hu)).1
  have hac : ∀ u, armC j arm (e.symm u) = e.symm (arm u) := fun u => by simp [armC, e]
  have hbc : ∀ u, armC j (C.oth arm) (e.symm u) = e.symm (C.oth arm u) := fun u => by simp [armC, e]
  have hSpA : ∀ u ∈ A, e.symm u ∉ Rs ∧ e.symm (arm u) ∉ Rs ∧ e.symm (C.oth arm u) ∉ Rs ∧
      ∀ h ∈ Rt, e.symm (C.oth arm u) ∉ Cand h := fun u hu => hSp u (hAp u hu).1 (hAp u hu).2
  have hJa : ∀ u ∈ A, J.Adj (e.symm u) (e.symm (arm u)) := by
    intro u hu
    refine (hfix _ _ (by simp only [e, Equiv.apply_symm_apply]; exact ((C.mem_fixedH).mp (hAf u hu)).2)).mpr
      (Or.inl ⟨by simp only [e, Equiv.apply_symm_apply]; exact hAf u hu, by simp [e]⟩)
  have hJ'a : ∀ u ∈ A, J'.Adj (e.symm u) (e.symm (arm u)) := fun u hu =>
    (hJ'adj _ _).mpr (Or.inl ⟨hJa u hu, (hSpA u hu).1, (hSpA u hu).2.1⟩)
  have hothO : ∀ u ∈ A, (C.oth arm u).2 ∈ Om := by
    intro u hu
    rcases C.oth_cases (arm := arm) u with h | h <;> rw [h]
    · exact (hF.sw_mem u (hAS hu)).1
    · exact (hF.sw_mem u (hAS hu)).2
  have hothh : ∀ u ∈ A, e.symm (C.oth arm u) ∉ holes M := fun u hu => by
    rw [← hhole, not_not]; exact cov_oth arm C (hAc u hu)
  have hJb : ∀ u ∈ A, ∀ z, ¬ J.Adj (e.symm (C.oth arm u)) z := by
    intro u hu z hz
    have h := (hfix _ z (by simp only [e, Equiv.apply_symm_apply]; exact hothO u hu)).mp hz
    simp only [e, Equiv.apply_symm_apply] at h
    rcases h with ⟨hf, -⟩ | ⟨hf, he'⟩
    · exact ((C.mem_fixedH).mp hf).1 (cov_oth arm C (hAc u hu))
    · have hw := C.recv_inj (hAc u hu) ((C.mem_fixedH).mp hf).1 (C.oth_cases u)
        (he' ▸ (hF.arm_mem _ hf).1)
      rw [← hw] at he'
      exact arm_ne_oth arm C (hAc u hu) he'.symm
  have hJ'b : ∀ u ∈ A, ∀ z, ¬ J'.Adj (e.symm (C.oth arm u)) z := by
    intro u hu z hz
    rcases (hJ'adj _ _).mp hz with h | ⟨-, ⟨h1, -⟩ | ⟨h1, h2⟩⟩
    · exact hJb u hu z h.1
    · exact hothh u hu (hRth _ h1)
    · exact (hSpA u hu).2.2.2 z h1 (h2 ▸ hrC z h1)
  -- 4. the switched matching
  set A' := A.image e.symm with hA'
  have hAh : A' ⊆ holes M := by
    intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact (hhole u).mp (hAc u hu)
  have hP := swG_props (cubeGraph (d + 1)) M.spanningCoe J' (holes M) A' (armC j arm)
    (armC j (C.oth arm)) hJ'm hJ'G hJ'M hJ'acyc hHM hJ'sat hAh
    (by intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hac]; exact hJ'a u hu)
    (by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hac, ← hhole, not_not]
      exact (hF.arm_mem u (hAf u hu)).2.2)
    (by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hbc]
      have := adj_oth arm C (hAc u hu)
      rw [← labEquiv_adj_iff j]; simp only [e, Equiv.apply_symm_apply]; exact this)
    (by intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hbc]; exact hothh u hu)
    (by intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hbc]; exact hJ'b u hu)
    (by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      rw [hbc, hbc] at hxy
      rw [oth_inj arm C (hAc u hu) (hAc w hw) (e.symm.injective hxy)])
  obtain ⟨p1, p2, p3, p4, p5, -, -, p8, p9⟩ := hP
  set J'' := swG J' A' (armC j arm) (armC j (C.oth arm)) with hJ''
  -- the balance of slab `false`
  have hbal0 : E J'' = 0 := by
    have h := sum_exI_swC hM j Om arm hF J' hJ'm A hAS hJ'a hJ'b
    simp only [hE]
    rw [h, hsum, hΔ]
    simp only [hE]; ring
  -- untouched labels
  have hA'R : ∀ x ∈ A', x ∉ Rs := by
    intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact (hSpA u hu).1
  have hunt : ∀ v, v ∉ A' → (∀ u ∈ A, v ≠ e.symm (arm u) ∧ v ≠ e.symm (C.oth arm u)) →
      ∀ y, (J''.Adj v y ↔ J'.Adj v y) := by
    intro v hvA hv
    refine p8 v hvA ?_
    intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hac, hbc]; exact hv u hu
  have harmh : ∀ u ∈ A, e.symm (arm u) ∉ holes M := fun u hu => by
    rw [← hhole, not_not]; exact (hF.arm_mem u (hAf u hu)).2.2
  refine ⟨p1, p2, p3, p4, p5, ?_, ?_, ?_, ?_⟩
  · -- reserve labels unused
    intro v hv hvh z hz
    rcases p9 v z hz with h | h | ⟨x, hx, rfl⟩
    · exact hJ'Rs v hv hvh z h
    · exact hvh (hAh h)
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      rw [hbc] at hv
      exact (hSpA u hu).2.2.1 hv
  · -- reserve holes
    intro h hh hR
    obtain ⟨h1, h2⟩ := hJ'Rh h hh hR
    refine ⟨(hunt h (fun hA => hA'R h hA hR) (fun u hu => ⟨fun he' => harmh u hu (he' ▸ hh),
      fun he' => hothh u hu (he' ▸ hh)⟩) _).mpr h1, h2⟩
  · -- exact balance in both slabs
    intro s
    cases s
    · exact hbal0
    · rw [slab_balance_compl hM j J'' p1 p2 p5 hbal]
      have : ∑ x ∈ slabC j false, cs j x * exI M.spanningCoe J'' x = 0 := hbal0
      rw [this, neg_zero]
  · -- the changed labels
    intro v
    by_cases h1 : v ∈ chg J Rs
    · exact Or.inr (Or.inl h1)
    by_cases h2 : ∃ h ∈ Rt, r h = v
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : ∃ u ∈ A, v = e.symm (arm u) ∨ v = e.symm (C.oth arm u)
    · exact Or.inr (Or.inr (Or.inr h3))
    left
    by_cases hvA : v ∈ A'
    · have hvh := hAh hvA
      exact ⟨fun _ => hsat v hvh, fun _ => p5 v hvh⟩
    have hv' : ∀ u ∈ A, v ≠ e.symm (arm u) ∧ v ≠ e.symm (C.oth arm u) := by
      intro u hu
      push Not at h3
      exact h3 u hu
    rw [exists_congr (hunt v hvA hv')]
    apply hT1
    rw [mem_union, not_or]
    refine ⟨h1, fun h => h2 ?_⟩
    obtain ⟨w, hw, hwv⟩ := mem_image.mp h
    exact ⟨w, hw, hwv⟩

end X1362
