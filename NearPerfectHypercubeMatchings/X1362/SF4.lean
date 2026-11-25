import X1362.SF3
import X1362.Switch
import X1362.SJ2

/-!
# Survivor forest, part 4: slabs on the cube, fixed and active parts

`X1362-proof.md` l. 3108–3122. On `Q_{d+1}` with axis `j`, the sign of a
vertex is `cs j x = sg (labEquiv j x)` and the slab `s` is `x j = s`.

* `cs_adj`, `sum_cs`, `sum_cs_holes`, `holes_iff`: the hypotheses of the
  exposure identity of `SF3` on the cube (old matching `M.spanningCoe`).
* **`slab_balance_compl`**: slab `true` has minus the signed exposure of slab
  `false` once the holes are balanced.
* **`fix_eq_imb`**: if at the fixed labels (tag in `Om`) the selected
  matching consists exactly of the fixed arms `u – arm u`, the signed exposure
  of the fixed labels of slab `false` is `imb Om arm false` (`imb_eq_flag`).
* **`act_eq`**: the signed exposure of the active labels, rewritten through
  a coverage predicate (the forest coverage at the sampled outcome).
* **`slab_split`**: slab = fixed part + active part.
* **`sum_exI_swC`**: switching the guards `A` (labels) changes the signed
  exposure of slab `false` by `∑_{u ∈ A} swEff arm u`.
* **`selJ_fix`**: the selected matching `selJ` has exactly the fixed arms at
  the fixed labels.
* **`sum_exI_change_le`**: the signed exposure moves by at most the number
  of labels of the slab whose matchedness changed.
-/

set_option linter.unusedSectionVars false

namespace X1362

open Finset SimpleGraph

variable {d : ℕ}

/-- The sign of a cube vertex along axis `j`. -/
def cs (j : Fin (d + 1)) (x : Cube (d + 1)) : ℤ := sg (labEquiv j x)

open Classical in
/-- The slab `s` along axis `j`. -/
noncomputable def slabC (j : Fin (d + 1)) (s : Bool) : Finset (Cube (d + 1)) :=
  univ.filter fun x => x j = s

open Classical in
/-- The fixed part of a slab (tags in `Om`). -/
noncomputable def fslab (j : Fin (d + 1)) (Om : Finset (Cube d)) (s : Bool) : Finset (Cube (d + 1)) :=
  (slabC j s).filter fun x => (labEquiv j x).2 ∈ Om

open Classical in
/-- The active part of a slab (tags outside `Om`). -/
noncomputable def aslab (j : Fin (d + 1)) (Om : Finset (Cube d)) (s : Bool) : Finset (Cube (d + 1)) :=
  (slabC j s).filter fun x => (labEquiv j x).2 ∉ Om

/-- The arm map on the cube. -/
def armC (j : Fin (d + 1)) (arm : Lab d → Lab d) (x : Cube (d + 1)) : Cube (d + 1) :=
  (labEquiv j).symm (arm (labEquiv j x))

lemma mem_slabC {j : Fin (d + 1)} {s : Bool} {x : Cube (d + 1)} : x ∈ slabC j s ↔ x j = s := by
  classical simp [slabC]

lemma cs_eq (j : Fin (d + 1)) (x : Cube (d + 1)) : cs j x = if parity x = 0 then 1 else -1 := by
  unfold cs sg; rw [lpar_labEquiv]

lemma cs_cases (j : Fin (d + 1)) (x : Cube (d + 1)) : cs j x = 1 ∨ cs j x = -1 := sg_cases _

/-- Adjacent vertices have opposite signs. -/
lemma cs_adj (j : Fin (d + 1)) {K : SimpleGraph (Cube (d + 1))} (hK : K ≤ cubeGraph (d + 1)) :
    ∀ x y, K.Adj x y → cs j y = - cs j x := by
  intro x y h
  have h1 := lpar_adj ((labEquiv_adj_iff j).mpr (hK h))
  unfold cs sg
  rw [h1]
  rcases ZMod2_eq_zero_or_one (lpar (labEquiv j x)) with h | h <;> rw [h] <;> decide

/-- The signs sum to zero. -/
lemma sum_cs (j : Fin (d + 1)) : ∑ x, cs j x = 0 := by
  unfold cs
  rw [Equiv.sum_comp (labEquiv j) (fun v => sg v), Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  refine sum_eq_zero fun t _ => ?_
  rw [sg_col]; ring

open Classical in
/-- Balanced holes have signed count zero. -/
lemma sum_cs_holes (j : Fin (d + 1)) (H : Finset (Cube (d + 1)))
    (hbal : (H.filter fun x => parity x = 0).card = (H.filter fun x => parity x = 1).card) :
    ∑ x ∈ H, cs j x = 0 := by
  rw [← sum_filter_add_sum_filter_not H (fun x => parity x = 0)]
  have e : H.filter (fun x => ¬ parity x = 0) = H.filter fun x => parity x = 1 := by
    congr 1; ext x
    rcases ZMod2_eq_zero_or_one (parity x) with h | h <;> rw [h] <;> decide
  have a1 : ∑ x ∈ H.filter (fun x => parity x = 0), cs j x = ∑ _x ∈ H.filter (fun x => parity x = 0), (1 : ℤ) :=
    sum_congr rfl fun x hx => by rw [cs_eq, sfP (mem_filter.mp hx).2]
  have a2 : ∑ x ∈ H.filter (fun x => parity x = 1), cs j x = ∑ _x ∈ H.filter (fun x => parity x = 1), (-1 : ℤ) :=
    sum_congr rfl fun x hx => by
      rw [cs_eq, sfN (by rw [(mem_filter.mp hx).2]; decide)]
  rw [e, a1, a2]
  simp [hbal]

/-- Holes are the `M`-unmatched vertices. -/
lemma holes_iff {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (v : Cube (d + 1)) :
    v ∈ holes M ↔ ∀ y, ¬ M.spanningCoe.Adj v y := by
  rw [mem_holes, mem_verts_iff_exists_adj hM.1]
  simp

section Cube

variable {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))

open Classical in
include hM in
/-- **Opposite slabs.** -/
theorem slab_balance_compl (K : SimpleGraph (Cube (d + 1))) (hK : IsMatchingGraph K)
    (hKG : K ≤ cubeGraph (d + 1)) (hsat : ∀ h ∈ holes M, ∃ u, K.Adj h u)
    (hbal : ((holes M).filter fun x => parity x = 0).card = ((holes M).filter fun x => parity x = 1).card) :
    ∑ x ∈ slabC j true, cs j x * exI M.spanningCoe K x =
      - ∑ x ∈ slabC j false, cs j x * exI M.spanningCoe K x := by
  have h := sum_exI_compl M.spanningCoe K hK (holes M) (holes_iff hM) hsat (cs j) (cs_adj j hKG)
    (sum_cs j) (sum_cs_holes j _ hbal) (fun x => x j = false)
  have e1 : univ.filter (fun x : Cube (d + 1) => ¬ x j = false) = slabC j true := by
    ext x; rw [mem_filter, mem_slabC]; simp
  have e2 : univ.filter (fun x : Cube (d + 1) => x j = false) = slabC j false := by
    ext x; rw [mem_filter, mem_slabC]; simp
  rw [e1, e2] at h
  exact h

open Classical in
/-- **Slab = fixed part + active part.** -/
lemma slab_split (Om : Finset (Cube d)) (s : Bool) (f : Cube (d + 1) → ℤ) :
    ∑ x ∈ slabC j s, f x = ∑ x ∈ fslab j Om s, f x + ∑ x ∈ aslab j Om s, f x :=
  (sum_filter_add_sum_filter_not _ _ _).symm

variable (Om : Finset (Cube d)) (arm : Lab d → Lab d)

open Classical in
/-- **The fixed part of slab `false` is the nominal fixed imbalance.** -/
theorem fix_eq_imb (K : SimpleGraph (Cube (d + 1))) (hsat : ∀ h ∈ holes M, ∃ u, K.Adj h u)
    (harm : ∀ u ∈ (chartOf M hM j ∅).fixedH Om, (arm u).2 ∈ Om ∧ (chartOf M hM j ∅).Cov (arm u))
    (harmi : Set.InjOn arm ((chartOf M hM j ∅).fixedH Om))
    (hfix : ∀ x y, (labEquiv j x).2 ∈ Om → (K.Adj x y ↔
      (labEquiv j x ∈ (chartOf M hM j ∅).fixedH Om ∧ labEquiv j y = arm (labEquiv j x)) ∨
      (labEquiv j y ∈ (chartOf M hM j ∅).fixedH Om ∧ labEquiv j x = arm (labEquiv j y))))
    (s : Bool) :
    ∑ x ∈ fslab j Om s, cs j x * exI M.spanningCoe K x = (chartOf M hM j ∅).imb Om arm s := by
  set C := chartOf M hM j ∅
  set e := labEquiv j
  rw [C.imb_eq_flag Om arm s (fun u hu => (harm u hu).1)]
  refine sum_equiv e (fun x => ?_) (fun x hx => ?_)
  · simp only [fslab, mem_filter, mem_slabC, ErasedChart.mem_flab, labEquiv_fst, e]; tauto
  · have hxO : (e x).2 ∈ Om := (mem_filter.mp hx).2
    rw [exI_eq M.spanningCoe K (holes M) (holes_iff hM) hsat x]
    unfold cs
    congr 1
    have hh : (if x ∈ holes M then (1 : ℤ) else 0) = if C.Cov (e x) then 0 else 1 := by
      by_cases hc : C.Cov (e x)
      · rw [sfP hc, sfN (fun h => ((chartOf_not_cov_iff hM j ∅ x).mpr h) hc)]
      · rw [sfN hc, sfP ((chartOf_not_cov_iff hM j ∅ x).mp hc)]
    rw [hh]
    congr 1
    -- the selected degree at a fixed label
    have hcard : ((C.fixedH Om).filter fun u => arm u = e x).card ≤ 1 := by
      rw [card_le_one]
      intro u hu w hw
      exact harmi (mem_filter.mp hu).1 (mem_filter.mp hw).1
        ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm)
    unfold kdeg ErasedChart.selDeg
    by_cases hf : e x ∈ C.fixedH Om
    · have h0 : ((C.fixedH Om).filter fun u => arm u = e x) = ∅ := by
        rw [filter_eq_empty_iff]
        intro u hu he
        exact ((C.mem_fixedH).mp hf).1 (he ▸ (harm u hu).2)
      have hm : ∃ y, K.Adj x y := ⟨e.symm (arm (e x)), (hfix x _ hxO).mpr
        (Or.inl ⟨hf, by simp [e]⟩)⟩
      rw [sfP hm, sfP hf, h0]; simp
    · rw [sfN hf, zero_add]
      by_cases hm : ∃ y, K.Adj x y
      · obtain ⟨y, hy⟩ := hm
        rcases (hfix x y hxO).mp hy with h | ⟨hyf, hxy⟩
        · exact absurd h.1 hf
        · rw [sfP ⟨y, hy⟩]
          have : 1 ≤ ((C.fixedH Om).filter fun u => arm u = e x).card :=
            card_pos.mpr ⟨e y, mem_filter.mpr ⟨hyf, hxy.symm⟩⟩
          have : ((C.fixedH Om).filter fun u => arm u = e x).card = 1 := by omega
          rw [this]; simp
      · rw [sfN hm]
        have : ((C.fixedH Om).filter fun u => arm u = e x) = ∅ := by
          rw [filter_eq_empty_iff]
          intro u hu he
          exact hm ⟨e.symm u, (hfix x _ hxO).mpr (Or.inr ⟨by simpa [e] using hu, by simp [e, he]⟩)⟩
        rw [this]; simp

open Classical in
include hM in
/-- **The active part**, through the coverage predicate `cv` of the active
non-hole labels (`selJ_props`: coverage of the copy in the forest). -/
theorem act_eq (K : SimpleGraph (Cube (d + 1))) (hsat : ∀ h ∈ holes M, ∃ u, K.Adj h u)
    (cv : Cube (d + 1) → Prop) (hcv : ∀ x, (labEquiv j x).2 ∉ Om → ((∃ y, K.Adj x y) ↔ cv x))
    (s : Bool) :
    ∑ x ∈ aslab j Om s, cs j x * exI M.spanningCoe K x =
      ∑ x ∈ aslab j Om s, (if x ∈ holes M then cs j x else if cv x then 0 else cs j x) := by
  refine sum_congr rfl fun x hx => ?_
  have hxO : (labEquiv j x).2 ∉ Om := (mem_filter.mp hx).2
  rw [exI_eq M.spanningCoe K (holes M) (holes_iff hM) hsat x]
  unfold kdeg
  by_cases hh : x ∈ holes M
  · rw [sfP hh, sfP hh, sfP (hsat x hh)]; ring
  · rw [sfN hh, sfN hh]
    by_cases hc : cv x
    · rw [sfP ((hcv x hxO).mpr hc), sfP hc]; ring
    · rw [sfN (fun h => hc ((hcv x hxO).mp h)), sfN hc]; ring

/-! ## Guards on the cube -/

variable {m : ℕ} {θd : ℝ} {Sw : Finset (Lab d)}

lemma arm_ne_oth (C : ErasedChart d) {u : Lab d} (hu : ¬ C.Cov u) : arm u ≠ C.oth arm u := by
  unfold ErasedChart.oth
  by_cases hc : arm u = ErasedChart.cap u
  · rw [sfP hc, hc]; exact C.cap_ne_rrcv hu hu
  · rw [sfN hc]; exact hc

lemma oth_inj (C : ErasedChart d) {u w : Lab d} (hu : ¬ C.Cov u) (hw : ¬ C.Cov w)
    (h : C.oth arm u = C.oth arm w) : u = w :=
  C.recv_inj hu hw (C.oth_cases u) (h ▸ C.oth_cases w)

lemma cov_oth (C : ErasedChart d) {u : Lab d} (hu : ¬ C.Cov u) : C.Cov (C.oth arm u) := by
  rcases C.oth_cases (arm := arm) u with h | h <;> rw [h]
  · exact C.cov_cap_of_not_cov hu
  · exact C.cov_rrcv hu

lemma adj_oth (C : ErasedChart d) {u : Lab d} (hu : ¬ C.Cov u) : (labG d).Adj u (C.oth arm u) := by
  rcases C.oth_cases (arm := arm) u with h | h <;> rw [h]
  · exact ErasedChart.cap_adj u
  · obtain ⟨i, hi⟩ := C.rrcv_eq hu; rw [hi]; exact ⟨some i, rfl⟩

open Classical in
/-- **The effect of switching on slab `false`**: the guards `A` (labels) with
current arms `arm`, switched to their other arms. -/
theorem sum_exI_swC (hF : (chartOf M hM j ∅).FixedPart m θd Om arm Sw)
    (K : SimpleGraph (Cube (d + 1))) (hK : IsMatchingGraph K) (A : Finset (Lab d)) (hA : A ⊆ Sw)
    (ha : ∀ u ∈ A, K.Adj ((labEquiv j).symm u) ((labEquiv j).symm (arm u)))
    (hbK : ∀ u ∈ A, ∀ z, ¬ K.Adj ((labEquiv j).symm ((chartOf M hM j ∅).oth arm u)) z) :
    ∑ x ∈ slabC j false, cs j x *
        exI M.spanningCoe (swG K (A.image (labEquiv j).symm) (armC j arm)
          (armC j ((chartOf M hM j ∅).oth arm))) x =
      ∑ x ∈ slabC j false, cs j x * exI M.spanningCoe K x + ∑ u ∈ A, (chartOf M hM j ∅).swEff arm u := by
  set C := chartOf M hM j ∅
  set e := labEquiv j
  have hAf : ∀ u ∈ A, ¬ C.Cov u := fun u hu => ((C.mem_fixedH).mp (hF.sw_sub (hA hu))).1
  have hhole : ∀ v : Lab d, ¬ C.Cov v ↔ e.symm v ∈ holes M := fun v => by
    rw [← chartOf_not_cov_iff hM j ∅, Equiv.apply_symm_apply]
  have hAh : A.image e.symm ⊆ holes M := by
    intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact (hhole u).mp (hAf u hu)
  have hac : ∀ u, armC j arm (e.symm u) = e.symm (arm u) := fun u => by simp [armC, e]
  have hbc : ∀ u, armC j (C.oth arm) (e.symm u) = e.symm (C.oth arm u) := fun u => by simp [armC, e]
  have h := sum_exI_swG M.spanningCoe K (holes M) (A.image e.symm) (armC j arm) (armC j (C.oth arm))
    (holes_iff hM) hK hAh
    (by intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hac]; exact ha u hu)
    (by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hac, ← hhole, not_not]
      exact (hF.arm_mem u (hF.sw_sub (hA hu))).2.2)
    (by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hbc, ← hhole, not_not]
      exact cov_oth arm C (hAf u hu))
    (by intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; rw [hbc]; exact hbK u hu)
    (by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      rw [hbc, hbc] at hxy
      rw [oth_inj arm C (hAf u hu) (hAf w hw) (e.symm.injective hxy)])
    (cs j) (slabC j false)
  rw [h, sum_image (fun x _ y _ hxy => e.symm.injective hxy)]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  rw [hac, hbc]
  unfold ErasedChart.swEff term cs
  simp only [mem_slabC, Equiv.apply_symm_apply, e]
  have e1 : ∀ v : Lab d, ((labEquiv j).symm v) j = v.1 := fun v => by
    have := labEquiv_fst j ((labEquiv j).symm v); rw [Equiv.apply_symm_apply] at this
    exact this.symm
  simp only [e1]
  ring

/-! ## The selected matching at the fixed labels -/

section SelJ

variable {β : ℝ} {pp : Lab d → ℝ}
  (W : (chartOf M hM j Om).PWit β pp) (w' : Lab d → Lab d → ℝ)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hws : ∀ a b, 0 < w' a b → 0 < W.p a b) (H : Finset (Lab d ⊕ Lab d))
  (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d))

include hpp hws in
/-- **`selJ` consists of the fixed arms at the fixed labels.** -/
theorem selJ_fix
    (harm : ∀ u ∈ (chartOf M hM j ∅).fixedH Om, (arm u).2 ∈ Om ∧ (chartOf M hM j ∅).Cov (arm u)) :
    ∀ x y, (labEquiv j x).2 ∈ Om → ((selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj x y ↔
      (labEquiv j x ∈ (chartOf M hM j ∅).fixedH Om ∧ labEquiv j y = arm (labEquiv j x)) ∨
      (labEquiv j y ∈ (chartOf M hM j ∅).fixedH Om ∧ labEquiv j x = arm (labEquiv j y))) := by
  intro x y hx
  unfold selJ
  rw [SimpleGraph.comap_adj]
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact absurd (ErasedChart.selL_act W w' par dep hdep hpp hws H L ω h).1 (not_not.mpr hx)
    · exact Or.inl h
    · exact Or.inr h
  · intro h
    refine ⟨?_, Or.inr h⟩
    rcases h with ⟨hf, he⟩ | ⟨hf, he⟩
    · intro h'
      rw [← h'] at he
      exact ((ErasedChart.mem_fixedH _).mp hf).1 (he ▸ (harm _ hf).2)
    · intro h'
      rw [h'] at he
      exact ((ErasedChart.mem_fixedH _).mp hf).1 (he ▸ (harm _ hf).2)

end SelJ

end Cube

/-! ## Changes of matchedness -/

open Classical in
/-- **The signed exposure moves by at most the number of changed labels.** -/
theorem sum_exI_change_le {V : Type*} [Fintype V] [DecidableEq V] (M K K' : SimpleGraph V)
    (σ : V → ℤ) (hσ : ∀ v, σ v = 1 ∨ σ v = -1) (S T : Finset V)
    (hT : ∀ v, v ∉ T → ((∃ y, K'.Adj v y) ↔ (∃ y, K.Adj v y))) :
    |∑ v ∈ S, σ v * exI M K' v - ∑ v ∈ S, σ v * exI M K v| ≤ (S.filter (· ∈ T)).card := by
  rw [← sum_sub_distrib]
  have e : ∑ v ∈ S, (σ v * exI M K' v - σ v * exI M K v) =
      ∑ v ∈ S.filter (· ∈ T), (σ v * exI M K' v - σ v * exI M K v) := by
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ T
    · rw [sfP hv]
    · rw [sfN hv, exI_congr (hT v hv)]; ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun v _ => ?_
  unfold exI
  rcases hσ v with h | h <;> rw [h] <;> split_ifs <;> simp

end X1362
