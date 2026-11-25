import X1362.SampJ
import X1362.FG2

/-!
# The selected matching on the labels

`X1362-proof.md` l. 3077–3088 and 2918–2945.

* **`selL_hole`**: at an outcome of positive weight of the forest sampler
  (exact one-label marginals, degree rounding `⌊q·⌋ ≤ q w' ≤ ⌈q·⌉`), every
  active hole has a sampled edge: its copy has degree one in the forest, so
  its exposure probability `1 - deg` vanishes.
* **`JL`**: the selected matching on the labels, the sampled edges plus the
  fixed arms `h — arm h` at the fixed holes (old holes in erased columns).
  It is a matching (**`JL_matching`**) of physical edges (**`JL_le`**)
  avoiding the old edges (**`JL_notM`**) and saturating every old hole
  (**`JL_hole`**); an active label is matched iff its copy is covered in the
  forest (**`JL_act_iff_covered`**).
* **`JL_acyclic`**: the old and selected edges form a forest
  (`acyclic_of_potential` with colour = even parity; the potential is `pp`
  on active labels and the potential of the old mate on erased labels).
  Arms never join two internal labels (a fixed hole is not covered).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

/-! ## Hole saturation -/

section Sat

variable (W : C.PWit β pp) {q : ℕ} (hq : 0 < q) (w' : Lab d → Lab d → ℝ) (hw0 : ∀ a b, 0 ≤ w' a b)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hroot : ∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
  (hws : ∀ a b, 0 < w' a b → 0 < W.p a b)
  (H : Finset (Lab d ⊕ Lab d)) {x : Lab d ⊕ Lab d → ℝ} {c : ℝ} (hx : (rfOf par dep hdep H).Params x c) (L : ℕ)
  (hm : ∀ v, ((rfOf par dep hdep H).par v).isSome →
    pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).sel L ω v = true) = X1362.ewt w' par v)
  (hrow : ∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊)
  (hcol : ∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊)

lemma sum_eq_one_of_round {q : ℕ} (hq : 0 < q) {s s' : ℝ} (hs : s = 1)
    (h1 : (⌊(q : ℝ) * s⌋₊ : ℝ) ≤ q * s') (h2 : (q : ℝ) * s' ≤ ⌈(q : ℝ) * s⌉₊) : s' = 1 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have e := GR.eq_of_floor_ceil (y := (q : ℝ) * s) (z := (q : ℝ) * s') (k := q)
    (by rw [hs, mul_one]) h1 h2
  rw [hs] at e
  exact mul_left_cancel₀ hqr.ne' e

include hq hw0 hpp hroot hws hx hm hrow hcol in
/-- **Hole saturation.** At an outcome of positive weight every active hole
has a sampled edge. -/
theorem selL_hole {ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)}
    (hω : 0 < pw ((rfOf par dep hdep H).plaw x) ω) {h : Lab d} (hh : C.Hole h) :
    ∃ u, (selL (rfOf par dep hdep H) L ω).Adj h u := by
  have hpar : ∀ v u, par v = some u → dep u < dep v ∧ GR.SuppAdj w' u v :=
    fun v u h => ⟨hdep v u h, suppAdj_of_pair (hpp v u h)⟩
  have hp0 : ∀ i o, 0 ≤ (rfOf par dep hdep H).plaw x i o := fun i o => RForest.plaw_nonneg hx i o
  rcases ZMod2_eq_zero_or_one (lpar h) with h0 | h1
  · have hs : ∑ b, w' h b = 1 := sum_eq_one_of_round hq (W.phole0 h hh h0) (hrow h).1 (hrow h).2
    have e1 := (rfOf par dep hdep H).pr_expo hx L hm (Sum.inl h)
    have e2 := deg_inl w' hw0 par dep hpar hroot H h
    rw [e2, hs, sub_self] at e1
    have hne := pPr_zero_not hp0 e1 hω
    have hcov : (rfOf par dep hdep H).covered L ω (Sum.inl h) := by
      by_contra hc; exact hne (((rfOf par dep hdep H).expo_iff L ω _).mpr hc)
    obtain ⟨b, hb⟩ := covered_sE_inl w' par dep hdep hpp H hcov
    have hP := sE_parc W w' par dep hdep hpp hws H hb
    exact ⟨b, hP.2.2.2.1.ne, Or.inl hb⟩
  · have hs : ∑ a, w' a h = 1 := sum_eq_one_of_round hq (W.phole1 h hh h1) (hcol h).1 (hcol h).2
    have e1 := (rfOf par dep hdep H).pr_expo hx L hm (Sum.inr h)
    have e2 := deg_inr w' hw0 par dep hpar hroot H h
    rw [e2, hs, sub_self] at e1
    have hne := pPr_zero_not hp0 e1 hω
    have hcov : (rfOf par dep hdep H).covered L ω (Sum.inr h) := by
      by_contra hc; exact hne (((rfOf par dep hdep H).expo_iff L ω _).mpr hc)
    obtain ⟨a, ha⟩ := covered_sE_inr w' par dep hdep hpp H hcov
    have hP := sE_parc W w' par dep hdep hpp hws H ha
    exact ⟨a, hP.2.2.2.1.ne.symm, Or.inr ha⟩

end Sat

/-! ## The selected matching on the labels -/

/-- The arm relation: `x` is a fixed hole and `y` its arm. -/
def armR (C : ErasedChart d) (arm : Lab d → Lab d) (x y : Lab d) : Prop :=
  x ∈ C.fixedH C.Om ∧ y = arm x

/-- **The selected matching on the labels**: sampled edges plus fixed arms. -/
def JL (C : ErasedChart d) (F : RForest (Lab d ⊕ Lab d)) (L : ℕ)
    (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (arm : Lab d → Lab d) : SimpleGraph (Lab d) where
  Adj x y := x ≠ y ∧ ((selL F L ω).Adj x y ∨ C.armR arm x y ∨ C.armR arm y x)
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section JL

variable (W : C.PWit β pp) (w' : Lab d → Lab d → ℝ)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hws : ∀ a b, 0 < w' a b → 0 < W.p a b) (H : Finset (Lab d ⊕ Lab d))
  (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (arm : Lab d → Lab d)
  (harm : ∀ u ∈ C.fixedH C.Om, (arm u = cap u ∨ arm u = C.rrcv u) ∧ (arm u).2 ∈ C.Om ∧ C.Cov (arm u))
  (harmi : Set.InjOn arm (C.fixedH C.Om))

include hpp in
lemma sE_pos {L : ℕ} {ω} {a b : Lab d} (h : sE (rfOf par dep hdep H) L ω a b) : 0 < w' a b := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · have := hpp _ _ h; simpa [pairW] using this
  · have := hpp _ _ h; simpa [pairW] using this

include hpp hws in
lemma selL_parc {x y : Lab d} (h : (selL (rfOf par dep hdep H) L ω).Adj x y) :
    C.PArc x y ∨ C.PArc y x := by
  rcases h.2 with h | h
  · exact Or.inl (sE_parc W w' par dep hdep hpp hws H h)
  · exact Or.inr (sE_parc W w' par dep hdep hpp hws H h)

include hpp hws in
lemma selL_act {x y : Lab d} (h : (selL (rfOf par dep hdep H) L ω).Adj x y) : C.Act x ∧ C.Act y := by
  rcases selL_parc W w' par dep hdep hpp hws H L ω h with h | h
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.2.1, h.1⟩

lemma armR_src {x y : Lab d} (h : C.armR arm x y) : ¬ C.Cov x ∧ ¬ C.Act x := by
  have := (C.mem_fixedH).mp h.1
  exact ⟨this.1, fun ha => ha this.2⟩

include harm in
lemma armR_tgt {x y : Lab d} (h : C.armR arm x y) : C.Cov y ∧ ¬ C.Act y := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨(harm x h1).2.2, fun ha => ha (harm x h1).2.1⟩

include harm in
/-- At an active label the selected edges are the sampled edges. -/
lemma JL_adj_act {v u : Lab d} (hv : C.Act v) :
    (C.JL (rfOf par dep hdep H) L ω arm).Adj v u ↔ (selL (rfOf par dep hdep H) L ω).Adj v u := by
  constructor
  · rintro ⟨-, h | h | h⟩
    · exact h
    · exact absurd hv (armR_src arm h).2
    · exact absurd hv (armR_tgt arm harm h).2
  · intro h; exact ⟨h.1, Or.inl h⟩

include hpp hws harm harmi in
/-- **The selected graph is a matching.** -/
theorem JL_matching : IsMatchingGraph (C.JL (rfOf par dep hdep H) L ω arm) := by
  intro v y z hy hz
  by_cases hv : C.Act v
  · rw [JL_adj_act par dep hdep H L ω arm harm hv] at hy hz
    exact selL_matching W w' par dep hdep hpp hws H L ω v y z hy hz
  · have hs : ∀ {u}, (C.JL (rfOf par dep hdep H) L ω arm).Adj v u → C.armR arm v u ∨ C.armR arm u v := by
      rintro u ⟨-, h | h | h⟩
      · exact absurd (selL_act W w' par dep hdep hpp hws H L ω h).1 hv
      · exact Or.inl h
      · exact Or.inr h
    rcases hs hy with h1 | h1 <;> rcases hs hz with h2 | h2
    · rw [h1.2, h2.2]
    · exact absurd (armR_tgt arm harm h2).1 (armR_src arm h1).1
    · exact absurd (armR_tgt arm harm h1).1 (armR_src arm h2).1
    · exact harmi h1.1 h2.1 (h1.2.symm.trans h2.2)

include hpp hws harm in
/-- **Selected edges are physical edges.** -/
theorem JL_le : C.JL (rfOf par dep hdep H) L ω arm ≤ labG d := by
  have harmG : ∀ {x y}, C.armR arm x y → (labG d).Adj x y := by
    rintro x y ⟨h1, rfl⟩
    rcases (harm x h1).1 with h | h
    · rw [h]; exact cap_adj x
    · obtain ⟨i, hi⟩ := C.rrcv_eq ((C.mem_fixedH).mp h1).1
      rw [h, hi]; exact ⟨some i, rfl⟩
  rintro x y ⟨-, h | h | h⟩
  · rcases selL_parc W w' par dep hdep hpp hws H L ω h with h | h
    · exact h.2.2.2.1
    · exact h.2.2.2.1.symm
  · exact harmG h
  · exact (harmG h).symm

include hpp hws in
/-- **Selected edges are not old edges.** -/
theorem JL_notM {x y : Lab d} (h : (C.JL (rfOf par dep hdep H) L ω arm).Adj x y) : ¬ C.M.Adj x y := by
  rcases h with ⟨-, h | h | h⟩
  · rcases selL_parc W w' par dep hdep hpp hws H L ω h with h | h
    · exact h.2.2.2.2
    · exact fun h' => h.2.2.2.2 h'.symm
  · exact fun h' => (armR_src arm h).1 ⟨y, h'⟩
  · exact fun h' => (armR_src arm h).1 ⟨x, h'.symm⟩

include harm in
/-- **Every old hole is selected**, given that the active holes are sampled. -/
theorem JL_hole (hsat : ∀ h, C.Hole h → ∃ u, (selL (rfOf par dep hdep H) L ω).Adj h u)
    {h : Lab d} (hh : ¬ C.Cov h) : ∃ u, (C.JL (rfOf par dep hdep H) L ω arm).Adj h u := by
  by_cases ha : C.Act h
  · obtain ⟨u, hu⟩ := hsat h ⟨ha, hh⟩
    exact ⟨u, hu.1, Or.inl hu⟩
  · have hf : h ∈ C.fixedH C.Om := (C.mem_fixedH).mpr ⟨hh, by by_contra h'; exact ha h'⟩
    refine ⟨arm h, fun he => hh ?_, Or.inr (Or.inl ⟨hf, rfl⟩)⟩
    have := (harm h hf).2.2; rwa [← he] at this

include hpp hws in
/-- A label has a sampled edge iff its copy is covered in the forest. -/
theorem selL_iff_covered (v : Lab d) :
    (∃ u, (selL (rfOf par dep hdep H) L ω).Adj v u) ↔ (rfOf par dep hdep H).covered L ω (cp v) := by
  constructor
  · rintro ⟨u, hu⟩
    rcases hu.2 with h | h
    · have h0 := (sE_parc W w' par dep hdep hpp hws H h).2.2.1
      have : cp v = Sum.inl v := by simp [cp, h0]
      rw [this]
      rcases h with ⟨hp, hs⟩ | ⟨hp, hs⟩
      · exact Or.inl hs
      · exact Or.inr ⟨_, hp, hs⟩
    · have hP := sE_parc W w' par dep hdep hpp hws H h
      have h1 := lpar_one_of_adj' hP.2.2.1 hP.2.2.2.1
      have : cp v = Sum.inr v := by simp [cp, h1]
      rw [this]
      rcases h with ⟨hp, hs⟩ | ⟨hp, hs⟩
      · exact Or.inr ⟨_, hp, hs⟩
      · exact Or.inl hs
  · intro hc
    rcases ZMod2_eq_zero_or_one (lpar v) with h0 | h1
    · have : cp v = Sum.inl v := by simp [cp, h0]
      rw [this] at hc
      obtain ⟨b, hb⟩ := covered_sE_inl w' par dep hdep hpp H hc
      exact ⟨b, (sE_parc W w' par dep hdep hpp hws H hb).2.2.2.1.ne, Or.inl hb⟩
    · have : cp v = Sum.inr v := by simp [cp, h1]
      rw [this] at hc
      obtain ⟨a, ha⟩ := covered_sE_inr w' par dep hdep hpp H hc
      exact ⟨a, (sE_parc W w' par dep hdep hpp hws H ha).2.2.2.1.ne.symm, Or.inr ha⟩

include hpp hws harm in
/-- **The exposed characterization**: an active label is selected iff its
copy is covered in the forest, i.e. iff its copy is not exposed. -/
theorem JL_act_iff_covered {v : Lab d} (hv : C.Act v) :
    (∃ u, (C.JL (rfOf par dep hdep H) L ω arm).Adj v u) ↔ (rfOf par dep hdep H).covered L ω (cp v) := by
  rw [← selL_iff_covered W w' par dep hdep hpp hws H L ω v]
  exact exists_congr fun u => JL_adj_act par dep hdep H L ω arm harm hv

include hpp hws harm in
theorem JL_act_iff_not_expo {v : Lab d} (hv : C.Act v) :
    (∃ u, (C.JL (rfOf par dep hdep H) L ω arm).Adj v u) ↔ ¬ (rfOf par dep hdep H).expo L ω (cp v) := by
  rw [JL_act_iff_covered W w' par dep hdep hpp hws H L ω arm harm hv, RForest.expo_iff, not_not]

/-- The potential: `pp` on active labels, the potential of the old mate on
erased labels with an active mate, and `0` otherwise. -/
noncomputable def jpot (C : ErasedChart d) (pp : Lab d → ℝ) (v : Lab d) : ℝ := by
  classical
  exact if C.Act v then pp v else if C.Act (C.mate v) then pp (C.mate v) else 0

include hpp hws harm harmi in
/-- **The old and selected edges form a forest.** -/
theorem JL_acyclic (hppc : ∀ v, C.Act v → C.Cov v → C.Act (C.mate v) → pp (C.mate v) = pp v) :
    (C.M ⊔ C.JL (rfOf par dep hdep H) L ω arm).IsAcyclic := by
  classical
  refine acyclic_of_potential C.hMm (JL_matching W w' par dep hdep hpp hws H L ω arm harm harmi)
    (fun v => decide (lpar v = 0)) (C.jpot pp) ?_ ?_ ?_
  · intro x y hxy
    have e := lpar_adj (C.hMle hxy)
    rw [e]
    rcases ZMod2_eq_zero_or_one (lpar x) with h | h <;> rw [h] <;> decide
  · intro x y hxy hcx hix hiy
    have h0 : lpar x = 0 := of_decide_eq_true hcx
    rcases hxy with ⟨-, h | h | h⟩
    · rcases h.2 with h | h
      · have hP := sE_parc W w' par dep hdep hpp hws H h
        have hlt := W.order x y (hws x y (sE_pos w' par dep hdep hpp H h)) hix.1 hiy.1
        simp only [jpot, hP.1, hP.2.1, ↓reduceIte]
        exact hlt
      · have hP := sE_parc W w' par dep hdep hpp hws H h
        have h1 := lpar_one_of_adj' hP.2.2.1 hP.2.2.2.1
        rw [h0] at h1; exact absurd h1 (by decide)
    · exact absurd hix.1 (armR_src arm h).1
    · exact absurd hiy.1 (armR_src arm h).1
  · intro x y hxy _ _
    have hcx : C.Cov x := ⟨y, hxy⟩
    have hcy : C.Cov y := ⟨x, hxy.symm⟩
    have mx : C.mate x = y := C.mate_eq hxy
    have my : C.mate y = x := C.mate_eq hxy.symm
    by_cases ax : C.Act x <;> by_cases ay : C.Act y
    · have := hppc x ax hcx (by rw [mx]; exact ay)
      rw [mx] at this
      simp only [jpot, ax, ay, ↓reduceIte]; exact this.symm
    · simp only [jpot, ax, ay, my, ↓reduceIte]
    · simp only [jpot, ax, ay, mx, ↓reduceIte]
    · simp only [jpot, ax, ay, mx, my, ↓reduceIte]

end JL

end ErasedChart

end X1362
