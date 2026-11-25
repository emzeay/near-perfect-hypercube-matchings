import X1362.SF6
import X1362.SurvA1

/-!
# Survivor assembly, part 2: the deterministic set `T*`

`X1362-proof.md` l. 3036–3040 and 3150–3153. `T*` contains the endpoints of
the rounded support, the fixed (inactive) labels and the physical neighbours
of the old holes. A sampled or fixed selected edge has both ends in `T*`
(**`JL_mem_Tstar`**). After rearming and switching, a label outside `T*` and
outside the reserve is still unmatched by the actual selected matching
(**`unmatched_of_notT`**), hence exposed: "the remaining targets outside `T*`
stay exposed by the definition of `T*`".
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

open Classical in
/-- The deterministic set `T*` of the chart. -/
noncomputable def Tstar (C : ErasedChart d) (w' : Lab d → Lab d → ℝ) : Finset (Lab d) :=
  univ.filter fun v => (∃ y, w' v y ≠ 0 ∨ w' y v ≠ 0) ∨ ¬ C.Act v ∨ ∃ h, ¬ C.Cov h ∧ (labG d).Adj h v

variable {C : ErasedChart d}

lemma mem_Tstar {w' : Lab d → Lab d → ℝ} {v : Lab d} :
    v ∈ C.Tstar w' ↔ (∃ y, w' v y ≠ 0 ∨ w' y v ≠ 0) ∨ ¬ C.Act v ∨ ∃ h, ¬ C.Cov h ∧ (labG d).Adj h v := by
  classical simp [Tstar]

/-- **Selected edges have both ends in `T*`.** -/
theorem JL_mem_Tstar (w' : Lab d → Lab d → ℝ) (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d))
    (dep : Lab d ⊕ Lab d → ℕ) (hdep : ∀ v u, par v = some u → dep u < dep v)
    (hpp : ∀ v u, par v = some u → 0 < pairW w' v u) (H : Finset (Lab d ⊕ Lab d)) (L : ℕ) (ω)
    {arm : Lab d → Lab d} (harm : ∀ u ∈ C.fixedH C.Om, (arm u).2 ∈ C.Om)
    {v y : Lab d} (h : (C.JL (rfOf par dep hdep H) L ω arm).Adj v y) : v ∈ C.Tstar w' := by
  rw [mem_Tstar]
  obtain ⟨-, h | h | h⟩ := h
  · left
    obtain ⟨-, hs | hs⟩ := h
    · refine ⟨y, Or.inl ?_⟩
      rcases hs with ⟨hp, -⟩ | ⟨hp, -⟩
      · have := hpp _ _ hp; simp [pairW] at this; exact this.ne'
      · have := hpp _ _ hp; simp [pairW] at this; exact this.ne'
    · refine ⟨y, Or.inr ?_⟩
      rcases hs with ⟨hp, -⟩ | ⟨hp, -⟩
      · have := hpp _ _ hp; simp [pairW] at this; exact this.ne'
      · have := hpp _ _ hp; simp [pairW] at this; exact this.ne'
  · right; left
    exact fun ha => ha ((C.mem_fixedH.mp h.1).2)
  · right; left
    obtain ⟨hy, rfl⟩ := h
    exact fun ha => ha (harm y hy)

end ErasedChart

/-- **Labels outside `T*` and the reserve stay unmatched.** -/
theorem unmatched_of_notT {J J'' : SimpleGraph (Cube (d + 1))} (j : Fin (d + 1)) (T : Finset (Lab d))
    (Rs : Finset (Cube (d + 1))) (R : Finset (Cube (d + 1))) (r : Cube (d + 1) → Cube (d + 1))
    (Ar : Finset (Cube (d + 1)))
    (hsel : ∀ v y, J.Adj v y → labEquiv j v ∈ T)
    (hrecv : ∀ h ∈ R, labEquiv j (r h) ∈ T) (harm : ∀ v ∈ Ar, labEquiv j v ∈ T)
    (hchg : ∀ v, ((∃ y, J''.Adj v y) ↔ (∃ y, J.Adj v y)) ∨ v ∈ chg J Rs ∨ (∃ h ∈ R, r h = v) ∨ v ∈ Ar)
    {v : Cube (d + 1)} (hvT : labEquiv j v ∉ T) (hvR : v ∉ Rs) : ¬ ∃ y, J''.Adj v y := by
  rcases hchg v with h | h | ⟨h, hh, rfl⟩ | h
  · rw [h]; rintro ⟨y, hy⟩; exact hvT (hsel v y hy)
  · rcases mem_chg.mp h with ⟨h, -⟩ | ⟨u, -, hu⟩
    · exact absurd h hvR
    · exact absurd (hsel v u hu) hvT
  · exact absurd (hrecv h hh) hvT
  · exact absurd (harm v h) hvT

end X1362
