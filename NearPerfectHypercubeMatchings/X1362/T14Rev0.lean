import X1362.T14Paid

/-!
# The reversal chart (Theorem 14, step 7, second half)

`X1362-proof.md` l. 2196, 2384: thresholds below the median are handled by
the complementary orientation. Transport the chart along the column flip
`cap : (s, x) ↦ (!s, x)`, which exchanges the label parities and keeps every
tag (`ErasedChart.rev`). Activity, erasure counts and orphan tags are
unchanged; coverage, holes and mates are transported.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

lemma cap_cap (v : Lab d) : cap (cap v) = v := flipL_flipL _ _

lemma cap_snd (v : Lab d) : (cap v).2 = v.2 := rfl

lemma cap_flipL (s : Option (Fin d)) (v : Lab d) : cap (flipL s v) = flipL s (cap v) := flipL_comm _ _ _

lemma cap_adj_iff {u v : Lab d} : (labG d).Adj (cap u) (cap v) ↔ (labG d).Adj u v := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have := congrArg cap hs
    rwa [cap_cap, cap_flipL, cap_cap] at this
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, cap_flipL]⟩

/-- The chart transported along `cap`. -/
def rev (C : ErasedChart d) : ErasedChart d where
  M := C.M.comap cap
  hMle := by
    intro u v h
    rw [SimpleGraph.comap_adj] at h
    exact cap_adj_iff.mp (C.hMle h)
  hMm := by
    intro x y z h1 h2
    rw [SimpleGraph.comap_adj] at h1 h2
    exact cap_inj (C.hMm _ _ _ h1 h2)
  hmax := by
    intro u v h
    rcases C.hmax _ _ (cap_adj_iff.mpr h) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨cap w, by rw [SimpleGraph.comap_adj, cap_cap]; exact hw⟩
    · exact Or.inr ⟨cap w, by rw [SimpleGraph.comap_adj, cap_cap]; exact hw⟩
  Om := C.Om

variable (C : ErasedChart d)

lemma rev_Act (v : Lab d) : C.rev.Act v ↔ C.Act v := Iff.rfl

lemma rev_Om : C.rev.Om = C.Om := rfl

lemma rev_MAdj {u v : Lab d} : C.rev.M.Adj (cap u) (cap v) ↔ C.M.Adj u v := by
  show C.M.Adj (cap (cap u)) (cap (cap v)) ↔ _
  rw [cap_cap, cap_cap]

lemma rev_Cov (v : Lab d) : C.rev.Cov (cap v) ↔ C.Cov v := by
  constructor
  · rintro ⟨w, hw⟩
    rw [← cap_cap w] at hw
    exact ⟨cap w, (C.rev_MAdj).mp hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨cap w, (C.rev_MAdj).mpr hw⟩

lemma rev_Hole (v : Lab d) : C.rev.Hole (cap v) ↔ C.Hole v := by
  unfold Hole; rw [rev_Act, rev_Cov]; exact Iff.rfl

lemma rev_mate {v : Lab d} (h : C.Cov v) : C.rev.mate (cap v) = cap (C.mate v) :=
  C.rev.mate_eq ((C.rev_MAdj).mpr (C.mate_adj h))

lemma rev_rho (v : Lab d) : C.rev.rho v = C.rho v := rfl

open Classical in
lemma rev_PO : C.rev.PO = C.PO := by
  unfold PO
  ext t
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨ha, hc, hm⟩, rfl⟩
    rw [← cap_cap v] at hc hm
    rw [C.rev_Cov] at hc
    rw [C.rev_mate hc, rev_Act] at hm
    exact ⟨cap v, ⟨ha, hc, hm⟩, rfl⟩
  · rintro ⟨v, ⟨ha, hc, hm⟩, rfl⟩
    refine ⟨cap v, ⟨ha, (C.rev_Cov v).mpr hc, ?_⟩, rfl⟩
    rw [C.rev_mate hc, rev_Act]; exact hm

lemma sig_cap (v : Lab d) : sig (cap v) = - sig v := by
  unfold sig
  rcases lpar_cases v with h | h
  · rw [lpar_one_of h, h]; simp
  · rw [lpar_zero_of h, h]; simp

open Classical in
lemma rev_holes (e : ZMod 2) :
    (univ.filter fun v : Lab d => C.rev.Hole v ∧ lpar v = e).card =
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = e + 1).card := by
  apply card_bij (fun v _ => cap v)
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rw [← cap_cap v, rev_Hole] at hv
    refine ⟨hv.1, ?_⟩
    rw [← hv.2, lpar_cap, cap_cap]
  · intro a _ b _ h; exact cap_inj h
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine ⟨cap w, ?_, cap_cap w⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨(C.rev_Hole w).mpr hw.1, ?_⟩
    rw [lpar_cap, hw.2, add_assoc]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, add_zero]

end ErasedChart

end X1362
