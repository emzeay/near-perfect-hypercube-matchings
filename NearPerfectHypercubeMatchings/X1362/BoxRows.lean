import X1362.GrayPath

/-!
# Row hosts inside the box

A row host whose interface graph lies in `Q_d` is a subgraph of
`Q_d □ Q_m`, so companions in it are companions in the box host.
-/

namespace X1362

open SimpleGraph

variable {d m : ℕ}

lemma rowHost_le_box {Tr : SimpleGraph (Cube d)} (h : Tr ≤ cubeGraph d) :
    rowHost Tr m ≤ boxHost d m := by
  rintro ⟨a, w⟩ ⟨b, w'⟩ (⟨hab, hw⟩ | ⟨hab, hw⟩)
  · simp only at hab hw; subst hab; exact boxProd_adj.mpr (Or.inr ⟨hw, rfl⟩)
  · simp only at hab hw; subst hw; exact boxProd_adj.mpr (Or.inl ⟨h hab, rfl⟩)

/-- Companions survive enlarging the host. -/
lemma IsCompanionOn.mono_host {V : Type*} {host host' : SimpleGraph V} {W : Finset V}
    {P F : SimpleGraph V} (h : IsCompanionOn host W P F) (hh : host ≤ host') :
    IsCompanionOn host' W P F :=
  ⟨h.le.trans hh, h.pairing, h.disj, h.conn⟩

end X1362
