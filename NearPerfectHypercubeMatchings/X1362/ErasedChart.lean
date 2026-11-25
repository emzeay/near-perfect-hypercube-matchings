import X1362.Entropy5
import X1362.CubeTools
import X1362.GluingPairs

/-!
# The erased chart

`X1362-proof.md` l. 1575–1606. Labels of `Q_n` with a fixed axis `j` are
pairs `(slab, tag)` with `tag ∈ Q_d`, `d = n - 1`. Physical edges are
transverse (same slab, adjacent tags) or column edges (same tag, the two
slabs). `flipL s` flips the slab (`s = none`) or tag coordinate `i`
(`s = some i`); every physical edge is `v — flipL s v`.

An `ErasedChart` is a maximal matching `M` of this graph (holes are
independent) and a set `Om` of erased tags. Active labels have tags outside
`Om`; holes are active unmatched labels; `ρ(v)` counts erased tags adjacent
to the tag of `v`.
-/

namespace X1362

open Finset

variable {d : ℕ}

/-- Labels: slab bit and tag. -/
abbrev Lab (d : ℕ) := Bool × Cube d

/-- Flip a physical coordinate: the slab (`none`) or a tag coordinate. -/
def flipL : Option (Fin d) → Lab d → Lab d
  | none, v => (!v.1, v.2)
  | some i, v => (v.1, flip i v.2)

@[simp] lemma flipL_none (v : Lab d) : flipL none v = (!v.1, v.2) := rfl
@[simp] lemma flipL_some (i : Fin d) (v : Lab d) : flipL (some i) v = (v.1, flip i v.2) := rfl

lemma flipL_flipL (s : Option (Fin d)) (v : Lab d) : flipL s (flipL s v) = v := by
  cases s <;> simp [flip_flip]

lemma flipL_comm (s t : Option (Fin d)) (v : Lab d) : flipL s (flipL t v) = flipL t (flipL s v) := by
  cases s <;> cases t <;> simp [flip_comm]

lemma flipL_ne (s : Option (Fin d)) (v : Lab d) : flipL s v ≠ v := by
  cases s with
  | none => simp [Prod.ext_iff]
  | some i => simp only [flipL_some, ne_eq, Prod.ext_iff, true_and]; exact flip_ne_self i v.2

lemma flipL_inj_dir {s t : Option (Fin d)} {v : Lab d} (h : flipL s v = flipL t v) : s = t := by
  cases s <;> cases t
  · rfl
  · simp [Prod.ext_iff] at h
  · simp [Prod.ext_iff] at h
  · rename_i i i'
    simp only [flipL_some, Prod.mk.injEq, true_and] at h
    congr 1
    by_contra hne
    have := congrFun h i
    rw [flip_apply_self, flip_apply_ne hne] at this
    simp at this

/-- Physical adjacency. -/
def labG (d : ℕ) : SimpleGraph (Lab d) where
  Adj u v := ∃ s, v = flipL s u
  symm := ⟨fun u v ⟨s, hs⟩ => ⟨s, by rw [hs, flipL_flipL]⟩⟩
  loopless := ⟨fun u ⟨s, hs⟩ => flipL_ne s u hs.symm⟩

/-- Physical parity of a label. -/
def lpar (v : Lab d) : ZMod 2 := parity v.2 + (if v.1 then 1 else 0)

lemma lpar_flipL (s : Option (Fin d)) (v : Lab d) : lpar (flipL s v) = lpar v + 1 := by
  cases s with
  | none =>
    obtain ⟨b, t⟩ := v
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    cases b
    · simp [lpar]
    · simp only [lpar, flipL_none, Bool.not_true, Bool.false_eq_true, if_false, if_true, add_zero]
      rw [add_assoc, h2, add_zero]
  | some i => simp only [lpar, flipL_some, parity_flip]; abel

lemma lpar_adj {u v : Lab d} (h : (labG d).Adj u v) : lpar v = lpar u + 1 := by
  obtain ⟨s, rfl⟩ := h; exact lpar_flipL s u

/-- The erased chart. -/
structure ErasedChart (d : ℕ) where
  M : SimpleGraph (Lab d)
  hMle : M ≤ labG d
  hMm : IsMatchingGraph M
  hmax : ∀ u v, (labG d).Adj u v → (∃ w, M.Adj u w) ∨ (∃ w, M.Adj v w)
  Om : Finset (Cube d)

namespace ErasedChart

variable (C : ErasedChart d)

/-- Active labels. -/
def Act (v : Lab d) : Prop := v.2 ∉ C.Om

/-- Covered labels (by the old matching). -/
def Cov (v : Lab d) : Prop := ∃ w, C.M.Adj v w

/-- Active holes. -/
def Hole (v : Lab d) : Prop := C.Act v ∧ ¬ C.Cov v

open Classical in
/-- The number of erased tags adjacent to the tag of `v`. -/
noncomputable def rho (v : Lab d) : ℕ := (univ.filter fun i : Fin d => flip i v.2 ∈ C.Om).card

lemma holes_indep {u v : Lab d} (hu : C.Hole u) (hv : C.Hole v) : ¬ (labG d).Adj u v := by
  intro h
  rcases C.hmax u v h with h1 | h1
  · exact hu.2 h1
  · exact hv.2 h1

lemma mate_unique {v w w' : Lab d} (h1 : C.M.Adj v w) (h2 : C.M.Adj v w') : w = w' := C.hMm _ _ _ h1 h2

lemma mate_dir {v w : Lab d} (h : C.M.Adj v w) : ∃ s, w = flipL s v := C.hMle h

open Classical in
/-- The old mate of a covered label (an arbitrary label otherwise). -/
noncomputable def mate (v : Lab d) : Lab d := if h : C.Cov v then h.choose else v

lemma mate_adj {v : Lab d} (h : C.Cov v) : C.M.Adj v (C.mate v) := by
  unfold mate; rw [dif_pos h]; exact h.choose_spec

lemma mate_eq {v w : Lab d} (h : C.M.Adj v w) : C.mate v = w :=
  C.mate_unique (C.mate_adj ⟨w, h⟩) h

lemma mate_mate {v : Lab d} (h : C.Cov v) : C.mate (C.mate v) = v :=
  C.mate_eq (C.mate_adj h).symm

lemma cov_mate {v : Lab d} (h : C.Cov v) : C.Cov (C.mate v) := ⟨v, (C.mate_adj h).symm⟩

open Classical in
/-- The direction of the old edge at a covered label. -/
noncomputable def mdir (v : Lab d) : Option (Fin d) :=
  if h : C.Cov v then (C.mate_dir (C.mate_adj h)).choose else none

lemma mate_eq_flip {v : Lab d} (h : C.Cov v) : C.mate v = flipL (C.mdir v) v := by
  unfold mdir; rw [dif_pos h]; exact (C.mate_dir (C.mate_adj h)).choose_spec

lemma mdir_mate {v : Lab d} (h : C.Cov v) : C.mdir (C.mate v) = C.mdir v := by
  have h1 := C.mate_eq_flip (C.cov_mate h)
  rw [C.mate_mate h] at h1
  have h2 := C.mate_eq_flip h
  rw [h2] at h1
  have h3 : flipL (C.mdir v) (flipL (C.mdir v) v) = v := flipL_flipL _ _
  rw [← h2] at h1 h3
  exact flipL_inj_dir (h1.symm.trans h3.symm)

end ErasedChart

end X1362
