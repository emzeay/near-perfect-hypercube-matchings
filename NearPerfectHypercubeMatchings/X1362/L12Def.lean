import X1362.T14Brouwer
import X1362.ProbLLL
import X1362.ProbCond

/-!
# Lemma 12: the truncated pointer sampler

`X1362-proof.md` l. 2543–2610. A rooted forest on a finite vertex set is
given by a parent map with a strictly increasing depth. Every vertex `u`
points to one of its children `w` with probability `x_w/(1 - x_u)` (with
`x_u` the weight of its own parent edge), or to nothing. Mandatory vertices
(the set `H`) never point to nothing: a missing pointer is replaced by a
default child (`ptr`). An ordinary pointer is deleted (`clip`) when the
pointed ancestry through its vertex contains at least `L` ordinary vertices
(`oc`). The sample `sel` takes alternate edges from the top of each pointed
chain; `sel0` is the untruncated version.

Also: **`BrouwerConvex`**, Brouwer's theorem for compact convex sets in
`ι → ℝ` (published result, named hypothesis), and its cube form.
-/

namespace X1362

open Finset

/-- **Brouwer's fixed-point theorem** for nonempty compact convex subsets of `ι → ℝ`.
Published result; used as a named hypothesis. -/
def BrouwerConvex : Prop :=
  ∀ (ι : Type) [Fintype ι] (K : Set (ι → ℝ)), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ f : (ι → ℝ) → (ι → ℝ), ContinuousOn f K → Set.MapsTo f K K → ∃ x ∈ K, f x = x

/-- The cube form follows. -/
theorem brouwer_cube (hB : BrouwerConvex) : BrouwerFixedPoint := by
  intro ι _ g hg hmap
  obtain ⟨x, hx, hfx⟩ := hB ι (Metric.closedBall 0 1) (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ g hg.continuousOn (fun x hx => by
      rw [mem_closedBall_zero_iff] at hx ⊢; exact hmap x hx)
  exact ⟨x, mem_closedBall_zero_iff.mp hx, hfx⟩

/-- A rooted forest with a mandatory vertex set. -/
structure RForest (V : Type) [Fintype V] [DecidableEq V] where
  par : V → Option V
  dep : V → ℕ
  hdep : ∀ v u, par v = some u → dep u < dep v
  H : Finset V

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

/-- Children. -/
def ch (u : V) : Finset V := univ.filter fun v => F.par v = some u

/-- The weight of the parent edge (zero at a root). -/
def up (x : V → ℝ) (v : V) : ℝ := if (F.par v).isSome then x v else 0

/-- The pointer law at `u`. -/
noncomputable def plaw (x : V → ℝ) (u : V) : Option V → ℝ
  | none => 1 - ∑ w ∈ F.ch u, x w / (1 - F.up x u)
  | some w => if F.par w = some u then x w / (1 - F.up x u) else 0

open Classical in
/-- A default child. -/
noncomputable def dflt (u : V) : Option V := if h : (F.ch u).Nonempty then some h.choose else none

open Classical in
/-- The sanitized pointer. -/
noncomputable def ptr (ω : V → Option V) (u : V) : Option V :=
  match ω u with
  | some w => if F.par w = some u then some w else if u ∈ F.H then F.dflt u else none
  | none => if u ∈ F.H then F.dflt u else none

open Classical in
/-- The number of ordinary vertices on the pointed ancestry through `v`. -/
noncomputable def oc (ω : V → Option V) (v : V) : ℕ :=
  (if v ∈ F.H then 0 else 1) + match h : F.par v with
    | none => 0
    | some u => if F.ptr ω u = some v then oc ω u else 0
termination_by F.dep v
decreasing_by exact F.hdep v u h

/-- A clipped pointer. -/
def clip (L : ℕ) (ω : V → Option V) (u : V) : Prop := u ∉ F.H ∧ L ≤ F.oc ω u

open Classical in
/-- **The truncated sample**: `sel ω v` says the edge from `v` to its parent is selected. -/
noncomputable def sel (L : ℕ) (ω : V → Option V) (v : V) : Bool :=
  match h : F.par v with
  | none => false
  | some u => decide (F.ptr ω u = some v ∧ ¬ F.clip L ω u) && !(sel L ω u)
termination_by F.dep v
decreasing_by exact F.hdep v u h

open Classical in
/-- The untruncated sample. -/
noncomputable def sel0 (ω : V → Option V) (v : V) : Bool :=
  match h : F.par v with
  | none => false
  | some u => decide (F.ptr ω u = some v) && !(sel0 ω u)
termination_by F.dep v
decreasing_by exact F.hdep v u h

/-- A covered vertex. -/
def covered (L : ℕ) (ω : V → Option V) (v : V) : Prop :=
  F.sel L ω v = true ∨ ∃ w, F.par w = some v ∧ F.sel L ω w = true

lemma sel_root {L : ℕ} {ω : V → Option V} {v : V} (h : F.par v = none) : F.sel L ω v = false := by
  rw [sel]; split
  · rfl
  · rename_i u hu; rw [h] at hu; exact absurd hu (by simp)

lemma sel_par {L : ℕ} {ω : V → Option V} {v u : V} (h : F.par v = some u) :
    F.sel L ω v = true ↔ (F.ptr ω u = some v ∧ ¬ F.clip L ω u) ∧ F.sel L ω u = false := by
  classical
  rw [sel]; split
  · rename_i hu; rw [h] at hu; exact absurd hu (by simp)
  · rename_i u' hu
    rw [h] at hu; cases hu
    simp

lemma sel0_root {ω : V → Option V} {v : V} (h : F.par v = none) : F.sel0 ω v = false := by
  rw [sel0]; split
  · rfl
  · rename_i u hu; rw [h] at hu; exact absurd hu (by simp)

lemma sel0_par {ω : V → Option V} {v u : V} (h : F.par v = some u) :
    F.sel0 ω v = true ↔ F.ptr ω u = some v ∧ F.sel0 ω u = false := by
  classical
  rw [sel0]; split
  · rename_i hu; rw [h] at hu; exact absurd hu (by simp)
  · rename_i u' hu
    rw [h] at hu; cases hu
    simp

lemma oc_root {ω : V → Option V} {v : V} (h : F.par v = none) :
    F.oc ω v = if v ∈ F.H then 0 else 1 := by
  classical
  rw [oc]
  have : (match hp : F.par v with
      | none => 0
      | some u => if F.ptr ω u = some v then F.oc ω u else 0) = 0 := by
    split
    · rfl
    · rename_i u hu; rw [h] at hu; exact absurd hu (by simp)
  rw [this, add_zero]

lemma oc_par {ω : V → Option V} {v u : V} (h : F.par v = some u) :
    F.oc ω v = (if v ∈ F.H then 0 else 1) + if F.ptr ω u = some v then F.oc ω u else 0 := by
  classical
  rw [oc]
  have : (match hp : F.par v with
      | none => 0
      | some u => if F.ptr ω u = some v then F.oc ω u else 0) =
      if F.ptr ω u = some v then F.oc ω u else 0 := by
    split
    · rename_i hu; rw [h] at hu; exact absurd hu (by simp)
    · rename_i u' hu
      rw [h] at hu; cases hu; rfl
  rw [this]

lemma ptr_child {ω : V → Option V} {u w : V} (h : F.ptr ω u = some w) : F.par w = some u := by
  classical
  have hd : ∀ w, F.dflt u = some w → F.par w = some u := by
    intro w hw; unfold dflt at hw; split_ifs at hw with h3
    cases hw; exact (mem_filter.mp h3.choose_spec).2
  unfold ptr at h
  split at h <;> split_ifs at h <;> first | (cases h; assumption) | exact hd _ h | exact absurd h (by simp)

lemma ptr_mand {ω : V → Option V} {u : V} (hu : u ∈ F.H) (hch : (F.ch u).Nonempty) : (F.ptr ω u).isSome := by
  classical
  unfold ptr
  have hd : (F.dflt u).isSome := by unfold dflt; rw [dif_pos hch]; rfl
  split
  · split_ifs <;> simp_all
  · simp_all

/-- **The sample is a matching**: two selected edges at a common parent coincide. -/
lemma sel_unique {L : ℕ} {ω : V → Option V} {v w u : V} (hv : F.par v = some u) (hw : F.par w = some u)
    (hsv : F.sel L ω v = true) (hsw : F.sel L ω w = true) : v = w := by
  have h1 := ((F.sel_par hv).mp hsv).1.1
  have h2 := ((F.sel_par hw).mp hsw).1.1
  rw [h1] at h2; exact Option.some_injective _ h2

/-- A selected edge is not adjacent to the selected parent edge. -/
lemma sel_not_par {L : ℕ} {ω : V → Option V} {v u : V} (hv : F.par v = some u) (hsv : F.sel L ω v = true) :
    F.sel L ω u = false := ((F.sel_par hv).mp hsv).2

/-- **Mandatory vertices are covered** in every outcome. -/
theorem mand_covered {L : ℕ} (ω : V → Option V) {h : V} (hh : h ∈ F.H) (hch : (F.ch h).Nonempty) :
    F.covered L ω h := by
  by_cases hs : F.sel L ω h = true
  · exact Or.inl hs
  · right
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (F.ptr_mand (ω := ω) hh hch)
    have hpw := F.ptr_child hw
    refine ⟨w, hpw, (F.sel_par hpw).mpr ⟨⟨hw, fun hc => hc.1 hh⟩, by simpa using hs⟩⟩

end RForest

end X1362
