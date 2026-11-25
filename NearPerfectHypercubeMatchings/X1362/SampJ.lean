import X1362.ST4
import X1362.Acyc

/-!
# The sampled matching on the labels

`X1362-proof.md` l. 3077–3088. An outcome `ω` of the forest sampler on the
two copies `Lab d ⊕ Lab d` selects edges `inl a — inr b`; these are pairs
`(a, b)` of the rounded concentrated layer. `selL` is the resulting graph on
the labels. It is a matching (**`selL_matching`**), every edge is a free
physical arc of the chart from an even to an odd label (**`sE_parc`**), and a
covered copy has a selected edge (`covered_sE_inl/inr`). At an outcome of
positive weight every old hole is saturated (**`selL_hole`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

/-- A selected edge from the even copy `inl a` to the odd copy `inr b`. -/
def sE (F : RForest (Lab d ⊕ Lab d)) (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (a b : Lab d) : Prop :=
  (F.par (Sum.inl a) = some (Sum.inr b) ∧ F.sel L ω (Sum.inl a) = true) ∨
  (F.par (Sum.inr b) = some (Sum.inl a) ∧ F.sel L ω (Sum.inr b) = true)

/-- The sampled matching on the labels. -/
def selL (F : RForest (Lab d ⊕ Lab d)) (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) :
    SimpleGraph (Lab d) where
  Adj x y := x ≠ y ∧ (sE F L ω x y ∨ sE F L ω y x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma pPr_zero_not {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x)
    {E : (∀ i, Ω i) → Prop} (h : pPr p E = 0) {ω : ∀ i, Ω i} (hω : 0 < pw p ω) : ¬ E ω := by
  classical
  intro hE
  unfold pPr pE at h
  have hle : pw p ω * (if E ω then (1 : ℝ) else 0) ≤ ∑ ω', pw p ω' * (if E ω' then (1 : ℝ) else 0) :=
    single_le_sum (f := fun ω' => pw p ω' * (if E ω' then (1 : ℝ) else 0))
      (fun ω' _ => mul_nonneg (pw_nonneg hp0 ω') (by split_ifs <;> norm_num)) (mem_univ ω)
  simp only [hE, ↓reduceIte, mul_one] at hle
  linarith

variable (W : C.PWit β pp) (w' : Lab d → Lab d → ℝ)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hws : ∀ a b, 0 < w' a b → 0 < W.p a b) (H : Finset (Lab d ⊕ Lab d))

include hpp hws in
/-- **Selected edges are free physical arcs**, even to odd. -/
theorem sE_parc {L : ℕ} {ω} {a b : Lab d} (h : sE (rfOf par dep hdep H) L ω a b) : C.PArc a b := by
  have hw : 0 < w' a b := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · have := hpp _ _ h; simpa [pairW] using this
    · have := hpp _ _ h; simpa [pairW] using this
  exact W.p_supp a b (hws a b hw).ne'

include hpp hws in
/-- **The sampled graph is a matching.** -/
theorem selL_matching (L : ℕ) (ω) : IsMatchingGraph (selL (rfOf par dep hdep H) L ω) := by
  set F := rfOf par dep hdep H
  have hpar : ∀ {x y z : Lab d}, sE F L ω x y → sE F L ω z x → False := by
    intro x y z h1 h2
    have e1 := (sE_parc W w' par dep hdep hpp hws H h1).2.2.1
    have e2 := (sE_parc W w' par dep hdep hpp hws H h2).2.2.1
    have := lpar_one_of_adj' e2 (sE_parc W w' par dep hdep hpp hws H h2).2.2.2.1
    rw [e1] at this; exact absurd this (by decide)
  intro x y z ⟨_, hy⟩ ⟨_, hz⟩
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · -- both at the even copy `inl x`
    rcases hy with ⟨py, sy⟩ | ⟨py, sy⟩ <;> rcases hz with ⟨pz, sz⟩ | ⟨pz, sz⟩
    · rw [py] at pz; exact Sum.inr_injective (Option.some_injective _ pz)
    · have := F.sel_not_par pz sz; rw [sy] at this; exact absurd this (by simp)
    · have := F.sel_not_par py sy; rw [sz] at this; exact absurd this (by simp)
    · exact Sum.inr_injective (F.sel_unique py pz sy sz)
  · exact (hpar hy hz).elim
  · exact (hpar hz hy).elim
  · -- both at the odd copy `inr x`
    rcases hy with ⟨py, sy⟩ | ⟨py, sy⟩ <;> rcases hz with ⟨pz, sz⟩ | ⟨pz, sz⟩
    · exact Sum.inl_injective (F.sel_unique py pz sy sz)
    · have := F.sel_not_par py sy; rw [sz] at this; exact absurd this (by simp)
    · have := F.sel_not_par pz sz; rw [sy] at this; exact absurd this (by simp)
    · rw [py] at pz; exact Sum.inl_injective (Option.some_injective _ pz)

include hpp in
/-- A covered even copy has a selected edge. -/
theorem covered_sE_inl {L : ℕ} {ω} {a : Lab d} (h : (rfOf par dep hdep H).covered L ω (Sum.inl a)) :
    ∃ b, sE (rfOf par dep hdep H) L ω a b := by
  set F := rfOf par dep hdep H
  rcases h with h | ⟨w, hw, hsw⟩
  · cases hpa : F.par (Sum.inl a) with
    | none => rw [F.sel_root hpa] at h; exact absurd h (by simp)
    | some u =>
      have := hpp _ _ hpa
      rcases u with u | b
      · simp [pairW] at this
      · exact ⟨b, Or.inl ⟨hpa, h⟩⟩
  · have := hpp _ _ hw
    rcases w with w | b
    · simp [pairW] at this
    · exact ⟨b, Or.inr ⟨hw, hsw⟩⟩

include hpp in
/-- A covered odd copy has a selected edge. -/
theorem covered_sE_inr {L : ℕ} {ω} {b : Lab d} (h : (rfOf par dep hdep H).covered L ω (Sum.inr b)) :
    ∃ a, sE (rfOf par dep hdep H) L ω a b := by
  set F := rfOf par dep hdep H
  rcases h with h | ⟨w, hw, hsw⟩
  · cases hpb : F.par (Sum.inr b) with
    | none => rw [F.sel_root hpb] at h; exact absurd h (by simp)
    | some u =>
      have := hpp _ _ hpb
      rcases u with a | u
      · exact ⟨a, Or.inr ⟨hpb, h⟩⟩
      · simp [pairW] at this
  · have := hpp _ _ hw
    rcases w with a | w
    · exact ⟨a, Or.inl ⟨hw, hsw⟩⟩
    · simp [pairW] at this

end ErasedChart

end X1362
