import X1362.SJ1

/-!
# The selected matching on `Q_{d+1}`

`X1362-proof.md` l. 3077–3088 and 2918–2945. Transport the selected matching
`JL` (sampled edges plus fixed arms) of the erased chart `chartOf M hM j Om`
back to the cube along `labEquiv j` (**`selJ`**). With `M.spanningCoe` as the
old matching, it satisfies the interface of `rearm_reserve` (`FR7`):
a matching (`hJ`), of cube edges (`hJG`), sharing no edge with `M` (`hMJ`),
with `M ⊔ J` acyclic (`hacyc`), and saturating every hole of `M` (`hsat`) at
an outcome of positive weight; holes are unmatched by `M` (`hHM`)
(**`selJ_props`**). An active label is matched iff its copy is covered in the
forest (**`selJ_iff_covered`**).
-/

namespace X1362

open Finset SimpleGraph

variable {d : ℕ}

/-- **The selected matching on `Q_{d+1}`.** -/
def selJ {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
    (Om : Finset (Cube d)) (F : RForest (Lab d ⊕ Lab d)) (L : ℕ)
    (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (arm : Lab d → Lab d) : SimpleGraph (Cube (d + 1)) :=
  ((chartOf M hM j Om).JL F L ω arm).comap (labEquiv j)

namespace ErasedChart

section Cube

variable {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
  (Om : Finset (Cube d)) {β : ℝ} {pp : Lab d → ℝ}
  (W : (chartOf M hM j Om).PWit β pp) (w' : Lab d → Lab d → ℝ)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hws : ∀ a b, 0 < w' a b → 0 < W.p a b) (H : Finset (Lab d ⊕ Lab d))
  (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (arm : Lab d → Lab d)
  (harm : ∀ u ∈ (chartOf M hM j Om).fixedH Om, (arm u = cap u ∨ arm u = (chartOf M hM j Om).rrcv u) ∧
    (arm u).2 ∈ Om ∧ (chartOf M hM j Om).Cov (arm u))
  (harmi : Set.InjOn arm ((chartOf M hM j Om).fixedH Om))

lemma selJ_adj {x y : Cube (d + 1)} :
    (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj x y ↔
      ((chartOf M hM j Om).JL (rfOf par dep hdep H) L ω arm).Adj (labEquiv j x) (labEquiv j y) := Iff.rfl

include hpp hws harm harmi in
/-- **`J` is a matching.** -/
theorem selJ_matching : IsMatchingGraph (selJ hM j Om (rfOf par dep hdep H) L ω arm) := by
  intro x y z hy hz
  exact (labEquiv j).injective
    (JL_matching W w' par dep hdep hpp hws H L ω arm harm harmi _ _ _ hy hz)

include hpp hws harm in
/-- **`J` consists of cube edges.** -/
theorem selJ_le : selJ hM j Om (rfOf par dep hdep H) L ω arm ≤ cubeGraph (d + 1) := by
  intro x y h
  exact (labEquiv_adj_iff j).mp (JL_le W w' par dep hdep hpp hws H L ω arm harm h)

include hpp hws in
/-- **`J` shares no edge with `M`.** -/
theorem selJ_notM {x y : Cube (d + 1)} (h : (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj x y) :
    ¬ M.spanningCoe.Adj x y := by
  rw [Subgraph.spanningCoe_adj, ← chartOf_adj hM j Om]
  exact JL_notM W w' par dep hdep hpp hws H L ω arm h

include hpp hws harm harmi in
/-- **`M ⊔ J` is acyclic.** -/
theorem selJ_acyclic
    (hppc : ∀ v, (chartOf M hM j Om).Act v → (chartOf M hM j Om).Cov v →
      (chartOf M hM j Om).Act ((chartOf M hM j Om).mate v) → pp ((chartOf M hM j Om).mate v) = pp v) :
    (M.spanningCoe ⊔ selJ hM j Om (rfOf par dep hdep H) L ω arm).IsAcyclic := by
  let f : (M.spanningCoe ⊔ selJ hM j Om (rfOf par dep hdep H) L ω arm) →g
      ((chartOf M hM j Om).M ⊔ (chartOf M hM j Om).JL (rfOf par dep hdep H) L ω arm) :=
    ⟨labEquiv j, fun {x y} h => by
      rcases (sup_adj _ _ _ _).mp h with h | h
      · exact (sup_adj _ _ _ _).mpr (Or.inl ((chartOf_adj hM j Om x y).mpr
          (by simpa using h)))
      · exact (sup_adj _ _ _ _).mpr (Or.inr h)⟩
  exact IsAcyclic.comap f (labEquiv j).injective
    (JL_acyclic W w' par dep hdep hpp hws H L ω arm harm harmi hppc)

/-- Holes of `M` are unmatched by `M`. -/
lemma holes_notM {h : Cube (d + 1)} (hh : h ∈ holes M) (u : Cube (d + 1)) : ¬ M.spanningCoe.Adj h u := by
  rw [Subgraph.spanningCoe_adj]
  intro h'
  exact (mem_holes.mp hh) (M.edge_vert h')

include harm in
/-- Every hole of `M` is `J`-matched once every active hole is sampled. -/
theorem selJ_hole_of
    (hsat : ∀ h, (chartOf M hM j Om).Hole h → ∃ u, (selL (rfOf par dep hdep H) L ω).Adj h u)
    {h : Cube (d + 1)} (hh : h ∈ holes M) : ∃ u, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj h u := by
  have hc : ¬ (chartOf M hM j Om).Cov (labEquiv j h) := (chartOf_not_cov_iff hM j Om h).mpr hh
  obtain ⟨u, hu⟩ := JL_hole par dep hdep H L ω arm harm hsat hc
  refine ⟨(labEquiv j).symm u, ?_⟩
  rw [selJ_adj, Equiv.apply_symm_apply]; exact hu

include hpp hws harm in
/-- **The exposed characterization** on the cube: an active vertex (tag not
erased) is `J`-matched iff its copy is covered in the forest. -/
theorem selJ_iff_covered {x : Cube (d + 1)} (hx : (labEquiv j x).2 ∉ Om) :
    (∃ y, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj x y) ↔
      (rfOf par dep hdep H).covered L ω (cp (labEquiv j x)) := by
  rw [← JL_act_iff_covered W w' par dep hdep hpp hws H L ω arm harm hx]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨_, hy⟩
  · rintro ⟨u, hu⟩
    refine ⟨(labEquiv j).symm u, ?_⟩
    rw [selJ_adj, Equiv.apply_symm_apply]; exact hu

include hpp hws harm in
theorem selJ_iff_not_expo {x : Cube (d + 1)} (hx : (labEquiv j x).2 ∉ Om) :
    (∃ y, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj x y) ↔
      ¬ (rfOf par dep hdep H).expo L ω (cp (labEquiv j x)) := by
  rw [selJ_iff_covered hM j Om W w' par dep hdep hpp hws H L ω arm harm hx, RForest.expo_iff, not_not]

include hpp hws harm harmi in
/-- **The selected matching**: the interface of `rearm_reserve` with
`G = cubeGraph (d+1)`, old matching `M.spanningCoe`, `J = selJ`,
`holes = holes M`, at every outcome of positive weight. -/
theorem selJ_props {q : ℕ} (hq : 0 < q) (hw0 : ∀ a b, 0 ≤ w' a b)
    (hroot : ∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
    {x : Lab d ⊕ Lab d → ℝ} {c : ℝ} (hx : (rfOf par dep hdep H).Params x c)
    (hm : ∀ v, ((rfOf par dep hdep H).par v).isSome →
      pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).sel L ω v = true) = X1362.ewt w' par v)
    (hrow : ∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊)
    (hcol : ∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊)
    (hppc : ∀ v, (chartOf M hM j Om).Act v → (chartOf M hM j Om).Cov v →
      (chartOf M hM j Om).Act ((chartOf M hM j Om).mate v) → pp ((chartOf M hM j Om).mate v) = pp v)
    (hω : 0 < pw ((rfOf par dep hdep H).plaw x) ω) :
    let J := selJ hM j Om (rfOf par dep hdep H) L ω arm
    IsMatchingGraph J ∧ J ≤ cubeGraph (d + 1) ∧ (∀ x y, J.Adj x y → ¬ M.spanningCoe.Adj x y) ∧
      (M.spanningCoe ⊔ J).IsAcyclic ∧ (∀ h ∈ holes M, ∀ u, ¬ M.spanningCoe.Adj h u) ∧
      (∀ h ∈ holes M, ∃ u, J.Adj h u) ∧
      (∀ x, (labEquiv j x).2 ∉ Om → ((∃ y, J.Adj x y) ↔ (rfOf par dep hdep H).covered L ω (cp (labEquiv j x)))) := by
  intro J
  refine ⟨selJ_matching hM j Om W w' par dep hdep hpp hws H L ω arm harm harmi,
    selJ_le hM j Om W w' par dep hdep hpp hws H L ω arm harm,
    fun x y h => selJ_notM hM j Om W w' par dep hdep hpp hws H L ω arm h,
    selJ_acyclic hM j Om W w' par dep hdep hpp hws H L ω arm harm harmi hppc,
    fun h hh u => holes_notM hh u, fun h hh => ?_,
    fun x hx => selJ_iff_covered hM j Om W w' par dep hdep hpp hws H L ω arm harm hx⟩
  exact selJ_hole_of hM j Om par dep hdep H L ω arm harm
    (fun h hh => selL_hole W hq w' hw0 par dep hdep hpp hroot hws H hx L hm hrow hcol hω hh) hh

end Cube

end ErasedChart

end X1362
