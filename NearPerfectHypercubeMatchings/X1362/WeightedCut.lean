import X1362.NearHalf

/-!
# The weighted degree identity

`flat-reserve.md` l. 122–131 and `X1362-proof.md` l. 3257–3262. On the
nonreserve chart give every edge weight one and add `r(x)/t` on each
thickening edge above the background address `x`; the weighted degree is
then exactly `N`. Generically: for a symmetric bipartite weight `w`
supported on `NR` with constant weighted degree `Nw`, sources `S` (even) and
targets `T` (odd) satisfy `p0 - r0 = Nw (|S| - |T|)`, where `p0` and `r0` are
the weighted forward and reverse boundary counts.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The weighted forward count from `S` to the odd part of `NR` outside `T`. -/
noncomputable def wFwd (col : V → Bool) (NR : Finset V) (w : V → V → ℝ) (S T : Finset V) : ℝ :=
  ∑ v ∈ S, ∑ u ∈ (NR.filter fun u => col u = false) \ T, w v u

open Classical in
/-- **The weighted identity.** -/
theorem wFwd_sub_wRev (col : V → Bool) (NR : Finset V) (w : V → V → ℝ) (Nw : ℝ)
    (hsymm : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, w u v ≠ 0 → u ∈ NR ∧ v ∈ NR ∧ col u ≠ col v)
    (hdeg : ∀ v ∈ NR, ∑ u, w v u = Nw) (S T : Finset V)
    (hS : ∀ v ∈ S, v ∈ NR ∧ col v = true) (hT : ∀ v ∈ T, v ∈ NR ∧ col v = false) :
    wFwd col NR w S T - wFwd (fun v => !col v) NR w T S = Nw * (S.card - T.card) := by
  have hsplit : ∀ v, col v = true → ∀ (X : Finset V), (∀ x ∈ X, x ∈ NR ∧ col x = false) →
      ∑ u, w v u = ∑ u ∈ X, w v u + ∑ u ∈ (NR.filter fun u => col u = false) \ X, w v u := by
    intro v hv X hX
    rw [← sum_subset (subset_univ (X ∪ ((NR.filter fun u => col u = false) \ X)))]
    · rw [sum_union]
      exact Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 hx
    · intro u _ hu
      by_contra hne
      obtain ⟨-, huNR, hcol⟩ := hsupp v u hne
      apply hu
      by_cases hx : u ∈ X
      · exact mem_union_left _ hx
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨huNR, ?_⟩, hx⟩)
        rw [hv] at hcol; simpa using hcol.symm
  have hsplit' : ∀ v, col v = false → ∀ (X : Finset V), (∀ x ∈ X, x ∈ NR ∧ col x = true) →
      ∑ u, w v u = ∑ u ∈ X, w v u + ∑ u ∈ (NR.filter fun u => (!col u) = false) \ X, w v u := by
    intro v hv X hX
    rw [← sum_subset (subset_univ (X ∪ ((NR.filter fun u => (!col u) = false) \ X)))]
    · rw [sum_union]
      exact Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 hx
    · intro u _ hu
      by_contra hne
      obtain ⟨-, huNR, hcol⟩ := hsupp v u hne
      apply hu
      by_cases hx : u ∈ X
      · exact mem_union_left _ hx
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨huNR, ?_⟩, hx⟩)
        rw [hv] at hcol; simp only [Bool.not_eq_false']; simpa using hcol.symm
  have h1 : (S.card : ℝ) * Nw = ∑ v ∈ S, ∑ u ∈ T, w v u + wFwd col NR w S T := by
    unfold wFwd
    rw [← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl; intro v hv
    rw [← hdeg v (hS v hv).1]
    exact hsplit v (hS v hv).2 T hT
  have h2 : (T.card : ℝ) * Nw = ∑ v ∈ T, ∑ u ∈ S, w v u + wFwd (fun v => !col v) NR w T S := by
    unfold wFwd
    rw [← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl; intro v hv
    rw [← hdeg v (hT v hv).1]
    exact hsplit' v (hT v hv).2 S hS
  have h3 : ∑ v ∈ S, ∑ u ∈ T, w v u = ∑ v ∈ T, ∑ u ∈ S, w v u := by
    rw [sum_comm]; apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _; exact hsymm _ _
  linarith

end X1362
