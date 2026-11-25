import X1362.RepairAug

/-!
# The exact internal unit assignment

`X1362-proof.md` l. 3378–3387. The diffuse repair gives an integral
assignment `x` (even to odd, within the caps) of degree exactly `L0` at
every label. If a seed `Z` is closed under the support of `x` (every altered
edge has both ends in the seed, and the baseline never joins two flats),
then `w₀ = (x + xᵀ)/L0` restricted to `Z` has unit outgoing and unit
incoming weight at every label of `Z`, is symmetric, is supported on edges of
`H` inside `Z`, and is at most `K / L0`.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The internal assignment from an exact repair. -/
noncomputable def wInt (x : V → V → ℕ) (L0 : ℕ) (Z : Finset V) (u v : V) : ℝ :=
  if u ∈ Z ∧ v ∈ Z then ((x u v : ℝ) + x v u) / L0 else 0

open Classical in
/-- **The exact internal unit assignment.** -/
theorem wInt_props (col : V → Bool) (H : SimpleGraph V) (K L0 : ℕ) (hL0 : 0 < L0)
    (hbip : ∀ u v, H.Adj u v → col u ≠ col v)
    (x : V → V → ℕ) (hx : ∀ u v, x u v ≤ capB col H K u v) (hdeg : ∀ u, degB col x u = L0)
    (Z : Finset V) (hZ : ∀ u v, x u v ≠ 0 → (u ∈ Z ↔ v ∈ Z)) :
    (∀ u v, 0 ≤ wInt x L0 Z u v) ∧
    (∀ u v, wInt x L0 Z u v = wInt x L0 Z v u) ∧
    (∀ u v, wInt x L0 Z u v ≤ K / L0) ∧
    (∀ u v, wInt x L0 Z u v ≠ 0 → u ∈ Z ∧ v ∈ Z ∧ H.Adj u v) ∧
    (∀ u ∈ Z, ∑ v, wInt x L0 Z u v = 1) ∧
    (∀ v ∈ Z, ∑ u, wInt x L0 Z u v = 1) := by
  have hL0r : (0 : ℝ) < L0 := by exact_mod_cast hL0
  have hsupp : ∀ u v, x u v ≠ 0 → col u = true ∧ H.Adj u v := by
    intro u v h
    have := hx u v
    unfold capB at this
    split_ifs at this with hc
    · exact hc
    · omega
  have hzero : ∀ u v, x u v ≠ 0 → x v u = 0 := by
    intro u v h
    by_contra h'
    have a := hsupp u v h; have b := hsupp v u h'
    exact hbip u v a.2 (by rw [a.1, b.1])
  have hsymm : ∀ u v, wInt x L0 Z u v = wInt x L0 Z v u := by
    intro u v; unfold wInt
    by_cases h : u ∈ Z ∧ v ∈ Z
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, add_comm]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
  have hw0 : ∀ u v, 0 ≤ wInt x L0 Z u v := by
    intro u v; unfold wInt; split_ifs <;> positivity
  have hsum : ∀ u ∈ Z, ∑ v, wInt x L0 Z u v = 1 := by
    intro u hu
    have hcl : ∀ v, wInt x L0 Z u v = ((x u v : ℝ) + x v u) / L0 := by
      intro v; unfold wInt
      by_cases hv : v ∈ Z
      · rw [if_pos ⟨hu, hv⟩]
      · rw [if_neg (fun h => hv h.2)]
        have h1 : x u v = 0 := by by_contra h; exact hv ((hZ u v h).mp hu)
        have h2 : x v u = 0 := by by_contra h; exact hv ((hZ v u h).mpr hu)
        simp [h1, h2]
    simp only [hcl, ← sum_div, sum_add_distrib]
    rw [div_eq_one_iff_eq hL0r.ne']
    have hd := hdeg u
    unfold degB at hd
    by_cases hc : col u = true
    · rw [if_pos hc] at hd
      have : ∑ v, (x v u : ℝ) = 0 := by
        apply sum_eq_zero; intro v _
        by_contra h
        have := hsupp v u (by exact_mod_cast h)
        exact hbip v u this.2 (by rw [this.1, hc])
      rw [this, add_zero]; exact_mod_cast hd
    · rw [if_neg hc] at hd
      have : ∑ v, (x u v : ℝ) = 0 := by
        apply sum_eq_zero; intro v _
        by_contra h
        exact hc (hsupp u v (by exact_mod_cast h)).1
      rw [this, zero_add]; exact_mod_cast hd
  refine ⟨hw0, hsymm, ?_, ?_, hsum, ?_⟩
  · intro u v; unfold wInt
    split_ifs
    · apply div_le_div_of_nonneg_right _ hL0r.le
      by_cases h : x u v = 0
      · rw [h, Nat.cast_zero, zero_add]
        have := hx v u; unfold capB at this
        have : (x v u : ℝ) ≤ K := by exact_mod_cast this.trans (by split_ifs <;> omega)
        exact this
      · rw [hzero u v h, Nat.cast_zero, add_zero]
        have := hx u v; unfold capB at this
        exact_mod_cast this.trans (by split_ifs <;> omega)
    · positivity
  · intro u v h
    unfold wInt at h
    split_ifs at h with hZuv
    · refine ⟨hZuv.1, hZuv.2, ?_⟩
      by_cases h1 : x u v = 0
      · have h2 : x v u ≠ 0 := by
          intro h2; apply h; rw [h1, h2]; simp
        exact (hsupp v u h2).2.symm
      · exact (hsupp u v h1).2
    · exact absurd rfl h
  · intro v hv
    rw [← hsum v hv]
    exact sum_congr rfl fun u _ => hsymm u v

end X1362
