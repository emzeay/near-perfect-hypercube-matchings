import X1362.PhaseCount
import X1362.GluingPairs

/-!
# No weak axis inside a weak slab

`X1362-proof.md` l. 3176–3187 and 3300–3305. If all but `ε 2^{N-1}` labels
of one parity class of a cube are left unmatched by a matching `Ms` (in a
weak `j`-slab, the labels matched along the weak phase of `j` are not
matched inside the slab), then no phase of any axis has more than
`ε 2^{N-1}` rungs in `Ms` (**`phase_le_of_class`**): every rung has one
endpoint in the class. With `ε = 1/100` this is the `hnoweak` bound
`99/100 · 2^N/4` (**`noweak_of_class`**).
-/

namespace X1362

open Finset

variable {N : ℕ}

open Classical in
/-- **Rungs of a phase through one parity class.** -/
theorem phase_le_of_class (Ms : SimpleGraph (Cube N)) (hM : IsMatchingGraph Ms) (b : Bool) (i : Fin N)
    (c : Bool) :
    ((phaseSet i c).filter fun x => Ms.Adj x (flip i x)).card ≤
      (univ.filter fun y : Cube N => decide (IsEven y) = b ∧ ∃ z, Ms.Adj y z).card := by
  set f : Cube N → Cube N := fun x => if decide (IsEven x) = b then x else flip i x
  have hpar : ∀ x, IsEven (flip i x) ↔ ¬ IsEven x := fun x => isEven_flip i x
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases h : decide (IsEven x) = b
    · simp only [f, h, ↓reduceIte]; exact ⟨by simpa using h, flip i x, hx2⟩
    · simp only [f, h, ↓reduceIte]
      refine ⟨?_, x, hx2.symm⟩
      cases b <;> simp_all [hpar]
  · intro x hx x' hx' he
    have hxe : IsEven x := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2.1
    have hxe' : IsEven x' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx')).1).2.1
    -- both are even, so both take the same branch
    have hb : decide (IsEven x) = decide (IsEven x') := by simp [hxe, hxe']
    simp only [f] at he
    by_cases h : decide (IsEven x) = b
    · rw [if_pos h, if_pos (hb ▸ h)] at he; exact he
    · rw [if_neg h, if_neg (hb ▸ h)] at he
      have := congrArg (flip i) he; rwa [flip_flip, flip_flip] at this

open Classical in
/-- **No weak axis in a slab whose class is almost unmatched.** -/
theorem noweak_of_class (Ms : SimpleGraph (Cube N)) (hM : IsMatchingGraph Ms) (b : Bool)
    (hcl : ((univ.filter fun y : Cube N => decide (IsEven y) = b ∧ ∃ z, Ms.Adj y z).card : ℝ) ≤
      1 / 100 * 2 ^ (N - 1)) (hN : 1 ≤ N) (i : Fin N) (c : Bool) :
    (((phaseSet i c).filter fun x => Ms.Adj x (flip i x)).card : ℝ) ≤ 99 / 100 * (2 ^ N / 4) := by
  have h1 : (((phaseSet i c).filter fun x => Ms.Adj x (flip i x)).card : ℝ) ≤
      (univ.filter fun y : Cube N => decide (IsEven y) = b ∧ ∃ z, Ms.Adj y z).card := by
    exact_mod_cast phase_le_of_class Ms hM b i c
  have h2 : (2 : ℝ) ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : (0 : ℝ) ≤ 2 ^ (N - 1) := by positivity
  rw [h2]; linarith

end X1362
