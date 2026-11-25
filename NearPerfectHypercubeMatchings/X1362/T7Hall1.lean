import X1362.T7Plan
import X1362.HallTest

/-!
# Theorem 7, stage H: base halves, phases, terminal rows, blocked interfaces

`sparse-signed-completion.md` l. 165–222.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ}

/-! ## Base halves and physical phases -/

/-- The rows of the base phase of the half `(i, β)`: even rows inside the half
and odd rows outside it. -/
def InBasePhase {d : ℕ} (i : Fin d) (β : Bool) (ρ : Cube d) : Prop :=
  (IsEven ρ ∧ ρ i = β) ∨ (¬ IsEven ρ ∧ ρ i ≠ β)

/-- The physical phase parity corresponding to the base half `(i, β)` at
buffer parity `q`. -/
def phaseOf (β q : Bool) : Bool := decide (β = !q)

lemma parity_update_false (x : Cube n) (I : Fin n) :
    parity (Function.update x I false) = parity x + (if x I then 1 else 0) := by
  unfold parity
  rw [← Finset.add_sum_erase _ _ (mem_univ I), ← Finset.add_sum_erase _ _ (mem_univ I)]
  have : ∑ k ∈ univ.erase I, (if Function.update x I false k then (1 : ZMod 2) else 0) =
      ∑ k ∈ univ.erase I, (if x k then (1 : ZMod 2) else 0) := by
    apply sum_congr rfl; intro k hk
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [this, Function.update_self]
  generalize ∑ k ∈ univ.erase I, (if x k then (1 : ZMod 2) else 0) = c
  cases x I <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring_nf
  revert c; decide

lemma baseProj_apply (S : Finset (Fin n)) (x : Cube n) (i : Fin S.card) :
    baseProj S x i = x (baseEquiv S i) := rfl

/-- **Correspondence** (l. 194–199, 205–212): at buffer parity `q`, a label lies
in the physical phase `(I, phaseOf β q)`, `I` the base coordinate `i`, exactly
when its row lies in the base phase of `(i, β)`. -/
theorem inPhase_iff_inBasePhase (S : Finset (Fin n)) (i : Fin S.card) (β q : Bool)
    {x : Cube n} (hx : IsEven (bufProj S x) ↔ q = true) :
    inPhase (baseEquiv S i) (phaseOf β q) x ↔ InBasePhase i β (baseProj S x) := by
  unfold inPhase outEven InBasePhase phaseOf
  simp only [isEven_iff_parity] at hx ⊢
  rw [parity_update_false, parity_split S x]
  have hxi : x (baseEquiv S i : Fin n) = baseProj S x i := rfl
  rw [hxi]
  -- reduce to the parities of the base, the buffer, and the base bit
  have hb : parity (bufProj S x) = if q then 0 else 1 := by
    rcases zmod2_cases (parity (bufProj S x)) with h | h <;> cases q <;> simp_all
  rw [hb]
  rcases zmod2_cases (parity (baseProj S x)) with h | h <;> rw [h] <;>
    cases hxi : baseProj S x i <;> cases β <;> cases q <;> decide

/-- Flipping a coordinate other than `I` changes the phase of a label. -/
lemma inPhase_flip_other {I j : Fin n} (hij : j ≠ I) (e : Bool) (x : Cube n) :
    inPhase I e (flip j x) ↔ ¬ inPhase I e x := by
  unfold inPhase outEven
  have : Function.update (flip j x) I false = flip j (Function.update x I false) := by
    funext k
    by_cases hk : k = I
    · subst hk; simp [Function.update_self, flip_apply_ne (Ne.symm hij)]
    · rw [Function.update_of_ne hk]
      by_cases hkj : k = j
      · subst hkj; simp [flip_apply_self, Function.update_of_ne hk]
      · simp [flip_apply_ne hkj, Function.update_of_ne hk]
  rw [this, isEven_flip]
  cases e <;> simp

/-- The two phases on an axis have opposite demands. -/
lemma demand_add (H A : Finset (Cube n)) {s : ℤ} (hs : (H.card : ℤ) - A.card = 2 * s)
    (I : Fin n) (e : Bool) : demand H A s I e + demand H A s I (!e) = 0 := by
  classical
  unfold demand
  have h1 := card_filter_add_card_filter_not (s := H) (inPhase I e)
  have h2 := card_filter_add_card_filter_not (s := A) (inPhase I e)
  have e1 : (H.filter fun x => ¬ inPhase I e x) = H.filter (inPhase I (!e)) := by
    ext x; simp only [mem_filter, inPhase]; cases e <;> simp
  have e2 : (A.filter fun x => ¬ inPhase I e x) = A.filter (inPhase I (!e)) := by
    ext x; simp only [mem_filter, inPhase]; cases e <;> simp
  rw [e1] at h1; rw [e2] at h2
  push_cast [← h1, ← h2] at hs ⊢
  linarith

end X1362
