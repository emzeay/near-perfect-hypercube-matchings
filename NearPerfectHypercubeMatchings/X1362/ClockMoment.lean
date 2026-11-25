import X1362.ClockHax3
import X1362.MomentBalance

/-!
# Moments in the clock opening

`clock-opening.md` l. 137–150 and l. 152–162. A host edge of the box that is
not along an inner axis `j` negates the parity moment and the `j`-moment.
Sets closed under a sign-reversing involution have zero moment.
-/

namespace X1362

open Finset SimpleGraph

variable {d m : ℕ}

/-- A box edge not along any inner axis of `J`. -/
def Transv (J : Finset (Fin m)) (p q : Cube d × Cube m) : Prop :=
  ∀ j ∈ J, ¬ (p.1 = q.1 ∧ q.2 = flip j p.2)

/-- Moments preserved by the clock: parity and the axes of `J`. -/
def KeptMom (J : Finset (Fin m)) (k : Option (Fin m)) : Prop := k = none ∨ ∃ j ∈ J, k = some j

lemma moment_flip_outer (i : Fin d) (x : Cube d) (w : Cube m) (k : Option (Fin m)) :
    moment (flip i x) w k = - moment x w k := by
  cases k <;> simp [moment, psgn_flip]

lemma moment_flip_inner {i : Fin m} (x : Cube d) (w : Cube m) {k : Option (Fin m)}
    (hk : k ≠ some i) : moment x (flip i w) k = - moment x w k := by
  rcases k with _ | j
  · simp [moment, psgn_flip]
  · have hji : j ≠ i := fun h => hk (by rw [h])
    simp [moment, psgn_flip, flip_apply_ne hji]

/-- **Transverse edges negate the kept moments.** -/
lemma moment_neg_of_adj {J : Finset (Fin m)} {p q : Cube d × Cube m} (h : (boxHost d m).Adj p q)
    (ht : Transv J p q) {k : Option (Fin m)} (hk : KeptMom J k) :
    moment q.1 q.2 k = - moment p.1 p.2 k := by
  rcases p with ⟨x, w⟩
  rcases q with ⟨x', w'⟩
  rcases boxProd_adj.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h1
    simp only at h2; subst h2
    exact moment_flip_outer i x w k
  · obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h1
    simp only at h2; subst h2
    apply moment_flip_inner
    rintro rfl
    rcases hk with h | ⟨j', hj, h⟩
    · exact absurd h (by simp)
    · cases h; exact ht _ hj ⟨rfl, rfl⟩

/-- **Zero sum under a sign-reversing involution.** -/
lemma sum_eq_zero_of_invol {α : Type*} [DecidableEq α] (Z : Finset α) (f : α → α) (F : α → ℤ)
    (hf : ∀ z ∈ Z, f z ∈ Z ∧ f z ≠ z ∧ f (f z) = z ∧ F (f z) = - F z) : ∑ z ∈ Z, F z = 0 := by
  apply sum_involution (fun z _ => f z)
  · intro z hz; rw [(hf z hz).2.2.2]; ring
  · intro z hz _; exact (hf z hz).2.1
  · intro z hz; exact (hf z hz).1
  · intro z hz; exact (hf z hz).2.2.1

/-- **A full row has zero moment** (for `m ≥ 2`). -/
lemma sum_row_moment (hm : 2 ≤ m) (x : Cube d) (k : Option (Fin m)) : ∑ w : Cube m, moment x w k = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin m, k ≠ some j := by
    rcases k with _ | i
    · exact ⟨⟨0, by omega⟩, by simp⟩
    · by_cases hi : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by
          simp only [Option.some.injEq] at h; rw [h] at hi; simp at hi⟩
      · exact ⟨⟨0, by omega⟩, fun h => by
          simp only [Option.some.injEq] at h; rw [h] at hi; simp at hi⟩
  apply sum_eq_zero_of_invol univ (flip j) (fun w => moment x w k)
  intro w _
  refine ⟨mem_univ _, ?_, flip_flip j w, moment_flip_inner x w hj⟩
  intro h
  have := congrFun h j
  simp [flip] at this

end X1362
