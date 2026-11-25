import X1362.BoxCube

/-!
# Theorem 11: statement and degenerate cases

`guarded-pure-deletions.md` l. 10–27.

**Theorem 11.** There is an absolute `C` with the following property. In
`Q_d □ Q_m` delete a phase-balanced set `A` of `a` labels, with at most `2r`
labels in each row `Q_m`, where `r ≥ 1`. If
`m ≥ C((r+1)√(d+1) + log(a+2))`, the remaining host is
pairing-Hamiltonian.

Phase balance is read in `Q_{d+m}` through `boxIso`.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- Phase balance of a box set, read in `Q_{d+m}`. -/
def PhaseBalBox (A : Finset (Cube d × Cube m)) : Prop := PhaseBal (A.map boxSplit.symm.toEmbedding)

/-- **Theorem 11**, as a named internal claim (not yet formalized). -/
def Theorem11 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d m r : ℕ) (A : Finset (Cube d × Cube m)), 1 ≤ r → PhaseBalBox A →
    (∀ x, (A.filter fun p => p.1 = x).card ≤ 2 * r) →
    C * ((r + 1) * √(d + 1) + Real.log (A.card + 2)) ≤ m →
    ∀ P : SimpleGraph (Cube d × Cube m), IsPairingOn (univ \ A) P →
      ∃ F, IsCompanionOn (boxHost d m) (univ \ A) P F

/-- Transport of companions along the box identification, for any deleted
set. -/
theorem box_of_cube {A : Finset (Cube d × Cube m)}
    (hcube : ∀ P : SimpleGraph (Cube (d + m)), IsPairingOn (univ \ A.map boxSplit.symm.toEmbedding) P →
      ∃ F, IsCompanionOn (cubeGraph (d + m)) (univ \ A.map boxSplit.symm.toEmbedding) P F)
    (P : SimpleGraph (Cube d × Cube m)) (hP : IsPairingOn (univ \ A) P) :
    ∃ F, IsCompanionOn (boxHost d m) (univ \ A) P F := by
  classical
  let φ : Cube (d + m) ↪ Cube d × Cube m := boxSplit.toEmbedding
  set A' := A.map boxSplit.symm.toEmbedding
  have hmap : (univ \ A').map φ = univ \ A := by
    ext p
    simp only [mem_map, mem_sdiff, mem_univ, true_and, A', φ, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩ hA
      exact hx ⟨_, hA, by simp⟩
    · intro hp
      refine ⟨boxSplit.symm p, ?_, by simp⟩
      rintro ⟨q, hq, he⟩
      rw [boxSplit.symm.injective he] at hq; exact hp hq
  have hQ : IsPairingOn (univ \ A') (P.comap φ) := by
    constructor
    · intro x y h
      have := hP.supp _ _ h
      rw [← hmap] at this
      obtain ⟨x', hx', he⟩ := mem_map.mp this
      rw [φ.injective he] at hx'; exact hx'
    · intro x hx
      have hx' : φ x ∈ univ \ A := by rw [← hmap]; exact mem_map_of_mem _ hx
      obtain ⟨y, hy, hyu⟩ := hP.unique _ hx'
      have hyA : y ∈ univ \ A := hP.mem_right hy
      rw [← hmap] at hyA
      obtain ⟨y', -, rfl⟩ := mem_map.mp hyA
      exact ⟨y', hy, fun z hz => φ.injective (hyu _ hz)⟩
  obtain ⟨C, hC⟩ := hcube _ hQ
  have hL : IsPairingOn ((univ \ A').map φ) P := by rw [hmap]; exact hP
  have := companion_map φ (cubeGraph (d + m)) (boxHost d m)
    (fun a b h => (boxIso.map_adj_iff).mpr h) hL hC
  rw [hmap] at this
  exact ⟨_, this⟩

/-- **Theorem 11 for a single row** (`d = 0`, l. 25–27): Theorem 7 with all
demands zero. -/
theorem t11_single_row (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {r : ℕ}
    (A : Finset (Cube 0 × Cube m)) (hbal : PhaseBalBox A) (hrow : ∀ x, (A.filter fun p => p.1 = x).card ≤ 2 * r)
    (hm : 64 * r + 256 ≤ m) (P : SimpleGraph (Cube 0 × Cube m)) (hP : IsPairingOn (univ \ A) P) :
    ∃ F, IsCompanionOn (boxHost 0 m) (univ \ A) P F := by
  classical
  apply box_of_cube _ P hP
  intro Q hQ
  have hA : A.card ≤ 2 * r := by
    have := hrow (fun i => i.elim0)
    have he : (A.filter fun p => p.1 = fun i => i.elim0) = A := by
      ext p; simp only [mem_filter, and_iff_left_iff_imp]
      intro _; funext i; exact i.elim0
    rwa [he] at this
  have hcard : (A.map boxSplit.symm.toEmbedding).card ≤ 2 * r := by rw [card_map]; exact hA
  have := phaseBal_row hFink hFM (m := 0 + m) (A.map boxSplit.symm.toEmbedding) hbal hcard
    (by omega) Q hQ
  exact this

/-- **Theorem 11 with no deletions** (`a = 0`, l. 18): Fink. -/
theorem t11_empty (hFink : FinkPerfectPairing) (h2 : 2 ≤ d + m) (P : SimpleGraph (Cube d × Cube m))
    (hP : IsPairingOn (univ \ (∅ : Finset (Cube d × Cube m))) P) :
    ∃ F, IsCompanionOn (boxHost d m) (univ \ ∅) P F := by
  rw [sdiff_empty] at hP ⊢
  exact box_fink hFink h2 P hP

end X1362
