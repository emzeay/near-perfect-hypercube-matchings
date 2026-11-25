import X1362.GrayBlocks

/-!
# The end of the proof of Theorem 11

`guarded-pure-deletions.md` l. 133–206. Take the exceptional rows `X`, with
guards in their unmarked phases, and ordinary rows that are purely deleted
and phase-balanced. Then every pairing of the live labels has a companion in
`Q_d □ Q_m`. The blocks are the Gray blocks of `X` (at most `2|X| + 1`), and
`connect_blocks` does the rest.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

open Classical in
/-- **Theorem 11, after the packets are placed** (l. 133–206). -/
theorem t11_finish (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {R : ℕ}
    (hm : 64 * R + 256 ≤ m) (X : Finset (Cube d)) (D₀ : Cube d → Finset (Cube m))
    (hX : ∀ x ∈ X, (D₀ x |>.filter fun w => IsEven w).card = (D₀ x |>.filter fun w => ¬ IsEven w).card ∧
      (D₀ x).card + 8 ≤ 2 * R)
    (hO : ∀ x, x ∉ X → PhaseBal (D₀ x) ∧ (D₀ x).card + 16 ≤ 2 * R)
    (H : Cube d → Fin m → Bool → Finset (Sym2 (Cube d × Cube m)))
    (hH : ∀ x ∈ X, ∀ j e, ¬ ReserveOK (D₀ x) j e → RowGuards x (D₀ x) j e (H x j e))
    (hHdisj : ∀ x ∈ X, ∀ j e j' e', ¬ ReserveOK (D₀ x) j e → ¬ ReserveOK (D₀ x) j' e' →
      ∀ g₁ ∈ H x j e, ∀ g₂ ∈ H x j' e', ((j, e) ≠ (j', e') ∨ g₁ ≠ g₂) → ∀ v ∈ g₁, v ∉ g₂)
    (Gend : Finset (Cube d × Cube m))
    (hGend : ∀ x ∈ X, ∀ j e, ¬ ReserveOK (D₀ x) j e → ∀ g ∈ H x j e, ∀ v ∈ g, v ∈ Gend)
    (hroom : 2 * (4 * R + 2 * Gend.card + 4 * (2 * X.card + 1)) + 8 < 2 ^ (m - 3))
    (P₀ : SimpleGraph (Cube d × Cube m)) (hP₀ : IsPairingOn (liveSet D₀ univ) P₀)
    (hinv₀ : ∀ x ∈ X, ∀ j e, ¬ ReserveOK (D₀ x) j e →
      2 * R + 1 + 2 * X.card * (2 * R * (2 * m) + 1) ≤
        ((H x j e).filter fun g => g ∉ P₀.edgeSet).card) :
    ∃ F, IsCompanionOn (boxHost d m) (liveSet D₀ univ) P₀ F := by
  classical
  haveI : Nonempty (GrayRep X) := ⟨grayBlkOf X (fun _ => false)⟩
  have hk := card_grayRep_le (X := X)
  have hnotX : ∀ (i : GrayRep X), i.1 ∉ X → ∀ x ∈ grayBlk X i, x ∉ X := by
    intro i hi x hx hxX
    simp only [grayBlk, mem_filter, mem_univ, true_and] at hx
    rw [blkRep_of_mem hxX] at hx
    exact hi (hx ▸ hxX)
  refine connect_blocks hFink hFM hm (grayBlk X) grayBlk_disjoint grayBlk_nonempty
    (grayBlkOf X) mem_grayBlkOf (fun i => i.1 ∈ X) (fun i => i.1) D₀
    (fun i hi => ⟨grayBlk_of_mem i hi, (hX _ hi).1, (hX _ hi).2⟩)
    (fun i hi => ⟨grayBlk_connected i hi, fun x hx => hO x (hnotX i hi x hx)⟩)
    (fun i => H i.1) (fun i hi => hH _ hi) (fun i hi => hHdisj _ hi) Gend
    (fun i hi => hGend _ hi) ?_ P₀ hP₀ ?_
  · have : 4 * Fintype.card (GrayRep X) ≤ 4 * (2 * X.card + 1) := by omega
    omega
  · intro i hi j e hok
    refine le_trans ?_ (hinv₀ _ hi j e hok)
    have : (Fintype.card (GrayRep X) - 1) * (2 * R * (2 * m) + 1) ≤
        2 * X.card * (2 * R * (2 * m) + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

end X1362
