import X1362.T11Core

/-!
# Theorem 11 when no outer axis is heavy

`packet-transport.md` l. 148–176 and `guarded-pure-deletions.md` l. 18–24.
Take `α = 1/4608`, `k = 4/α`, the `β` of Lemma 8 for this `k`, and `η` with
`16η^{8/17} < (αβ)²`. If every outer direction has prescribed density at
most `η`, `tag_selection` gives a common tag `z`. Blocking the interfaces
with `L_e(z) ≥ α` leaves a base graph satisfying `lemma9_cube`, which is the
flow oracle with `K(B) = ⌈2π√d B⌉ + B`, and `t11_core` applies.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

lemma presCol_flip {P : SimpleGraph (Cube d × Cube m)} (x : Cube d) (i : Fin d) :
    presCol P (flip i x) i = presCol P x i := by
  classical
  ext w; simp only [presCol, mem_filter, mem_univ, true_and, flip_flip]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma blockVal_flip (P : SimpleGraph (Cube d × Cube m)) (x : Cube d) (i : Fin d) (z : Cube m) :
    blockVal P (flip i x) i z = blockVal P x i z := by
  unfold blockVal; rw [presCol_flip]

/-- The blocked interfaces at the tag `z`. -/
def blockedG (P : SimpleGraph (Cube d × Cube m)) (z : Cube m) (α : ℝ) : SimpleGraph (Cube d) where
  Adj x y := ∃ i, y = flip i x ∧ α ≤ blockVal P x i z
  symm := ⟨fun x y ⟨i, h, hb⟩ => ⟨i, by rw [h, flip_flip], by rw [h, blockVal_flip]; exact hb⟩⟩
  loopless := ⟨fun x ⟨i, h, _⟩ => flip_ne_self i x h.symm⟩

lemma blockedG_adj_flip {P : SimpleGraph (Cube d × Cube m)} {z : Cube m} {α : ℝ} {x : Cube d}
    {i : Fin d} : (blockedG P z α).Adj x (flip i x) ↔ α ≤ blockVal P x i z := by
  constructor
  · rintro ⟨i', h, hb⟩
    rw [flip_eq_flip_iff.mp h.symm] at hb; exact hb
  · intro h; exact ⟨i, rfl, h⟩

/-- **Theorem 11 when every outer direction is light.** -/
theorem t11_light (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) (hHax : HaxellIT)
    (hBB : BonamiBeckner) :
    ∃ η > (0 : ℝ), ∀ (d m r : ℕ), 1 ≤ d → ∀ (A : Finset (Cube d × Cube m)), PhaseBalBox A →
      (∀ x, (A.filter fun p => p.1 = x).card ≤ 2 * r) →
      ∀ P : SimpleGraph (Cube d × Cube m), IsPairingOn (univ \ A) P →
      (∀ i, expect (dirDens P i) ≤ η) →
      let K : ℕ → ℕ := fun B => ⌈2 * Real.pi * √d * B⌉₊ + B
      let L := 2 * K (2 * r) + 8 * K (8 * r)
      let R := r + 9 * L + 8
      let Gq := 2 * R + 1 + 4 * A.card * (2 * R * (2 * m) + 1)
      let Gt := 4 * m * Gq * (2 * A.card)
      64 * R + 256 ≤ m → 4 * m * Gq + Gq + 2 * (2 * r) ≤ 2 ^ (m - 3) →
      2 * (4 * R + 2 * Gt + 4 * (2 * (2 * A.card) + 1)) + 8 < 2 ^ (m - 3) →
      128 * (9 * (2 * (2 * r + 2 * Gt)) + 144) * 4 ^ m ≤ 5 ^ m →
      41472 * L * 4 ^ m ≤ 5 ^ m →
      ∃ F, IsCompanionOn (boxHost d m) (univ \ A) P F := by
  classical
  set α : ℝ := 1 / 4608 with hα
  obtain ⟨β, hβ, hL9⟩ := lemma9_cube hBB 18432 (by norm_num)
  set c : ℝ := (α * β) ^ 2 / 32 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c ^ ((17 : ℝ) / 8), by positivity, ?_⟩
  intro d m r hd A hbal hrow P hP hlight K L R Gq Gt c1 c2 c3 c4 c5
  have hPm := hP.isMatchingGraph
  have hkey : 16 * (c ^ ((17 : ℝ) / 8)) ^ ((8 : ℝ) / 17) < (α * β) ^ 2 := by
    rw [← Real.rpow_mul hc0.le]
    norm_num
    rw [hc]
    have : 0 < (α * β) ^ 2 := by positivity
    linarith
  obtain ⟨z, hzrow, hzdir⟩ := tag_selection hBB hd P hPm (by positivity) hlight
    (by norm_num [hα]) hβ hkey
  set Rm := blockedG P z α
  have hRm : Rm ≤ cubeGraph d := by
    rintro x y ⟨i, rfl, -⟩; exact adj_flip i x
  have hRmv : ∀ x, (univ.filter fun i : Fin d => Rm.Adj x (flip i x)).card ≤ 18432 := by
    intro x
    have h := hzrow x
    have e : (univ.filter fun i : Fin d => Rm.Adj x (flip i x)) =
        univ.filter fun i => α ≤ blockVal P x i z := by
      ext i; simp only [mem_filter, mem_univ, true_and]; exact blockedG_adj_flip
    rw [e]
    have : ((univ.filter fun i => α ≤ blockVal P x i z).card : ℝ) ≤ 18432 := by
      rw [hα] at h; linarith
    exact_mod_cast this
  have hRmd : ∀ i : Fin d, ((univ.filter fun x => Rm.Adj x (flip i x)).card : ℝ) ≤ β * 2 ^ d := by
    intro i
    set A0 := univ.filter fun x : Cube d => x i = false ∧ α ≤ blockVal P x i z
    have hsub : (univ.filter fun x => Rm.Adj x (flip i x)) ⊆ A0 ∪ A0.image (flip i) := by
      intro x hx
      have hb : α ≤ blockVal P x i z := blockedG_adj_flip.mp (mem_filter.mp hx).2
      cases hxi : x i
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hxi, hb⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨flip i x, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, flip_flip i x⟩)
        · rw [flip_apply_self, hxi]; rfl
        · rw [blockVal_flip]; exact hb
    have h1 := card_le_card hsub
    have h2 := card_union_le A0 (A0.image (flip i))
    have h3 := card_image_le (s := A0) (f := flip i)
    have h4 := hzdir i
    have : ((univ.filter fun x => Rm.Adj x (flip i x)).card : ℝ) ≤ 2 * A0.card := by
      exact_mod_cast (by omega : (univ.filter fun x => Rm.Adj x (flip i x)).card ≤ 2 * A0.card)
    linarith
  have hO : FlowOracle (cubeGraph d \ Rm) K := by
    intro B b hb0 hB
    exact hL9 d hd Rm hRm hRmv hRmd b hb0 B hB
  refine t11_core hFink hFM hHax hd sdiff_le hO A hbal hrow P hP z ?_ c1 c2 c3 c4 c5
  intro x y hxy
  obtain ⟨hc', hnb⟩ := hxy
  obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp hc'
  have : ¬ α ≤ blockVal P x i z := fun h => hnb (blockedG_adj_flip.mpr h)
  push Not at this
  unfold blockVal at this
  exact this

end X1362
