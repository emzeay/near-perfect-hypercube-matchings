import X1362.SR3
import X1362.RG2
import X1362.WeakSlab

/-!
# Weak axis, part 1: the slab charts in `Q_n`

For a weak axis `k = inO O j₀`, the slab `s` of `Q_n` (`u k = s`) is identified with the
box `Q_{|Ob|} □ Q_{n-1-|Ob|}` by **`slabIn s`** (the inverse of `slabRead`), and the box
with `Q_{n-1}` by **`slabPsi`**. This file records: injectivity, the image, adjacency in
both directions, the row background, `slabBox s a = splitO O (slabIn s a)`, and the parity
`psgn (slabIn s (slabPsi x)) = zsgn s * psgn x`.
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ} {Ob O : Finset (Fin n)}

/-- The chart of the slab `s` in `Q_n`. -/
noncomputable def slabIn (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (s : Bool)
    (a : Cube Ob.card × Cube (n - 1 - Ob.card)) : Cube n :=
  (slabReadEquiv hOO j₀).symm (s, a)

variable (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card))

lemma slabRead_slabIn (s : Bool) (a : Cube Ob.card × Cube (n - 1 - Ob.card)) :
    slabRead hOO j₀ (slabIn hOO j₀ s a) = (s, a) :=
  (slabReadEquiv hOO j₀).apply_symm_apply (s, a)

lemma slabIn_k (s : Bool) (a : Cube Ob.card × Cube (n - 1 - Ob.card)) :
    slabIn hOO j₀ s a (inO O j₀) = s :=
  congrArg Prod.fst (slabRead_slabIn hOO j₀ s a)

lemma slabIn_out (s : Bool) (a : Cube Ob.card × Cube (n - 1 - Ob.card)) (i : Fin Ob.card) :
    slabIn hOO j₀ s a (outO Ob i) = a.1 i :=
  congrFun (congrArg (fun z => z.2.1) (slabRead_slabIn hOO j₀ s a)) i

lemma slabIn_injective (s : Bool) : Function.Injective (slabIn hOO j₀ s) := fun a b h => by
  have := congrArg (slabRead hOO j₀) h
  rw [slabRead_slabIn, slabRead_slabIn] at this
  exact (Prod.ext_iff.mp this).2

lemma slabIn_of (s : Bool) (y : Cube n) (hy : y (inO O j₀) = s) :
    slabIn hOO j₀ s (slabRead hOO j₀ y).2 = y := by
  apply slabRead_injective hOO j₀
  rw [slabRead_slabIn]
  exact Prod.ext hy.symm rfl

lemma exists_slabIn (s : Bool) (y : Cube n) (hy : y (inO O j₀) = s) : ∃ b, slabIn hOO j₀ s b = y :=
  ⟨_, slabIn_of hOO j₀ s y hy⟩

lemma splitO_slabIn_fst (s : Bool) (a : Cube Ob.card × Cube (n - 1 - Ob.card)) :
    (splitO Ob (slabIn hOO j₀ s a)).1 = a.1 := by
  funext i; rw [splitO_fst, slabIn_out]

lemma slabBox_eq (s : Bool) (a : Cube Ob.card × Cube (n - 1 - Ob.card)) :
    slabBox hOO j₀ s a = splitO O (slabIn hOO j₀ s a) := rfl

lemma splitO_symm_slabBox (s : Bool) (a : Cube Ob.card × Cube (n - 1 - Ob.card)) :
    (splitO O).symm (slabBox hOO j₀ s a) = slabIn hOO j₀ s a := by
  rw [slabBox_eq, Equiv.symm_apply_apply]

/-- **Adjacency in a slab chart.** -/
lemma slabIn_adj_iff (s : Bool) {a b : Cube Ob.card × Cube (n - 1 - Ob.card)} :
    (boxHost Ob.card (n - 1 - Ob.card)).Adj a b ↔
      (cubeGraph n).Adj (slabIn hOO j₀ s a) (slabIn hOO j₀ s b) := by
  constructor
  · intro h
    rw [cubeGraph_adj_iff_flip]
    rcases box_adj_cases h with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · refine ⟨outO Ob i, slabRead_injective hOO j₀ ?_⟩
      rw [slabRead_flip_out, slabRead_slabIn, slabRead_slabIn]
      exact Prod.ext rfl (Prod.ext h1 h2)
    · refine ⟨restIdx hOO j₀ i, slabRead_injective hOO j₀ ?_⟩
      rw [slabRead_flip_rest, slabRead_slabIn, slabRead_slabIn]
      exact Prod.ext rfl (Prod.ext h1 h2)
  · intro h
    obtain ⟨c, hc⟩ := cubeGraph_adj_iff_flip.mp h
    have hr := congrArg (slabRead hOO j₀) hc
    rw [slabRead_slabIn] at hr
    by_cases hck : c = inO O j₀
    · subst hck
      have := congrArg Prod.fst hr
      simp only [slabRead, flip_apply_self, slabIn_k] at this
      cases s <;> simp at this
    by_cases hcO : c ∈ Ob
    · obtain ⟨i, rfl⟩ := outO_surj Ob hcO
      rw [slabRead_flip_out, slabRead_slabIn] at hr
      have h2 := congrArg Prod.snd hr
      rw [Prod.ext_iff] at h2
      rw [boxHost, boxProd_adj]
      left
      refine ⟨cubeGraph_adj_iff_flip.mpr ⟨i, h2.1⟩, h2.2.symm⟩
    · obtain ⟨r, rfl⟩ := restIdx_surj hOO j₀ (mem_slabRest.mpr ⟨hcO, hck⟩)
      rw [slabRead_flip_rest, slabRead_slabIn] at hr
      have h2 := congrArg Prod.snd hr
      rw [Prod.ext_iff] at h2
      rw [boxHost, boxProd_adj]
      right
      refine ⟨cubeGraph_adj_iff_flip.mpr ⟨r, h2.2⟩, h2.1.symm⟩

/-- **The parity across the slab chart.** -/
lemma psgn_slabRead (u : Cube n) :
    psgn u = zsgn (u (inO O j₀)) * psgn (slabRead hOO j₀ u).2.1 * psgn (slabRead hOO j₀ u).2.2 := by
  classical
  unfold psgn
  simp only [slabRead]
  set k := inO O j₀
  have hkOb : k ∉ Ob := inO_notMem_sub hOO j₀
  have hk : k ∉ Ob ∪ slabRest Ob k := by
    rw [mem_union, not_or]; exact ⟨hkOb, fun h => (mem_slabRest.mp h).2 rfl⟩
  have hU : (univ : Finset (Fin n)) = insert k (Ob ∪ slabRest Ob k) := by
    ext c
    simp only [mem_univ, mem_insert, mem_union, mem_slabRest, true_iff]
    by_cases h1 : c = k
    · exact Or.inl h1
    · by_cases h2 : c ∈ Ob
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
  have hd : Disjoint Ob (slabRest Ob k) :=
    Finset.disjoint_left.mpr fun c h1 h2 => (mem_slabRest.mp h2).1 h1
  rw [hU, prod_insert hk, prod_union hd, mul_assoc]
  congr 2
  · rw [← prod_image (s := univ) (g := outO Ob) (f := fun c => zsgn (u c))
      (fun a _ b _ h => outO_injective Ob h)]
    congr 1; ext c
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro h; exact outO_surj Ob h
    · rintro ⟨i, rfl⟩; exact outO_mem Ob i
  · rw [← prod_image (s := univ) (g := restIdx hOO j₀) (f := fun c => zsgn (u c))
      (fun a _ b _ h => restIdx_injective hOO j₀ h)]
    congr 1; ext c
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro h; exact restIdx_surj hOO j₀ h
    · rintro ⟨r, rfl⟩; exact restIdx_mem hOO j₀ r

lemma psgn_slabIn (s : Bool) (a : Cube Ob.card × Cube (n - 1 - Ob.card)) :
    psgn (slabIn hOO j₀ s a) = zsgn s * psgn a.1 * psgn a.2 := by
  rw [psgn_slabRead hOO j₀, slabRead_slabIn, slabIn_k]

/-- The identification of a box with a cube. -/
noncomputable def slabPsi (D R N : ℕ) (h : N = D + R) : cubeGraph N ≃g boxHost D R :=
  (cubePermIso (finCongr h)).trans boxIso

lemma psgn_slabPsi {D R N : ℕ} (h : N = D + R) (x : Cube N) :
    psgn x = psgn (slabPsi D R N h x).1 * psgn (slabPsi D R N h x).2 := by
  have e : slabPsi D R N h x = boxSplit (cubeEquiv (finCongr h) x) := rfl
  rw [e, ← psgn_boxSplit_symm, Prod.mk.eta, Equiv.symm_apply_apply, psgn_cubeEquiv]

/-- **The parity of a slab point read in `Q_{n-1}`.** -/
lemma psgn_slabIn_psi (s : Bool) (h : n - 1 = Ob.card + (n - 1 - Ob.card)) (x : Cube (n - 1)) :
    psgn (slabIn hOO j₀ s (slabPsi _ _ _ h x)) = zsgn s * psgn x := by
  rw [psgn_slabIn, psgn_slabPsi h x, mul_assoc]

lemma isEven_slabIn_psi (s : Bool) (h : n - 1 = Ob.card + (n - 1 - Ob.card)) (x : Cube (n - 1)) :
    IsEven (slabIn hOO j₀ s (slabPsi _ _ _ h x)) ↔ (IsEven x ↔ s = false) := by
  rw [← psgn_eq_one_iff, ← psgn_eq_one_iff, psgn_slabIn_psi]
  rcases psgn_cases x with h1 | h1 <;> rw [h1] <;> cases s <;> simp [zsgn]

end X1362
