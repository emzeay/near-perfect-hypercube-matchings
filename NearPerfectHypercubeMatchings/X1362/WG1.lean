import X1362.RepairGlue

/-!
# The two slabs of a weak axis

`X1362-proof.md` l. 3176–3187. A weak axis is an inner (buffer) coordinate
`k = inO O j₀` of the clock box `Q_{|O|} □ Q_m`, `m = n - |O|`. Each
`k`-slab of `Q_n` is a chart of dimension `n - 1`, split into the
background coordinates `Ob ⊆ O` and the remaining `n - 1 - |Ob|`
coordinates. `slabEquiv` identifies the clock box with
`Bool × (Q_{|Ob|} □ Q_{n-1-|Ob|})` (slab bit, then the slab chart).
`slabBox s` is the inclusion of the chart of slab `s`. It preserves
adjacency, its row background is the first chart component (`rowMap`),
and its inner `j₀` bit is `s`.
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ} {Ob O : Finset (Fin n)}

/-- The weak axis is not a background coordinate. -/
lemma inO_notMem_sub (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) : inO O j₀ ∉ Ob :=
  fun h => inO_notMem O j₀ (hOO h)

open Classical in
/-- The slab coordinates other than the background and the weak axis. -/
noncomputable def slabRest (Ob : Finset (Fin n)) (k : Fin n) : Finset (Fin n) :=
  univ.filter fun i => i ∉ Ob ∧ i ≠ k

lemma mem_slabRest {k i : Fin n} : i ∈ slabRest Ob k ↔ i ∉ Ob ∧ i ≠ k := by
  classical
  simp [slabRest]

lemma card_slabRest {k : Fin n} (hk : k ∉ Ob) :
    (slabRest Ob k).card = n - 1 - Ob.card ∧ Ob.card + 1 ≤ n := by
  classical
  have e : slabRest Ob k = (insert k Ob)ᶜ := by
    ext i; rw [mem_slabRest, mem_compl, mem_insert]; tauto
  have h1 := card_insert_of_notMem hk
  have h2 := card_le_univ (insert k Ob)
  rw [Fintype.card_fin] at h2
  rw [e, card_compl, Fintype.card_fin, h1]
  omega

/-- The `r`-th remaining slab coordinate. -/
noncomputable def restIdx (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (r : Fin (n - 1 - Ob.card)) : Fin n :=
  ((slabRest Ob (inO O j₀)).equivFin.symm
    (Fin.cast (card_slabRest (inO_notMem_sub hOO j₀)).1.symm r) : Fin n)

lemma restIdx_mem (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (r : Fin (n - 1 - Ob.card)) :
    restIdx hOO j₀ r ∈ slabRest Ob (inO O j₀) :=
  ((slabRest Ob (inO O j₀)).equivFin.symm _).2

lemma restIdx_injective (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) : Function.Injective (restIdx hOO j₀) := by
  intro r r' h
  have := (slabRest Ob (inO O j₀)).equivFin.symm.injective (Subtype.ext h)
  exact Fin.cast_injective _ this

lemma restIdx_surj (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) {c : Fin n}
    (hc : c ∈ slabRest Ob (inO O j₀)) : ∃ r, restIdx hOO j₀ r = c := by
  refine ⟨Fin.cast (card_slabRest (inO_notMem_sub hOO j₀)).1
    ((slabRest Ob (inO O j₀)).equivFin ⟨c, hc⟩), ?_⟩
  simp [restIdx]

/-- Reading a label of `Q_n` as (slab bit, chart point). -/
noncomputable def slabRead (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (u : Cube n) :
    Bool × (Cube Ob.card × Cube (n - 1 - Ob.card)) :=
  (u (inO O j₀), (fun i => u (outO Ob i), fun r => u (restIdx hOO j₀ r)))

lemma slabRead_injective (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) :
    Function.Injective (slabRead hOO j₀) := by
  intro u v h
  simp only [slabRead, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  funext c
  by_cases hc : c = inO O j₀
  · subst hc; exact h1
  by_cases hb : c ∈ Ob
  · obtain ⟨i, rfl⟩ := outO_surj Ob hb; exact congrFun h2 i
  · obtain ⟨r, rfl⟩ := restIdx_surj hOO j₀ (mem_slabRest.mpr ⟨hb, hc⟩); exact congrFun h3 r

lemma slabRead_bijective (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) :
    Function.Bijective (slabRead hOO j₀) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨slabRead_injective hOO j₀, ?_⟩
  have h := (card_slabRest (inO_notMem_sub hOO j₀)).2
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_add, ← pow_succ']
  congr 1; omega

/-- `Q_n ≅ Bool × (Q_{|Ob|} □ Q_{n-1-|Ob|})`. -/
noncomputable def slabReadEquiv (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) :
    Cube n ≃ Bool × (Cube Ob.card × Cube (n - 1 - Ob.card)) :=
  Equiv.ofBijective _ (slabRead_bijective hOO j₀)

lemma slabRead_flip_out (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (u : Cube n) (i : Fin Ob.card) :
    slabRead hOO j₀ (flip (outO Ob i) u) =
      ((slabRead hOO j₀ u).1, (flip i (slabRead hOO j₀ u).2.1, (slabRead hOO j₀ u).2.2)) := by
  have hk : inO O j₀ ≠ outO Ob i := fun e => inO_notMem_sub hOO j₀ (e ▸ outO_mem Ob i)
  simp only [slabRead, Prod.mk.injEq]
  refine ⟨flip_apply_ne hk u, ?_, ?_⟩
  · funext i'
    by_cases h : i' = i
    · subst h; simp
    · rw [flip_apply_ne (fun e => h (outO_injective Ob e)), flip_apply_ne h]
  · funext r
    have : restIdx hOO j₀ r ≠ outO Ob i := fun e =>
      (mem_slabRest.mp (restIdx_mem hOO j₀ r)).1 (e ▸ outO_mem Ob i)
    exact flip_apply_ne this u

lemma slabRead_flip_rest (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (u : Cube n) (r : Fin (n - 1 - Ob.card)) :
    slabRead hOO j₀ (flip (restIdx hOO j₀ r) u) =
      ((slabRead hOO j₀ u).1, ((slabRead hOO j₀ u).2.1, flip r (slabRead hOO j₀ u).2.2)) := by
  have hm := mem_slabRest.mp (restIdx_mem hOO j₀ r)
  simp only [slabRead, Prod.mk.injEq]
  refine ⟨flip_apply_ne (Ne.symm hm.2) u, ?_, ?_⟩
  · funext i
    exact flip_apply_ne (fun e => hm.1 (by rw [← e]; exact outO_mem Ob i)) u
  · funext r'
    by_cases h : r' = r
    · subst h; simp
    · rw [flip_apply_ne (fun e => h (restIdx_injective hOO j₀ e)), flip_apply_ne h]

/-- **The slab identification of the clock box.** -/
noncomputable def slabEquiv (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) :
    Cube O.card × Cube (n - O.card) ≃ Bool × (Cube Ob.card × Cube (n - 1 - Ob.card)) :=
  (splitO O).symm.trans (slabReadEquiv hOO j₀)

lemma slabEquiv_apply (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (p : Cube O.card × Cube (n - O.card)) :
    slabEquiv hOO j₀ p = slabRead hOO j₀ ((splitO O).symm p) := rfl

/-- The slab bit is the inner `j₀` bit. -/
lemma slabEquiv_fst (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (p : Cube O.card × Cube (n - O.card)) :
    (slabEquiv hOO j₀ p).1 = p.2 j₀ := by
  rw [slabEquiv_apply]
  show ((splitO O).symm p) (inO O j₀) = p.2 j₀
  rw [← splitO_snd O ((splitO O).symm p) j₀, Equiv.apply_symm_apply]

/-- The chart background is the row background. -/
lemma slabEquiv_row (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (p : Cube O.card × Cube (n - O.card)) :
    (slabEquiv hOO j₀ p).2.1 = rowMap hOO p.1 := by
  rw [slabEquiv_apply]
  funext i
  show ((splitO O).symm p) (outO Ob i) = p.1 (idxOO hOO i)
  rw [← outO_idxOO hOO i, ← splitO_fst O ((splitO O).symm p), Equiv.apply_symm_apply]

/-- **Adjacency inside one slab.** -/
lemma slabEquiv_adj (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) {p q : Cube O.card × Cube (n - O.card)}
    (hs : (slabEquiv hOO j₀ p).1 = (slabEquiv hOO j₀ q).1)
    (ha : (boxHost Ob.card (n - 1 - Ob.card)).Adj (slabEquiv hOO j₀ p).2 (slabEquiv hOO j₀ q).2) :
    (boxHost O.card (n - O.card)).Adj p q := by
  set u := (splitO O).symm p
  set v := (splitO O).symm q
  have hu : slabEquiv hOO j₀ p = slabRead hOO j₀ u := rfl
  have hv : slabEquiv hOO j₀ q = slabRead hOO j₀ v := rfl
  rw [hu, hv] at hs ha
  have hc : (cubeGraph n).Adj u v := by
    rw [cubeGraph_adj_iff_flip]
    rcases box_adj_cases ha with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · refine ⟨outO Ob i, slabRead_injective hOO j₀ ?_⟩
      rw [slabRead_flip_out]
      exact Prod.ext hs.symm (Prod.ext h1 h2)
    · refine ⟨restIdx hOO j₀ i, slabRead_injective hOO j₀ ?_⟩
      rw [slabRead_flip_rest]
      exact Prod.ext hs.symm (Prod.ext h1 h2)
  have := (splitIsoO O).map_adj_iff.mpr hc
  rw [splitIsoO_apply, splitIsoO_apply] at this
  simpa [u, v] using this

/-- The chart of slab `s` inside the clock box. -/
noncomputable def slabBox (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (s : Bool)
    (a : Cube Ob.card × Cube (n - 1 - Ob.card)) : Cube O.card × Cube (n - O.card) :=
  (slabEquiv hOO j₀).symm (s, a)

lemma slabBox_injective (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (s : Bool) :
    Function.Injective (slabBox hOO j₀ s) := fun a b h => by
  have := (slabEquiv hOO j₀).symm.injective h
  exact (Prod.ext_iff.mp this).2

lemma slabEquiv_slabBox (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (s : Bool) (a) :
    slabEquiv hOO j₀ (slabBox hOO j₀ s a) = (s, a) := by
  simp [slabBox]

lemma slabBox_slabEquiv (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (p : Cube O.card × Cube (n - O.card)) :
    slabBox hOO j₀ (slabEquiv hOO j₀ p).1 (slabEquiv hOO j₀ p).2 = p := by
  simp [slabBox]

/-- The slab `s` chart lies in the inner slab `ν j₀ = s`. -/
lemma slabBox_snd (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (s : Bool) (a) :
    (slabBox hOO j₀ s a).2 j₀ = s := by
  rw [← slabEquiv_fst hOO j₀, slabEquiv_slabBox]

lemma slabBox_row (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (s : Bool) (a) :
    rowMap hOO (slabBox hOO j₀ s a).1 = a.1 := by
  rw [← slabEquiv_row hOO j₀, slabEquiv_slabBox]

/-- Every point of the clock box lies in exactly one slab chart. -/
lemma exists_slabBox (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (p : Cube O.card × Cube (n - O.card)) :
    ∃ a, slabBox hOO j₀ (p.2 j₀) a = p :=
  ⟨(slabEquiv hOO j₀ p).2, by rw [← slabEquiv_fst hOO j₀]; exact slabBox_slabEquiv hOO j₀ p⟩

lemma slabBox_adj (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (s : Bool) {a b}
    (h : (boxHost Ob.card (n - 1 - Ob.card)).Adj a b) :
    (boxHost O.card (n - O.card)).Adj (slabBox hOO j₀ s a) (slabBox hOO j₀ s b) := by
  apply slabEquiv_adj hOO j₀ <;> rw [slabEquiv_slabBox, slabEquiv_slabBox]
  exact h

end X1362
