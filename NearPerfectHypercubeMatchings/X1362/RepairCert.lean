import X1362.RepairClose

/-!
# The surviving row certificate

`repair-and-row-closure.md` l. 244–257 (`X1362-proof.md` l. 3411–3429).
Rows of the box are `Q_D □ Q_t` (background and thickening coordinates).
The erased rows are the full thickening fibres over the closed background
erasure `U'`. For a set `X` of surviving rows, split it by thickening bits;
in each slice, the nonreserve part has the closure boundary and the reserve
part the internal reserve expansion. These two boundaries are disjoint.
-/

namespace X1362

open Finset SimpleGraph

section Gen

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Classical in
/-- Boundary of `X` towards vertices outside `X ∪ U`. -/
noncomputable def gBdry (G : SimpleGraph α) (U X : Finset α) : ℕ :=
  ∑ x ∈ X, (univ.filter fun y => G.Adj x y ∧ y ∉ X ∧ y ∉ U).card

open Classical in
lemma gBdry_iso {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) (U X : Finset α) :
    gBdry G U X = gBdry H (U.map e.toEquiv.toEmbedding) (X.map e.toEquiv.toEmbedding) := by
  unfold gBdry
  rw [sum_map]
  apply sum_congr rfl; intro x _
  apply card_bij (fun y _ => e y)
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _, e.map_adj_iff.mpr h1, ?_, ?_⟩
    · simp only [mem_map, not_exists, not_and]; intro z hz he
      exact h2 (by rw [e.toEquiv.injective he] at hz; exact hz)
    · simp only [mem_map, not_exists, not_and]; intro z hz he
      exact h3 (by rw [e.toEquiv.injective he] at hz; exact hz)
  · intro y _ z _ h; exact e.injective h
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hy).2
    refine ⟨e.symm y, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, by simp⟩
    · have := e.symm.map_adj_iff.mpr h1; simpa using this
    · intro h; exact h2 (mem_map.mpr ⟨_, h, by simp⟩)
    · intro h; exact h3 (mem_map.mpr ⟨_, h, by simp⟩)

end Gen

variable {d : ℕ}

open Classical in
lemma survBdry_eq_gBdry (U X : Finset (Cube d)) : survBdry U X = gBdry (cubeGraph d) U X := by
  unfold survBdry gBdry
  apply sum_congr rfl; intro x _
  apply card_bij (fun i _ => flip i x)
  · intro i hi
    obtain ⟨h1, h2⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, cubeGraph_adj_iff_flip.mpr ⟨i, rfl⟩, h1, h2⟩
  · intro i _ j _ h; exact flip_inj_index h
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hy).2
    obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h1
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, h2, h3⟩, rfl⟩

variable {D t : ℕ}

open Classical in
/-- **The row certificate in the box `Q_D □ Q_t`.** -/
theorem box_cert {N0 R U' : Finset (Cube D)} (hNR : ∀ x, x ∈ N0 ↔ x ∉ R) (hU'N : U' ⊆ N0)
    {a b sc : ℕ}
    (hclose : ∀ S ⊆ N0 \ U', S.Nonempty → S.card ≤ sc → a * S.card ≤ bdryTo S (N0 \ (U' ∪ S)))
    (hres : ∀ S ⊆ R, S.card ≤ sc → b * S.card ≤ bdryTo S (R \ S))
    (X : Finset (Cube D × Cube t)) (hXU : ∀ q ∈ X, q.1 ∉ U') (hXc : X.card ≤ sc) :
    min a b * X.card ≤ gBdry (boxHost D t) (U' ×ˢ univ) X := by
  set Xs : Cube t → Finset (Cube D) := fun τ => univ.filter fun x => (x, τ) ∈ X
  have hslice : ∀ τ, min a b * (Xs τ).card ≤
      ∑ x ∈ Xs τ, (univ.filter fun i : Fin D => flip i x ∉ Xs τ ∧ flip i x ∉ U').card := by
    intro τ
    set S := (Xs τ).filter fun x => x ∈ N0
    set SR := (Xs τ).filter fun x => x ∉ N0
    have hXsc : (Xs τ).card ≤ sc := by
      refine le_trans ?_ hXc
      have : (Xs τ).card = ((Xs τ).map ⟨fun x => (x, τ), fun x y h => (Prod.ext_iff.mp h).1⟩).card :=
        (card_map _).symm
      rw [this]; apply card_le_card
      intro q hq; obtain ⟨x, hx, rfl⟩ := mem_map.mp hq; exact (mem_filter.mp hx).2
    have hS : a * S.card ≤ bdryTo S (N0 \ (U' ∪ S)) := by
      rcases S.eq_empty_or_nonempty with h | h
      · rw [h]; simp
      · apply hclose S _ h ((card_filter_le _ _).trans hXsc)
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        exact mem_sdiff.mpr ⟨hx2, hXU _ (mem_filter.mp hx1).2⟩
    have hSR : b * SR.card ≤ bdryTo SR (R \ SR) := by
      apply hres SR _ ((card_filter_le _ _).trans hXsc)
      intro x hx; exact (hNR x).not_left.mp (mem_filter.mp hx).2
    have hsplit := card_filter_add_card_filter_not (s := Xs τ) (fun x => x ∈ N0)
    have e1 : ∑ x ∈ Xs τ, (univ.filter fun i : Fin D => flip i x ∉ Xs τ ∧ flip i x ∉ U').card =
        ∑ x ∈ S, (univ.filter fun i : Fin D => flip i x ∉ Xs τ ∧ flip i x ∉ U').card +
        ∑ x ∈ SR, (univ.filter fun i : Fin D => flip i x ∉ Xs τ ∧ flip i x ∉ U').card :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have hb1 : bdryTo S (N0 \ (U' ∪ S)) ≤
        ∑ x ∈ S, (univ.filter fun i : Fin D => flip i x ∉ Xs τ ∧ flip i x ∉ U').card := by
      apply sum_le_sum; intro x _; apply card_le_card; intro i hi
      obtain ⟨h1, h2⟩ := mem_sdiff.mp (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _, fun h => h2 (mem_union_right _ (mem_filter.mpr ⟨h, h1⟩)),
        fun h => h2 (mem_union_left _ h)⟩
    have hb2 : bdryTo SR (R \ SR) ≤
        ∑ x ∈ SR, (univ.filter fun i : Fin D => flip i x ∉ Xs τ ∧ flip i x ∉ U').card := by
      apply sum_le_sum; intro x _; apply card_le_card; intro i hi
      obtain ⟨h1, h2⟩ := mem_sdiff.mp (mem_filter.mp hi).2
      have hN : flip i x ∉ N0 := (hNR _).not_left.mpr h1
      refine mem_filter.mpr ⟨mem_univ _, fun h => h2 (mem_filter.mpr ⟨h, hN⟩),
        fun h => hN (hU'N h)⟩
    have m1 : min a b * S.card ≤ a * S.card := Nat.mul_le_mul_right _ (min_le_left _ _)
    have m2 : min a b * SR.card ≤ b * SR.card := Nat.mul_le_mul_right _ (min_le_right _ _)
    have : min a b * (Xs τ).card = min a b * S.card + min a b * SR.card := by
      rw [← mul_add, hsplit]
    omega
  -- sum over slices
  have hX : X.card = ∑ τ, (Xs τ).card := by
    rw [← card_sigma]
    apply card_bij (fun q _ => ⟨q.2, q.1⟩)
    · intro q hq; exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by simpa using hq⟩⟩
    · intro q _ q' _ h; simp only [Sigma.mk.inj_iff] at h; obtain ⟨h1, h2⟩ := h
      exact Prod.ext (eq_of_heq h2) h1
    · intro p hp
      obtain ⟨-, hp2⟩ := mem_sigma.mp hp
      exact ⟨(p.2, p.1), (mem_filter.mp hp2).2, rfl⟩
  have hB : ∑ τ, ∑ x ∈ Xs τ, (univ.filter fun i : Fin D => flip i x ∉ Xs τ ∧ flip i x ∉ U').card ≤
      gBdry (boxHost D t) (U' ×ˢ univ) X := by
    unfold gBdry
    have : ∑ q ∈ X, (univ.filter fun i : Fin D => (flip i q.1, q.2) ∉ X ∧ flip i q.1 ∉ U').card =
        ∑ τ, ∑ x ∈ Xs τ, (univ.filter fun i : Fin D => flip i x ∉ Xs τ ∧ flip i x ∉ U').card := by
      rw [← sum_fiberwise X Prod.snd]
      apply sum_congr rfl; intro τ _
      apply sum_bij (fun q _ => q.1)
      · intro q hq; obtain ⟨hq1, rfl⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_univ _, hq1⟩
      · intro q hq q' hq' h
        exact Prod.ext h ((mem_filter.mp hq).2.trans (mem_filter.mp hq').2.symm)
      · intro x hx; exact ⟨(x, τ), mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩, rfl⟩
      · intro q hq
        obtain ⟨-, rfl⟩ := mem_filter.mp hq
        congr 1; ext i
        simp only [Xs, mem_filter, mem_univ, true_and]
    rw [← this]
    apply sum_le_sum; intro q _
    apply card_le_card_of_injOn (fun i => (flip i q.1, q.2))
    · intro i hi
      obtain ⟨h1, h2⟩ := (mem_filter.mp (mem_coe.mp hi)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, h1, ?_⟩)
      · exact boxProd_adj.mpr (Or.inl ⟨cubeGraph_adj_iff_flip.mpr ⟨i, rfl⟩, rfl⟩)
      · simp [h2]
    · intro i _ j _ h; exact flip_inj_index (Prod.ext_iff.mp h).1
  calc min a b * X.card = ∑ τ, min a b * (Xs τ).card := by rw [hX, mul_sum]
    _ ≤ _ := (sum_le_sum fun τ _ => hslice τ).trans hB

end X1362
