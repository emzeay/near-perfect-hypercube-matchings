import X1362.EC1
import X1362.Duplicate
import X1362.Reflect3
import X1362.T14Block

/-!
# The erased chart of a maximal matching of `Q_{d+1}`

`X1362-proof.md` l. 1575–1606. A maximal matching `M` of `Q_{d+1}`, an axis
`j` and a set `Om` of erased tags give an `ErasedChart d` (**`chartOf`**):
the matching is transported along `labEquiv j`. Covered labels correspond to
`M.verts`, uncovered ones to `holes M`, and parity is preserved.

Counting: the active holes of parity `e` are the holes of `M` of parity `e`
whose tag is not erased (**`card_activeHoles`**), each erased column has two
labels (**`card_column`**), and there are at most `2|Om|` orphan tags
(**`card_PO_le`**). Cap receivers (l. 2918–2922): **`cap_receiver`**.
-/

namespace X1362

open Finset SimpleGraph

variable {d : ℕ}

/-- The matching `M` transported to labels along axis `j`. -/
def transM (j : Fin (d + 1)) (M : (cubeGraph (d + 1)).Subgraph) : SimpleGraph (Lab d) where
  Adj u v := M.Adj ((labEquiv j).symm u) ((labEquiv j).symm v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (M.adj_sub h).ne rfl⟩

@[simp] lemma transM_adj (j : Fin (d + 1)) (M : (cubeGraph (d + 1)).Subgraph) (x y : Cube (d + 1)) :
    (transM j M).Adj (labEquiv j x) (labEquiv j y) ↔ M.Adj x y := by
  simp [transM]

lemma mem_verts_iff_exists_adj {M : (cubeGraph (d + 1)).Subgraph} (hM : M.IsMatching)
    (x : Cube (d + 1)) : x ∈ M.verts ↔ ∃ y, M.Adj x y :=
  ⟨fun h => (hM h).exists, fun ⟨_, h⟩ => M.edge_vert h⟩

/-- **The erased chart of a maximal matching** along axis `j`. -/
def chartOf (M : (cubeGraph (d + 1)).Subgraph) (hM : IsMaximalMatching M) (j : Fin (d + 1))
    (Om : Finset (Cube d)) : ErasedChart d where
  M := transM j M
  hMle := by
    intro u v h
    have h' := M.adj_sub h
    rw [← labEquiv_adj_iff j, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    exact h'
  hMm := by
    intro x y z h1 h2
    exact (labEquiv j).symm.injective ((hM.1 (M.edge_vert h1)).unique h1 h2)
  hmax := by
    intro u v h
    by_contra hc
    rw [not_or] at hc
    have hu : (labEquiv j).symm u ∉ M.verts := by
      rw [mem_verts_iff_exists_adj hM.1]
      rintro ⟨w, hw⟩
      exact hc.1 ⟨labEquiv j w, by simpa [transM] using hw⟩
    have hv : (labEquiv j).symm v ∉ M.verts := by
      rw [mem_verts_iff_exists_adj hM.1]
      rintro ⟨w, hw⟩
      exact hc.2 ⟨labEquiv j w, by simpa [transM] using hw⟩
    refine hM.indep hu hv ?_
    rw [← labEquiv_adj_iff j, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  Om := Om

section Chart

variable {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
  (Om : Finset (Cube d))

@[simp] lemma chartOf_M : (chartOf M hM j Om).M = transM j M := rfl
@[simp] lemma chartOf_Om : (chartOf M hM j Om).Om = Om := rfl

lemma chartOf_adj (x y : Cube (d + 1)) :
    (chartOf M hM j Om).M.Adj (labEquiv j x) (labEquiv j y) ↔ M.Adj x y := transM_adj j M x y

/-- Covered labels are the labels of `M.verts`. -/
lemma chartOf_cov_iff (x : Cube (d + 1)) :
    (chartOf M hM j Om).Cov (labEquiv j x) ↔ x ∈ M.verts := by
  rw [mem_verts_iff_exists_adj hM.1]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(labEquiv j).symm w, ?_⟩
    rw [← chartOf_adj hM j Om, Equiv.apply_symm_apply]; exact hw
  · rintro ⟨y, hy⟩
    exact ⟨labEquiv j y, (chartOf_adj hM j Om x y).mpr hy⟩

/-- Uncovered labels are the holes of `M`. -/
lemma chartOf_not_cov_iff (x : Cube (d + 1)) :
    ¬ (chartOf M hM j Om).Cov (labEquiv j x) ↔ x ∈ holes M := by
  rw [chartOf_cov_iff, mem_holes]

lemma chartOf_cov_iff' (v : Lab d) :
    (chartOf M hM j Om).Cov v ↔ (labEquiv j).symm v ∈ M.verts := by
  rw [← chartOf_cov_iff hM j Om, Equiv.apply_symm_apply]

lemma chartOf_act_iff (v : Lab d) : (chartOf M hM j Om).Act v ↔ v.2 ∉ Om := Iff.rfl

/-- Active holes are the holes of `M` whose tag is not erased. -/
lemma chartOf_hole_iff (x : Cube (d + 1)) :
    (chartOf M hM j Om).Hole (labEquiv j x) ↔ x ∈ holes M ∧ (labEquiv j x).2 ∉ Om := by
  unfold ErasedChart.Hole
  rw [chartOf_not_cov_iff, chartOf_act_iff, and_comm]

lemma chartOf_mate {x y : Cube (d + 1)} (h : M.Adj x y) :
    (chartOf M hM j Om).mate (labEquiv j x) = labEquiv j y :=
  (chartOf M hM j Om).mate_eq ((chartOf_adj hM j Om x y).mpr h)

end Chart

/-! ## Counting -/

/-- Counting labels is counting cube vertices. -/
lemma card_filter_lab (j : Fin (d + 1)) (P : Lab d → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun x : Cube (d + 1) => P (labEquiv j x)).card := by
  refine card_nbij' (labEquiv j).symm (labEquiv j) ?_ ?_ ?_ ?_
  · intro v hv; simpa using hv
  · intro x hx; simpa using hx
  · intro v _; simp
  · intro x _; simp

section Count

variable {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
  (Om : Finset (Cube d))

open Classical in
/-- Uncovered labels of parity `e` ↔ holes of `M` of parity `e`. -/
theorem card_uncov_lpar (e : ZMod 2) :
    (univ.filter fun v : Lab d => ¬ (chartOf M hM j Om).Cov v ∧ lpar v = e).card =
      ((holes M).filter fun x => parity x = e).card := by
  rw [card_filter_lab j]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, chartOf_not_cov_iff, lpar_labEquiv]

open Classical in
/-- Even uncovered labels ↔ even holes of `M`. -/
theorem card_uncov_even :
    (univ.filter fun v : Lab d => ¬ (chartOf M hM j Om).Cov v ∧ lpar v = 0).card =
      ((holes M).filter fun x => IsEven x).card :=
  card_uncov_lpar hM j Om 0

open Classical in
/-- Active holes of parity `e`: the holes of parity `e` outside erased columns. -/
theorem card_activeHoles_eq (e : ZMod 2) :
    (univ.filter fun v : Lab d => (chartOf M hM j Om).Hole v ∧ lpar v = e).card =
      ((holes M).filter fun x => parity x = e ∧ (labEquiv j x).2 ∉ Om).card := by
  rw [card_filter_lab j]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, chartOf_hole_iff, lpar_labEquiv]
  tauto

open Classical in
/-- **Active hole count** = holes of parity `e` minus those with erased tag. -/
theorem card_activeHoles (e : ZMod 2) :
    (univ.filter fun v : Lab d => (chartOf M hM j Om).Hole v ∧ lpar v = e).card =
      ((holes M).filter fun x => parity x = e).card -
        ((holes M).filter fun x => parity x = e ∧ (labEquiv j x).2 ∈ Om).card := by
  rw [card_activeHoles_eq]
  have h := card_filter_add_card_filter_not (s := (holes M).filter fun x => parity x = e)
    (fun x => (labEquiv j x).2 ∈ Om)
  rw [filter_filter, filter_filter] at h
  omega

open Classical in
/-- Holes with erased tag of a given parity: at most `2|Om|`. -/
theorem card_erasedHoles_le (e : ZMod 2) :
    ((holes M).filter fun x => parity x = e ∧ (labEquiv j x).2 ∈ Om).card ≤ 2 * Om.card := by
  calc ((holes M).filter fun x => parity x = e ∧ (labEquiv j x).2 ∈ Om).card
      ≤ (univ.filter fun x : Cube (d + 1) => (labEquiv j x).2 ∈ Om).card :=
        card_le_card (fun x hx => by
          simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2.2)
    _ = (univ.filter fun v : Lab d => v.2 ∈ Om).card := (card_filter_lab j (fun v => v.2 ∈ Om)).symm
    _ = 2 * Om.card := by
        have : (univ.filter fun v : Lab d => v.2 ∈ Om) = (univ : Finset Bool) ×ˢ Om := by
          ext v; simp
        rw [this, card_product, card_univ, Fintype.card_bool]

end Count

open Classical in
/-- Each column has exactly two labels. -/
theorem card_column (t : Cube d) : (univ.filter fun v : Lab d => v.2 = t).card = 2 := by
  have : (univ.filter fun v : Lab d => v.2 = t) = (univ : Finset Bool) ×ˢ {t} := by
    ext v; rw [mem_filter, mem_product, mem_singleton]; simp
  rw [this, card_product, card_univ, Fintype.card_bool, card_singleton]

open Classical in
/-- The erased columns contain `2|Om|` labels. -/
theorem card_erased_labels (Om : Finset (Cube d)) :
    (univ.filter fun v : Lab d => v.2 ∈ Om).card = 2 * Om.card := by
  have : (univ.filter fun v : Lab d => v.2 ∈ Om) = (univ : Finset Bool) ×ˢ Om := by
    ext v; simp
  rw [this, card_product, card_univ, Fintype.card_bool]

namespace ErasedChart

/-- **At most `2|Om|` orphan tags.** -/
theorem card_PO_le (C : ErasedChart d) : C.PO.card ≤ 2 * C.Om.card := by
  classical
  unfold PO
  exact card_image_le.trans C.card_orphans_le

/-! ## Cap receivers of old holes (`X1362-proof.md` l. 2918–2922) -/

variable (C : ErasedChart d)

/-- The cap receiver of an uncovered label is covered (maximality). -/
lemma cov_cap_of_not_cov {v : Lab d} (h : ¬ C.Cov v) : C.Cov (cap v) := by
  rcases C.hmax v (cap v) (cap_adj v) with h1 | h1
  · exact absurd h1 h
  · exact h1

/-- Its old mate is transverse. -/
lemma mdir_cap_of_not_cov {v : Lab d} (h : ¬ C.Cov v) : ∃ i, C.mdir (cap v) = some i := by
  rcases hm : C.mdir (cap v) with _ | i
  · exfalso
    have h1 := C.mate_eq_flip (C.cov_cap_of_not_cov h)
    rw [hm] at h1
    have hv : C.mate (cap v) = v := by rw [h1]; simp [cap]
    have hadj := (C.mate_adj (C.cov_cap_of_not_cov h)).symm
    rw [hv] at hadj
    exact h ⟨cap v, hadj⟩
  · exact ⟨i, rfl⟩

/-- The reflected receiver (cap of the old mate) is covered. -/
lemma cov_reflected_of_not_cov {v : Lab d} (h : ¬ C.Cov v) : C.Cov (cap (C.mate (cap v))) := by
  obtain ⟨i, hi⟩ := C.mdir_cap_of_not_cov h
  have he : cap (C.mate (cap v)) = flipL (some i) v := by
    rw [C.mate_eq_flip (C.cov_cap_of_not_cov h), hi]; simp [cap]
  rw [he]
  rcases C.hmax v (flipL (some i) v) ⟨some i, rfl⟩ with h1 | h1
  · exact absurd h1 h
  · exact h1

end ErasedChart

/-- **Cap receivers in the cube.** For a hole `u` of a maximal matching, the
cap receiver `flip j u` is covered, every old mate `w` of it is transverse
(`w j = (flip j u) j`), and the reflected receiver `flip j w` is covered. -/
theorem cap_receiver {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M)
    (j : Fin (d + 1)) {u : Cube (d + 1)} (hu : u ∈ holes M) :
    flip j u ∈ M.verts ∧
      ∀ w, M.Adj (flip j u) w → w ≠ u ∧ w j = flip j u j ∧ flip j w ∈ M.verts := by
  rw [mem_holes] at hu
  have hc : flip j u ∈ M.verts := by
    by_contra hc
    exact hM.indep hu hc (adj_flip j u)
  refine ⟨hc, fun w hw => ?_⟩
  have hwu : w ≠ u := by rintro rfl; exact hu (M.edge_vert hw.symm)
  obtain ⟨k, rfl⟩ := cubeGraph_adj_iff_flip.mp (M.adj_sub hw)
  have hkj : k ≠ j := by
    rintro rfl; exact hwu (flip_flip k u)
  refine ⟨hwu, flip_apply_ne hkj.symm _, ?_⟩
  by_contra hc'
  rw [flip_comm j k, flip_flip] at hc'
  exact hM.indep hu hc' (adj_flip k u)

end X1362
