import X1362.EC2
import X1362.GroupSel

/-!
# Fixed guards, part 1: footprints and footprint-bounded column selection

`X1362-proof.md` l. 2886–2962. For an erased chart `C` (only its matching is
used) and a set `G` of columns, the *footprint* `foot C G` is `G` together
with the tags of the old mates of all labels in those columns. The orphan
tags of `C` with erased set `Om` lie in `foot C Om` (**`om_po_subset_foot`**),
so the erased-witness hypothesis `hθl` of Theorem 14 reduces to bounding
`|foot C Om ∩ nbr t|` (**`card_flip_le_foot`**).

Footprints have at most `3|G|` tags (**`card_foot_le`**), and for pairwise
disjoint column sets every tag lies in at most three footprints
(**`foot_mult`**). **`select_cols`** applies `group_select` to such a family.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

/-- The chart with another erased set (same matching). -/
def withOm (C : ErasedChart d) (Om : Finset (Cube d)) : ErasedChart d := { C with Om := Om }

variable (C : ErasedChart d)

@[simp] lemma withOm_Om (Om : Finset (Cube d)) : (C.withOm Om).Om = Om := rfl
@[simp] lemma withOm_M (Om : Finset (Cube d)) : (C.withOm Om).M = C.M := rfl

lemma withOm_cov (Om : Finset (Cube d)) (v : Lab d) : (C.withOm Om).Cov v ↔ C.Cov v := Iff.rfl

lemma withOm_mate (Om : Finset (Cube d)) (v : Lab d) : (C.withOm Om).mate v = C.mate v := rfl

lemma withOm_hole (Om : Finset (Cube d)) (v : Lab d) :
    (C.withOm Om).Hole v ↔ v.2 ∉ Om ∧ ¬ C.Cov v := Iff.rfl

lemma mate_of_not_cov {v : Lab d} (h : ¬ C.Cov v) : C.mate v = v := by
  unfold mate; exact dif_neg h

/-- Two uncovered labels with the same tag are equal. -/
lemma oh_same_tag {u w : Lab d} (hu : ¬ C.Cov u) (hw : ¬ C.Cov w) (ht : u.2 = w.2) : u = w := by
  by_contra hne
  have : w = flipL none u := by
    obtain ⟨b, t⟩ := u; obtain ⟨b', t'⟩ := w
    simp only at ht; subst ht
    simp only [flipL_none, Prod.mk.injEq, and_true]
    cases b <;> cases b' <;> simp_all
  rcases C.hmax u w ⟨none, this⟩ with h | h
  · exact hu h
  · exact hw h

open Classical in
/-- The footprint of a set of columns: the columns and the tags of the old
mates of their labels. -/
noncomputable def foot (G : Finset (Cube d)) : Finset (Cube d) :=
  G ∪ (univ.filter fun v : Lab d => v.2 ∈ G).image fun v => (C.mate v).2

lemma mem_foot {G : Finset (Cube d)} {y : Cube d} :
    y ∈ C.foot G ↔ y ∈ G ∨ ∃ v : Lab d, v.2 ∈ G ∧ (C.mate v).2 = y := by
  classical
  unfold foot
  simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]

lemma subset_foot (G : Finset (Cube d)) : G ⊆ C.foot G := fun y hy => (C.mem_foot).mpr (Or.inl hy)

lemma foot_mono {G G' : Finset (Cube d)} (h : G ⊆ G') : C.foot G ⊆ C.foot G' := by
  intro y hy
  rcases (C.mem_foot).mp hy with h1 | ⟨v, hv, hv'⟩
  · exact (C.mem_foot).mpr (Or.inl (h h1))
  · exact (C.mem_foot).mpr (Or.inr ⟨v, h hv, hv'⟩)

lemma foot_union (A B : Finset (Cube d)) : C.foot (A ∪ B) = C.foot A ∪ C.foot B := by
  classical
  ext y
  simp only [mem_union, C.mem_foot]
  constructor
  · rintro ((h | h) | ⟨v, hv | hv, hv'⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨v, hv, hv'⟩)
    · exact Or.inr (Or.inr ⟨v, hv, hv'⟩)
  · rintro ((h | ⟨v, hv, hv'⟩) | (h | ⟨v, hv, hv'⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨v, Or.inl hv, hv'⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨v, Or.inr hv, hv'⟩

lemma foot_biUnion {ι : Type*} [DecidableEq ι] (S : Finset ι) (G : ι → Finset (Cube d)) :
    C.foot (S.biUnion G) = S.biUnion fun c => C.foot (G c) := by
  classical
  ext y
  simp only [mem_biUnion, C.mem_foot]
  constructor
  · rintro (⟨c, hc, h⟩ | ⟨v, ⟨c, hc, hv⟩, hv'⟩)
    · exact ⟨c, hc, Or.inl h⟩
    · exact ⟨c, hc, Or.inr ⟨v, hv, hv'⟩⟩
  · rintro ⟨c, hc, h | ⟨v, hv, hv'⟩⟩
    · exact Or.inl ⟨c, hc, h⟩
    · exact Or.inr ⟨v, ⟨c, hc, hv⟩, hv'⟩

/-- **Footprint size.** -/
lemma card_foot_le (G : Finset (Cube d)) : (C.foot G).card ≤ 3 * G.card := by
  classical
  unfold foot
  have h1 := card_union_le G ((univ.filter fun v : Lab d => v.2 ∈ G).image fun v => (C.mate v).2)
  have h2 := card_image_le (s := univ.filter fun v : Lab d => v.2 ∈ G) (f := fun v => (C.mate v).2)
  rw [card_erased_labels] at h2
  omega

/-- The candidates whose column set may produce a given footprint tag. -/
lemma foot_cases {G : Finset (Cube d)} {y : Cube d} (h : y ∈ C.foot G) :
    y ∈ G ∨ (C.mate (false, y)).2 ∈ G ∨ (C.mate (true, y)).2 ∈ G := by
  rcases (C.mem_foot).mp h with h1 | ⟨v, hv, hv'⟩
  · exact Or.inl h1
  · by_cases hc : C.Cov v
    · have hm : C.mate (C.mate v) = v := C.mate_mate hc
      have hw : C.mate v = ((C.mate v).1, y) := Prod.ext rfl hv'
      rcases hb : (C.mate v).1 with _ | _
      · right; left; rw [hb] at hw; rw [← hw, hm]; exact hv
      · right; right; rw [hb] at hw; rw [← hw, hm]; exact hv
    · rw [C.mate_of_not_cov hc] at hv'; rw [← hv']; exact Or.inl hv

lemma card_filter_mem_le_one {ι : Type*} (K : Finset ι) (G : ι → Finset (Cube d))
    (hdisj : ∀ c ∈ K, ∀ c' ∈ K, c ≠ c' → Disjoint (G c) (G c')) (z : Cube d) :
    (K.filter fun c => z ∈ G c).card ≤ 1 := by
  classical
  refine card_le_one.mpr fun a ha b hb => ?_
  rw [mem_filter] at ha hb
  by_contra hne
  exact disjoint_left.mp (hdisj a ha.1 b hb.1 hne) ha.2 hb.2

/-- **Footprint multiplicity** of a disjoint family. -/
lemma foot_mult {ι : Type*} (K : Finset ι) (G : ι → Finset (Cube d))
    (hdisj : ∀ c ∈ K, ∀ c' ∈ K, c ≠ c' → Disjoint (G c) (G c')) (y : Cube d) :
    (K.filter fun c => y ∈ C.foot (G c)).card ≤ 3 := by
  classical
  have hsub : (K.filter fun c => y ∈ C.foot (G c)) ⊆
      ((K.filter fun c => y ∈ G c) ∪ (K.filter fun c => (C.mate (false, y)).2 ∈ G c)) ∪
        (K.filter fun c => (C.mate (true, y)).2 ∈ G c) := by
    intro c hc
    rw [mem_filter] at hc
    simp only [mem_union, mem_filter]
    rcases C.foot_cases hc.2 with h | h | h
    · exact Or.inl (Or.inl ⟨hc.1, h⟩)
    · exact Or.inl (Or.inr ⟨hc.1, h⟩)
    · exact Or.inr ⟨hc.1, h⟩
  have := card_le_card hsub
  have h0 := card_union_le ((K.filter fun c => y ∈ G c) ∪ (K.filter fun c => (C.mate (false, y)).2 ∈ G c))
    (K.filter fun c => (C.mate (true, y)).2 ∈ G c)
  have h0' := card_union_le (K.filter fun c => y ∈ G c) (K.filter fun c => (C.mate (false, y)).2 ∈ G c)
  have h1 := card_filter_mem_le_one K G hdisj y
  have h2 := card_filter_mem_le_one K G hdisj (C.mate (false, y)).2
  have h3 := card_filter_mem_le_one K G hdisj (C.mate (true, y)).2
  omega

/-- **Orphan tags lie in the footprint** of the erased set. -/
lemma om_po_subset_foot (Om : Finset (Cube d)) : Om ∪ (C.withOm Om).PO ⊆ C.foot Om := by
  classical
  intro t ht
  rcases mem_union.mp ht with h | h
  · exact C.subset_foot Om h
  · unfold PO at h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    obtain ⟨-, hc, hm⟩ := (mem_filter.mp hv).2
    have hm' : (C.mate v).2 ∈ Om := by
      simpa [ErasedChart.Act, withOm_mate] using hm
    refine (C.mem_foot).mpr (Or.inr ⟨C.mate v, hm', ?_⟩)
    rw [C.mate_mate ((C.withOm_cov Om v).mp hc)]

end ErasedChart

/-! ## Neighbourhoods -/

/-- The neighbourhood of a tag. -/
def nbr (t : Cube d) : Finset (Cube d) := univ.image fun i => flip i t

lemma mem_nbr {t y : Cube d} : y ∈ nbr t ↔ ∃ i, flip i t = y := by
  simp [nbr]

lemma mem_nbr_comm {t y : Cube d} : y ∈ nbr t ↔ t ∈ nbr y := by
  simp only [mem_nbr]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, flip_flip i t⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, flip_flip i y⟩

lemma card_nbr (t : Cube d) : (nbr t).card = d := by
  unfold nbr
  rw [card_image_of_injective _ (fun i j h => flip_eq_flip_iff.mp h), card_univ, Fintype.card_fin]

lemma card_in_nbr (y : Cube d) : (univ.filter fun t => y ∈ nbr t).card = d := by
  have : (univ.filter fun t : Cube d => y ∈ nbr t) = nbr y := by
    ext t; simp only [mem_filter, mem_univ, true_and]; exact mem_nbr_comm
  rw [this, card_nbr]

/-- Counting flipped neighbours in a set. -/
lemma card_flip_mem (t : Cube d) (X : Finset (Cube d)) :
    (univ.filter fun i : Fin d => flip i t ∈ X).card = (X ∩ nbr t).card := by
  classical
  rw [← card_image_of_injective (univ.filter fun i : Fin d => flip i t ∈ X)
    (f := fun i => flip i t) (fun i j h => flip_eq_flip_iff.mp h)]
  congr 1
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, mem_nbr]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
  · rintro ⟨hy, i, rfl⟩; exact ⟨i, hy, rfl⟩

namespace ErasedChart

variable (C : ErasedChart d)

/-- **The `hθl` count is bounded by the footprint count.** -/
lemma card_flip_le_foot (Om : Finset (Cube d)) (t : Cube d) :
    (univ.filter fun i : Fin d => flip i t ∈ Om ∪ (C.withOm Om).PO).card ≤
      (C.foot Om ∩ nbr t).card := by
  rw [card_flip_mem]
  exact card_le_card (inter_subset_inter_right (C.om_po_subset_foot Om))

/-- The load of a union of footprints. -/
lemma card_foot_biUnion_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (G : ι → Finset (Cube d))
    (t : Cube d) :
    ((C.foot (S.biUnion G) ∩ nbr t).card : ℝ) ≤ ∑ c ∈ S, ((C.foot (G c) ∩ nbr t).card : ℝ) := by
  rw [foot_biUnion, biUnion_inter]
  exact_mod_cast card_biUnion_le

set_option maxHeartbeats 400000 in
/-- **Footprint-bounded selection of disjoint column sets** (via `group_select`). -/
theorem select_cols {ι : Type} [Fintype ι] [DecidableEq ι] (K : Finset ι) (G : ι → Finset (Cube d))
    (hdisj : ∀ c ∈ K, ∀ c' ∈ K, c ≠ c' → Disjoint (G c) (G c')) {g : ℕ} (hg0 : 0 < g)
    (hg : ∀ c ∈ K, (G c).card ≤ g) (hd : 0 < d) {ρ Θ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hs : 0 < Θ - 3 * g - ρ * (3 * d))
    (hX : 3 * g * d * exp (-2 * (Θ - 3 * g - ρ * (3 * d)) ^ 2 / (3 * g * (3 * d))) ≤ 1 / 2)
    (m : ℕ) (hm : (m : ℝ) ≤ ρ * K.card / 2) :
    ∃ S ⊆ K, S.card = m ∧ ∀ t, ∑ c ∈ S, ((C.foot (G c) ∩ nbr t).card : ℝ) ≤ Θ := by
  classical
  have hfoot : ∀ c ∈ K, (C.foot (G c)).card ≤ 3 * g := fun c hc =>
    (C.card_foot_le (G c)).trans (Nat.mul_le_mul_left 3 (hg c hc))
  obtain ⟨ω, hload, hcard⟩ := group_select K (fun c => C.foot (G c)) nbr h0 h1 Θ (f := 3 * g) (μ := 3)
    (D := d) hfoot (fun t' => C.foot_mult K G hdisj t') (fun t => (card_nbr t).le)
    (fun t' => (card_in_nbr t').le) (by push_cast; linarith)
    (by have : (0 : ℝ) < g := by exact_mod_cast hg0
        have : (0 : ℝ) < d := by exact_mod_cast hd
        push_cast; positivity)
  have hX' : ((3 * g : ℕ) : ℝ) * d * exp (-2 * (Θ - ((3 * g : ℕ) : ℝ) - ρ * ((3 : ℕ) * d)) ^ 2 /
      (((3 * g : ℕ) : ℝ) * ((3 : ℕ) * d))) ≤ 1 / 2 := by push_cast; exact hX
  have hK : (0 : ℝ) ≤ ρ * K.card := by positivity
  have hmS : m ≤ (Sfin K (fun c => C.foot (G c)) nbr Θ ω).card := by
    have : (m : ℝ) ≤ (Sfin K (fun c => C.foot (G c)) nbr Θ ω).card := by nlinarith
    exact_mod_cast this
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hmS
  have hSK : Sfin K (fun c => C.foot (G c)) nbr Θ ω ⊆ K := fun c hc =>
    (mem_filter.mp (mem_filter.mp hc).1).1
  refine ⟨S, hS.trans hSK, hSc, fun t => ?_⟩
  exact (load_mono (fun c => C.foot (G c)) nbr hS t).trans (hload t)

end ErasedChart

end X1362
