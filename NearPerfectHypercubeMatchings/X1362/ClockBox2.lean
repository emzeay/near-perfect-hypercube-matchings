import X1362.ClockBox1

/-!
# The clock opening in the box: reserve neighbours and small lemmas
-/

namespace X1362

open Finset SimpleGraph

variable {d m : ℕ}

open Classical in
/-- The reserve neighbours of a label: aligned labels in reserve rows. -/
noncomputable def resNb (Rv : Finset (Cube d)) (u : Cube d × Cube m) : Finset (Cube d × Cube m) :=
  (univ.filter fun i : Fin d => flip i u.1 ∈ Rv).image fun i => (flip i u.1, u.2)

lemma mem_resNb {Rv : Finset (Cube d)} {u r : Cube d × Cube m} :
    r ∈ resNb Rv u ↔ ∃ i, flip i u.1 ∈ Rv ∧ r = (flip i u.1, u.2) := by
  classical
  unfold resNb
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

lemma flip_inj_index {n : ℕ} {i i' : Fin n} {x : Cube n} (h : flip i x = flip i' x) : i = i' := by
  by_contra hne
  have := congrFun h i
  rw [flip_apply_self, flip_apply_ne hne] at this
  cases hx : x i <;> simp [hx] at this

lemma card_resNb (Rv : Finset (Cube d)) (u : Cube d × Cube m) :
    (resNb Rv u).card = (univ.filter fun i : Fin d => flip i u.1 ∈ Rv).card := by
  classical
  unfold resNb
  apply card_image_of_injective
  intro i i' h
  exact flip_inj_index (Prod.ext_iff.mp h).1

lemma card_resNb_le (Rv : Finset (Cube d)) (u : Cube d × Cube m) : (resNb Rv u).card ≤ d := by
  rw [card_resNb]
  exact (card_filter_le _ _).trans (by simp)

open Classical in
lemma card_resNb_inv (Rv : Finset (Cube d)) (r : Cube d × Cube m) :
    (univ.filter fun u => r ∈ resNb Rv u).card ≤ d := by
  have hsub : (univ.filter fun u => r ∈ resNb Rv u) ⊆
      (univ : Finset (Fin d)).image fun i => (flip i r.1, r.2) := by
    intro u hu
    obtain ⟨i, -, rfl⟩ := mem_resNb.mp (mem_filter.mp hu).2
    exact mem_image.mpr ⟨i, mem_univ _, by simp [flip_flip]⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

lemma resNb_adj {Rv : Finset (Cube d)} {u r : Cube d × Cube m} (h : r ∈ resNb Rv u) :
    (boxHost d m).Adj u r := by
  obtain ⟨i, -, rfl⟩ := mem_resNb.mp h
  exact boxProd_adj.mpr (Or.inl ⟨cubeGraph_adj_iff_flip.mpr ⟨i, rfl⟩, rfl⟩)

lemma resNb_moment {Rv : Finset (Cube d)} {u r : Cube d × Cube m} (h : r ∈ resNb Rv u)
    (k : Option (Fin m)) : moment r.1 r.2 k = - moment u.1 u.2 k := by
  obtain ⟨i, -, rfl⟩ := mem_resNb.mp h
  exact moment_flip_outer i u.1 u.2 k

lemma resNb_row {Rv : Finset (Cube d)} {u r : Cube d × Cube m} (h : r ∈ resNb Rv u) : r.1 ∈ Rv := by
  obtain ⟨i, hi, rfl⟩ := mem_resNb.mp h; exact hi

lemma Transv.symm {J : Finset (Fin m)} {p q : Cube d × Cube m} (h : Transv J p q) : Transv J q p := by
  intro j hj ⟨h1, h2⟩
  apply h j hj
  refine ⟨h1.symm, ?_⟩
  rw [h2, flip_flip]

lemma box_moment_none_ne {p q : Cube d × Cube m} (h : (boxHost d m).Adj p q) :
    decide (psgn q.1 * psgn q.2 = 1) ≠ decide (psgn p.1 * psgn p.2 = 1) := by
  have hm := moment_neg_of_adj (J := ∅) h (fun j hj => absurd hj (by simp)) (Or.inl rfl)
  simp only [moment] at hm
  rw [hm]
  rcases psgn_cases p.1 with h1 | h1 <;> rcases psgn_cases p.2 with h2 | h2 <;> simp [h1, h2]

end X1362
