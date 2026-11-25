import X1362.SRBox
import X1362.ClassComb

/-!
# The survivor assignment on the clock box

`X1362-proof.md` l. 3434–3446. For an erasure `U` of background addresses
disjoint from the reserve, the live labels of the rows over `U` are actual
live nonreserve sources. Combining the four class assignments
(`combine_classes`), dividing by the demand and reading the result through
`splitO O` gives the assignment `w₁` required by `clockIn_of_repair`
(**`w1_of_classes`**).
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ}

open Classical in
/-- **The survivor assignment on the clock box.** -/
theorem w1_of_classes {Ob O : Finset (Fin n)} (hOO : Ob ⊆ O) (j : Fin n) (Wn : Finset (Cube n))
    (Pn : SimpleGraph (Cube n)) (F : Finset (Cube Ob.card)) {sX : ℕ} {dem u κ η ε₁ : ℝ}
    (hdem : 0 < dem) (hκη : κ / dem ≤ η) (huε : u / dem ≤ 1 - ε₁)
    (hcl : ∀ (s p : Bool) (X : Finset (Cube n)),
      (∀ x ∈ X, x ∈ Wn ∧ (splitO Ob x).1 ∉ F ∧ x j = s ∧ decide (IsEven x) = p) → X.card ≤ sX →
      ∃ g : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
        (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph n).Adj x y ∧ y j = x j ∧
          y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y) ∧
        (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u))
    (U : Finset (Cube Ob.card)) (hUF : Disjoint U F)
    (hsize : (univ.filter fun x : Cube n => x ∈ Wn ∧ (splitO Ob x).1 ∈ U).card ≤ sX) :
    ∃ w₁ : Cube O.card × Cube (n - O.card) → Cube O.card × Cube (n - O.card) → ℝ,
      (∀ p q, 0 ≤ w₁ p q) ∧ (∀ p q, w₁ p q ≤ η) ∧
      (∀ p q, w₁ p q ≠ 0 → p ∈ Wn.map (splitO O).toEmbedding ∧ p.1 ∈ rowsOver hOO U ∧
        (boxHost O.card (n - O.card)).Adj p q ∧ ¬ (Pn.comap (splitO O).symm).Adj p q ∧
        q ∈ Wn.map (splitO O).toEmbedding ∧ q.1 ∉ rowsOver hOO F ∧
        Transv (∅ : Finset (Fin (n - O.card))) p q) ∧
      (∀ p ∈ Wn.map (splitO O).toEmbedding, p.1 ∈ rowsOver hOO U → ∑ q, w₁ p q = 1) ∧
      (∀ q, ∑ p, w₁ p q ≤ 1 - ε₁) := by
  set A := univ.filter fun x : Cube n => x ∈ Wn ∧ (splitO Ob x).1 ∈ U
  obtain ⟨G, hG0, hGκ, hGs, hGo, hGi⟩ := combine_classes j (κ := κ) (u := u) (dem := dem) A
    (fun x y => y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y)
    (fun s p X hXA hX => by
      obtain ⟨g, h0, h1, h2, h3, h4⟩ := hcl s p X (fun x hx => by
        obtain ⟨hxW, hxU⟩ := (Finset.mem_filter.mp (hXA hx)).2
        exact ⟨hxW, fun hF => Finset.disjoint_left.mp hUF hxU hF, (hX x hx).1, (hX x hx).2⟩)
        ((card_le_card hXA).trans hsize)
      exact ⟨g, h0, h1, fun x y h => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2 x y h
        exact ⟨a1, a2, a3, a4, a5, a6⟩, h3, h4⟩)
  set e := (splitO O).symm
  have hmemW : ∀ q, q ∈ Wn.map (splitO O).toEmbedding ↔ e q ∈ Wn := fun q => by
    simp only [mem_map_equiv]; rfl
  have hrow : ∀ q : Cube O.card × Cube (n - O.card), rowMap hOO q.1 = (splitO Ob (e q)).1 := by
    intro q
    have := rowMap_split hOO (e q)
    simp only [e, Equiv.apply_symm_apply] at this
    exact this
  refine ⟨fun p q => G (e p) (e q) / dem, fun p q => div_nonneg (hG0 _ _) hdem.le,
    fun p q => (div_le_div_of_nonneg_right (hGκ _ _) hdem.le).trans hκη, ?_, ?_, ?_⟩
  · intro p q h
    have hG : G (e p) (e q) ≠ 0 := fun h' => h (by show G (e p) (e q) / dem = 0; rw [h', zero_div])
    obtain ⟨hA, hadj, -, hqW, hqF, hnP⟩ := hGs _ _ hG
    obtain ⟨hpW, hpU⟩ := (Finset.mem_filter.mp hA).2
    refine ⟨(hmemW p).mpr hpW, ?_, ?_, hnP, (hmemW q).mpr hqW, ?_, fun j hj => by simp at hj⟩
    · rw [mem_rowsOver, hrow]; exact hpU
    · have := ((splitIsoO O).map_adj_iff (v := e p) (w := e q)).mpr hadj
      simpa [splitIsoO_apply, e] using this
    · rw [mem_rowsOver, hrow]; exact hqF
  · intro p hp hpU
    have hpA : e p ∈ A := Finset.mem_filter.mpr ⟨mem_univ _, (hmemW p).mp hp, by
      rw [← hrow]; exact (mem_rowsOver hOO).mp hpU⟩
    rw [← sum_div]
    have : ∑ q, G (e p) (e q) = ∑ y, G (e p) y := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [this, hGo _ hpA, div_self hdem.ne']
  · intro q
    rw [← sum_div]
    have : ∑ p, G (e p) (e q) = ∑ x, G x (e q) := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [this]
    exact (div_le_div_of_nonneg_right (hGi _) hdem.le).trans huε

end X1362
