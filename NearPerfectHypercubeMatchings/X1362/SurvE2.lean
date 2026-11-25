import X1362.SurvE1

/-!
# Survivor assembly: the losses of the final assignment

`X1362-proof.md` l. 3129–3153. With `Live x` (actually exposed, nonreserve) and
`Allowed x y` (the target `y` actually exposed, nonreserve, and not the
partner of `x`):
* a sampled-exposed target near a live source is disallowed only if its
  matchedness changed, it is fixed, it lies in the reserve, or it is the
  partner (**`loss_out`**);
* a live source of `Z` sampled as unexposed is changed or fixed (**`loss_in`**);
* outside `T*` a target is lost only to the reserve or the partner
  (**`loss_new`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

section

variable {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
  (Om : Finset (Cube d)) (J J'' : SimpleGraph (Cube (d + 1))) (Ob : Finset (Fin (d + 1)))
  (F : Finset (Cube Ob.card)) (Pn : SimpleGraph (Cube (d + 1))) (eS : Lab d → ℝ)

/-- A changed label: matched by exactly one of `J`, `J''`. -/
def Chd (J J'' : SimpleGraph (Cube (d + 1))) (v : Cube (d + 1)) : Prop :=
  ¬ ((∃ y, J''.Adj v y) ↔ (∃ y, J.Adj v y))

open Classical in
include hM in
/-- **Losses at a tested source.** -/
theorem loss_out (x : Lab d) {Ch Γfix Rmax : ℕ}
    (hS1 : ∀ v, (chartOf M hM j Om).Act v → ¬ (chartOf M hM j Om).Hole v → eS v = 1 →
      ¬ ∃ z, J.Adj ((labEquiv j).symm v) z)
    (hch : (univ.filter fun k : Fin (d + 1) => Chd J J'' (flip k ((labEquiv j).symm x))).card ≤ Ch)
    (hfix : (univ.filter fun y => adjT x y ∧ ¬ (chartOf M hM j Om).Act y).card ≤ Γfix)
    (hres : (univ.filter fun k : Fin (d + 1) => (splitO Ob (flip k ((labEquiv j).symm x))).1 ∈ F).card ≤ Rmax)
    (hpar : (univ.filter fun k : Fin (d + 1) => Pn.Adj ((labEquiv j).symm x) (flip k ((labEquiv j).symm x))).card ≤ 1) :
    (univ.filter fun y => adjT x y ∧ eS y = 1 ∧
      ¬ ((labEquiv j).symm y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob ((labEquiv j).symm y)).1 ∉ F ∧
        ¬ Pn.Adj ((labEquiv j).symm x) ((labEquiv j).symm y))).card ≤ Ch + Γfix + Rmax + 1 := by
  have hsub : (univ.filter fun y => adjT x y ∧ eS y = 1 ∧
      ¬ ((labEquiv j).symm y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob ((labEquiv j).symm y)).1 ∉ F ∧ ¬ Pn.Adj ((labEquiv j).symm x) ((labEquiv j).symm y))) ⊆
      (univ.filter fun y => adjT x y ∧ Chd J J'' ((labEquiv j).symm y)) ∪ (univ.filter fun y => adjT x y ∧ ¬ (chartOf M hM j Om).Act y) ∪
      (univ.filter fun y => adjT x y ∧ (splitO Ob ((labEquiv j).symm y)).1 ∈ F) ∪
      (univ.filter fun y => adjT x y ∧ Pn.Adj ((labEquiv j).symm x) ((labEquiv j).symm y)) := by
    intro y hy
    obtain ⟨hadj, he1, hn⟩ := (Finset.mem_filter.mp hy).2
    simp only [mem_union, Finset.mem_filter, mem_univ, true_and]
    by_cases hP : Pn.Adj ((labEquiv j).symm x) ((labEquiv j).symm y)
    · exact Or.inr ⟨hadj, hP⟩
    by_cases hF : (splitO Ob ((labEquiv j).symm y)).1 ∈ F
    · exact Or.inl (Or.inr ⟨hadj, hF⟩)
    by_cases ha : (chartOf M hM j Om).Act y
    · -- not exposed although sampled exposed: a change
      have hnW : (labEquiv j).symm y ∉ exposedBy M.spanningCoe J'' := fun h => hn ⟨h, hF, hP⟩
      rw [mem_exposedBy, not_not] at hnW
      obtain ⟨⟨w, hw⟩, hJ''⟩ := hnW
      have hcov : (chartOf M hM j Om).Cov y := by
        rw [chartOf_cov_iff' hM j Om]
        rw [SimpleGraph.Subgraph.spanningCoe_adj] at hw; exact M.edge_vert hw
      have hnh : ¬ (chartOf M hM j Om).Hole y := fun h => h.2 hcov
      have hJ := hS1 y ha hnh he1
      exact Or.inl (Or.inl (Or.inl ⟨hadj, fun h => hJ (h.mp hJ'')⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hadj, ha⟩))
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _)
    _ ≤ Ch + Γfix + Rmax + 1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        ((card_adjT_le j x (Chd J J'')).trans hch) hfix) ((card_adjT_le j x (fun u => (splitO Ob u).1 ∈ F)).trans hres))
        ((card_adjT_le j x (fun u => Pn.Adj ((labEquiv j).symm x) u)).trans hpar)

open Classical in
include hM in
/-- **Late sources near a target.** -/
theorem loss_in (Z : Finset (Lab d)) (y : Lab d) {Ch Γfix : ℕ}
    (hS0 : ∀ v, (chartOf M hM j Om).Act v → ¬ (chartOf M hM j Om).Hole v → eS v = 0 →
      ∃ z, J.Adj ((labEquiv j).symm v) z)
    (hSh : ∀ v, (chartOf M hM j Om).Hole v → eS v = 1)
    (hch : (univ.filter fun k : Fin (d + 1) => Chd J J'' (flip k ((labEquiv j).symm y))).card ≤ Ch)
    (hfix : (univ.filter fun x => adjT y x ∧ ¬ (chartOf M hM j Om).Act x).card ≤ Γfix) :
    (Z.filter fun x => adjT x y ∧ eS x = 0 ∧
      ((labEquiv j).symm x ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob ((labEquiv j).symm x)).1 ∉ F)).card ≤
      Ch + Γfix := by
  have hsub : (Z.filter fun x => adjT x y ∧ eS x = 0 ∧
      ((labEquiv j).symm x ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob ((labEquiv j).symm x)).1 ∉ F)) ⊆
      (univ.filter fun x => adjT y x ∧ Chd J J'' ((labEquiv j).symm x)) ∪ (univ.filter fun x => adjT y x ∧ ¬ (chartOf M hM j Om).Act x) := by
    intro x hx
    obtain ⟨-, ⟨i, hi⟩, he0, hW, -⟩ := Finset.mem_filter.mp hx
    have hyx : adjT y x := ⟨i, by rw [hi, flipL_flipL]⟩
    simp only [mem_union, Finset.mem_filter, mem_univ, true_and]
    by_cases ha : (chartOf M hM j Om).Act x
    · have hnh : ¬ (chartOf M hM j Om).Hole x := fun h => by rw [hSh x h] at he0; norm_num at he0
      have hJ := hS0 x ha hnh he0
      have hcov : (chartOf M hM j Om).Cov x := by by_contra hc; exact hnh ⟨ha, hc⟩
      rw [chartOf_cov_iff' hM j Om] at hcov
      obtain ⟨w, hw, -⟩ := hM.1 hcov
      rw [mem_exposedBy] at hW
      left
      refine ⟨hyx, fun h => hW ⟨⟨w, by simpa using hw⟩, h.mpr hJ⟩⟩
    · exact Or.inr ⟨hyx, ha⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ Ch + Γfix := Nat.add_le_add ((card_adjT_le j y (Chd J J'')).trans hch) hfix

open Classical in
/-- **Losses of a new source outside `T*`.** -/
theorem loss_new (Tb : Finset (Lab d)) (x : Lab d) {Rmax : ℕ}
    (hT : ∀ y, y ∉ Tb → (splitO Ob ((labEquiv j).symm y)).1 ∉ F → ¬ ∃ z, J''.Adj ((labEquiv j).symm y) z)
    (hres : (univ.filter fun k : Fin (d + 1) => (splitO Ob (flip k ((labEquiv j).symm x))).1 ∈ F).card ≤ Rmax)
    (hpar : (univ.filter fun k : Fin (d + 1) => Pn.Adj ((labEquiv j).symm x) (flip k ((labEquiv j).symm x))).card ≤ 1) :
    (Tbᶜ.filter fun y => adjT x y ∧
      ¬ ((labEquiv j).symm y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob ((labEquiv j).symm y)).1 ∉ F ∧
        ¬ Pn.Adj ((labEquiv j).symm x) ((labEquiv j).symm y))).card ≤ Rmax + 1 := by
  have hsub : (Tbᶜ.filter fun y => adjT x y ∧
      ¬ ((labEquiv j).symm y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob ((labEquiv j).symm y)).1 ∉ F ∧ ¬ Pn.Adj ((labEquiv j).symm x) ((labEquiv j).symm y))) ⊆
      (univ.filter fun y => adjT x y ∧ (splitO Ob ((labEquiv j).symm y)).1 ∈ F) ∪
      (univ.filter fun y => adjT x y ∧ Pn.Adj ((labEquiv j).symm x) ((labEquiv j).symm y)) := by
    intro y hy
    obtain ⟨hyT, hadj, hn⟩ := Finset.mem_filter.mp hy
    simp only [mem_union, Finset.mem_filter, mem_univ, true_and]
    by_cases hF : (splitO Ob ((labEquiv j).symm y)).1 ∈ F
    · exact Or.inl ⟨hadj, hF⟩
    · right
      refine ⟨hadj, ?_⟩
      by_contra hP
      apply hn
      refine ⟨?_, hF, hP⟩
      rw [mem_exposedBy]
      rintro ⟨-, h⟩
      exact hT y (mem_compl.mp hyT) hF h
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ Rmax + 1 := Nat.add_le_add ((card_adjT_le j x (fun u => (splitO Ob u).1 ∈ F)).trans hres)
        ((card_adjT_le j x (fun u => Pn.Adj ((labEquiv j).symm x) u)).trans hpar)

end

end X1362
