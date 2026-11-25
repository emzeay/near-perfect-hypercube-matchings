import X1362.SurvA2
import X1362.SurvD0

/-!
# Survivor assembly: the size of `T*`

`X1362-proof.md` l. 3036–3040 and 3150–3153. `T*` consists of the endpoints
of the rounded support (at most two per support pair), the inactive labels and
the physical neighbours (at most `d + 1` each) of the old holes
(**`card_Tstar_le`**). For the chart of a maximal matching the inactive labels
are the `2|Om|` labels of the erased columns and the old holes are the holes
of `M` (**`card_Tstar_chartOf_le`**); on the grid of denominator `q` the support
has at most `q Σ w'` pairs (`card_supp_le`, **`card_Tstar_chartOf_grid`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

open Classical in
/-- A label has at most `d + 1` physical neighbours. -/
lemma card_labG_nbr_le (h : Lab d) : (univ.filter fun v => (labG d).Adj h v).card ≤ d + 1 := by
  calc (univ.filter fun v => (labG d).Adj h v).card
      ≤ ((univ : Finset (Option (Fin d))).image fun s => flipL s h).card := by
        apply card_le_card
        intro v hv
        obtain ⟨s, rfl⟩ := (Finset.mem_filter.mp hv).2
        exact mem_image_of_mem _ (mem_univ _)
    _ ≤ (univ : Finset (Option (Fin d))).card := card_image_le
    _ = d + 1 := by rw [card_univ, Fintype.card_option, Fintype.card_fin]

namespace ErasedChart

open Classical in
/-- **The size of `T*`.** -/
theorem card_Tstar_le (C : ErasedChart d) (w' : Lab d → Lab d → ℝ) :
    (C.Tstar w').card ≤
      2 * ((univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0).card +
        (univ.filter fun v => ¬ C.Act v).card + (d + 1) * (univ.filter fun h => ¬ C.Cov h).card := by
  set S := (univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0
  set Hs := univ.filter fun h : Lab d => ¬ C.Cov h
  have hsub : C.Tstar w' ⊆ (S.image Prod.fst ∪ S.image Prod.snd) ∪ (univ.filter fun v => ¬ C.Act v) ∪
      Hs.biUnion (fun h => univ.filter fun v => (labG d).Adj h v) := by
    intro v hv
    rcases mem_Tstar.mp hv with ⟨y, hy | hy⟩ | hv | ⟨h, hh, hadj⟩
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
      exact mem_image.mpr ⟨(v, y), Finset.mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      exact mem_image.mpr ⟨(y, v), Finset.mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩
    · exact mem_union_left _ (mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, hv⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨mem_univ _, hh⟩,
        Finset.mem_filter.mpr ⟨mem_univ _, hadj⟩⟩)
  have h1 : (S.image Prod.fst ∪ S.image Prod.snd).card ≤ 2 * S.card :=
    (card_union_le _ _).trans (by have := card_image_le (s := S) (f := Prod.fst)
                                  have := card_image_le (s := S) (f := Prod.snd); omega)
  have h3 : (Hs.biUnion (fun h => univ.filter fun v => (labG d).Adj h v)).card ≤ (d + 1) * Hs.card := by
    calc _ ≤ ∑ h ∈ Hs, (univ.filter fun v => (labG d).Adj h v).card := card_biUnion_le
      _ ≤ ∑ _h ∈ Hs, (d + 1) := sum_le_sum fun h _ => card_labG_nbr_le h
      _ = (d + 1) * Hs.card := by rw [sum_const, smul_eq_mul, mul_comm]
  calc (C.Tstar w').card ≤ _ := card_le_card hsub
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ _ := by omega

end ErasedChart

section Chart

variable {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
  (Om : Finset (Cube d))

open Classical in
/-- The inactive labels of the chart: the `2|Om|` labels of erased columns. -/
theorem card_not_act_chartOf :
    (univ.filter fun v => ¬ (chartOf M hM j Om).Act v).card = 2 * Om.card := by
  rw [← card_erased_labels Om]
  congr 1; ext v
  simp only [Finset.mem_filter, mem_univ, true_and, chartOf_act_iff, not_not]

open Classical in
/-- The old holes of the chart are the holes of `M`. -/
theorem card_not_cov_chartOf :
    (univ.filter fun h => ¬ (chartOf M hM j Om).Cov h).card = (holes M).card := by
  rw [card_filter_lab j]
  congr 1; ext x
  simp only [Finset.mem_filter, mem_univ, true_and, chartOf_not_cov_iff]

open Classical in
/-- **`|T*|` for the chart of a maximal matching.** -/
theorem card_Tstar_chartOf_le (w' : Lab d → Lab d → ℝ) :
    ((chartOf M hM j Om).Tstar w').card ≤
      2 * ((univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0).card +
        2 * Om.card + (d + 1) * (holes M).card := by
  have := (chartOf M hM j Om).card_Tstar_le w'
  rw [card_not_act_chartOf, card_not_cov_chartOf] at this
  exact this

/-- **`|T*|` on the grid of denominator `q`** (with `card_supp_le`). -/
theorem card_Tstar_chartOf_grid (w' : Lab d → Lab d → ℝ) {q : ℕ} (hq : 0 < q)
    (hgrid : ∀ a b, ∃ k : ℕ, (q : ℝ) * w' a b = k) (hw0 : ∀ a b, 0 ≤ w' a b) :
    (((chartOf M hM j Om).Tstar w').card : ℝ) ≤
      2 * (q * ∑ a, ∑ b, w' a b) + 2 * Om.card + (d + 1) * (holes M).card := by
  classical
  have h1 := card_Tstar_chartOf_le hM j Om w'
  have h2 := card_supp_le w' hq hgrid hw0
  have h1' : (((chartOf M hM j Om).Tstar w').card : ℝ) ≤
      2 * (((univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0).card : ℝ) +
        2 * Om.card + (d + 1) * (holes M).card := by exact_mod_cast h1
  linarith

end Chart

end X1362
