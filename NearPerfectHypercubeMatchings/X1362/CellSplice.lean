import X1362.T11Split

/-!
# Tree splicing with secondary cells

`directed-finish.md` l. 186–200. Each primary row `Q_m` has a common
secondary buffer `B` of coordinates. Its secondary cells are the fibres
`rowOf Bᶜ ζ`. A row is admissible (`cellAdm`) when it is phase-balanced,
has at most four deletions in every secondary cell, and has room for its
remaining root groups within `T` deletions.
* `cellAdm_rowGood`: Theorem 11 (secondary split) makes every admissible row
  pairing-Hamiltonian.
* `cellAdm_sel`: at a tree interface, common roots are chosen in a secondary
  cell untouched by both rows (`local_roots`), adding a balanced group.
* `cell_splice`: hence any tree of rows with admissible faults is
  pairing-Hamiltonian (`lemma10_tree`).
-/

namespace X1362

open SimpleGraph Finset

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Admissibility with secondary cells. -/
def cellAdm (B : Finset (Fin m)) (T : ℕ) (cap : ι → ℕ) : ι → ℕ → Finset (Cube m) → Prop :=
  fun c g F => g ≤ cap c ∧ PhaseBal F ∧ (∀ ζ, (F.filter fun w => w ∈ rowOf Bᶜ ζ).card ≤ 4) ∧
    F.card + 4 * (cap c - g) ≤ T

lemma rowOf_eq_of_mem {S : Finset (Fin m)} {ζ ζ' w : Cube m} (h : w ∈ rowOf S ζ) (h' : w ∈ rowOf S ζ') :
    rowOf S ζ = rowOf S ζ' := by
  ext y
  rw [mem_rowOf, mem_rowOf]
  rw [mem_rowOf] at h h'
  constructor
  · intro hy i hi; rw [hy i hi, ← h i hi, h' i hi]
  · intro hy i hi; rw [hy i hi, ← h' i hi, h i hi]

lemma even_card_compl_of_phaseBal (hm : 1 ≤ m) {F : Finset (Cube m)} (hbal : PhaseBal F) :
    Even (univ \ F).card := even_card_sdiff_of_parity hm hbal.1

/-- **Admissible rows are pairing-Hamiltonian.** -/
theorem cellAdm_rowGood (h11 : Theorem11) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (B : Finset (Fin m)) (T : ℕ) {ι : Type*} (cap : ι → ℕ),
      C * (3 * √((Bᶜ).card + 1) + Real.log (T + 2)) ≤ B.card → T + 4 ≤ 2 ^ m →
      RowGood (cellAdm B T cap) := by
  classical
  obtain ⟨C, hC, h⟩ := theorem11_split h11
  refine ⟨C, hC, fun m B T ι cap hℓ hT => ?_⟩
  intro a g F ⟨_, hbal, hcell, hcard⟩
  have hFT : F.card ≤ T := by omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at hT
    · exact h0
  have hU : (univ \ F).card = 2 ^ m - F.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_cube]
  refine ⟨by omega, even_card_compl_of_phaseBal hm1 hbal, ?_⟩
  intro P hP
  refine h m Bᶜ 2 F (by norm_num) hbal (fun u₀ => ?_) ?_ P hP
  · have e : (F.filter fun u => ∀ k ∈ Bᶜ, u k = u₀ k) = F.filter fun w => w ∈ rowOf Bᶜ u₀ := by
      congr 1; ext w; rw [mem_rowOf]
    rw [e]; exact hcell u₀
  · have hcB : (m - Bᶜ.card : ℕ) = B.card := by
      rw [card_compl, Fintype.card_fin]; have := card_le_univ B; simp at this; omega
    rw [hcB]
    have hlog : Real.log (F.card + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : F.card + 2 ≤ T + 2))
    have : C * ((2 + 1) * √((Bᶜ).card + 1) + Real.log (F.card + 2)) ≤
        C * (3 * √((Bᶜ).card + 1) + Real.log (T + 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le; norm_num; linarith
    push_cast at this ⊢
    linarith

/-- An untouched secondary cell. -/
lemma exists_untouched_cell (B : Finset (Fin m)) (Del : Finset (Cube m))
    (h : Del.card < 2 ^ (Bᶜ).card) : ∃ ζ : Cube m, ∀ w ∈ Del, w ∉ rowOf Bᶜ ζ := by
  classical
  set O := Bᶜ
  have himg : (Del.image fun w => (splitO O w).1).card < (univ : Finset (Cube O.card)).card := by
    rw [card_cube]; exact lt_of_le_of_lt card_image_le h
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card himg
  refine ⟨(splitO O).symm (x, fun _ => false), fun w hw hwc => hx (mem_image.mpr ⟨w, hw, ?_⟩)⟩
  have : (splitO O w).1 = (splitO O ((splitO O).symm (x, fun _ => false))).1 :=
    (splitO_fst_eq_iff O _ _).mpr (mem_rowOf.mp hwc)
  rw [this]; simp

/-- **Root selection in an untouched cell.** -/
theorem cellAdm_sel {Tr : SimpleGraph ι} {B : Finset (Fin m)} {T : ℕ} {cap : ι → ℕ}
    (hℓ : 16 < B.card) (hcells : 2 * T < 2 ^ (Bᶜ).card) :
    SelProp Tr (cellAdm (m := m) B T cap) cap := by
  classical
  intro a b _ F g hF hga hgb A A' _ _ _ PA PB hPA hPB
  obtain ⟨-, -, -, hFa⟩ := hF a
  obtain ⟨-, -, -, hFb⟩ := hF b
  obtain ⟨ζ, hζ⟩ := exists_untouched_cell B (F a ∪ F b)
    (lt_of_le_of_lt (card_union_le _ _) (by omega))
  have hD : ((F a ∪ F b).filter fun w => w ∈ rowOf Bᶜ ζ).card ≤ 0 := by
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]; exact hζ
  have hroom : 0 + 2 < 2 ^ (B.card - 3) := by
    have : 2 ^ 4 ≤ 2 ^ (B.card - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨j, hjB, w₁, w₂, hw₁, hw₂, hj₁, hj₂, he₁, he₂, hlive, hfa₁, hfa₂, hfb₁, hfb₂, hacA, hacB⟩ :=
    local_roots hPA.isMatchingGraph hPB.isMatchingGraph a b B ζ hℓ (F a ∪ F b) hD hroom
  obtain ⟨hGbal, hG4⟩ := group_phaseBal hj₁ hj₂ he₁ he₂
  have hd : w₁ ≠ w₂ := fun h => he₂ (h ▸ he₁)
  have hdist : w₁ ≠ w₂ ∧ w₁ ≠ flip j w₂ ∧ flip j w₁ ≠ w₂ ∧ flip j w₁ ≠ flip j w₂ :=
    ⟨hd, flip_ne_of_false hj₁ hj₂, fun h => flip_ne_of_false hj₂ hj₁ h.symm,
      fun h => hd (flip_injective j h)⟩
  set G := rootGroup w₁ (flip j w₁) w₂ (flip j w₂)
  have hjc : j ∉ Bᶜ := by simpa using hjB
  have hGcell : ∀ w ∈ G, w ∈ rowOf Bᶜ ζ := by
    intro w hw
    simp only [G, rootGroup, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hw₁
    · exact flip_mem_rowOf hjc hw₁
    · exact hw₂
    · exact flip_mem_rowOf hjc hw₂
  have hliveA : ∀ w ∈ G, w ∉ F a := fun w hw h => hlive w hw (mem_union_left _ h)
  have hliveB : ∀ w ∈ G, w ∉ F b := fun w hw h => hlive w hw (mem_union_right _ h)
  have hadm : ∀ c, g c + 1 ≤ cap c → (∀ w ∈ G, w ∉ F c) → (∀ w ∈ F c, w ∉ rowOf Bᶜ ζ) →
      cellAdm B T cap c (g c + 1) (F c ∪ G) := by
    intro c hgc hl hun
    obtain ⟨-, hbal, hcell, hcard⟩ := hF c
    have hdj : Disjoint (F c) G := Finset.disjoint_left.mpr fun w hw hwG => hl w hwG hw
    refine ⟨hgc, phaseBal_union hbal hGbal hdj, fun ζ' => ?_, ?_⟩
    · rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdj)]
      by_cases hmeet : ∃ w ∈ G, w ∈ rowOf Bᶜ ζ'
      · obtain ⟨w, hwG, hw'⟩ := hmeet
        have heq := rowOf_eq_of_mem (hGcell w hwG) hw'
        have h0 : ((F c).filter fun w => w ∈ rowOf Bᶜ ζ').card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro v hv; rw [← heq]; exact hun v hv
        rw [h0, zero_add]
        exact (card_filter_le _ _).trans hG4.le
      · push Not at hmeet
        have h0 : (G.filter fun w => w ∈ rowOf Bᶜ ζ').card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; exact hmeet
        rw [h0, add_zero]; exact hcell ζ'
    · rw [card_union_of_disjoint hdj, hG4]; omega
  exact ⟨w₁, flip j w₁, w₂, flip j w₂, ⟨adj_flip j w₁, adj_flip j w₂, hdist, hliveA, hliveB,
    ⟨hfa₁, hfa₂⟩, ⟨hfb₁, hfb₂⟩, hacA, hacB,
    hadm a hga hliveA (fun w hw => hζ w (mem_union_left _ hw)),
    hadm b hgb hliveB (fun w hw => hζ w (mem_union_right _ hw))⟩⟩

open Classical in
/-- **Tree splicing with secondary cells.** -/
theorem cell_splice (h11 : Theorem11) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (B : Finset (Fin m)) (T : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
      (Tr : SimpleGraph ι) (cap : ι → ℕ),
      C * (3 * √((Bᶜ).card + 1) + Real.log (T + 2)) ≤ B.card → T + 4 ≤ 2 ^ m →
      16 < B.card → 2 * T < 2 ^ (Bᶜ).card → Tr.Connected →
      (∀ c, (univ.filter fun d => Tr.Adj c d).card ≤ cap c) →
      ∀ F : ι → Finset (Cube m), (∀ c, cellAdm B T cap c 0 (F c)) →
      ∀ P : SimpleGraph (ι × Cube m), IsPairingOn (liveSet F univ) P →
        ∃ C', IsCompanionOn (rowHost Tr m) (liveSet F univ) P C' := by
  obtain ⟨C, hC, hrow⟩ := cellAdm_rowGood h11
  exact ⟨C, hC, fun m B T ι _ _ Tr cap hℓ hT h16 hcells hTr hcap F hF P hP =>
    lemma10_tree (hrow m B T cap hℓ hT) (cellAdm_sel h16 hcells) hTr hcap F hF P hP⟩

end X1362
