import X1362.WinTree

/-!
# Toughness of the surviving row graph

`directed-finish.md` l. 168–185. Let `𝒦` be a family of nonempty,
pairwise disjoint sets of rows inside `Y`, each closed under cube adjacency
within `Y` (the components of `Y`).
* `card_comp_gray`: `|𝒦| ≤ 1 + |Yᶜ|`. Each component's first row in the Gray
  order follows a row outside `Y`, or is the first row.
* `card_comp_cert`: if `Yᶜ ⊆ U ∪ C` and the row certificate holds, then
  `a₀ (|𝒦| - 1) ≤ |C|`. Components of at most half the cube have a boundary
  of at least one edge per row, all of it into `U ∪ C`, so their union is
  small. The certificate then bounds it by `|C|/a₀`.
-/

namespace X1362

open SimpleGraph Finset

variable {d : ℕ}

/-- **Counting components along the Gray path.** -/
theorem card_comp_gray (Y : Finset (Cube d)) (𝒦 : Finset (Finset (Cube d)))
    (hsub : ∀ K ∈ 𝒦, K ⊆ Y) (hne : ∀ K ∈ 𝒦, K.Nonempty)
    (hdisj : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → Disjoint K K')
    (hclosed : ∀ K ∈ 𝒦, ∀ x ∈ K, ∀ y ∈ Y, (cubeGraph d).Adj x y → y ∈ K) :
    𝒦.card ≤ 1 + (univ \ Y).card := by
  classical
  -- the first index of a component
  let fst : Finset (Cube d) → ℕ := fun K => if h : K.Nonempty then (K.image grayIdx).min' (h.image _) else 0
  have hfst : ∀ K ∈ 𝒦, ∃ x ∈ K, grayIdx x = fst K ∧ ∀ y ∈ K, grayIdx x ≤ grayIdx y := by
    intro K hK
    have h := hne K hK
    simp only [fst, dif_pos h]
    obtain ⟨x, hx, hxe⟩ := mem_image.mp ((K.image grayIdx).min'_mem (h.image _))
    exact ⟨x, hx, hxe, fun y hy => hxe ▸ (K.image grayIdx).min'_le _ (mem_image_of_mem _ hy)⟩
  have hinj : Set.InjOn fst 𝒦 := by
    intro K hK K' hK' h
    by_contra hne'
    obtain ⟨x, hx, hxe, -⟩ := hfst K hK
    obtain ⟨x', hx', hxe', -⟩ := hfst K' hK'
    have : x = x' := by rw [← rowAt_grayIdx x, ← rowAt_grayIdx x', hxe, hxe', h]
    subst this
    exact Finset.disjoint_left.mp (hdisj K hK K' hK' hne') hx hx'
  have hmaps : ∀ K ∈ 𝒦, fst K ∈ insert 0 ((univ \ Y).image fun y => grayIdx y + 1) := by
    intro K hK
    obtain ⟨x, hx, hxe, hmin⟩ := hfst K hK
    rcases Nat.eq_zero_or_pos (grayIdx x) with h0 | hpos
    · rw [← hxe, h0]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_image.mpr ⟨rowAt d (grayIdx x - 1), ?_, ?_⟩)
      · rw [mem_sdiff]; refine ⟨mem_univ _, fun hy => ?_⟩
        have hlt : grayIdx x - 1 < (grayList d).length := by have := grayIdx_lt x; omega
        have hadj : (cubeGraph d).Adj x (rowAt d (grayIdx x - 1)) := by
          apply grayG_le
          show grayIdx x + 1 = grayIdx (rowAt d (grayIdx x - 1)) ∨ grayIdx (rowAt d (grayIdx x - 1)) + 1 = grayIdx x
          rw [grayIdx_rowAt hlt]; right; omega
        have := hmin _ (hclosed K hK x hx _ hy hadj)
        rw [grayIdx_rowAt hlt] at this; omega
      · have hlt : grayIdx x - 1 < (grayList d).length := by have := grayIdx_lt x; omega
        rw [grayIdx_rowAt hlt, ← hxe]; omega
  calc 𝒦.card = (𝒦.image fst).card := (card_image_of_injOn hinj).symm
    _ ≤ (insert 0 ((univ \ Y).image fun y => grayIdx y + 1)).card :=
        card_le_card (image_subset_iff.mpr hmaps)
    _ ≤ ((univ \ Y).image fun y => grayIdx y + 1).card + 1 := card_insert_le _ _
    _ ≤ 1 + (univ \ Y).card := by have := card_image_le (s := univ \ Y) (f := fun y => grayIdx y + 1); omega

open Classical in
/-- **Counting components with the row certificate.** -/
theorem card_comp_cert (hd : 1 ≤ d) (Y : Finset (Cube d)) (𝒦 : Finset (Finset (Cube d)))
    (hsub : ∀ K ∈ 𝒦, K ⊆ Y) (hne : ∀ K ∈ 𝒦, K.Nonempty)
    (hdisj : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → Disjoint K K')
    (hclosed : ∀ K ∈ 𝒦, ∀ x ∈ K, ∀ y ∈ Y, (cubeGraph d).Adj x y → y ∈ K)
    (U C : Finset (Cube d)) (hYc : ∀ y, y ∉ Y → y ∈ U ∨ y ∈ C) (hYU : Disjoint Y U)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {sc : ℕ}
    (hcert : ∀ X : Finset (Cube d), Disjoint X U → X.card ≤ sc → a₀ * d * X.card ≤ survBdry U X)
    (hsmall : d * (U.card + C.card) ≤ sc) :
    a₀ * ((𝒦.card : ℝ) - 1) ≤ C.card := by
  classical
  set Small := 𝒦.filter fun K => 2 * K.card ≤ 2 ^ d
  set Big := 𝒦.filter fun K => ¬ 2 * K.card ≤ 2 ^ d
  have hBig : Big.card ≤ 1 := by
    apply card_le_one.mpr
    intro K hK K' hK'
    by_contra hKK
    obtain ⟨hK1, hK2⟩ := mem_filter.mp hK
    obtain ⟨hK1', hK2'⟩ := mem_filter.mp hK'
    have h := card_union_of_disjoint (hdisj K hK1 K' hK1' hKK)
    have := card_le_univ (K ∪ K')
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    omega
  have hsplit : 𝒦.card = Small.card + Big.card := (card_filter_add_card_filter_not _).symm
  set S' := Small.biUnion id
  have hS'card : S'.card = ∑ K ∈ Small, K.card :=
    card_biUnion fun K hK K' hK' h => hdisj K (mem_filter.mp hK).1 K' (mem_filter.mp hK').1 h
  have hSmall_le : Small.card ≤ S'.card := by
    rw [hS'card, card_eq_sum_ones]
    exact sum_le_sum fun K hK => (hne K (mem_filter.mp hK).1).card_pos
  have hS'Y : S' ⊆ Y := by
    intro x hx; obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hx
    exact hsub K (mem_filter.mp hK).1 hxK
  -- the boundary of a small component goes to `U ∪ C`
  have hcomp : ∀ K ∈ Small, K.card ≤ ∑ x ∈ K, (univ.filter fun i : Fin d => flip i x ∈ U ∪ C).card := by
    intro K hK
    obtain ⟨hK𝒦, hKs⟩ := mem_filter.mp hK
    have h1 := outDeg_ge K
    have hpos : (0 : ℝ) < K.card := by exact_mod_cast (hne K hK𝒦).card_pos
    have hlog : Real.logb 2 K.card ≤ d - 1 := by
      have : (K.card : ℝ) ≤ 2 ^ ((d : ℝ) - 1) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
        have : (2 * K.card : ℝ) ≤ 2 ^ d := by exact_mod_cast hKs
        linarith
      calc Real.logb 2 K.card ≤ Real.logb 2 (2 ^ ((d : ℝ) - 1)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos this
        _ = d - 1 := by rw [Real.logb_rpow (by norm_num) (by norm_num)]
    have h2 : (K.card : ℝ) ≤ outDeg K := by nlinarith
    have h3 : outDeg K ≤ ∑ x ∈ K, (univ.filter fun i : Fin d => flip i x ∈ U ∪ C).card := by
      unfold outDeg
      apply sum_le_sum; intro x hx
      apply card_le_card; intro i hi
      have hn := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_cases hY : flip i x ∈ Y
      · exact absurd (hclosed K hK𝒦 x hx _ hY (adj_flip i x)) hn
      · rcases hYc _ hY with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ h
    have : K.card ≤ outDeg K := by exact_mod_cast h2
    omega
  have hS'small : S'.card ≤ sc := by
    have h1 : S'.card ≤ ∑ x ∈ S', (univ.filter fun i : Fin d => flip i x ∈ U ∪ C).card := by
      have e : ∑ x ∈ S', (univ.filter fun i : Fin d => flip i x ∈ U ∪ C).card =
          ∑ K ∈ Small, ∑ x ∈ id K, (univ.filter fun i : Fin d => flip i x ∈ U ∪ C).card :=
        sum_biUnion fun K hK K' hK' h => hdisj K (mem_filter.mp hK).1 K' (mem_filter.mp hK').1 h
      rw [hS'card, e]
      exact sum_le_sum hcomp
    have h2 := card_flip_into S' (U ∪ C)
    have h3 := card_union_le U C
    have : d * (U ∪ C).card ≤ d * (U.card + C.card) := Nat.mul_le_mul_left _ h3
    omega
  have hcert' := hcert S' (Finset.disjoint_of_subset_left hS'Y hYU) hS'small
  -- the surviving boundary of `S'` goes to `C`
  have hbd : survBdry U S' ≤ d * C.card := by
    refine le_trans ?_ (card_flip_into S' C)
    unfold survBdry
    apply sum_le_sum; intro x hx
    apply card_le_card; intro i hi
    obtain ⟨hn1, hn2⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hx
    by_cases hY : flip i x ∈ Y
    · exact absurd (mem_biUnion.mpr ⟨K, hK, hclosed K (mem_filter.mp hK).1 x hxK _ hY (adj_flip i x)⟩) hn1
    · exact (hYc _ hY).resolve_left hn2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : a₀ * d * S'.card ≤ d * C.card := by
    have : (survBdry U S' : ℝ) ≤ d * C.card := by exact_mod_cast hbd
    linarith
  have h2 : a₀ * S'.card ≤ C.card := by
    have := le_of_mul_le_mul_left (by nlinarith : d * (a₀ * S'.card) ≤ d * C.card) hdR
    exact this
  have h3 : ((𝒦.card : ℝ) - 1) ≤ S'.card := by
    have : 𝒦.card ≤ S'.card + 1 := by omega
    have : (𝒦.card : ℝ) ≤ S'.card + 1 := by exact_mod_cast this
    linarith
  nlinarith

/-- The surviving row graph. -/
def survG (U : Finset (Cube d)) : SimpleGraph (SurvRow U) := (cubeGraph d).comap Subtype.val

open Classical in
/-- **Component bounds for the surviving row graph minus `S`.** -/
theorem surv_comp_bounds (hd : 1 ≤ d) (U : Finset (Cube d)) (S : Finset (SurvRow U))
    {a₀ : ℝ} (ha₀ : 0 < a₀) {sc : ℕ}
    (hcert : ∀ X : Finset (Cube d), Disjoint X U → X.card ≤ sc → a₀ * d * X.card ≤ survBdry U X) :
    Nat.card ((survG U).induce {v | v ∉ S}).ConnectedComponent ≤ 1 + U.card + S.card ∧
      (d * (U.card + S.card) ≤ sc →
        a₀ * ((Nat.card ((survG U).induce {v | v ∉ S}).ConnectedComponent : ℝ) - 1) ≤ S.card) := by
  classical
  set H := (survG U).induce {v | v ∉ S}
  set Y : Finset (Cube d) := univ.filter fun x => ∃ h : x ∉ U, (⟨x, h⟩ : SurvRow U) ∉ S
  set Sc : Finset (Cube d) := S.map (Function.Embedding.subtype _)
  let Kset : H.ConnectedComponent → Finset (Cube d) := fun κ =>
    univ.filter fun x => ∃ h : x ∉ U, ∃ h' : (⟨x, h⟩ : SurvRow U) ∉ S, H.connectedComponentMk ⟨⟨x, h⟩, h'⟩ = κ
  have hKne : ∀ κ, (Kset κ).Nonempty := by
    intro κ
    obtain ⟨v, rfl⟩ := κ.exists_rep
    exact ⟨v.1.1, mem_filter.mpr ⟨mem_univ _, v.1.2, v.2, rfl⟩⟩
  have hKinj : Function.Injective Kset := by
    intro κ κ' h
    obtain ⟨x, hx⟩ := hKne κ
    have hx' : x ∈ Kset κ' := h ▸ hx
    obtain ⟨h1, h2, e1⟩ := (mem_filter.mp hx).2
    obtain ⟨h1', h2', e2⟩ := (mem_filter.mp hx').2
    rw [← e1, ← e2]
  set 𝒦 := (univ : Finset H.ConnectedComponent).image Kset
  have hN : Nat.card H.ConnectedComponent = 𝒦.card := by
    rw [Nat.card_eq_fintype_card, card_image_of_injective _ hKinj, card_univ]
  have hsub : ∀ K ∈ 𝒦, K ⊆ Y := by
    intro K hK x hx
    obtain ⟨κ, -, rfl⟩ := mem_image.mp hK
    obtain ⟨h1, h2, -⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, h1, h2⟩
  have hne : ∀ K ∈ 𝒦, K.Nonempty := by
    intro K hK; obtain ⟨κ, -, rfl⟩ := mem_image.mp hK; exact hKne κ
  have hdisj : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → Disjoint K K' := by
    intro K hK K' hK' hKK
    obtain ⟨κ, -, rfl⟩ := mem_image.mp hK
    obtain ⟨κ', -, rfl⟩ := mem_image.mp hK'
    rw [Finset.disjoint_left]
    intro x hx hx'
    apply hKK
    obtain ⟨h1, h2, e1⟩ := (mem_filter.mp hx).2
    obtain ⟨h1', h2', e2⟩ := (mem_filter.mp hx').2
    rw [← e1, ← e2]
  have hclosed : ∀ K ∈ 𝒦, ∀ x ∈ K, ∀ y ∈ Y, (cubeGraph d).Adj x y → y ∈ K := by
    intro K hK x hx y hy hxy
    obtain ⟨κ, -, rfl⟩ := mem_image.mp hK
    obtain ⟨h1, h2, e1⟩ := (mem_filter.mp hx).2
    obtain ⟨h1', h2'⟩ := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _, h1', h2', ?_⟩
    rw [← e1]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    exact (SimpleGraph.Adj.reachable (show H.Adj ⟨⟨x, h1⟩, h2⟩ ⟨⟨y, h1'⟩, h2'⟩ from hxy)).symm
  have hYc : ∀ y, y ∉ Y → y ∈ U ∨ y ∈ Sc := by
    intro y hy
    by_cases hU : y ∈ U
    · exact Or.inl hU
    · right
      have : (⟨y, hU⟩ : SurvRow U) ∈ S := by
        by_contra h; exact hy (mem_filter.mpr ⟨mem_univ _, hU, h⟩)
      exact mem_map.mpr ⟨_, this, rfl⟩
  have hYU : Disjoint Y U := by
    rw [Finset.disjoint_left]; intro x hx hU
    obtain ⟨h1, -⟩ := (mem_filter.mp hx).2; exact h1 hU
  have hSc : Sc.card = S.card := card_map _
  have hYcard : (univ \ Y).card ≤ U.card + S.card := by
    have : univ \ Y ⊆ U ∪ Sc := by
      intro y hy; rcases hYc y (mem_sdiff.mp hy).2 with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ h
    have := card_le_card this
    have := card_union_le U Sc
    omega
  refine ⟨?_, fun hsm => ?_⟩
  · rw [hN]; have := card_comp_gray Y 𝒦 hsub hne hdisj hclosed; omega
  · rw [hN]
    have := card_comp_cert hd Y 𝒦 hsub hne hdisj hclosed U Sc hYc hYU ha₀ hcert (by rw [hSc]; exact hsm)
    rw [hSc] at this; exact this

open Classical in
/-- **A bounded-degree spanning tree of the surviving rows** (Win). -/
theorem surv_tree (hWin : WinTree) (hd : 1 ≤ d) (U : Finset (Cube d)) (hUlt : U.card < 2 ^ d)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1) {sc : ℕ}
    (hcert : ∀ X : Finset (Cube d), Disjoint X U → X.card ≤ sc → a₀ * d * X.card ≤ survBdry U X)
    (hU : 2 * d * U.card ≤ sc) (k : ℕ) (hk : 3 ≤ k) (hka : 2 + 1 / a₀ ≤ (k : ℝ) - 2) :
    ∃ T : SimpleGraph (SurvRow U), T ≤ survG U ∧ T.IsTree ∧ ∀ v, (T.neighborSet v).ncard ≤ k := by
  classical
  have hne : Nonempty (SurvRow U) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : U = univ := by
      ext x; simp only [mem_univ, iff_true]; by_contra hx; exact h.false ⟨x, hx⟩
    rw [this, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hUlt
    omega
  have ha₀' : 1 ≤ 1 / a₀ := by rw [le_div_iff₀ ha₀]; linarith
  apply hWin (SurvRow U) (survG U) k hk
  · -- connectivity from the bounds at `S = ∅`
    rw [connected_iff]
    refine ⟨?_, hne⟩
    intro x y
    obtain ⟨hA, hB⟩ := surv_comp_bounds hd U ∅ ha₀ hcert
    have h1 : Nat.card ((survG U).induce {v | v ∉ (∅ : Finset (SurvRow U))}).ConnectedComponent ≤ 1 := by
      rcases Nat.eq_zero_or_pos U.card with h0 | hpos
      · simp only [card_empty, add_zero] at hA; omega
      · have := hB (by simp; nlinarith)
        simp only [card_empty, Nat.cast_zero] at this
        have : (Nat.card ((survG U).induce {v | v ∉ (∅ : Finset (SurvRow U))}).ConnectedComponent : ℝ) ≤ 1 := by
          nlinarith
        exact_mod_cast this
    have hx : x ∈ {v | v ∉ (∅ : Finset (SurvRow U))} := by simp
    have hy : y ∈ {v | v ∉ (∅ : Finset (SurvRow U))} := by simp
    have heq : ((survG U).induce {v | v ∉ (∅ : Finset (SurvRow U))}).connectedComponentMk ⟨x, hx⟩ =
        ((survG U).induce {v | v ∉ (∅ : Finset (SurvRow U))}).connectedComponentMk ⟨y, hy⟩ := by
      haveI : Finite ((survG U).induce {v | v ∉ (∅ : Finset (SurvRow U))}).ConnectedComponent := inferInstance
      exact (Finite.card_le_one_iff_subsingleton.mp h1).elim _ _
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
    exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
  · -- toughness
    intro S hS2
    obtain ⟨hA, hB⟩ := surv_comp_bounds hd U S ha₀ hcert
    set N := Nat.card ((survG U).induce {v | v ∉ S}).ConnectedComponent
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rcases le_or_gt U.card S.card with hUS | hUS
    · have hS1 : 1 ≤ S.card := by omega
      have : (N : ℝ) ≤ 3 * S.card := by
        have : (N : ℝ) ≤ 1 + U.card + S.card := by exact_mod_cast hA
        have : (U.card : ℝ) ≤ S.card := by exact_mod_cast hUS
        have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS1
        linarith
      have h3 : (3 : ℝ) ≤ (k : ℝ) - 2 := by linarith
      have : (N : ℝ) ≤ ((k - 2 : ℕ) : ℝ) * S.card := by
        rw [hk2]; nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
      exact_mod_cast this
    · have h := hB (by nlinarith)
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hS2
      have hS1 : (1 : ℝ) ≤ S.card := by
        have : a₀ ≤ S.card := by nlinarith
        have : (0 : ℝ) < S.card := by linarith
        have : 0 < S.card := by exact_mod_cast this
        exact_mod_cast this
      have : (N : ℝ) ≤ (1 + 1 / a₀) * S.card := by
        have : (N : ℝ) - 1 ≤ S.card / a₀ := by rw [le_div_iff₀ ha₀]; linarith
        have : S.card / a₀ = 1 / a₀ * S.card := by ring
        nlinarith
      have : (N : ℝ) ≤ ((k - 2 : ℕ) : ℝ) * S.card := by
        rw [hk2]; nlinarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
      exact_mod_cast this

end X1362
