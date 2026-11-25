import X1362.SmallImbalance

/-!
# Lemma 3 (exact Hall test with balanced faults)

`signed-cell-preliminaries.md` l. 100–136.  Let `F` consist of `k` vertices
of each parity of `Q_d`, `1 ≤ k ≤ d - 2`, and let `D` be a matching in
`Q_d - F`.  Then `Q_d - F - D` has a perfect matching iff
`c_B ≥ b_B - a_B` for every coordinate half `B`.

Hall's theorem is Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective`.
-/

namespace X1362

open SimpleGraph Finset

variable {d : ℕ}

/-- The residual graph `Q_d - F - D`. -/
def residual (F : Finset (Cube d)) (D : SimpleGraph (Cube d)) : SimpleGraph (Cube d) where
  Adj x y := (cubeGraph d).Adj x y ∧ x ∉ F ∧ y ∉ F ∧ ¬ D.Adj x y
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h3, h2, fun h => h4 h.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `Q_d - F - D` has a perfect matching: a subgraph `M` of the residual graph
in which every surviving vertex has exactly one neighbour. -/
def HasResidualPM (F : Finset (Cube d)) (D : SimpleGraph (Cube d)) : Prop :=
  ∃ M : SimpleGraph (Cube d), M ≤ residual F D ∧ ∀ x, x ∉ F → ∃! y, M.Adj x y

/-- `D` is a matching in `Q_d - F`. -/
structure IsFaultMatching (F : Finset (Cube d)) (D : SimpleGraph (Cube d)) : Prop where
  le : D ≤ cubeGraph d
  avoid : ∀ x y, D.Adj x y → x ∉ F ∧ y ∉ F
  unique : ∀ x y y', D.Adj x y → D.Adj x y' → y = y'

/-- `a_B`: even faults in the half `B = {x j = β}`. -/
def aB (F : Finset (Cube d)) (j : Fin d) (β : Bool) : ℕ :=
  (F.filter fun x => IsEven x ∧ x j = β).card

/-- `b_B`: odd faults in `B`. -/
def bB (F : Finset (Cube d)) (j : Fin d) (β : Bool) : ℕ :=
  (F.filter fun x => ¬ IsEven x ∧ x j = β).card

/-- The surviving edges outside `D` from even vertices of `B` to odd vertices
outside `B`, indexed by their even end (the only edge from `x ∈ B` leaving `B`
is `x x^j`). -/
noncomputable def cSet (F : Finset (Cube d)) (D : SimpleGraph (Cube d)) (j : Fin d) (β : Bool) :
    Finset (Cube d) := by
  classical exact
    univ.filter fun x => IsEven x ∧ x j = β ∧ x ∉ F ∧ flip j x ∉ F ∧ ¬ D.Adj x (flip j x)

lemma mem_cSet {F : Finset (Cube d)} {D : SimpleGraph (Cube d)} {j : Fin d} {β : Bool}
    {x : Cube d} : x ∈ cSet F D j β ↔
      IsEven x ∧ x j = β ∧ x ∉ F ∧ flip j x ∉ F ∧ ¬ D.Adj x (flip j x) := by
  classical simp [cSet]

/-- `c_B`. -/
noncomputable def cB (F : Finset (Cube d)) (D : SimpleGraph (Cube d)) (j : Fin d) (β : Bool) : ℕ :=
  (cSet F D j β).card

lemma eq_flip_of_adj_ne {x y : Cube d} {j : Fin d} (h : (cubeGraph d).Adj x y)
    (hj : y j ≠ x j) : y = flip j x := by
  obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h
  rw [flip_apply_ne_iff.mp hj]

lemma isEven_of_adj {x y : Cube d} (h : (cubeGraph d).Adj x y) : IsEven y ↔ ¬ IsEven x :=
  isEven_iff_not_of_adj h

lemma half_even_eq_odd (hd : 2 ≤ d) (j : Fin d) (β : Bool) :
    (univ.filter fun x : Cube d => IsEven x ∧ x j = β).card =
      (univ.filter fun x : Cube d => ¬ IsEven x ∧ x j = β).card := by
  have := card_half_colour_eq (isProper_oddCol (d := d)) j β false hd
  simp only [Bool.not_false, oddCol_eq_false, oddCol_eq_true] at this
  convert this using 2 <;> ext x <;> simp [and_comm]

lemma even_eq_odd (hd : 1 ≤ d) :
    (univ.filter fun x : Cube d => IsEven x).card =
      (univ.filter fun x : Cube d => ¬ IsEven x).card := card_even_eq_card_odd hd

/-! ## Necessity -/

/-- **Lemma 3, necessity** (l. 109–110): a perfect matching sends `b_B - a_B`
more edges out of the even side of `B` than out of its odd side. -/
theorem lemma3_necessary (hd : 2 ≤ d) {F : Finset (Cube d)} {D : SimpleGraph (Cube d)}
    (hM : HasResidualPM F D) (j : Fin d) (β : Bool) :
    (bB F j β : ℤ) - aB F j β ≤ cB F D j β := by
  classical
  obtain ⟨M, hMle, hMu⟩ := hM
  let μ : Cube d → Cube d := fun x => if h : x ∉ F then (hMu x h).exists.choose else x
  have hμ : ∀ x, x ∉ F → M.Adj x (μ x) := by
    intro x hx; simp only [μ, hx, not_false_eq_true, dite_true]; exact (hMu x hx).exists.choose_spec
  have hμF : ∀ x, x ∉ F → μ x ∉ F := fun x hx => (hMle (hμ x hx)).2.2.1
  have hμμ : ∀ x, x ∉ F → μ (μ x) = x := fun x hx =>
    (hMu (μ x) (hμF x hx)).unique (hμ _ (hμF x hx)) (hμ x hx).symm
  have hμadj : ∀ x, x ∉ F → (cubeGraph d).Adj x (μ x) := fun x hx => (hMle (hμ x hx)).1
  have hμpar : ∀ x, x ∉ F → (IsEven (μ x) ↔ ¬ IsEven x) := fun x hx => isEven_of_adj (hμadj x hx)
  set survE := univ.filter fun x : Cube d => IsEven x ∧ x j = β ∧ x ∉ F
  set survO := univ.filter fun x : Cube d => ¬ IsEven x ∧ x j = β ∧ x ∉ F
  have hin : (survE.filter fun x => μ x j = β).card = (survO.filter fun x => μ x j = β).card := by
    apply Finset.card_nbij' μ μ
    · intro x hx
      simp only [survE, survO, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨⟨by rw [hμpar x hx.1.2.2]; exact not_not.mpr hx.1.1, hx.2, hμF x hx.1.2.2⟩,
        by rw [hμμ x hx.1.2.2]; exact hx.1.2.1⟩
    · intro x hx
      simp only [survE, survO, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨⟨by rw [hμpar x hx.1.2.2]; exact hx.1.1, hx.2, hμF x hx.1.2.2⟩,
        by rw [hμμ x hx.1.2.2]; exact hx.1.2.1⟩
    · intro x hx
      simp only [survE, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      exact hμμ x hx.1.2.2
    · intro x hx
      simp only [survO, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      exact hμμ x hx.1.2.2
  have hout : (survE.filter fun x => ¬ μ x j = β).card ≤ cB F D j β := by
    apply card_le_card
    intro x hx
    simp only [survE, mem_filter, mem_univ, true_and] at hx
    obtain ⟨⟨he, hj, hF⟩, hμj⟩ := hx
    have hfl : μ x = flip j x := eq_flip_of_adj_ne (hμadj x hF) (by rw [hj]; exact hμj)
    have hres := hMle (hμ x hF)
    rw [hfl] at hres
    rw [mem_cSet]
    exact ⟨he, hj, hF, hres.2.2.1, hres.2.2.2⟩
  have hE := card_filter_add_card_filter_not (s := survE) (fun x => μ x j = β)
  have hO := card_filter_add_card_filter_not (s := survO) (fun x => μ x j = β)
  have hsE : survE.card + aB F j β = (univ.filter fun x : Cube d => IsEven x ∧ x j = β).card := by
    have : survE = (univ.filter fun x : Cube d => IsEven x ∧ x j = β) \
        F.filter fun x => IsEven x ∧ x j = β := by
      ext x; simp only [survE, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    rw [this, card_sdiff_of_subset (fun x hx => by simp at hx ⊢; exact hx.2), aB]
    have := card_le_card (show (F.filter fun x => IsEven x ∧ x j = β) ⊆
      univ.filter fun x : Cube d => IsEven x ∧ x j = β from fun x hx => by
        simp at hx ⊢; exact hx.2)
    omega
  have hsO : survO.card + bB F j β = (univ.filter fun x : Cube d => ¬ IsEven x ∧ x j = β).card := by
    have : survO = (univ.filter fun x : Cube d => ¬ IsEven x ∧ x j = β) \
        F.filter fun x => ¬ IsEven x ∧ x j = β := by
      ext x; simp only [survO, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    rw [this, card_sdiff_of_subset (fun x hx => by simp at hx ⊢; exact hx.2), bB]
    have := card_le_card (show (F.filter fun x => ¬ IsEven x ∧ x j = β) ⊆
      univ.filter fun x : Cube d => ¬ IsEven x ∧ x j = β from fun x hx => by
        simp at hx ⊢; exact hx.2)
    omega
  have hW := half_even_eq_odd hd j β
  omega

/-! ## Sufficiency: the Hall condition -/

section Hall

variable {F : Finset (Cube d)} {D : SimpleGraph (Cube d)} {k : ℕ}

/-- The residual neighbourhood of `S`. -/
noncomputable def resNbhd (F : Finset (Cube d)) (D : SimpleGraph (Cube d))
    (S : Finset (Cube d)) : Finset (Cube d) := by
  classical exact univ.filter fun y => ∃ s ∈ S, (residual F D).Adj s y

lemma mem_resNbhd {F : Finset (Cube d)} {D : SimpleGraph (Cube d)} {S : Finset (Cube d)}
    {y : Cube d} : y ∈ resNbhd F D S ↔ ∃ s ∈ S, (residual F D).Adj s y := by
  classical simp [resNbhd]

/-- **Hall condition** (l. 112–136). -/
theorem hall_condition (hFe : (F.filter fun x => IsEven x).card = k)
    (hFo : (F.filter fun x => ¬ IsEven x).card = k) (hk : k + 2 ≤ d)
    (hD : IsFaultMatching F D) (hcap : ∀ j β, (bB F j β : ℤ) - aB F j β ≤ cB F D j β)
    (S : Finset (Cube d)) (hS : ∀ s ∈ S, IsEven s ∧ s ∉ F) :
    S.card ≤ (resNbhd F D S).card := by
  classical
  have hd2 : 2 ≤ d := by omega
  set adj := (cubeGraph d).Adj
  set T := univ.filter fun y => ∃ s ∈ S, adj s y
  have hTodd : ∀ y ∈ T, ¬ IsEven y := by
    intro y hy
    obtain ⟨s, hs, hsy⟩ := (mem_filter.mp hy).2
    exact (isEven_of_adj hsy).not.mpr (not_not.mpr (hS s hs).1)
  -- private neighbours, owners, selection
  let priv : Cube d → Prop := fun y => y ∈ T ∧ ∀ s ∈ S, ∀ s' ∈ S, adj s y → adj s' y → s = s'
  let hasPriv : Cube d → Prop := fun s => ∃ y, adj s y ∧ priv y
  set O := S.filter hasPriv
  let sel : Cube d → Cube d := fun s => if h : hasPriv s then h.choose else s
  have hsel : ∀ s ∈ O, adj s (sel s) ∧ priv (sel s) := by
    intro s hs
    have h := (mem_filter.mp hs).2
    simp only [sel, h, dite_true]; exact h.choose_spec
  have hselinj : Set.InjOn sel O := by
    intro s hs s' hs' heq
    have h1 := hsel s hs; have h2 := hsel s' hs'
    rw [← heq] at h2
    exact h1.2.2 s (mem_filter.mp hs).1 s' (mem_filter.mp hs').1 h1.1 h2.1
  set U := O.image sel
  have hUc : U.card = O.card := card_image_of_injOn hselinj
  have hUT : U ⊆ T := by
    intro y hy; obtain ⟨s, hs, rfl⟩ := mem_image.mp hy; exact (hsel s hs).2.1
  set A' := S ∪ (T \ U)
  have hevA : evenPart oddCol A' = S := by
    ext x
    simp only [evenPart, A', mem_filter, mem_union, mem_sdiff, oddCol_eq_false]
    constructor
    · rintro ⟨h | h, he⟩
      · exact h
      · exact absurd he (hTodd x h.1)
    · intro h; exact ⟨Or.inl h, (hS x h).1⟩
  have hodA : oddPart oddCol A' = T \ U := by
    ext x
    simp only [oddPart, A', mem_filter, mem_union, mem_sdiff, oddCol_eq_true]
    constructor
    · rintro ⟨h | h, he⟩
      · exact absurd (hS x h).1 he
      · exact h
    · intro h; exact ⟨Or.inr h, hTodd x h.1⟩
  -- positive edges are exactly `s — sel s`
  have hposchar : ∀ x y, PosEdge oddCol A' x y → x ∈ O ∧ y = sel x := by
    rintro x y ⟨hadj, hx, hxA, hy, hyA⟩
    have hxS : x ∈ S := by
      rw [← hevA]; exact mem_filter.mpr ⟨hxA, hx⟩
    have hyT : y ∈ T := mem_filter.mpr ⟨mem_univ _, x, hxS, hadj⟩
    have hyU : y ∈ U := by
      by_contra h; exact hyA (mem_union_right _ (mem_sdiff.mpr ⟨hyT, h⟩))
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hyU
    have := hsel s hs
    have hxs : x = s := this.2.2 x hxS s (mem_filter.mp hs).1 hadj this.1
    subst hxs
    exact ⟨hs, rfl⟩
  have hPM : PosMatching oddCol A' := by
    constructor
    · intro x y y' h1 h2
      rw [(hposchar x y h1).2, (hposchar x y' h2).2]
    · intro x x' y h1 h2
      obtain ⟨hx, hy⟩ := hposchar x y h1
      obtain ⟨hx', hy'⟩ := hposchar x' y h2
      exact hselinj hx hx' (hy.symm.trans hy')
  -- Lemma 1: nonnegative imbalance
  have hle := lemma1_card_le hd2 isProper_oddCol hPM
  rw [hevA, hodA] at hle
  obtain ⟨h', hh'⟩ := Nat.exists_eq_add_of_le hle
  have hTU : (T \ U).card + O.card = T.card := by
    rw [card_sdiff_of_subset hUT, hUc]; have := card_le_card hUT; omega
  -- general bound: |N'(S)| ≥ |T| - k - p
  have hgen : T.card ≤ (resNbhd F D S).card + k + O.card := by
    set Lost := T.filter fun y => y ∉ F ∧ y ∉ resNbhd F D S
    have hsub : T ⊆ resNbhd F D S ∪ ((T.filter fun y => y ∈ F) ∪ Lost) := by
      intro y hy
      by_cases h1 : y ∈ resNbhd F D S
      · exact mem_union_left _ h1
      · by_cases h2 : y ∈ F
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hy, h2⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hy, h2, h1⟩))
    have hTF : (T.filter fun y => y ∈ F).card ≤ k := by
      rw [← hFo]; apply card_le_card
      intro y hy; simp only [mem_filter] at hy ⊢; exact ⟨hy.2, hTodd y hy.1⟩
    let owner : Cube d → Cube d := fun y => if h : ∃ s ∈ S, adj s y then h.choose else y
    have hown : ∀ y ∈ T, owner y ∈ S ∧ adj (owner y) y := by
      intro y hy
      have h := (mem_filter.mp hy).2
      simp only [owner, h, dite_true]; exact h.choose_spec
    have hDadj : ∀ y ∈ Lost, ∀ s ∈ S, adj s y → D.Adj s y := by
      intro y hy s hs hsy
      simp only [Lost, mem_filter] at hy
      by_contra hD'
      exact hy.2.2 (mem_resNbhd.mpr ⟨s, hs, hsy, (hS s hs).2, hy.2.1, hD'⟩)
    have hLost : Lost.card ≤ O.card := by
      apply card_le_card_of_injOn owner
      · intro y hy
        have hyT : y ∈ T := (mem_filter.mp hy).1
        obtain ⟨hs, hsy⟩ := hown y hyT
        have hp : priv y := ⟨hyT, fun s1 h1 s2 h2 a1 a2 =>
          hD.unique y s1 s2 (hDadj y hy s1 h1 a1).symm (hDadj y hy s2 h2 a2).symm⟩
        exact mem_filter.mpr ⟨hs, ⟨y, hsy, hp⟩⟩
      · intro y hy y' hy' heq
        have hyT : y ∈ T := (mem_filter.mp hy).1
        have hyT' : y' ∈ T := (mem_filter.mp hy').1
        obtain ⟨hs, hsy⟩ := hown y hyT
        obtain ⟨hs', hsy'⟩ := hown y' hyT'
        rw [← heq] at hsy'
        exact hD.unique _ y y' (hDadj y hy _ hs hsy) (hDadj y' hy' _ (heq ▸ hs') hsy')
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  by_cases hbig : k ≤ h'
  · omega
  push Not at hbig
  -- small imbalance: Lemma 2
  rcases lemma2 h' d oddCol A' isProper_oddCol hPM (by rw [hevA, hodA]; exact hh') (by omega)
    with ⟨h1, -⟩ | ⟨h2, h2c⟩ | ⟨j, β, h3⟩
  · -- form 1: `S = ∅`
    have : S = ∅ := by
      ext s; simp only [notMem_empty, iff_false]; intro hs
      have := h1 s (mem_union_left _ hs)
      rw [oddCol_eq_true] at this; exact this (hS s hs).1
    simp [this]
  · -- form 2: impossible, the `k` even faults lie outside `A'`
    exfalso
    have : (F.filter fun x => IsEven x).card ≤ (univ \ A').card := by
      apply card_le_card
      intro x hx
      simp only [mem_filter] at hx
      simp only [mem_sdiff, mem_univ, true_and, A', mem_union, not_or, mem_sdiff, not_and,
        not_not]
      exact ⟨fun hs => (hS x hs).2 hx.1, fun hT => absurd hx.2 (hTodd x hT)⟩
    omega
  -- form 3
  obtain ⟨c1, c2, c3⟩ := h3
  simp only [oddCol_eq_true, oddCol_eq_false] at c1 c2
  set X := changesIn oddCol A' j β
  set Y := changesOut oddCol A' j β
  have hXmem : ∀ x, x ∈ X ↔ IsEven x ∧ x j = β ∧ x ∉ A' := by
    intro x; simp [X, changesIn]
  have hYmem : ∀ x, x ∈ Y ↔ ¬ IsEven x ∧ x j ≠ β ∧ x ∈ A' := by
    intro x; simp [Y, changesOut]
  have hSA : ∀ x, IsEven x → (x ∈ A' ↔ x ∈ S) := by
    intro x hx
    constructor
    · intro h; rw [← hevA]; exact mem_filter.mpr ⟨h, by simpa using hx⟩
    · intro h; exact mem_union_left _ h
  -- (i) odd vertices inside `B` have two distinct `S`-neighbours
  have htwo : ∀ z, ¬ IsEven z → z j = β →
      ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ adj s₁ z ∧ adj s₂ z := by
    intro z hz hzj
    set Dirs := univ.filter fun i : Fin d => i ≠ j ∧ flip i z ∈ S
    set Bad := univ.filter fun i : Fin d => i ≠ j ∧ flip i z ∉ S
    have hall : Dirs.card + Bad.card = d - 1 := by
      have := card_filter_add_card_filter_not (s := univ.filter fun i : Fin d => i ≠ j)
        (fun i => flip i z ∈ S)
      simp only [filter_filter] at this
      have e : (univ.filter fun i : Fin d => i ≠ j) = univ.erase j := by ext i; simp
      rw [e, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      exact this
    have hBad : Bad.card ≤ X.card := by
      apply card_le_card_of_injOn (fun i => flip i z)
      · intro i hi
        simp only [Bad, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
        rw [mem_coe, hXmem]
        have he : IsEven (flip i z) := (isEven_flip i z).mpr hz
        exact ⟨he, by show flip i z j = β; rw [flip_apply_ne (Ne.symm hi.1)]; exact hzj,
          fun h => hi.2 ((hSA _ he).mp h)⟩
      · intro i _ i' _ h; exact flip_eq_flip_iff.mp h
    have hX : X.card ≤ h' := by omega
    have h2 : 1 < Dirs.card := by omega
    obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ := one_lt_card_iff.mp h2
    simp only [Dirs, mem_filter, mem_univ, true_and] at hi₁ hi₂
    refine ⟨_, hi₁.2, _, hi₂.2, fun h => hne (flip_eq_flip_iff.mp h), ?_, ?_⟩
    · have := adj_flip i₁ (flip i₁ z); rwa [flip_flip] at this
    · have := adj_flip i₂ (flip i₂ z); rwa [flip_flip] at this
  -- (ii) no additions outside `B`
  have hY : Y = ∅ := by
    ext y
    simp only [notMem_empty, iff_false]
    intro hyY
    obtain ⟨hy, hyj, hyA⟩ := (hYmem y).mp hyY
    have hyTU : y ∈ T \ U := by
      rcases mem_union.mp hyA with h | h
      · exact absurd (hS y h).1 hy
      · exact h
    obtain ⟨hyT, hyU⟩ := mem_sdiff.mp hyTU
    -- every `S`-neighbour of `y` is `y^j`
    have honly : ∀ s ∈ S, adj s y → s = flip j y := by
      intro s hs hsy
      have hsj : s j = β := by
        by_contra h; exact c2 s (hS s hs).1 h (mem_union_left _ hs)
      exact eq_flip_of_adj_ne hsy.symm (by rw [hsj]; exact fun h => hyj h.symm)
    have hpriv : priv y := ⟨hyT, fun s hs s' hs' h1 h2 => (honly s hs h1).trans (honly s' hs' h2).symm⟩
    obtain ⟨s, hs, hsy⟩ := (mem_filter.mp hyT).2
    have hsfl := honly s hs hsy
    have hsO : s ∈ O := mem_filter.mpr ⟨hs, y, hsy, hpriv⟩
    obtain ⟨hadj, hpriv'⟩ := hsel s hsO
    obtain ⟨i, hi⟩ := cubeGraph_adj_iff_flip.mp hadj
    by_cases hij : i = j
    · subst hij
      have : sel s = y := by rw [hi, hsfl, flip_flip]
      exact hyU (mem_image.mpr ⟨s, hsO, this⟩)
    · have hsj : s j = β := by
        rw [hsfl, flip_apply_self]; cases h : y j <;> cases β <;> simp_all
      have hz : ¬ IsEven (sel s) := hTodd _ hpriv'.1
      have hzj : (sel s) j = β := by rw [hi, flip_apply_ne (Ne.symm hij)]; exact hsj
      obtain ⟨s₁, h₁, s₂, h₂, hne, a₁, a₂⟩ := htwo _ hz hzj
      exact hne (hpriv'.2 s₁ h₁ s₂ h₂ a₁ a₂)
  have hXc : X.card = h' := by rw [hY, card_empty] at c3; omega
  -- (iii) `|S| + h' = W`
  set halfE := univ.filter fun x : Cube d => IsEven x ∧ x j = β
  set halfO := univ.filter fun x : Cube d => ¬ IsEven x ∧ x j = β
  have hSX : S.card + X.card = halfE.card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, halfE, mem_filter, mem_univ, true_and, hXmem]
      constructor
      · rintro (h | ⟨he, hj, -⟩)
        · refine ⟨(hS x h).1, ?_⟩
          by_contra hj; exact c2 x (hS x h).1 hj (mem_union_left _ h)
        · exact ⟨he, hj⟩
      · rintro ⟨he, hj⟩
        by_cases h : x ∈ S
        · exact Or.inl h
        · exact Or.inr ⟨he, hj, fun h' => h ((hSA x he).mp h')⟩
    · rw [Finset.disjoint_left]; intro x hx hX
      exact ((hXmem x).mp hX).2.2 (mem_union_left _ hx)
  -- (iv) the surviving odd vertices of `B` are residual neighbours
  set InB := univ.filter fun z : Cube d => ¬ IsEven z ∧ z j = β ∧ z ∉ F
  have hInB : InB ⊆ resNbhd F D S := by
    intro z hz
    simp only [InB, mem_filter, mem_univ, true_and] at hz
    obtain ⟨s₁, h₁, s₂, h₂, hne, a₁, a₂⟩ := htwo z hz.1 hz.2.1
    rw [mem_resNbhd]
    by_cases hD₁ : D.Adj s₁ z
    · refine ⟨s₂, h₂, a₂, (hS s₂ h₂).2, hz.2.2, fun hD₂ => hne ?_⟩
      exact hD.unique z s₁ s₂ hD₁.symm hD₂.symm
    · exact ⟨s₁, h₁, a₁, (hS s₁ h₁).2, hz.2.2, hD₁⟩
  have hInBc : InB.card + bB F j β = halfO.card := by
    have : InB = halfO \ F.filter fun x => ¬ IsEven x ∧ x j = β := by
      ext x; simp only [InB, halfO, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
    rw [this, card_sdiff_of_subset (fun x hx => by simp [halfO] at hx ⊢; exact hx.2), bB]
    have := card_le_card (show (F.filter fun x => ¬ IsEven x ∧ x j = β) ⊆ halfO from
      fun x hx => by simp [halfO] at hx ⊢; exact hx.2)
    omega
  -- (v) the outgoing edges from `S`
  set OutB := (cSet F D j β ∩ S).image (flip j)
  have hOutB : OutB ⊆ resNbhd F D S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxc, hxS⟩ := mem_inter.mp hx
    rw [mem_cSet] at hxc
    rw [mem_resNbhd]
    exact ⟨x, hxS, adj_flip j x, hxc.2.2.1, hxc.2.2.2.1, hxc.2.2.2.2⟩
  have hOutBc : OutB.card = (cSet F D j β ∩ S).card :=
    card_image_of_injective _ (flip_injective j)
  have hdisj : Disjoint InB OutB := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz'
    rw [mem_inter, mem_cSet] at hx
    simp only [InB, mem_filter, mem_univ, true_and, flip_apply_self] at hz
    rw [hx.1.2.1] at hz; cases β <;> simp at hz
  have hcS : (cSet F D j β).card + aB F j β ≤ (cSet F D j β ∩ S).card + h' := by
    have hsplit := card_filter_add_card_filter_not (s := cSet F D j β) (fun x => x ∈ S)
    rw [filter_mem_eq_inter] at hsplit
    have hsub : (cSet F D j β).filter (fun x => x ∉ S) ⊆ X.filter fun x => x ∉ F := by
      intro x hx
      rw [mem_filter, mem_cSet] at hx
      simp only [mem_filter, hXmem]
      exact ⟨⟨hx.1.1, hx.1.2.1, fun h => hx.2 ((hSA x hx.1.1).mp h)⟩, hx.1.2.2.1⟩
    have hXF := card_filter_add_card_filter_not (s := X) (fun x => x ∉ F)
    have haX : aB F j β ≤ (X.filter fun x => ¬ x ∉ F).card := by
      apply card_le_card
      intro x hx
      simp only [mem_filter] at hx
      simp only [mem_filter, hXmem, not_not]
      exact ⟨⟨hx.2.1, hx.2.2, fun h => (hS x ((hSA x hx.2.1).mp h)).2 hx.1⟩, hx.1⟩
    have := card_le_card hsub
    omega
  have hNres := card_le_card (union_subset hInB hOutB)
  rw [card_union_of_disjoint hdisj] at hNres
  have hW : halfE.card = halfO.card := half_even_eq_odd hd2 j β
  have hcapB := hcap j β
  unfold cB at hcapB
  omega

end Hall

/-! ## Lemma 3 -/

/-- Hall's theorem (Mathlib) turns the Hall condition into a perfect matching. -/
theorem pm_of_hall {F : Finset (Cube d)} {D : SimpleGraph (Cube d)} {k : ℕ} (hd : 1 ≤ d)
    (hFe : (F.filter fun x => IsEven x).card = k) (hFo : (F.filter fun x => ¬ IsEven x).card = k)
    (hHall : ∀ S : Finset (Cube d), (∀ s ∈ S, IsEven s ∧ s ∉ F) →
      S.card ≤ (resNbhd F D S).card) :
    HasResidualPM F D := by
  classical
  let ι := {x : Cube d // IsEven x ∧ x ∉ F}
  let t : ι → Finset (Cube d) := fun x => univ.filter fun y => (residual F D).Adj x.1 y
  have hcond : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
    intro s
    have h := hHall (s.map (Function.Embedding.subtype _)) (by
      intro x hx; obtain ⟨y, -, rfl⟩ := mem_map.mp hx; exact y.2)
    rw [card_map] at h
    convert h using 2
    ext y
    simp only [t, mem_biUnion, mem_filter, mem_univ, true_and, mem_resNbhd, mem_map,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨x, hx, hxy⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, hxy⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩; exact ⟨x, hx, hxy⟩
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond
  have hfadj : ∀ x : ι, (residual F D).Adj x.1 (f x) := fun x => by simpa [t] using hft x
  have hfodd : ∀ x : ι, ¬ IsEven (f x) := fun x =>
    (isEven_of_adj (hfadj x).1).not.mpr (not_not.mpr x.2.1)
  -- `f` is onto the surviving odd vertices
  set R := univ.filter fun y : Cube d => ¬ IsEven y ∧ y ∉ F
  have hsurj : ∀ y ∈ R, ∃ x : ι, f x = y := by
    have hsub : (univ : Finset ι).image f ⊆ R := by
      intro y hy; obtain ⟨x, -, rfl⟩ := mem_image.mp hy
      simp only [R, mem_filter, mem_univ, true_and]; exact ⟨hfodd x, (hfadj x).2.2.1⟩
    have hcardι : (univ : Finset ι).card + k = (univ.filter fun x : Cube d => IsEven x).card := by
      rw [card_univ, Fintype.card_subtype]
      have := card_filter_add_card_filter_not (s := univ.filter fun x : Cube d => IsEven x)
        (fun x => x ∉ F)
      simp only [filter_filter, not_not] at this
      have e : (univ.filter fun x : Cube d => IsEven x ∧ x ∈ F) = F.filter fun x => IsEven x := by
        ext x; simp [and_comm]
      rw [e, hFe] at this; omega
    have hcardR : R.card + k = (univ.filter fun x : Cube d => ¬ IsEven x).card := by
      have := card_filter_add_card_filter_not (s := univ.filter fun x : Cube d => ¬ IsEven x)
        (fun x => x ∉ F)
      simp only [filter_filter, not_not] at this
      have e : (univ.filter fun x : Cube d => ¬ IsEven x ∧ x ∈ F) =
          F.filter fun x => ¬ IsEven x := by
        ext x; simp [and_comm]
      rw [e, hFo] at this; omega
    have heq : (univ : Finset ι).image f = R := by
      apply eq_of_subset_of_card_le hsub
      rw [card_image_of_injective _ hfinj]
      have := even_eq_odd hd; omega
    intro y hy
    rw [← heq] at hy
    obtain ⟨x, -, hx⟩ := mem_image.mp hy
    exact ⟨x, hx⟩
  let M : SimpleGraph (Cube d) :=
    { Adj := fun x y => (∃ h : IsEven x ∧ x ∉ F, y = f ⟨x, h⟩) ∨
        (∃ h : IsEven y ∧ y ∉ F, x = f ⟨y, h⟩)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨hx, h⟩ | ⟨hx, h⟩ <;> exact hfodd ⟨x, hx⟩ (h ▸ hx.1)⟩ }
  refine ⟨M, ?_, ?_⟩
  · rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact hfadj ⟨x, hx⟩
    · exact (hfadj ⟨y, hy⟩).symm
  · intro x hxF
    by_cases hx : IsEven x
    · refine ⟨f ⟨x, hx, hxF⟩, Or.inl ⟨⟨hx, hxF⟩, rfl⟩, ?_⟩
      rintro y (⟨_, rfl⟩ | ⟨hy, rfl⟩)
      · rfl
      · exact absurd hx (hfodd _)
    · obtain ⟨e, he⟩ := hsurj x (by simp [R, hx, hxF])
      refine ⟨e.1, Or.inr ⟨e.2, he.symm⟩, ?_⟩
      rintro y (⟨hx', -⟩ | ⟨hy, hxy⟩)
      · exact absurd hx'.1 hx
      · have : (⟨y, hy⟩ : ι) = e := hfinj (hxy.symm.trans he.symm)
        rw [← this]

/-- **Lemma 3 (exact Hall test with balanced faults)**,
`signed-cell-preliminaries.md` l. 102–107. -/
theorem lemma3 {F : Finset (Cube d)} {k : ℕ} (hFe : (F.filter fun x => IsEven x).card = k)
    (hFo : (F.filter fun x => ¬ IsEven x).card = k) (hk1 : 1 ≤ k) (hkd : k ≤ d - 2)
    {D : SimpleGraph (Cube d)} (hD : IsFaultMatching F D) :
    HasResidualPM F D ↔ ∀ j β, (bB F j β : ℤ) - aB F j β ≤ cB F D j β := by
  constructor
  · exact fun h => lemma3_necessary (by omega) h
  · intro hcap
    exact pm_of_hall (by omega) hFe hFo
      (hall_condition hFe hFo (by omega) hD hcap)

end X1362
