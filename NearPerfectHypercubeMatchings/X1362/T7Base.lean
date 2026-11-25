import X1362.T7Rows

/-!
# Theorem 7, preparation: the first base and the centers

`sparse-signed-completion.md` l. 67–94.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ}

/-- Labels are separated by a coordinate set. -/
def Separates (S : Finset (Fin n)) (D : Finset (Cube n)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∃ i ∈ S, x i ≠ y i

lemma Separates.mono {S S' : Finset (Fin n)} {D : Finset (Cube n)} (h : Separates S D)
    (hS : S ⊆ S') : Separates S' D := fun x hx y hy hxy => by
  obtain ⟨i, hi, h⟩ := h x hx y hy hxy; exact ⟨i, hS hi, h⟩

/-- **Separating coordinates** (l. 74–77): at most `|D|` coordinates separate
the labels of `D`. -/
lemma exists_separating (D : Finset (Cube n)) :
    ∃ Sep : Finset (Fin n), Sep.card ≤ D.card ∧ Separates Sep D := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨∅, by simp, fun x hx => by simp at hx⟩
  | @insert x D hx ih =>
    obtain ⟨Sep, hcard, hsep⟩ := ih
    by_cases hcl : ∃ y ∈ D, ∀ i ∈ Sep, y i = x i
    · obtain ⟨y, hy, hyx⟩ := hcl
      have hne : x ≠ y := fun h => hx (h ▸ hy)
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h; push Not at h; exact hne (funext h)
      refine ⟨insert i Sep, (card_insert_le _ _).trans (by rw [card_insert_of_notMem hx]; omega),
        ?_⟩
      have key : ∀ z ∈ D, z ≠ y → ∃ j ∈ Sep, x j ≠ z j := by
        intro z hz hzy
        by_contra h; push Not at h
        obtain ⟨j, hj, hjz⟩ := hsep z hz y hy hzy
        exact hjz ((h j hj).symm.trans (hyx j hj).symm)
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · by_cases hby : b = y
        · subst hby; exact ⟨i, mem_insert_self _ _, hi⟩
        · obtain ⟨j, hj, h⟩ := key b hb' hby; exact ⟨j, mem_insert_of_mem hj, h⟩
      · by_cases hay : a = y
        · subst hay; exact ⟨i, mem_insert_self _ _, fun h => hi h.symm⟩
        · obtain ⟨j, hj, h⟩ := key a ha' hay; exact ⟨j, mem_insert_of_mem hj, fun h' => h h'.symm⟩
      · obtain ⟨j, hj, h⟩ := hsep a ha' b hb' hab; exact ⟨j, mem_insert_of_mem hj, h⟩
    · push Not at hcl
      refine ⟨Sep, hcard.trans (card_le_card (subset_insert _ _)), ?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨j, hj, h⟩ := hcl b hb'; exact ⟨j, hj, fun h' => h h'.symm⟩
      · obtain ⟨j, hj, h⟩ := hcl a ha'; exact ⟨j, hj, h⟩
      · exact hsep a ha' b hb' hab

/-- Labels agreeing on a separating set are equal. -/
lemma Separates.eq_of_agree {S : Finset (Fin n)} {D : Finset (Cube n)} (h : Separates S D)
    {x y : Cube n} (hx : x ∈ D) (hy : y ∈ D) (hxy : ∀ i ∈ S, x i = y i) : x = y := by
  by_contra hne
  obtain ⟨i, hi, h'⟩ := h x hx y hy hne
  exact h' (hxy i hi)

variable {H A : Finset (Cube n)}

lemma origV_congr {a b : Cube n} (h : a = b) (ha : a ∉ A) (hb : b ∉ A) :
    (origV a ha : SignedVert H A) = origV b hb := by subst h; rfl

/-- Valid center directions on a set `H'` of clones (l. 84–94). -/
def CentersOK (P : SimpleGraph (SignedVert H A)) (B₀ : Finset (Fin n)) (D : Finset (Cube n))
    (Ev : Finset (SignedVert H A)) (H' : Finset (Cube n)) (dir : Cube n → Fin n) : Prop :=
  ∀ u ∈ H', dir u ∉ B₀ ∧ flip (dir u) u ∉ D ∧
    (∀ (hc : flip (dir u) u ∉ A) y, P.Adj (origV (flip (dir u) u) hc) y → y.proj ∉ H ∧ y ∉ Ev) ∧
    ∀ u' ∈ H', u' ≠ u → ∀ (hc : flip (dir u) u ∉ A) (hc' : flip (dir u') u' ∉ A),
      ¬ P.Adj (origV (flip (dir u) u) hc) (origV (flip (dir u') u') hc')

/-- **Centers** (l. 84–94).  Given a first base `B₀` separating the distinguished
labels `H ∪ A ∪ E`, each clone `u ∈ H` gets a direction `dir u ∉ B₀`; its center
`flip (dir u) u` is an ordinary label, and its `P`-mate avoids the labels of `H`,
the vertices of `Ev` and the other centers. -/
theorem exists_centers {P : SimpleGraph (SignedVert H A)} (hP : IsPairing P)
    (B₀ : Finset (Fin n)) (E : Finset (Cube n))
    (Ev : Finset (SignedVert H A)) (hsep : Separates B₀ (H ∪ A ∪ E))
    (hroom : 2 * H.card + Ev.card + H.card < n - B₀.card) :
    ∃ dir : Cube n → Fin n, CentersOK P B₀ (H ∪ A ∪ E) Ev H dir := by
  classical
  have hcen : ∀ u ∈ H, ∀ k, k ∉ B₀ → flip k u ∉ H ∪ A ∪ E := by
    intro u hu k hk hmem
    have huD : u ∈ H ∪ A ∪ E := mem_union_left _ (mem_union_left _ hu)
    have := hsep.eq_of_agree hmem huD (fun i hi => flip_apply_ne
      (by rintro rfl; exact hk hi) u)
    exact flip_ne_self k u this
  have hcenA : ∀ u ∈ H, ∀ k, k ∉ B₀ → flip k u ∉ A := fun u hu k hk h =>
    hcen u hu k hk (mem_union_left _ (mem_union_right _ h))
  suffices key : ∀ H' ⊆ H, ∃ dir : Cube n → Fin n, CentersOK P B₀ (H ∪ A ∪ E) Ev H' dir from
    key H subset_rfl
  intro H'
  induction H' using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ⟨0, by omega⟩, by simp [CentersOK]⟩
  | @insert u₀ H' hu₀ ih =>
    intro hsub
    obtain ⟨dir, hdir⟩ := ih ((subset_insert _ _).trans hsub)
    have hu₀H : u₀ ∈ H := hsub (mem_insert_self _ _)
    have hH' : H' ⊆ H := (subset_insert _ _).trans hsub
    -- the forbidden mates
    set F : Finset (SignedVert H A) := univ.filter fun y => y.proj ∈ H ∨ y ∈ Ev ∨
      ∃ u' ∈ H', ∃ hc : flip (dir u') u' ∉ A, y = origV (flip (dir u') u') hc
    have hF : F.card ≤ 2 * H.card + Ev.card + H'.card := by
      have h1 : (univ.filter fun y : SignedVert H A => y.proj ∈ H).card ≤ 2 * H.card := by
        have : (univ.filter fun y : SignedVert H A => y.proj ∈ H).card ≤
            (H ×ˢ (univ : Finset Bool)).card := by
          apply card_le_card_of_injOn (fun y => (y.proj, y.isRight))
          · intro y hy
            exact mem_coe.mpr (mem_product.mpr ⟨(mem_filter.mp (mem_coe.mp hy)).2, mem_univ _⟩)
          · rintro (⟨a, ha⟩ | ⟨a, ha⟩) _ (⟨b, hb⟩ | ⟨b, hb⟩) _ h <;>
              simp_all [SignedVert.proj, Prod.mk.injEq]
        simpa [card_product, mul_comm] using this
      have h3 : (univ.filter fun y : SignedVert H A => ∃ u' ∈ H', ∃ hc : flip (dir u') u' ∉ A,
          y = origV (flip (dir u') u') hc).card ≤ H'.card := by
        have hd : Nonempty (SignedVert H A) := ⟨copyV u₀ hu₀H⟩
        refine (card_le_card (t := H'.image fun u' => if hc : flip (dir u') u' ∉ A then
            origV (flip (dir u') u') hc else Classical.arbitrary _) ?_).trans card_image_le
        intro y hy
        obtain ⟨u', hu', hc, rfl⟩ := (mem_filter.mp hy).2
        exact mem_image.mpr ⟨u', hu', by simp [hc]⟩
      have hsub' : F ⊆ (univ.filter fun y : SignedVert H A => y.proj ∈ H) ∪ Ev ∪
          (univ.filter fun y : SignedVert H A => ∃ u' ∈ H', ∃ hc : flip (dir u') u' ∉ A,
            y = origV (flip (dir u') u') hc) := by
        intro y hy
        rcases (mem_filter.mp hy).2 with h | h | h
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
        · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      have := (card_le_card hsub').trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      omega
    -- the candidate centers of `u₀`
    set K := (univ : Finset (Fin n)) \ B₀
    have hK : K.card = n - B₀.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    let z : Fin n → SignedVert H A := fun k =>
      if hk : k ∉ B₀ then origV (flip k u₀) (hcenA u₀ hu₀H k hk) else copyV u₀ hu₀H
    have hz : ∀ k (hk : k ∈ K), z k = origV (flip k u₀) (hcenA u₀ hu₀H k (mem_sdiff.mp hk).2) := by
      intro k hk; simp [z, (mem_sdiff.mp hk).2]
    set Bad := K.filter fun k => ∃ y ∈ F, P.Adj (z k) y
    have hBad : Bad.card ≤ F.card := by
      refine (card_le_card (t := F.biUnion fun y => K.filter fun k => P.Adj (z k) y) ?_).trans
        (card_biUnion_le.trans ?_)
      · intro k hk
        obtain ⟨hkK, y, hy, hadj⟩ := mem_filter.mp hk
        exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hkK, hadj⟩⟩
      · calc ∑ y ∈ F, (K.filter fun k => P.Adj (z k) y).card ≤ ∑ _y ∈ F, 1 := by
              apply sum_le_sum; intro y _
              rw [card_le_one]; intro k₁ h₁ k₂ h₂
              obtain ⟨hk₁, ha₁⟩ := mem_filter.mp h₁
              obtain ⟨hk₂, ha₂⟩ := mem_filter.mp h₂
              have := hP.unique ha₁.symm ha₂.symm
              rw [hz k₁ hk₁, hz k₂ hk₂] at this
              simp only [origV, Sum.inl.injEq, Subtype.mk.injEq] at this
              exact flip_eq_flip_iff.mp
                (show flip k₁ u₀ = flip k₂ u₀ from this)
          _ = F.card := by simp
    obtain ⟨k, hkK, hkB⟩ : ∃ k ∈ K, k ∉ Bad := by
      by_contra h; push Not at h
      have := card_le_card (show K ⊆ Bad from h)
      have := card_le_card hH'
      omega
    have hkB₀ : k ∉ B₀ := (mem_sdiff.mp hkK).2
    have hgood : ∀ y, P.Adj (z k) y → y ∉ F := fun y hy hyF =>
      hkB (mem_filter.mpr ⟨hkK, y, hyF, hy⟩)
    refine ⟨Function.update dir u₀ k, ?_⟩
    have hupd : ∀ u ∈ H', Function.update dir u₀ k u = dir u := fun u hu =>
      Function.update_of_ne (by rintro rfl; exact hu₀ hu) _ _
    intro u hu
    rcases mem_insert.mp hu with rfl | huH'
    · rw [Function.update_self]
      refine ⟨hkB₀, hcen u hu₀H k hkB₀, ?_, ?_⟩
      · intro hc y hy
        have : y ∉ F := hgood y (by rw [hz k hkK]; exact hy)
        simp only [F, mem_filter, mem_univ, true_and, not_or] at this
        exact ⟨this.1, this.2.1⟩
      · intro u' hu' hne hc hc' hadj
        have hu'H : u' ∈ H' := (mem_insert.mp hu').resolve_left hne
        have e := hupd u' hu'H
        have hc'' : flip (dir u') u' ∉ A := by rw [← e]; exact hc'
        rw [origV_congr (by rw [e]) hc' hc''] at hadj
        have : origV (flip (dir u') u') hc'' ∉ F := hgood _ (by rw [hz k hkK]; exact hadj)
        exact this (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨u', hu'H, hc'', rfl⟩)⟩)
    · obtain ⟨h1, h2, h3, h4⟩ := hdir u huH'
      rw [hupd u huH']
      refine ⟨h1, h2, h3, ?_⟩
      intro u' hu' hne hc hc' hadj
      by_cases hu'0 : u' = u₀
      · subst hu'0
        have e : Function.update dir u' k u' = k := Function.update_self _ _ _
        have hc'' : flip k u' ∉ A := by rw [← e]; exact hc'
        rw [origV_congr (by rw [e]) hc' hc''] at hadj
        have : origV (flip (dir u) u) hc ∉ F := hgood _ (by rw [hz k hkK]; exact hadj.symm)
        exact this (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨u, huH', hc, rfl⟩)⟩)
      · have hu'H : u' ∈ H' := (mem_insert.mp hu').resolve_left hu'0
        have e := hupd u' hu'H
        have hc'' : flip (dir u') u' ∉ A := by rw [← e]; exact hc'
        rw [origV_congr (by rw [e]) hc' hc''] at hadj
        exact h4 u' hu'H hne hc hc'' hadj

end X1362
