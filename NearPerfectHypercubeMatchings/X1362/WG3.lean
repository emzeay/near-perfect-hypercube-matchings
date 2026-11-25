import X1362.WG2

/-!
# The clock input from the repair on the two slabs of a weak axis

`X1362-proof.md` l. 3176–3187 and 3434–3460, the weak-axis case of
`clockIn_of_repair`. The weak axis is the inner coordinate `j₀` of the
clock box. The repair runs on the two slab charts (`slabBox s`, `s : Bool`),
two `RepairHyp (n-1)` instances with the background coordinates `Ob` and a
common reserve `F`; one common erasure `U` serves both
(`repair_section_two`). The internal assignment of the clock box is the sum
of the two slab assignments (disjoint supports); each stays in its slab,
hence is transverse to `j₀`. Mixing with a survivor assignment `w₁`
(`mix_weights`) gives `ClockIn … {j₀} …`, and the box certificate of slab
`false` gives the row expansion of the erasure, up to `m` per row
(**`clockIn_of_repair_weak`**).
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ} {Ob O : Finset (Fin n)}

open Classical in
/-- **The clock input from the repair on two slabs.** -/
theorem clockIn_of_repair_weak (hBB : BonamiBeckner) (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) {hh : ℕ}
    (X : Bool → RepairHyp (n - 1) Ob.card (n - 1 - Ob.card) hh)
    (F : Finset (Cube Ob.card)) (hXF : ∀ s, (X s).F = F)
    (a b sc Cb : ℕ) (haδ : a ≤ Ob.card - (X false).sF)
    (hCb : seedBound (X false) + seedBound (X true) ≤ Cb)
    (hnum : ∀ u U0c : ℕ, U0c ≤ Cb → U0c ≤ u → u ≤ Cb + sc →
      ((Ob.card - (X false).sF - a : ℕ) : ℝ) * (u - U0c) * Real.log 2 ≤ u * Real.log u → u ≤ Cb)
    (hresx : ∀ S ⊆ F, S.card ≤ sc → b * S.card ≤ bdryTo S (F \ S))
    {Fp P : SimpleGraph (Cube O.card × Cube (n - O.card))} {W : Finset (Cube O.card × Cube (n - O.card))}
    (hPD : PathData Fp P W) (hFp : Fp ≤ boxHost O.card (n - O.card))
    (hPP : ∀ s p q, (X s).P.Adj p q ↔ P.Adj (slabBox hOO j₀ s p) (slabBox hOO j₀ s q))
    (hW : ∀ s p, slabBox hOO j₀ s p ∈ W ↔ p ∉ (X s).Int')
    (hbal : ∀ k, KeptMom ({j₀} : Finset (Fin (n - O.card))) k → ∑ q ∈ Wᶜ, moment q.1 q.2 k = 0)
    {η ε₁ : ℝ} {g : ℕ} (hKη : ∀ s, ((X s).K / hh : ℝ) ≤ η) (hε₁ : 0 ≤ ε₁)
    (hflag : ∀ x, g ≤ (flagD F x).card)
    (hw₁ : ∀ U : Finset (Cube Ob.card), U.card ≤ Cb → Disjoint U F →
      ∃ w₁ : Cube O.card × Cube (n - O.card) → Cube O.card × Cube (n - O.card) → ℝ,
        (∀ p q, 0 ≤ w₁ p q) ∧ (∀ p q, w₁ p q ≤ η) ∧
        (∀ p q, w₁ p q ≠ 0 → p ∈ W ∧ p.1 ∈ rowsOver hOO U ∧ (boxHost O.card (n - O.card)).Adj p q ∧
          ¬ P.Adj p q ∧ q ∈ W ∧ q.1 ∉ rowsOver hOO F ∧
          Transv ({j₀} : Finset (Fin (n - O.card))) p q) ∧
        (∀ p ∈ W, p.1 ∈ rowsOver hOO U → ∑ q, w₁ p q = 1) ∧ (∀ q, ∑ p, w₁ p q ≤ 1 - ε₁)) :
    ∃ U : Finset (Cube Ob.card), U.card ≤ Cb ∧ Disjoint U F ∧
      ∃ w, ClockIn Fp P W (rowsOver hOO U) (rowsOver hOO F) {j₀} w η (ε₁ / 2 ^ (n - O.card)) g ∧
        ∀ Y : Finset (Cube O.card), Disjoint Y (rowsOver hOO U) → Y.card ≤ sc →
          min a b * Y.card ≤ survBdry (rowsOver hOO U) Y + (n - O.card) * Y.card := by
  obtain ⟨U, hUC, hUF, hInt, hw0, hcert⟩ := repair_section_two hBB X F hXF a b sc Cb haδ hCb hnum hresx
  choose w0 h00 _hsym h0K h0supp h0out h0in using hw0
  set Uc := rowsOver hOO U
  set Rv := rowsOver hOO F
  have hη : 0 ≤ η := (by positivity : (0 : ℝ) ≤ (X false).K / hh).trans (hKη false)
  -- every clock point lies in a slab chart
  have hcov : ∀ p : Cube O.card × Cube (n - O.card), ∃ s a, slabBox hOO j₀ s a = p :=
    fun p => ⟨_, _, slabBox_slabEquiv hOO j₀ p⟩
  have hUc : ∀ s c, (slabBox hOO j₀ s c).1 ∈ Uc ↔ c.1 ∈ U := by
    intro s c; rw [mem_rowsOver, slabBox_row]
  have hUR : Disjoint Uc Rv := by
    rw [Finset.disjoint_left]; intro r hr hr'
    exact Finset.disjoint_left.mp hUF ((mem_rowsOver hOO).mp hr) ((mem_rowsOver hOO).mp hr')
  -- the summed slab assignment
  let w₀c : Cube O.card × Cube (n - O.card) → Cube O.card × Cube (n - O.card) → ℝ := fun p q =>
    if (slabEquiv hOO j₀ p).1 = (slabEquiv hOO j₀ q).1 then
      w0 (slabEquiv hOO j₀ p).1 (slabEquiv hOO j₀ p).2 (slabEquiv hOO j₀ q).2 else 0
  have wc : ∀ s t c d, w₀c (slabBox hOO j₀ s c) (slabBox hOO j₀ t d) = if s = t then w0 s c d else 0 := by
    intro s t c d
    simp only [w₀c, slabEquiv_slabBox]
  have hsum_out : ∀ s c, ∑ q, w₀c (slabBox hOO j₀ s c) q = ∑ d, w0 s c d := by
    intro s c
    rw [← Fintype.sum_equiv (slabEquiv hOO j₀).symm (fun t => w₀c (slabBox hOO j₀ s c)
      ((slabEquiv hOO j₀).symm t)) _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [show ∀ t d, (slabEquiv hOO j₀).symm (t, d) = slabBox hOO j₀ t d from fun _ _ => rfl, wc]
    rw [Fintype.sum_bool]
    cases s <;> simp
  have hsum_in : ∀ t d, ∑ p, w₀c p (slabBox hOO j₀ t d) = ∑ c, w0 t c d := by
    intro t d
    rw [← Fintype.sum_equiv (slabEquiv hOO j₀).symm (fun s => w₀c ((slabEquiv hOO j₀).symm s)
      (slabBox hOO j₀ t d)) _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [show ∀ s c, (slabEquiv hOO j₀).symm (s, c) = slabBox hOO j₀ s c from fun _ _ => rfl, wc]
    rw [Fintype.sum_bool]
    cases t <;> simp
  have h00' : ∀ p q, 0 ≤ w₀c p q := by
    intro p q; simp only [w₀c]; split_ifs
    · exact h00 _ _ _
    · exact le_rfl
  have h0η' : ∀ p q, w₀c p q ≤ η := by
    intro p q; simp only [w₀c]; split_ifs
    · exact (h0K _ _ _).trans (hKη _)
    · exact hη
  have h0supp' : ∀ p q, w₀c p q ≠ 0 → p ∈ W ∧ p.1 ∈ Uc ∧ (boxHost O.card (n - O.card)).Adj p q ∧
      ¬ P.Adj p q ∧ q ∈ W ∧ q.1 ∈ Uc ∧ Transv ({j₀} : Finset (Fin (n - O.card))) p q := by
    intro p q hpq
    obtain ⟨s, c, rfl⟩ := hcov p
    obtain ⟨t, d, rfl⟩ := hcov q
    rw [wc] at hpq
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte] at hpq
      obtain ⟨hc, hd, hcU, hdU, hadj, hnP⟩ := h0supp s c d hpq
      refine ⟨(hW s c).mpr (mem_sdiff.mp hc).2, (hUc s c).mpr hcU, slabBox_adj hOO j₀ s hadj,
        fun h => hnP ((hPP s c d).mpr h), (hW s d).mpr (mem_sdiff.mp hd).2, (hUc s d).mpr hdU, ?_⟩
      intro j hj
      rw [mem_singleton] at hj
      subst hj
      rintro ⟨-, he⟩
      have := congrFun he j
      rw [flip_apply_self, slabBox_snd, slabBox_snd] at this
      cases s <;> simp at this
    · simp only [hst, ↓reduceIte, ne_eq, not_true_eq_false] at hpq
  have hLv : ∀ s c, slabBox hOO j₀ s c ∈ W → (slabBox hOO j₀ s c).1 ∈ Uc →
      c ∈ (univ.filter fun q : Cube Ob.card × Cube (n - 1 - Ob.card) => q.1 ∉ F) \ (X s).Int' := by
    intro s c hW' hU'
    have h1 := (hUc s c).mp hU'
    refine mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, fun hF => ?_⟩, (hW s c).mp hW'⟩
    exact Finset.disjoint_left.mp hUF h1 hF
  obtain ⟨w₁, h10, h1η, h1supp, h1out, h1in⟩ := hw₁ U hUC hUF
  have hmix := mix_weights P W Uc Rv hUR {j₀} w₀c w₁ (η := η) (ε₁ := ε₁)
    h00' h0η' h0supp'
    (fun p hp hpU => by
      obtain ⟨s, c, rfl⟩ := hcov p
      rw [hsum_out]
      exact h0out s c (hLv s c hp hpU) ((hUc s c).mp hpU))
    (fun q => by
      obtain ⟨t, d, rfl⟩ := hcov q
      rw [hsum_in]
      by_cases hq : d ∈ (univ.filter fun q : Cube Ob.card × Cube (n - 1 - Ob.card) => q.1 ∉ F) \ (X t).Int' ∧
          d.1 ∈ U
      · exact (h0in t d hq.1 hq.2).le
      · rw [sum_eq_zero]; · norm_num
        intro c _
        by_contra hne
        obtain ⟨-, h2, -, h4, -⟩ := h0supp t c d hne
        exact hq ⟨h2, h4⟩)
    h10 h1η h1supp h1out h1in hε₁
  obtain ⟨m0, mη, msupp, mout, min', mrow⟩ := hmix
  refine ⟨U, hUC, hUF, _, ⟨hPD, hFp, hUR, ?_, hbal, m0, mη, msupp, mout, min', mrow, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨s, c, rfl⟩ := hcov q
    by_contra hqW
    have h1 : c ∈ (X s).Int' := by
      by_contra h2; exact hqW ((hW s c).mpr h2)
    exact hq ((hUc s c).mpr (hInt s c h1))
  · intro x _
    refine (hflag (rowMap hOO x)).trans ((card_flagRows_ge hOO F x).trans (le_of_eq ?_))
    congr 1; ext i; simp [Rv, mem_rowsOver hOO]
  · intro Y hYU hYc
    -- one inner slice of the rows `Y`, inside slab `false`
    set ν : Cube (n - O.card) := fun _ => false
    set Yc := Y ×ˢ ({ν} : Finset (Cube (n - O.card)))
    have hfst : ∀ p ∈ Yc, (slabEquiv hOO j₀ p).1 = false := by
      intro p hp
      rw [slabEquiv_fst, (mem_singleton.mp (mem_product.mp hp).2)]
    have hinj : Set.InjOn (fun p => (slabEquiv hOO j₀ p).2) Yc := by
      intro p hp p' hp' he
      apply (slabEquiv hOO j₀).injective
      exact Prod.ext ((hfst p hp).trans (hfst p' hp').symm) he
    set Ys := Yc.image fun p => (slabEquiv hOO j₀ p).2
    have hYs : Ys.card = Y.card := by
      rw [card_image_of_injOn hinj]; simp [Yc]
    have hc := hcert Ys (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      rw [slabEquiv_row]
      intro hpU
      exact Finset.disjoint_left.mp hYU (mem_product.mp hp).1 ((mem_rowsOver hOO).mpr hpU))
      (by rw [hYs]; exact hYc)
    have key : gBdry (boxHost Ob.card (n - 1 - Ob.card)) (U ×ˢ univ) Ys ≤
        gBdry (boxHost O.card (n - O.card)) (Uc ×ˢ univ) Yc := by
      unfold gBdry
      rw [sum_image hinj]
      apply sum_le_sum; intro p hp
      apply card_le_card_of_injOn (fun y => slabBox hOO j₀ false y)
      · intro y hy
        obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp (mem_coe.mp hy)).2
        refine mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩)
        · apply slabEquiv_adj hOO j₀
          · rw [slabEquiv_slabBox, hfst p hp]
          · rw [slabEquiv_slabBox]; exact h1
        · intro hm
          apply h2
          exact mem_image.mpr ⟨_, hm, by rw [slabEquiv_slabBox]⟩
        · intro hm
          apply h3
          exact mem_product.mpr ⟨(hUc false y).mp (mem_product.mp hm).1, mem_univ _⟩
      · intro y _ y' _ he
        exact slabBox_injective hOO j₀ false he
    have hsl : gBdry (boxHost O.card (n - O.card)) (Uc ×ˢ univ) Yc ≤ survBdry Uc Y + (n - O.card) * Y.card :=
      gBdry_slice_le Uc Y ν
    rw [hYs] at hc
    show min a b * Y.card ≤ survBdry Uc Y + (n - O.card) * Y.card
    omega

end X1362
