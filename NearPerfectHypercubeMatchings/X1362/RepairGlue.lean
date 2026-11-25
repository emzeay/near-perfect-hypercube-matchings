import X1362.ChartMap

/-!
# From the repair section to the clock input

`X1362-proof.md` l. 3430–3460. The repair section (`repair_section`) runs on
the box of the background coordinates `Ob`. Its erasure `U` becomes the set
of outer rows over `U` (`rowsOver`), the reserve becomes the rows over the
flags, and the internal assignment `w₀` is read through `boxOO`. Mixing with
a survivor assignment `w₁` on the same erasure (`mix_weights`) gives the
input `ClockIn` of the clock opening, here without a weak axis (`J = ∅`).
The box certificate of the repair gives the row expansion of the erasure,
up to `m` per row (**`clockIn_of_repair`**).
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ} {Ob O : Finset (Fin n)}

open Classical in
/-- The outer rows over a set of background addresses. -/
noncomputable def rowsOver (h : Ob ⊆ O) (U : Finset (Cube Ob.card)) : Finset (Cube O.card) :=
  univ.filter fun r => rowMap h r ∈ U

lemma mem_rowsOver (h : Ob ⊆ O) {U : Finset (Cube Ob.card)} {r : Cube O.card} :
    r ∈ rowsOver h U ↔ rowMap h r ∈ U := by
  classical
  simp [rowsOver]

open Classical in
/-- **The clock input from the repair section.** -/
theorem clockIn_of_repair (hBB : BonamiBeckner) (hOO : Ob ⊆ O) {hh : ℕ}
    (X : RepairHyp n Ob.card (n - Ob.card) hh)
    (a b sc Cb : ℕ) (haδ : a ≤ Ob.card - X.sF)
    (hCb : X.Int'.card + hh * X.Int'.card *
        (2 * (2 * (⌈1 / X.q⌉₊ * (Nat.log 2 (univ.filter fun v :
          {q // q ∈ (univ.filter fun q : Cube Ob.card × Cube (n - Ob.card) => q.1 ∉ X.F) \ X.Int'} =>
          X.col v = true).card + 1)) + 1) + 2) ≤ Cb)
    (hnum : ∀ u U0c : ℕ, U0c ≤ Cb → U0c ≤ u → u ≤ Cb + sc →
      ((Ob.card - X.sF - a : ℕ) : ℝ) * (u - U0c) * Real.log 2 ≤ u * Real.log u → u ≤ Cb)
    (hresx : ∀ S ⊆ X.F, S.card ≤ sc → b * S.card ≤ bdryTo S (X.F \ S))
    {Fp P : SimpleGraph (Cube O.card × Cube (n - O.card))} {W : Finset (Cube O.card × Cube (n - O.card))}
    (hPD : PathData Fp P W) (hFp : Fp ≤ boxHost O.card (n - O.card))
    (hPP : ∀ p q, X.P.Adj (boxOO Ob O p) (boxOO Ob O q) ↔ P.Adj p q)
    (hW : ∀ q, q ∈ W ↔ boxOO Ob O q ∉ X.Int')
    (hbal : ∀ k, KeptMom (∅ : Finset (Fin (n - O.card))) k → ∑ q ∈ Wᶜ, moment q.1 q.2 k = 0)
    {η ε₁ : ℝ} {g : ℕ} (hKη : (X.K / hh : ℝ) ≤ η) (hε₁ : 0 ≤ ε₁)
    (hflag : ∀ x, g ≤ (flagD X.F x).card)
    (hw₁ : ∀ U : Finset (Cube Ob.card), U.card ≤ Cb → Disjoint U X.F →
      ∃ w₁ : Cube O.card × Cube (n - O.card) → Cube O.card × Cube (n - O.card) → ℝ,
        (∀ p q, 0 ≤ w₁ p q) ∧ (∀ p q, w₁ p q ≤ η) ∧
        (∀ p q, w₁ p q ≠ 0 → p ∈ W ∧ p.1 ∈ rowsOver hOO U ∧ (boxHost O.card (n - O.card)).Adj p q ∧
          ¬ P.Adj p q ∧ q ∈ W ∧ q.1 ∉ rowsOver hOO X.F ∧ Transv (∅ : Finset (Fin (n - O.card))) p q) ∧
        (∀ p ∈ W, p.1 ∈ rowsOver hOO U → ∑ q, w₁ p q = 1) ∧ (∀ q, ∑ p, w₁ p q ≤ 1 - ε₁)) :
    ∃ U : Finset (Cube Ob.card), U.card ≤ Cb ∧ Disjoint U X.F ∧
      ∃ w, ClockIn Fp P W (rowsOver hOO U) (rowsOver hOO X.F) ∅ w η (ε₁ / 2 ^ (n - O.card)) g ∧
        ∀ Y : Finset (Cube O.card), Disjoint Y (rowsOver hOO U) → Y.card ≤ sc →
          min a b * Y.card ≤ survBdry (rowsOver hOO U) Y + (n - O.card) * Y.card := by
  obtain ⟨U, hUC, hUF, hInt, ⟨w₀, h00, -, h0K, h0supp, h0out, h0in⟩, hcert⟩ :=
    repair_section hBB X a b sc Cb haδ hCb hnum hresx
  set φ := boxOO Ob O
  set Uc := rowsOver hOO U
  set Rv := rowsOver hOO X.F
  set Lv := (univ.filter fun q : Cube Ob.card × Cube (n - Ob.card) => q.1 ∉ X.F) \ X.Int'
  have hφ1 : ∀ q, (φ q).1 = rowMap hOO q.1 := boxOO_fst hOO
  have hUc : ∀ q : Cube O.card × Cube (n - O.card), q.1 ∈ Uc ↔ (φ q).1 ∈ U := by
    intro q; rw [hφ1]; exact mem_rowsOver hOO
  have hLv : ∀ q, q ∈ W → q.1 ∈ Uc → φ q ∈ Lv := by
    intro q hq hqU
    have h1 := (hUc q).mp hqU
    refine mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, fun hF => ?_⟩, (hW q).mp hq⟩
    exact Finset.disjoint_left.mp hUF h1 hF
  obtain ⟨w₁, h10, h1η, h1supp, h1out, h1in⟩ := hw₁ U hUC hUF
  set w₀c : Cube O.card × Cube (n - O.card) → Cube O.card × Cube (n - O.card) → ℝ := fun p q => w₀ (φ p) (φ q)
  have hsum_out : ∀ p, ∑ q, w₀c p q = ∑ q', w₀ (φ p) q' := fun p =>
    Fintype.sum_equiv φ.toEquiv _ _ (fun _ => rfl)
  have hsum_in : ∀ q, ∑ p, w₀c p q = ∑ p', w₀ p' (φ q) := fun q =>
    Fintype.sum_equiv φ.toEquiv _ _ (fun _ => rfl)
  have h0supp' : ∀ p q, w₀c p q ≠ 0 → p ∈ W ∧ p.1 ∈ Uc ∧ (boxHost O.card (n - O.card)).Adj p q ∧
      ¬ P.Adj p q ∧ q ∈ W ∧ q.1 ∈ Uc ∧ Transv (∅ : Finset (Fin (n - O.card))) p q := by
    intro p q hpq
    obtain ⟨hp, hq, hpU, hqU, hadj, hnP⟩ := h0supp _ _ hpq
    refine ⟨(hW p).mpr (mem_sdiff.mp hp).2, (hUc p).mpr hpU, φ.map_adj_iff.mp hadj,
      fun h => hnP ((hPP p q).mpr h), (hW q).mpr (mem_sdiff.mp hq).2, (hUc q).mpr hqU, ?_⟩
    intro j hj; simp at hj
  have hmix := mix_weights P W Uc Rv (by
      rw [Finset.disjoint_left]; intro r hr hr'
      exact Finset.disjoint_left.mp hUF ((mem_rowsOver hOO).mp hr) ((mem_rowsOver hOO).mp hr'))
    ∅ w₀c w₁ (η := η) (ε₁ := ε₁)
    (fun p q => h00 _ _) (fun p q => (h0K _ _).trans hKη) h0supp'
    (fun p hp hpU => by rw [hsum_out]; exact h0out _ (hLv p hp hpU) ((hUc p).mp hpU))
    (fun q => by
      rw [hsum_in]
      by_cases hq : φ q ∈ Lv ∧ (φ q).1 ∈ U
      · exact (h0in _ hq.1 hq.2).le
      · rw [sum_eq_zero]; · norm_num
        intro p' _
        by_contra hne
        obtain ⟨-, h2, -, h4, -⟩ := h0supp _ _ hne
        exact hq ⟨h2, h4⟩)
    h10 h1η h1supp h1out h1in hε₁
  obtain ⟨m0, mη, msupp, mout, min', mrow⟩ := hmix
  refine ⟨U, hUC, hUF, _, ⟨hPD, hFp, ?_, ?_, hbal, m0, mη, msupp, mout, min', mrow, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]; intro r hr hr'
    exact Finset.disjoint_left.mp hUF ((mem_rowsOver hOO).mp hr) ((mem_rowsOver hOO).mp hr')
  · intro q hq
    by_contra hqW
    have h1 : φ q ∈ X.Int' := by
      by_contra h2; exact hqW ((hW q).mpr h2)
    exact hq ((hUc q).mpr (hInt _ h1))
  · intro x _
    refine (hflag (rowMap hOO x)).trans ((card_flagRows_ge hOO X.F x).trans (le_of_eq ?_))
    congr 1; ext i; simp [Rv, mem_rowsOver hOO]
  · intro Y hYU hYc
    -- one inner slice of the rows `Y`
    set ν : Cube (n - O.card) := fun _ => false
    set Ys := (Y ×ˢ ({ν} : Finset (Cube (n - O.card)))).map φ.toEquiv.toEmbedding
    have hYs : Ys.card = Y.card := by simp [Ys]
    have hc := hcert Ys (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_map.mp hq
      intro hpU
      have : p.1 ∈ Uc := (hUc p).mpr hpU
      exact Finset.disjoint_left.mp hYU (mem_product.mp hp).1 this) (by rw [hYs]; exact hYc)
    have hiso := gBdry_iso φ.symm (U ×ˢ univ) Ys
    have key : gBdry (boxHost Ob.card (n - Ob.card)) (U ×ˢ univ) Ys =
        gBdry (boxHost O.card (n - O.card)) (Uc ×ˢ univ) (Y ×ˢ {ν}) := by
      rw [hiso]; congr 1
      · ext p
        simp only [mem_map, mem_product, mem_univ, and_true]
        constructor
        · rintro ⟨q, hq, rfl⟩
          have : (φ (φ.symm q)).1 ∈ U := by simpa using hq
          exact (hUc _).mpr this
        · intro hp; exact ⟨φ p, (hUc p).mp hp, by simp⟩
      · ext p
        simp only [Ys, mem_map, mem_product, mem_singleton, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩; simpa using hr
        · intro hp; exact ⟨φ p, ⟨p, hp, rfl⟩, by simp⟩
    have hsl := gBdry_slice_le Uc Y ν
    rw [hYs, key] at hc
    show min a b * Y.card ≤ survBdry Uc Y + (n - O.card) * Y.card
    omega

end X1362
