import X1362.FG6

/-!
# Guard switching

`X1362-proof.md` l. 3117–3121. After the reserve is chosen, the signed slab
imbalance deviates from its nominal value zero by an integer `Δ`. If at
least `|Δ|` intact switchable holes of each effect sign remain, switching
`|Δ|` of the right sign corrects it exactly (**`exists_switch`**); with the
fixed part this makes both slab imbalances zero (**`switch_balance`**).
-/

namespace X1362

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Choosing switches with a prescribed total effect.** -/
theorem exists_switch (S : Finset α) (f : α → ℤ) (N : ℕ)
    (hp : N ≤ (S.filter fun u => f u = 1).card) (hn : N ≤ (S.filter fun u => f u = -1).card)
    (Δ : ℤ) (hΔ : |Δ| ≤ N) : ∃ A ⊆ S, ∑ u ∈ A, f u = Δ := by
  rcases le_or_gt 0 Δ with h | h
  · obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S.filter fun u => f u = 1) (n := Δ.toNat)
      (by have : Δ.toNat ≤ N := by rw [abs_of_nonneg h] at hΔ; omega
          omega)
    refine ⟨A, hA.trans (filter_subset _ _), ?_⟩
    rw [sum_congr rfl fun u hu => (Finset.mem_filter.mp (hA hu)).2, sum_const, hc]
    simp; omega
  · obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S.filter fun u => f u = -1) (n := (-Δ).toNat)
      (by have : (-Δ).toNat ≤ N := by
            rw [abs_of_neg h] at hΔ; omega
          omega)
    refine ⟨A, hA.trans (filter_subset _ _), ?_⟩
    rw [sum_congr rfl fun u hu => (Finset.mem_filter.mp (hA hu)).2, sum_const, hc]
    simp; omega

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

open Classical in
/-- **Exact slab balance by switching.** Removing `Sp` spoiled guards from the
switchable set leaves enough switches of each sign; the deviation `Δ` of
slab `false` is corrected, and slab `true` follows by the sign identity. -/
theorem switch_balance {m : ℕ} {θd : ℝ} {Om : Finset (Cube d)} {arm : Lab d → Lab d} {Sw : Finset (Lab d)}
    (hF : C.FixedPart m θd Om arm Sw) (Sp : Finset (Lab d)) (Δ : ℤ) (hΔ : |Δ| + Sp.card ≤ m) :
    ∃ A ⊆ Sw \ Sp, C.imb Om (C.switchA arm A) false = Δ ∧ C.imb Om (C.switchA arm A) true = -Δ := by
  have hp : m - Sp.card ≤ ((Sw \ Sp).filter fun u => C.swEff arm u = 1).card := by
    have h1 := hF.sw_pos
    have : (Sw.filter fun u => C.swEff arm u = 1) ⊆
        ((Sw \ Sp).filter fun u => C.swEff arm u = 1) ∪ Sp := by
      intro u hu
      by_cases h : u ∈ Sp
      · exact mem_union_right _ h
      · exact mem_union_left _ (Finset.mem_filter.mpr ⟨mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, h⟩,
          (Finset.mem_filter.mp hu).2⟩)
    have := (card_le_card this).trans (card_union_le _ _)
    omega
  have hn : m - Sp.card ≤ ((Sw \ Sp).filter fun u => C.swEff arm u = -1).card := by
    have h1 := hF.sw_neg
    have : (Sw.filter fun u => C.swEff arm u = -1) ⊆
        ((Sw \ Sp).filter fun u => C.swEff arm u = -1) ∪ Sp := by
      intro u hu
      by_cases h : u ∈ Sp
      · exact mem_union_right _ h
      · exact mem_union_left _ (Finset.mem_filter.mpr ⟨mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, h⟩,
          (Finset.mem_filter.mp hu).2⟩)
    have := (card_le_card this).trans (card_union_le _ _)
    omega
  obtain ⟨A, hA, hsum⟩ := exists_switch (Sw \ Sp) (C.swEff arm) (m - Sp.card) hp hn Δ (by omega)
  have hAS : A ⊆ Sw := hA.trans sdiff_subset
  obtain ⟨e0, e1⟩ := hF.sw_eff A hAS
  exact ⟨A, hA, by rw [e0, hsum], by rw [e1, hsum]⟩

end ErasedChart

end X1362
