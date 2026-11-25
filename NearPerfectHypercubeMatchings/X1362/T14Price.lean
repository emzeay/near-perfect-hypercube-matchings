import X1362.T14Cut

/-!
# Prices, potentials and the closure of threshold cuts (Theorem 14, step 3)

`X1362-proof.md` l. 1660–1767. Node prices `ξ` give covered preparatory
prices `p(v) = min(ξ_P, ξ_D)` (even) or `max(ξ_P, ξ_D)` (odd), and
`p(v) = ξ_P` at holes. The potential of a wholly active old pair is the
median of the two prices and the median level `t₀`; an orphan keeps its
price. Preparatory arcs at holes have capacity `C_p`; between covered labels
they have `C_p min(1, (π_s - π_u)₊/κ)`.

For a threshold `t > t₀`, the normalization of the cut `{ξ > t}` is the
threshold of `p` (`mem_cS_normQ_P`). If no outgoing preparatory arc is full
and `t` lies in no trim interval, its label sets satisfy `NormCut`
(**`normCut_of_threshold`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

/-- The preparatory price of a label. -/
noncomputable def pr (ξ : Lab d × Bool → ℝ) (v : Lab d) : ℝ := by
  classical
  exact if C.Cov v then (if lpar v = 0 then min (ξ (v, true)) (ξ (v, false)) else max (ξ (v, true)) (ξ (v, false)))
    else ξ (v, true)

/-- The median of three. -/
noncomputable def med3 (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)

/-- The potential of a label: the median on wholly active pairs, the price otherwise. -/
noncomputable def pot (ξ : Lab d × Bool → ℝ) (t₀ : ℝ) (v : Lab d) : ℝ := by
  classical
  exact if C.Cov v ∧ C.Act (C.mate v) then med3 (C.pr ξ v) (C.pr ξ (C.mate v)) t₀ else C.pr ξ v

/-- Trimmed preparatory capacities. -/
noncomputable def pcap (ξ : Lab d × Bool → ℝ) (t₀ Cp κ : ℝ) (x y : Lab d) : ℝ := by
  classical
  exact if C.Hole x ∨ C.Hole y then Cp else Cp * min 1 (max (C.pot ξ t₀ x - C.pot ξ t₀ y) 0 / κ)

lemma med3_gt {a b c t : ℝ} (h : (t < a ∧ t < b) ∨ (t < a ∧ t < c) ∨ (t < b ∧ t < c)) : t < med3 a b c := by
  unfold med3
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lt_max_of_lt_left (lt_min h1 h2)
  · exact lt_max_of_lt_right (lt_min (lt_max_of_lt_left h1) h2)
  · exact lt_max_of_lt_right (lt_min (lt_max_of_lt_right h1) h2)

lemma med3_le {a b c t : ℝ} (h : (a ≤ t ∧ b ≤ t) ∨ (a ≤ t ∧ c ≤ t) ∨ (b ≤ t ∧ c ≤ t)) : med3 a b c ≤ t := by
  unfold med3
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact max_le (min_le_left _ _ |>.trans h1) (min_le_left _ _ |>.trans (max_le h1 h2))
  · exact max_le (min_le_left _ _ |>.trans h1) (min_le_right _ _ |>.trans h2)
  · exact max_le (min_le_right _ _ |>.trans h1) (min_le_right _ _ |>.trans h2)

open Classical in
/-- The threshold cut. -/
noncomputable def thrQ (ξ : Lab d × Bool → ℝ) (t : ℝ) : Finset (Lab d × Bool) := univ.filter fun n => t < ξ n

open Classical in
/-- The even preparatory side of the normalized threshold cut is the threshold of `p`. -/
lemma mem_cS_normQ_P0 (ξ : Lab d × Bool → ℝ) (t : ℝ) (v : Lab d) :
    v ∈ C.cS (C.normQ (thrQ ξ t)) 0 true ↔ C.Act v ∧ lpar v = 0 ∧ t < C.pr ξ v := by
  simp only [cS, mem_filter, mem_univ, true_and, mem_normQ_P, thrQ, pr]
  constructor
  · rintro ⟨h1, h2, (⟨h3, h4⟩ | ⟨-, -, h4, -⟩)⟩
    · refine ⟨h1, h2, ?_⟩
      split_ifs with hc
      · exact lt_min h3 (by by_contra h; exact h4 ⟨hc, h2, h⟩)
      · exact h3
    · exact absurd h4 (lpar_ne h2)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, Or.inl ?_⟩
    split_ifs at h3 with hc
    · exact ⟨(lt_min_iff.mp h3).1, fun h => h.2.2 (lt_min_iff.mp h3).2⟩
    · exact ⟨h3, fun h => hc h.1⟩

open Classical in
/-- The odd preparatory side of the normalized threshold cut is the threshold of `p`. -/
lemma mem_cS_normQ_P1 (ξ : Lab d × Bool → ℝ) (t : ℝ) (v : Lab d) :
    v ∈ C.cS (C.normQ (thrQ ξ t)) 1 true ↔ C.Act v ∧ lpar v = 1 ∧ t < C.pr ξ v := by
  simp only [cS, mem_filter, mem_univ, true_and, mem_normQ_P, thrQ, pr]
  have h10 : lpar v = 1 → ¬ lpar v = 0 := fun h h' => lpar_ne h' h
  constructor
  · rintro ⟨h1, h2, (⟨h3, -⟩ | ⟨-, hc, -, h4⟩)⟩
    · refine ⟨h1, h2, ?_⟩
      split_ifs with hc h0
      · exact absurd h0 (h10 h2)
      · exact lt_max_of_lt_left h3
      · exact h3
    · refine ⟨h1, h2, ?_⟩
      rw [if_pos hc, if_neg (h10 h2)]; exact lt_max_of_lt_right h4
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    split_ifs at h3 with hc h0
    · exact absurd h0 (h10 h2)
    · rcases lt_max_iff.mp h3 with h | h
      · exact Or.inl ⟨h, fun h' => lpar_ne h'.2.1 h2⟩
      · exact Or.inr ⟨h1, hc, h2, h⟩
    · exact Or.inl ⟨h3, fun h' => hc h'.1⟩

lemma not_madj_of_hole {u v : Lab d} (h : C.Hole u ∨ C.Hole v) : ¬ C.M.Adj u v := by
  intro hm
  rcases h with h | h
  · exact h.2 ⟨v, hm⟩
  · exact h.2 ⟨u, hm.symm⟩

open Classical in
/-- **Closure of a normalized threshold cut.** -/
theorem normCut_of_threshold (ξ : Lab d × Bool → ℝ) {t t₀ Cp κ : ℝ} (ht : t₀ < t) (hκ : 0 < κ)
    (hfull : ∀ x y, x ∈ C.cS (C.normQ (thrQ ξ t)) 0 true → C.Act y → (labG d).Adj x y → ¬ C.M.Adj x y →
      y ∉ C.cS (C.normQ (thrQ ξ t)) 1 true → C.pcap ξ t₀ Cp κ x y < Cp)
    (htrim : ∀ x y, C.Cov x → C.Cov y → 0 < C.pot ξ t₀ x - C.pot ξ t₀ y → C.pot ξ t₀ x - C.pot ξ t₀ y < κ →
      ¬ (C.pot ξ t₀ y ≤ t ∧ t ≤ C.pot ξ t₀ x)) :
    C.NormCut (fun v => lpar v = 0) (C.cS (C.normQ (thrQ ξ t)) 0 false) (C.cS (C.normQ (thrQ ξ t)) 1 false)
      (C.cS (C.normQ (thrQ ξ t)) 0 true) (C.cS (C.normQ (thrQ ξ t)) 1 true) := by
  set Q := C.normQ (thrQ ξ t)
  have hside : ∀ u v : Lab d, (labG d).Adj u v → (lpar u = 0 ↔ ¬ lpar v = 0) := by
    intro u v h
    rw [lpar_adj h]
    rcases lpar_cases u with h1 | h1 <;> rw [h1] <;> decide
  have hcS : ∀ (z : ZMod 2) (b : Bool) v, v ∈ C.cS Q z b → C.Act v ∧ lpar v = z := by
    intro z b v hv; simp only [cS, mem_filter, mem_univ, true_and] at hv; exact ⟨hv.1, hv.2.1⟩
  have hodd : ∀ v : Lab d, lpar v = 1 → ¬ lpar v = 0 := fun v h h' => lpar_ne h' h
  refine ⟨hside, fun x hx => hcS _ _ x hx, fun y hy => ⟨(hcS _ _ y hy).1, hodd y (hcS _ _ y hy).2⟩,
    fun a ha => hcS _ _ a ha, fun b hb => ⟨(hcS _ _ b hb).1, hodd b (hcS _ _ b hb).2⟩, ?_, ?_, ?_, ?_⟩
  · -- normalization of `A`
    intro a ha hc
    simp only [Q, cS, mem_filter, mem_univ, true_and, mem_normQ_P, mem_normQ_D] at ha ⊢
    obtain ⟨h1, h2, (⟨h3, h4⟩ | ⟨-, -, h4, -⟩)⟩ := ha
    · exact ⟨h1, h2, by by_contra h; exact h4 ⟨hc, h2, h⟩⟩
    · exact absurd h4 (lpar_ne h2)
  · -- normalization of `Y`
    intro y hy hc
    simp only [Q, cS, mem_filter, mem_univ, true_and, mem_normQ_P, mem_normQ_D] at hy ⊢
    obtain ⟨h1, h2, h3⟩ := hy
    exact ⟨h1, h2, Or.inr ⟨h1, hc, h2, h3⟩⟩
  · -- good closure
    intro a ha hg y hay hy
    by_contra hyB
    have ha0 := (hcS _ _ a ha).2
    have hy1 : lpar y = 1 := by rw [lpar_adj hay, ha0]; rfl
    by_cases hc : C.Cov a
    swap
    · -- a hole source: a full arc
      have hh : C.Hole a := ⟨(hcS _ _ a ha).1, hc⟩
      have hm := C.not_madj_of_hole (u := a) (v := y) (Or.inl hh)
      have := hfull a y ha hy hay hm hyB
      simp only [pcap, if_pos (Or.inl hh : C.Hole a ∨ C.Hole y)] at this
      exact lt_irrefl _ this
    · -- a covered good source
      obtain ⟨hma, hmB⟩ := hg.resolve_left (not_not.mpr hc)
      have hya : y ≠ C.mate a := fun h => hyB (h ▸ hmB)
      have hm : ¬ C.M.Adj a y := fun h => hya (C.mate_eq h).symm
      have hfa := hfull a y ha hy hay hm hyB
      by_cases hyh : C.Cov y
      · -- both covered: the potential drop straddles `t`
        have hpa : t < C.pot ξ t₀ a := by
          rw [pot, if_pos (show C.Cov a ∧ C.Act (C.mate a) from ⟨hc, hma⟩)]
          apply med3_gt; left
          exact ⟨((C.mem_cS_normQ_P0 ξ t a).mp ha).2.2, ((C.mem_cS_normQ_P1 ξ t _).mp hmB).2.2⟩
        have hpry : C.pr ξ y ≤ t := by
          by_contra h; push Not at h
          exact hyB ((C.mem_cS_normQ_P1 ξ t y).mpr ⟨hy, hy1, h⟩)
        have hpy : C.pot ξ t₀ y ≤ t := by
          rw [pot]
          split_ifs
          · exact med3_le (Or.inr (Or.inl ⟨hpry, ht.le⟩))
          · exact hpry
        have hdrop : 0 < C.pot ξ t₀ a - C.pot ξ t₀ y := by linarith
        by_cases hk : C.pot ξ t₀ a - C.pot ξ t₀ y < κ
        · exact htrim a y hc hyh hdrop hk ⟨hpy, hpa.le⟩
        · push Not at hk
          have hn : ¬ (C.Hole a ∨ C.Hole y) := by
            rintro (h | h)
            · exact h.2 hc
            · exact h.2 hyh
          simp only [pcap, if_neg hn] at hfa
          have : 1 ≤ max (C.pot ξ t₀ a - C.pot ξ t₀ y) 0 / κ := by
            rw [le_div_iff₀ hκ, one_mul]; exact le_max_of_le_left hk
          rw [min_eq_left this, mul_one] at hfa
          exact lt_irrefl _ hfa
      · -- a hole target: a full arc
        have hh : C.Hole y := ⟨hy, hyh⟩
        simp only [pcap, if_pos (Or.inr hh : C.Hole a ∨ C.Hole y)] at hfa
        exact lt_irrefl _ hfa
  · -- the converse hole restriction
    intro y hh _ hyB a ha hay
    have hm := C.not_madj_of_hole (u := a) (v := y) (Or.inr hh)
    have := hfull a y ha hh.1 hay hm hyB
    simp only [pcap, if_pos (Or.inr hh : C.Hole a ∨ C.Hole y)] at this
    exact lt_irrefl _ this

end ErasedChart

end X1362
