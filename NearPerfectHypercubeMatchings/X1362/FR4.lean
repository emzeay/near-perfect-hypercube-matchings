import X1362.FR3

/-!
# Flat reserve, part 4: the flag selection theorem

`X1362-proof.md` l. 2723–2775. **`select_flags`**: under explicit numerical
conditions, some flagged set `F ⊆ Q_D` passes all degree, helper and tag
tests, and every given counting functional (`items j`, each item with a set
`B b` of potential flags) satisfies
`#{b ∈ items j : B b meets F} ≤ 2 m ρ Σ_{b ∈ items j} |B b|`.
The conditions: degree and helper tests fail with probability at most `q₁`
(McDiarmid: `2 exp(-ρ²D/2)` and `exp(-((D-3)ρ⁴/2)²/(2D))`), a tag test with
`kt` flags among at most `aMax` addresses with probability at most
`q₂ ≥ C(aMax, kt) ρ^kt` (binomial tail, strong enough to beat the
`2^{m+t}` tag tests per flag), and the asymmetric local lemma condition
`2 q₁ N₁ + 2 q₂ N₂ ≤ 1/2`, `N₁ = (4D + aMax)(D + 3D³ + 4D⁴)`,
`N₂ = (4D + aMax) Γt` (the manuscript's "sum of neighbouring parameters is
`o(1)`"). The conditional bound for a single flag is then `2ρ`, as in the
manuscript.

**`tag_count_le`**: the reduction of the full-tag test of the manuscript
(`|N(v) ∩ K| ≤ μ(n-1)`, `K` the tags with a flagged witness) to a count of
flagged addresses: if every address other than a small exceptional set is a
witness for at most two queried neighbours ("one nonreturn flag accounts for
at most two queried directions"), and the exceptional witnesses account for
at most `c0` neighbours (nonbackground directions and returns), then
`|N(v) ∩ K| ≤ c0 + 2 |A v ∩ F|` with `A v = ⋃_{u ∈ N v} W u`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace X1362

open Finset Real

variable {D : ℕ}

/-- The variable sets of the tests. -/
def vblF {τ : Type*} (A : τ → Finset (Cube D)) :
    Cube D ⊕ (Cube D × (Fin 2 → Fin D)) ⊕ (Cube D × (Fin 3 → Fin D)) ⊕ τ → Finset (Cube D)
  | .inl x => nbrs x
  | .inr (.inl p) => vblH p.1 (List.ofFn p.2)
  | .inr (.inr (.inl p)) => vblH p.1 (List.ofFn p.2)
  | .inr (.inr (.inr v)) => A v

/-- The failure events of the tests. -/
def EF {τ : Type*} (A : τ → Finset (Cube D)) (ρ Hh : ℝ) (kt : ℕ) :
    Cube D ⊕ (Cube D × (Fin 2 → Fin D)) ⊕ (Cube D × (Fin 3 → Fin D)) ⊕ τ →
      (Cube D → Bool) → Prop
  | .inl x => fun ω => ¬ (ρ * D / 2 ≤ ((flagD (flagSet ω) x).card : ℝ) ∧
      ((flagD (flagSet ω) x).card : ℝ) ≤ 2 * ρ * D)
  | .inr (.inl p) => fun ω => ((helpers (flagSet ω) p.1 (List.ofFn p.2)).card : ℝ) < Hh
  | .inr (.inr (.inl p)) => fun ω => ((helpers (flagSet ω) p.1 (List.ofFn p.2)).card : ℝ) < Hh
  | .inr (.inr (.inr v)) => fun ω => kt ≤ ((A v).filter fun z => ω z = true).card

/-- The classes of the tests: tag tests are `true`. -/
def clsF {τ : Type*} :
    Cube D ⊕ (Cube D × (Fin 2 → Fin D)) ⊕ (Cube D × (Fin 3 → Fin D)) ⊕ τ → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

lemma helpers_congr {ω ω' : Cube D → Bool} {a : Cube D} {l : List (Fin D)}
    (hag : ∀ z ∈ vblH a l, ω z = ω' z) : helpers (flagSet ω) a l = helpers (flagSet ω') a l := by
  unfold helpers
  apply filter_congr
  intro h _
  have : ∀ j ≤ l.length, (hint a l h j ∈ flagSet ω ↔ hint a l h j ∈ flagSet ω') := by
    intro j hj
    simp only [mem_flagSet]
    rw [hag]
    exact mem_biUnion.mpr ⟨h, mem_univ _, mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩⟩
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => (this j hj).mp (h2 j hj)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => (this j hj).mpr (h2 j hj)⟩

lemma detBy_EF {τ : Type*} (A : τ → Finset (Cube D)) (ρ Hh : ℝ) (kt : ℕ) (k) :
    DetBy (vblF A k) (EF A ρ Hh kt k) := by
  apply detBy_of_agree
  intro ω ω' hag
  rcases k with x | p | p | v
  · simp only [EF, flagD_card_eq]
    have : (nbrs x).filter (fun z => ω z = true) = (nbrs x).filter (fun z => ω' z = true) :=
      filter_congr fun z hz => by rw [hag z hz]
    rw [this]
  · simp only [EF]; rw [helpers_congr hag]
  · simp only [EF]; rw [helpers_congr hag]
  · simp only [EF]
    have : (A v).filter (fun z => ω z = true) = (A v).filter (fun z => ω' z = true) :=
      filter_congr fun z hz => by rw [hag z hz]
    rw [this]

lemma card_vblF {τ : Type*} (A : τ → Finset (Cube D)) (aMax : ℕ) (haMax : ∀ v, (A v).card ≤ aMax)
    (k) : (vblF A k).card ≤ 4 * D + aMax := by
  rcases k with x | p | p | v
  · simp only [vblF, card_nbrs]; omega
  · simp only [vblF]; have := card_vblH p.1 (List.ofFn p.2); simp only [List.length_ofFn] at this
    omega
  · simp only [vblF]; have := card_vblH p.1 (List.ofFn p.2); simp only [List.length_ofFn] at this
    omega
  · simp only [vblF]; have := haMax v; omega

lemma card_events_of_var {τ : Type*} [Fintype τ] (A : τ → Finset (Cube D)) (Γt : ℕ)
    (hΓt : ∀ z, (univ.filter fun v => z ∈ A v).card ≤ Γt) (z : Cube D) :
    (univ.filter fun k => z ∈ vblF A k).card ≤ D + 3 * D ^ 3 + 4 * D ^ 4 + Γt := by
  classical
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [← card_filter, ← card_filter, ← card_filter, ← card_filter]
  have h1 : (univ.filter fun x : Cube D => z ∈ vblF A (.inl x)).card ≤ D := by
    have hsub : (univ.filter fun x : Cube D => z ∈ vblF A (.inl x)) ⊆ nbrs z := by
      intro x hx
      have hx' : z ∈ nbrs x := (mem_filter.mp hx).2
      obtain ⟨i, -, hi⟩ := mem_image.mp hx'
      exact mem_image.mpr ⟨i, mem_univ _, by rw [← hi, flip_flip]⟩
    exact (card_le_card hsub).trans (card_nbrs z).le
  have h2 : (univ.filter fun p : Cube D × (Fin 2 → Fin D) => z ∈ vblF A (.inr (.inl p))).card ≤
      3 * D ^ 3 := by
    have := card_helper_events 2 z
    have e2 : D ^ 2 * (D * (2 + 1)) = 3 * D ^ 3 := by ring
    rw [e2] at this
    exact this
  have h3 : (univ.filter fun p : Cube D × (Fin 3 → Fin D) => z ∈ vblF A (.inr (.inr (.inl p)))).card ≤
      4 * D ^ 4 := by
    have := card_helper_events 3 z
    have e3 : D ^ 3 * (D * (3 + 1)) = 4 * D ^ 4 := by ring
    rw [e3] at this
    exact this
  have h4 : (univ.filter fun v : τ => z ∈ vblF A (.inr (.inr (.inr v)))).card ≤ Γt := hΓt z
  omega

lemma depNbr_card_le {I : Type*} [Fintype I] [DecidableEq I] (vbl : I → Finset (Cube D))
    {V Γ : ℕ} (hV : ∀ k, (vbl k).card ≤ V) (hΓ : ∀ z, (univ.filter fun k => z ∈ vbl k).card ≤ Γ)
    (k : I) : (depNbr vbl k).card ≤ V * Γ := by
  classical
  have hsub : depNbr vbl k ⊆ (vbl k).biUnion fun z => univ.filter fun k' => z ∈ vbl k' := by
    intro j hj
    unfold depNbr at hj
    obtain ⟨-, -, hd⟩ := mem_filter.mp hj
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨z, hz2, mem_filter.mpr ⟨mem_univ _, hz1⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ z ∈ vbl k, (univ.filter fun k' => z ∈ vbl k').card ≤ ∑ _z ∈ vbl k, Γ := sum_le_sum fun z _ => hΓ z
    _ = (vbl k).card * Γ := by rw [sum_const, smul_eq_mul]
    _ ≤ V * Γ := Nat.mul_le_mul_right _ (hV k)

lemma card_events_cls {τ : Type*} [Fintype τ] (A : τ → Finset (Cube D)) (Γt : ℕ)
    (hΓt : ∀ z, (univ.filter fun v => z ∈ A v).card ≤ Γt) (z : Cube D) :
    ((univ.filter fun k => z ∈ vblF A k).filter fun j => clsF j = false).card ≤
        D + 3 * D ^ 3 + 4 * D ^ 4 ∧
      ((univ.filter fun k => z ∈ vblF A k).filter fun j => clsF j = true).card ≤ Γt := by
  classical
  set S1 := univ.filter fun x : Cube D => z ∈ vblF A (.inl x)
  set S2 := univ.filter fun p : Cube D × (Fin 2 → Fin D) => z ∈ vblF A (.inr (.inl p))
  set S3 := univ.filter fun p : Cube D × (Fin 3 → Fin D) => z ∈ vblF A (.inr (.inr (.inl p)))
  set S4 := univ.filter fun v : τ => z ∈ vblF A (.inr (.inr (.inr v)))
  have h1 : S1.card ≤ D := by
    have hsub : S1 ⊆ nbrs z := by
      intro x hx
      have hx' : z ∈ nbrs x := (mem_filter.mp hx).2
      obtain ⟨i, -, hi⟩ := mem_image.mp hx'
      exact mem_image.mpr ⟨i, mem_univ _, by rw [← hi, flip_flip]⟩
    exact (card_le_card hsub).trans (card_nbrs z).le
  have h2 : S2.card ≤ 3 * D ^ 3 := by
    have := card_helper_events 2 z
    have e2 : D ^ 2 * (D * (2 + 1)) = 3 * D ^ 3 := by ring
    rw [e2] at this
    exact this
  have h3 : S3.card ≤ 4 * D ^ 4 := by
    have := card_helper_events 3 z
    have e3 : D ^ 3 * (D * (3 + 1)) = 4 * D ^ 4 := by ring
    rw [e3] at this
    exact this
  have h4 : S4.card ≤ Γt := hΓt z
  constructor
  · have hsub : ((univ.filter fun k => z ∈ vblF A k).filter fun j => clsF j = false) ⊆
        (S1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          S2.map ⟨fun p => Sum.inr (Sum.inl p), fun a b h => by simpa using h⟩) ∪
          S3.map ⟨fun p => Sum.inr (Sum.inr (Sum.inl p)), fun a b h => by simpa using h⟩ := by
      rintro (x | p | p | v) hk
      · apply mem_union_left; apply mem_union_left
        exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hk).1).2⟩)
      · apply mem_union_left; apply mem_union_right
        exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hk).1).2⟩)
      · apply mem_union_right
        exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hk).1).2⟩)
      · exact absurd (mem_filter.mp hk).2 (by simp [clsF])
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have := card_union_le (S1.map ⟨Sum.inl, Sum.inl_injective⟩)
      (S2.map (⟨fun p => Sum.inr (Sum.inl p), fun a b h => by simpa using h⟩ :
        Cube D × (Fin 2 → Fin D) ↪ Cube D ⊕ (Cube D × (Fin 2 → Fin D)) ⊕ (Cube D × (Fin 3 → Fin D)) ⊕ τ))
    simp only [card_map] at this ⊢
    omega
  · have hsub : ((univ.filter fun k => z ∈ vblF A k).filter fun j => clsF j = true) ⊆
        S4.map ⟨fun v => Sum.inr (Sum.inr (Sum.inr v)), fun a b h => by simpa using h⟩ := by
      rintro (x | p | p | v) hk
      · exact absurd (mem_filter.mp hk).2 (by simp [clsF])
      · exact absurd (mem_filter.mp hk).2 (by simp [clsF])
      · exact absurd (mem_filter.mp hk).2 (by simp [clsF])
      · exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hk).1).2⟩)
    exact (card_le_card hsub).trans (by rw [card_map]; exact h4)

lemma depNbr_cls_le {I : Type*} [Fintype I] [DecidableEq I] (vbl : I → Finset (Cube D))
    (cls : I → Bool) (b : Bool) {V Γ : ℕ} (hV : ∀ k, (vbl k).card ≤ V)
    (hΓ : ∀ z, ((univ.filter fun k => z ∈ vbl k).filter fun j => cls j = b).card ≤ Γ)
    (k : I) : ((depNbr vbl k).filter fun j => cls j = b).card ≤ V * Γ := by
  classical
  have hsub : (depNbr vbl k).filter (fun j => cls j = b) ⊆
      (vbl k).biUnion fun z => (univ.filter fun k' => z ∈ vbl k').filter fun j => cls j = b := by
    intro j hj
    obtain ⟨hj, hb⟩ := mem_filter.mp hj
    unfold depNbr at hj
    obtain ⟨-, -, hd⟩ := mem_filter.mp hj
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨z, hz2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hz1⟩, hb⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ z ∈ vbl k, ((univ.filter fun k' => z ∈ vbl k').filter fun j => cls j = b).card
      ≤ ∑ _z ∈ vbl k, Γ := sum_le_sum fun z _ => hΓ z
    _ = (vbl k).card * Γ := by rw [sum_const, smul_eq_mul]
    _ ≤ V * Γ := Nat.mul_le_mul_right _ (hV k)

lemma ofFn_two (l : List (Fin D)) (hl : l.length = 2) : ∃ w : Fin 2 → Fin D, List.ofFn w = l := by
  match l, hl with
  | [a, b], _ => exact ⟨![a, b], by simp [List.ofFn_succ]⟩

lemma ofFn_three (l : List (Fin D)) (hl : l.length = 3) : ∃ w : Fin 3 → Fin D, List.ofFn w = l := by
  match l, hl with
  | [a, b, c], _ => exact ⟨![a, b, c], by simp [List.ofFn_succ]⟩

/-- **Selecting the flags.** -/
theorem select_flags {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : 3 < D)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (A : τ → Finset (Cube D)) (aMax : ℕ)
    (haMax : ∀ v, (A v).card ≤ aMax)
    (Γt : ℕ) (hΓt : ∀ z, (univ.filter fun v => z ∈ A v).card ≤ Γt) (kt : ℕ)
    {q₁ q₂ : ℝ} (hq1 : 2 * Real.exp (-(ρ ^ 2 * D / 2)) ≤ q₁)
    (hq2 : Real.exp (-((((D : ℝ) - 3) * ρ ^ 4 / 2) ^ 2) / (2 * D)) ≤ q₁)
    (hq3 : ((aMax.choose kt : ℕ) : ℝ) * ρ ^ kt ≤ q₂) (hq₁1 : 2 * q₁ < 1) (hq₂1 : 2 * q₂ < 1)
    (hsmall : 2 * q₁ * (((4 * D + aMax) * (D + 3 * D ^ 3 + 4 * D ^ 4) : ℕ) : ℝ) +
      2 * q₂ * (((4 * D + aMax) * Γt : ℕ) : ℝ) ≤ 1 / 2)
    {m : ℕ} {β : Type*} (items : Fin m → Finset β) (B : β → Finset (Cube D)) :
    ∃ F : Finset (Cube D),
      (∀ x, ρ * D / 2 ≤ ((flagD F x).card : ℝ) ∧ ((flagD F x).card : ℝ) ≤ 2 * ρ * D) ∧
      HelperProp F (((D : ℝ) - 3) * ρ ^ 4 / 2) ∧
      (∀ v, ((A v).filter fun z => z ∈ F).card < kt) ∧
      ∀ j, (((items j).filter fun b => ∃ z ∈ B b, z ∈ F).card : ℝ) ≤
        m * 2 * ρ * ∑ b ∈ items j, ((B b).card : ℝ) := by
  classical
  have hp0 := bernF_nonneg (ι := Cube D) hρ0.le hρ1
  set Hh := ((D : ℝ) - 3) * ρ ^ 4 / 2
  set V := 4 * D + aMax
  set Γ₁ := D + 3 * D ^ 3 + 4 * D ^ 4
  have hV1 : 1 ≤ V := by simp only [V]; omega
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hq₁0 : 0 ≤ q₁ := le_trans (by positivity) hq1
  have hq₂0 : 0 ≤ q₂ := le_trans (by positivity) hq3
  -- probabilities
  have hq : ∀ k, pPr (bernF ρ) (EF A ρ Hh kt k) ≤ if clsF k then q₂ else q₁ := by
    rintro (x | p | p | v)
    · -- degree
      simp only [clsF]
      have hN : ((nbrs x).card : ℝ) = D := by rw [card_nbrs]
      have hT := flag_tails (ι := Cube D) hρ0.le hρ1 (nbrs x) (t := ρ * D / 2) (σ2 := D)
        (by positivity) hDr (le_of_eq hN)
      rw [hN] at hT
      have he : Real.exp (-2 * (ρ * D / 2) ^ 2 / D) = Real.exp (-(ρ ^ 2 * D / 2)) := by
        congr 1; field_simp
      rw [he] at hT
      refine le_trans (pPr_mono hp0 (G := fun ω =>
        ρ * D / 2 ≤ ρ * D - (((nbrs x).filter fun z => ω z = true).card : ℝ) ∨
        ρ * D / 2 ≤ (((nbrs x).filter fun z => ω z = true).card : ℝ) - ρ * D) fun ω hω => ?_) ?_
      · simp only [EF, flagD_card_eq] at hω
        by_cases h1 : ρ * D / 2 ≤ (((nbrs x).filter fun z => ω z = true).card : ℝ)
        · right
          have : 2 * ρ * D < (((nbrs x).filter fun z => ω z = true).card : ℝ) := by
            by_contra hc; exact hω ⟨h1, not_lt.mp hc⟩
          nlinarith
        · left; push Not at h1; linarith
      · refine (pPr_or_le hp0 _ _).trans ?_
        simp only [Bool.false_eq_true, if_false]
        linarith [hT.1, hT.2]
    · -- helpers, words of length two
      simp only [clsF, Bool.false_eq_true, if_false]
      refine le_trans ?_ hq2
      exact helper_tail hρ0 hρ1 hD p.1 (List.ofFn p.2) (by simp)
    · simp only [clsF, Bool.false_eq_true, if_false]
      refine le_trans ?_ hq2
      exact helper_tail hρ0 hρ1 hD p.1 (List.ofFn p.2) (by simp)
    · -- tags: the binomial tail
      simp only [clsF, if_true]
      refine le_trans ?_ hq3
      refine le_trans (le_of_eq ?_) ((flag_count_tail hρ0.le hρ1 (A v) kt).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose kt (haMax v))
          (by positivity)))
      rfl
  have hvarc := card_events_cls A Γt hΓt
  have hN : ∀ k, ((depNbr (vblF A) k).filter fun j => clsF j = false).card ≤ V * Γ₁ ∧
      ((depNbr (vblF A) k).filter fun j => clsF j = true).card ≤ V * Γt := fun k =>
    ⟨depNbr_cls_le (vblF A) clsF false (card_vblF A aMax haMax) (fun z => (hvarc z).1) k,
     depNbr_cls_le (vblF A) clsF true (card_vblF A aMax haMax) (fun z => (hvarc z).2) k⟩
  have hvar : ∀ z, ((univ.filter fun k => z ∈ vblF A k).filter fun j => clsF j = false).card ≤ V * Γ₁ ∧
      ((univ.filter fun k => z ∈ vblF A k).filter fun j => clsF j = true).card ≤ V * Γt := fun z =>
    ⟨(hvarc z).1.trans (Nat.le_mul_of_pos_left _ hV1), (hvarc z).2.trans (Nat.le_mul_of_pos_left _ hV1)⟩
  obtain ⟨ω, hgood, hfun⟩ := lll_avg2 hρ0.le hρ1 (detBy_EF A ρ Hh kt) clsF hq₁0 hq₂0 hq₁1 hq₂1 hq
    hN hvar hsmall items B
  refine ⟨flagSet ω, ?_, ?_, ?_, ?_⟩
  · intro x
    have := hgood (.inl x)
    simp only [EF, not_not] at this
    exact this
  · intro a l hl
    rcases hl with hl | hl
    · obtain ⟨w, rfl⟩ := ofFn_two l hl
      have := hgood (.inr (.inl (a, w)))
      simp only [EF, not_lt] at this
      exact this
    · obtain ⟨w, rfl⟩ := ofFn_three l hl
      have := hgood (.inr (.inr (.inl (a, w))))
      simp only [EF, not_lt] at this
      exact this
  · intro v
    have := hgood (.inr (.inr (.inr v)))
    simp only [EF, not_le] at this
    simpa only [mem_flagSet] using this
  · intro j
    simpa only [mem_flagSet] using hfun j

/-! ## The full-tag test reduces to a flag count -/

/-- **Counting tags with a flagged witness.** `W u` are the witness
addresses of the tag `u`, `Nb v` the queried neighbours of `v`. -/
theorem tag_count_le {τ : Type*} [DecidableEq τ] (W : τ → Finset (Cube D)) (Nb : τ → Finset τ)
    (Ex : τ → Finset (Cube D)) (c0 : ℕ) (v : τ)
    (hmult : ∀ z ∉ Ex v, ((Nb v).filter fun u => z ∈ W u).card ≤ 2)
    (hex : ∑ z ∈ Ex v, ((Nb v).filter fun u => z ∈ W u).card ≤ c0) (F : Finset (Cube D)) :
    ((Nb v).filter fun u => ∃ z ∈ W u, z ∈ F).card ≤
      c0 + 2 * ((((Nb v).biUnion W) \ Ex v).filter fun z => z ∈ F).card := by
  classical
  set U := (Nb v).biUnion W
  -- each counted tag has a flagged witness in `U`
  have h1 : ((Nb v).filter fun u => ∃ z ∈ W u, z ∈ F).card ≤
      ∑ z ∈ U.filter (· ∈ F), ((Nb v).filter fun u => z ∈ W u).card := by
    refine (card_le_card ?_).trans card_biUnion_le
    intro u hu
    obtain ⟨hu, z, hz, hzF⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_biUnion.mpr ⟨u, hu, hz⟩, hzF⟩,
      mem_filter.mpr ⟨hu, hz⟩⟩
  have h2 : ∑ z ∈ U.filter (· ∈ F), ((Nb v).filter fun u => z ∈ W u).card ≤
      ∑ z ∈ Ex v, ((Nb v).filter fun u => z ∈ W u).card +
        ∑ z ∈ (U \ Ex v).filter (· ∈ F), ((Nb v).filter fun u => z ∈ W u).card := by
    rw [← sum_filter_add_sum_filter_not (U.filter (· ∈ F)) (· ∈ Ex v)]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2)
        (fun _ _ _ => Nat.zero_le _)
    · apply le_of_eq; apply sum_congr _ (fun _ _ => rfl)
      ext z; simp only [mem_filter, mem_sdiff]; tauto
  have h3 : ∑ z ∈ (U \ Ex v).filter (· ∈ F), ((Nb v).filter fun u => z ∈ W u).card ≤
      2 * ((U \ Ex v).filter (· ∈ F)).card := by
    calc _ ≤ ∑ _z ∈ (U \ Ex v).filter (· ∈ F), 2 :=
          sum_le_sum fun z hz => hmult z (mem_sdiff.mp (mem_filter.mp hz).1).2
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

end X1362
