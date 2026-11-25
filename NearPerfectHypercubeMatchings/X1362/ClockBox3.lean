import X1362.ClockBox2

/-!
# The clock opening in the box: selection, opening and suppression

`clock-opening.md` l. 31–150. The filter and selection give a matching `S`
saturating the live labels of the erased rows; Haxell's theorem opens every
closed component on distinct reserve rows; the matching
`J = (S \ C) ∪ Att` is suppressed on the path forest. The result is a path
forest whose ends are the live labels of the surviving rows with at most two
faults per row, and whose interior is balanced in parity and in the axes of
`J` (transverse arcs, aligned reserve attachments).
-/

namespace X1362

open Finset SimpleGraph

variable {d m : ℕ} {Fp P : SimpleGraph (Cube d × Cube m)} {W : Finset (Cube d × Cube m)}
  {U Rv : Finset (Cube d)} {J : Finset (Fin m)} {w : Cube d × Cube m → Cube d × Cube m → ℝ}
  {η ε₀ : ℝ} {g : ℕ}

open Classical in
/-- **Stage 1 of the clock opening.** -/
theorem clock_stage1 (hHax : HaxellIT) (h : ClockIn Fp P W U Rv J w η ε₀ g) {L : ℕ} [NeZero L]
    {τ : ℝ} (hη : 0 < η) (hε : 0 ≤ ε₀) (hτκ : 2 ^ m * η < τ)
    (hL : Real.exp 1 * Real.exp (-(τ - 2 ^ m * η) ^ 2 / η) *
      ((((1 + (d + m) + (d + m) + 2 ^ m + 2 ^ m * (d + m)) * (6 + 2 * (d + m) + 4 * (d + m)) : ℕ) : ℝ)
        + 2) ≤ 1)
    (h2τ : 2 * τ ≤ 1 / (2 * L) * ε₀) (h3τ : 3 * τ ≤ 1 / (2 * L))
    (hnum : 2 * (4 * (2 ^ m * (d * d)) + 8 * (d * d) + 1) ≤ L * (g * (g - 3))) :
    ∃ (Fp1 P1 : SimpleGraph (Cube d × Cube m)) (A1 : Cube d → Finset (Cube m))
      (Tch : Finset (Cube d × Cube m)),
      PathData Fp1 P1 (liveU U A1) ∧ Fp ≤ Fp1 ∧ Fp1 ≤ boxHost d m ∧
      (∀ x, x ∉ U → (A1 x).card ≤ 2) ∧
      (∀ k, KeptMom J k → ∑ q ∈ (liveU U A1)ᶜ, moment q.1 q.2 k = 0) ∧
      Tch.card ≤ 4 * (W.filter fun q => q.1 ∈ U).card ∧
      (∀ x, x ∉ U → ∀ w' ∈ A1 x, (x, w') ∈ Tch) ∧
      (∀ p q, P1.Adj p q → ¬ P.Adj p q → ∃ p', P.Adj p p' ∧ p' ∈ Tch) := by
  set Asrc := W.filter fun q => q.1 ∈ U
  have hF := filterHyp_of h hε
  have hPm := h.path.pairing.isMatchingGraph
  have hdo : ∀ a, (univ.filter fun b => w a b ≠ 0).card ≤ d + m := fun a =>
    (card_le_card (fun b hb => mem_filter.mpr ⟨mem_univ _,
      (h.wsupp a b (mem_filter.mp hb).2).2.2.1⟩)).trans (card_box_nbrs_le a)
  have hdi : ∀ b, (univ.filter fun a => w a b ≠ 0).card ≤ d + m := fun b =>
    (card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ _,
      (h.wsupp a b (mem_filter.mp ha).2).2.2.1.symm⟩)).trans (card_box_nbrs_le b)
  have hrs : ∀ y, (univ.filter fun b : Cube d × Cube m => b.1 = y).card ≤ 2 ^ m :=
    fun y => (card_row_labels y).le
  have hsrc : ∀ a b, w a b ≠ 0 → a ∈ Asrc := fun a b hw =>
    mem_filter.mpr ⟨(h.wsupp a b hw).1, (h.wsupp a b hw).2.1⟩
  have hcol : ∀ a b, w a b ≠ 0 → (fun q : Cube d × Cube m => decide (psgn q.1 * psgn q.2 = 1)) b ≠
      (fun q : Cube d × Cube m => decide (psgn q.1 * psgn q.2 = 1)) a :=
    fun a b hw => box_moment_none_ne (h.wsupp a b hw).2.2.1
  obtain ⟨ω, σ, N, hσw, hinj, hrowcap, hN1, hN2, hN3⟩ := clock_select (L := L) hF hη (by positivity)
    hτκ hdo hdi hrs hL hsrc h.incap h2τ h3τ _ hcol
  -- the matching `S`
  have hNw : ∀ e ∈ N, e.1 ∈ Asrc ∧ e.2 = σ e.1 ∧ w e.1 e.2 ≠ 0 ∧ Elig P ω e.1 e.2 := by
    intro e he
    obtain ⟨h1, h2⟩ := hN1 e he
    rw [h2]; exact ⟨h1, rfl, hσw _ h1⟩
  let S : SimpleGraph (Cube d × Cube m) := SimpleGraph.fromRel fun x y => ∃ e ∈ N, x = e.1 ∧ y = e.2
  have hS : ∀ x y, S.Adj x y ↔ ∃ e ∈ N, (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1) := by
    intro x y
    simp only [S, fromRel_adj]
    constructor
    · rintro ⟨-, ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩⟩
      · exact ⟨e, he, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨e, he, Or.inr ⟨h2, h1⟩⟩
    · rintro ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨(h.wsupp _ _ (hNw e he).2.2.1).2.2.1.ne, Or.inl ⟨e, he, rfl, rfl⟩⟩
      · exact ⟨(h.wsupp _ _ (hNw e he).2.2.1).2.2.1.ne.symm, Or.inr ⟨e, he, rfl, rfl⟩⟩
  have hSw : ∀ x y, S.Adj x y → ∃ e ∈ N, (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1) :=
    fun x y hxy => (hS x y).mp hxy
  have hSedge : ∀ x y, S.Adj x y → (boxHost d m).Adj x y ∧ ¬ P.Adj x y ∧ Transv J x y ∧
      Elig P ω x y ∧ x ∈ W ∧ y ∈ W := by
    intro x y hxy
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hSw x y hxy
    · obtain ⟨hW, -, hadj, hn, hbW, -, ht⟩ := h.wsupp _ _ (hNw e he).2.2.1
      exact ⟨hadj, hn, ht, (hNw e he).2.2.2, hW, hbW⟩
    · obtain ⟨hW, -, hadj, hn, hbW, -, ht⟩ := h.wsupp _ _ (hNw e he).2.2.1
      exact ⟨hadj.symm, fun h' => hn h'.symm, ht.symm, (hNw e he).2.2.2.symm, hbW, hW⟩
  have hSm : ∀ x, (∃ y, S.Adj x y) → x ∈ Asrc ∨ ∃ a ∈ Asrc, x = σ a := by
    rintro x ⟨y, hxy⟩
    obtain ⟨e, he, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hSw x y hxy
    · exact Or.inl (hNw e he).1
    · exact Or.inr ⟨e.1, (hNw e he).1, (hNw e he).2.1⟩
  have hSrow : ∀ x, (∃ y, S.Adj x y) → x.1 ∉ Rv := by
    intro x hx
    rcases hSm x hx with hx | ⟨a, ha, rfl⟩
    · exact Finset.disjoint_left.mp h.disjUR (mem_filter.mp hx).2
    · exact (h.wsupp _ _ (hσw a ha).1).2.2.2.2.2.1
  have hSmatch : IsMatchingGraph S := by
    intro x y z hy hz
    obtain ⟨e, he, hey⟩ := hSw x y hy
    obtain ⟨e', he', hez⟩ := hSw x z hz
    by_cases hee : e = e'
    · subst hee
      rcases hey with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hez with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
      · rfl
      · exfalso; have := (h.wsupp _ _ (hNw e he).2.2.1).2.2.1.ne; exact this (h1.symm.trans h2)
      · exfalso; have := (h.wsupp _ _ (hNw e he).2.2.1).2.2.1.ne; exact this (h2.symm.trans h1)
      · rfl
    · exfalso
      obtain ⟨d1, d2, d3, d4⟩ := hN2 e he e' he' hee
      rcases hey with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases hez with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact d1 (h1.symm.trans h2)
      · exact d2 (h1.symm.trans h2)
      · exact d3 (h1.symm.trans h2)
      · exact d4 (h1.symm.trans h2)
  have hAsrcS : ∀ a ∈ Asrc, ∃ y, S.Adj a y := by
    intro a ha
    obtain ⟨e, he, rfl | rfl⟩ := hN3 a ha
    · exact ⟨e.2, (hS _ _).mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨e.1, (hS _ _).mpr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
  -- the opening
  have hOH : OpenHyp W P S ω Prod.fst (resNb Rv) g d d (2 ^ m) := by
    refine ⟨h.path.pairing, hSmatch, fun x y hxy => (hSedge x y hxy).2.2.2.2.1, ?_,
      fun a b hab => (hSedge a b hab).2.2.2.1, ?_, ?_, ?_, card_resNb_le Rv, card_resNb_inv Rv,
      fun ρ => (card_row_labels ρ).le⟩
    · rw [disjoint_iff_inf_le]; rintro x y ⟨h1, h2⟩; exact (hSedge x y h2).2.1 h1
    · intro u r hr
      have hrR := resNb_row hr
      refine ⟨h.surv r (fun hU => Finset.disjoint_left.mp h.disjUR hU hrR), fun hS' => ?_⟩
      exact hSrow r hS' hrR
    · intro u r r' hr hr' hrow
      obtain ⟨i, -, rfl⟩ := mem_resNb.mp hr
      obtain ⟨i', -, rfl⟩ := mem_resNb.mp hr'
      simp only at hrow
      rw [hrow]
    · intro u hu
      rw [card_resNb]; exact h.resv u.1 (hSrow u hu)
  obtain ⟨C, Att, hOD, hJm, hAttnb, hAttrow⟩ := open_haxell hHax hOH hnum
  set J1 := (S \ C) ⊔ Att
  have hAttS : ∀ x y, Att.Adj x y → (∃ b, C.Adj x b) → ¬ ∃ z, S.Adj y z := by
    intro x y hxy hx
    rcases hAttnb x y hxy with ⟨-, hy⟩ | ⟨⟨b, hb⟩, hx'⟩
    · exact (hOH.nbW _ _ hy).2
    · exact absurd ⟨_, hOD.cle hx.choose_spec⟩ (hOH.nbW _ _ hx').2
  have hSupp : SuppData (boxHost d m) W P J1 := by
    refine ⟨h.path.pairing, ?_, hJm, ?_, ?_, hOD.ends⟩
    · intro x y hxy
      rcases hxy with ⟨h1, -⟩ | h1
      · exact (hSedge x y h1).1
      · rcases hAttnb x y h1 with ⟨-, hy⟩ | ⟨-, hx⟩
        · exact resNb_adj hy
        · exact (resNb_adj hx).symm
    · intro x y hxy
      rcases hxy with ⟨h1, -⟩ | h1
      · exact (hSedge x y h1).2.2.2.2.1
      · rcases hAttnb x y h1 with ⟨⟨b, hb⟩, -⟩ | ⟨-, hx⟩
        · exact hOH.sW _ _ (hOD.cle hb)
        · exact (hOH.nbW _ _ hx).1
    · rw [disjoint_iff_inf_le]
      rintro x y ⟨h1, h2 | h2⟩
      · exact (hSedge x y h2.1).2.1 h1
      · -- an attachment joins a closed component to an open one
        rcases hAttnb x y h2 with ⟨⟨b, hb⟩, hy⟩ | ⟨⟨b, hb⟩, hx⟩
        · exact (hOH.nbW _ _ hy).2 (hOD.cclosed x b hb y (Adj.reachable (Or.inl h1)))
        · exact (hOH.nbW _ _ hx).2 (hOD.cclosed y b hb x (Adj.reachable (Or.inl h1.symm)))
  have hPD1 := h.path.suppress hSupp
  -- matched labels
  have hSJ : ∀ q, (∃ y, S.Adj q y) → ∃ y, J1.Adj q y := by
    rintro q ⟨y, hy⟩
    by_cases hc : C.Adj q y
    · obtain ⟨r, hr⟩ := hOD.att q ⟨y, hc⟩
      exact ⟨r, Or.inr hr⟩
    · exact ⟨y, Or.inl ⟨hy, hc⟩⟩
  have hJcases : ∀ q, (∃ y, J1.Adj q y) → (∃ y, S.Adj q y) ∨ ((∃ y, Att.Adj q y) ∧ ¬ ∃ y, S.Adj q y) := by
    rintro q ⟨y, hy | hy⟩
    · exact Or.inl ⟨y, hy.1⟩
    · by_cases hq : ∃ z, S.Adj q z
      · exact Or.inl hq
      · exact Or.inr ⟨⟨y, hy⟩, hq⟩
  have hARrow : ∀ q, (∃ y, Att.Adj q y) → (¬ ∃ y, S.Adj q y) → q.1 ∈ Rv := by
    rintro q ⟨y, hy⟩ hq
    rcases hAttnb q y hy with ⟨⟨b, hb⟩, -⟩ | ⟨-, hq'⟩
    · exact absurd ⟨b, hOD.cle hb⟩ hq
    · exact resNb_row hq'
  set A1 : Cube d → Finset (Cube m) := fun x => univ.filter fun w' => ∃ y, J1.Adj (x, w') y
  have hlive : unmatchedBy J1 W = liveU U A1 := by
    ext q
    rw [mem_unmatchedBy, mem_liveU]
    simp only [A1, mem_filter, mem_univ, true_and, Prod.mk.eta]
    constructor
    · rintro ⟨hqW, hqJ⟩
      refine ⟨fun hU => hqJ (hSJ q (hAsrcS q (mem_filter.mpr ⟨hqW, hU⟩))), hqJ⟩
    · rintro ⟨hU, hqJ⟩
      exact ⟨h.surv q hU, hqJ⟩
  rw [hlive] at hPD1
  refine ⟨Fp ⊔ J1, suppressed W P J1, A1, univ.filter fun q => ∃ y, J1.Adj q y, hPD1, le_sup_left,
    sup_le h.fle hSupp.jle, ?_, ?_, ?_, ?_, ?_⟩
  · -- at most two faults per surviving row
    intro x hxU
    by_cases hxR : x ∈ Rv
    · refine (card_le_one.mpr ?_).trans (by norm_num)
      intro w₁ h1 w₂ h2
      have h1' := (mem_filter.mp h1).2
      have h2' := (mem_filter.mp h2).2
      have hn1 : ¬ ∃ y, S.Adj (x, w₁) y := fun hs => hSrow _ hs hxR
      have hn2 : ¬ ∃ y, S.Adj (x, w₂) y := fun hs => hSrow _ hs hxR
      have ha1 := (hJcases _ h1').resolve_left hn1
      have ha2 := (hJcases _ h2').resolve_left hn2
      have := hAttrow (x, w₁) (x, w₂) rfl ha1.1 ha2.1 hn1 hn2
      exact (Prod.ext_iff.mp this).2
    · have hsub : A1 x ⊆ ((Asrc.filter fun a => (σ a).1 = x)).image fun a => (σ a).2 := by
        intro w' hw'
        have hJ := (mem_filter.mp hw').2
        rcases hJcases _ hJ with hs | ⟨ha, hn⟩
        · rcases hSm _ hs with hA | ⟨a, ha, he⟩
          · exact absurd (mem_filter.mp hA).2 hxU
          · refine mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, ?_⟩, ?_⟩
            · rw [← he]
            · rw [← he]
        · exact absurd (hARrow _ ha hn) hxR
      refine (card_le_card hsub).trans (card_image_le.trans ?_)
      exact hrowcap x (mem_filter.mpr ⟨mem_univ _, hxU, hxR⟩)
  · -- balance of the kept moments
    intro k hk
    choose! sm hsm using fun q (hq : ∃ y, S.Adj q y) => hq
    choose! ap hap using fun q (hq : ∃ y, Att.Adj q y) => hq
    have hAu : ∀ a b c, Att.Adj a b → Att.Adj a c → b = c :=
      fun a b c h1 h2 => hJm _ _ _ (Or.inr h1) (Or.inr h2)
    set Jm := univ.filter fun q => ∃ y, J1.Adj q y
    set SM := univ.filter fun q => ∃ y, S.Adj q y
    set AR := univ.filter fun q => (∃ y, Att.Adj q y) ∧ ¬ ∃ y, S.Adj q y
    have hset : (liveU U A1)ᶜ = Wᶜ ∪ Jm := by
      ext q
      rw [← hlive, mem_compl, mem_unmatchedBy, mem_union, mem_compl]
      simp only [Jm, mem_filter, mem_univ, true_and]
      constructor
      · intro hq; by_cases hqW : q ∈ W
        · exact Or.inr (by by_contra hc; exact hq ⟨hqW, hc⟩)
        · exact Or.inl hqW
      · rintro (hq | hq) ⟨hqW, hqJ⟩
        · exact hq hqW
        · exact hqJ hq
    have hdisj : Disjoint Wᶜ Jm := by
      rw [Finset.disjoint_left]
      intro q hq hqJ
      obtain ⟨y, hy⟩ := (mem_filter.mp hqJ).2
      exact (mem_compl.mp hq) (hSupp.jW q y hy)
    have hJsplit : Jm = SM ∪ AR := by
      ext q
      simp only [Jm, SM, AR, mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hq; exact hJcases q hq
      · rintro (hq | ⟨hq, -⟩)
        · exact hSJ q hq
        · obtain ⟨y, hy⟩ := hq; exact ⟨y, Or.inr hy⟩
    have hdisj2 : Disjoint SM AR := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      exact (mem_filter.mp hq').2.2 (mem_filter.mp hq).2
    rw [hset, sum_union hdisj, h.bal k hk, zero_add, hJsplit, sum_union hdisj2]
    have hSMz : ∑ q ∈ SM, moment q.1 q.2 k = 0 := by
      apply sum_eq_zero_of_invol SM sm (fun q => moment q.1 q.2 k)
      intro z hz
      have hz' := (mem_filter.mp hz).2
      have h1 := hsm z hz'
      refine ⟨mem_filter.mpr ⟨mem_univ _, ⟨z, h1.symm⟩⟩, h1.ne.symm, hSmatch _ _ _ (hsm _ ⟨z, h1.symm⟩)
        h1.symm, ?_⟩
      exact moment_neg_of_adj (hSedge _ _ h1).1 (hSedge _ _ h1).2.2.1 hk
    have hARz : ∑ q ∈ AR, moment q.1 q.2 k = 0 := by
      apply sum_eq_zero_of_invol AR (fun r => ap (sm (ap r))) (fun q => moment q.1 q.2 k)
      intro r hr
      obtain ⟨hrA, hrS⟩ := (mem_filter.mp hr).2
      set x := ap r
      have hrx : Att.Adj r x := hap r hrA
      have hxC : ∃ b, C.Adj x b ∧ r ∈ resNb Rv x := by
        rcases hAttnb r x hrx with ⟨⟨b, hb⟩, -⟩ | ⟨⟨b, hb⟩, hr'⟩
        · exact absurd ⟨b, hOD.cle hb⟩ hrS
        · exact ⟨b, hb, hr'⟩
      obtain ⟨b, hxb, hrnb⟩ := hxC
      have hxS : ∃ y, S.Adj x y := ⟨b, hOD.cle hxb⟩
      set y := sm x
      have hxy : S.Adj x y := hsm x hxS
      have hby : b = y := hSmatch _ _ _ (hOD.cle hxb) hxy
      have hyC : C.Adj y x := by rw [← hby]; exact hxb.symm
      have hyS : ∃ z, S.Adj y z := ⟨x, hxy.symm⟩
      have hyA : ∃ z, Att.Adj y z := hOD.att y ⟨x, hyC⟩
      set r' := ap y
      have hyr' : Att.Adj y r' := hap y hyA
      have hr'S : ¬ ∃ z, S.Adj r' z := hAttS y r' hyr' ⟨x, hyC⟩
      have hr'nb : r' ∈ resNb Rv y := by
        rcases hAttnb y r' hyr' with ⟨-, h1⟩ | ⟨⟨b', hb'⟩, -⟩
        · exact h1
        · exact absurd ⟨b', hOD.cle hb'⟩ hr'S
      have hr'A : ∃ z, Att.Adj r' z := ⟨y, hyr'.symm⟩
      have hap_r' : ap r' = y := hAu _ _ _ (hap r' hr'A) hyr'.symm
      have hsm_y : sm y = x := hSmatch _ _ _ (hsm y hyS) hxy.symm
      have hap_x : ap x = r := hAu _ _ _ (hap x ⟨r, hrx.symm⟩) hrx.symm
      refine ⟨mem_filter.mpr ⟨mem_univ _, hr'A, hr'S⟩, ?_, ?_, ?_⟩
      · intro he
        have : x = y := hAu _ _ _ hrx (he ▸ hyr'.symm)
        exact hxy.ne this
      · show ap (sm (ap r')) = r
        rw [hap_r', hsm_y, hap_x]
      · show moment r'.1 r'.2 k = - moment r.1 r.2 k
        rw [resNb_moment hr'nb, resNb_moment hrnb,
          moment_neg_of_adj (hSedge _ _ hxy).1 (hSedge _ _ hxy).2.2.1 hk]
    rw [hSMz, hARz, add_zero]
  · -- the touched labels
    choose! ap hap using fun q (hq : ∃ y, Att.Adj q y) => hq
    have hAu : ∀ a b c, Att.Adj a b → Att.Adj a c → b = c :=
      fun a b c h1 h2 => hJm _ _ _ (Or.inr h1) (Or.inr h2)
    set SM := univ.filter fun q => ∃ y, S.Adj q y
    set AR := univ.filter fun q => (∃ y, Att.Adj q y) ∧ ¬ ∃ y, S.Adj q y
    have hsub : (univ.filter fun q => ∃ y, J1.Adj q y) ⊆ SM ∪ AR := by
      intro q hq
      rcases hJcases q (mem_filter.mp hq).2 with h1 | h1
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
    have hSM : SM.card ≤ 2 * Asrc.card := by
      have : SM ⊆ Asrc ∪ Asrc.image σ := by
        intro q hq
        rcases hSm q (mem_filter.mp hq).2 with h1 | ⟨a, ha, rfl⟩
        · exact mem_union_left _ h1
        · exact mem_union_right _ (mem_image_of_mem _ ha)
      have h1 := card_le_card this
      have h2 := card_union_le Asrc (Asrc.image σ)
      have h3 := card_image_le (s := Asrc) (f := σ)
      omega
    have hAR : AR.card ≤ SM.card := by
      apply card_le_card_of_injOn ap
      · intro r hr
        rw [mem_coe] at hr ⊢
        obtain ⟨hrA, hrS⟩ := (mem_filter.mp hr).2
        have hrx := hap r hrA
        rcases hAttnb r (ap r) hrx with ⟨⟨b, hb⟩, -⟩ | ⟨⟨b, hb⟩, -⟩
        · exact absurd ⟨b, hOD.cle hb⟩ hrS
        · exact mem_filter.mpr ⟨mem_univ _, ⟨b, hOD.cle hb⟩⟩
      · intro r1 h1 r2 h2 he
        rw [mem_coe] at h1 h2
        have a1 := hap r1 (mem_filter.mp h1).2.1
        have a2 := hap r2 (mem_filter.mp h2).2.1
        rw [he] at a1
        exact hAu _ _ _ a1.symm a2.symm
    have := card_le_card hsub
    have := card_union_le SM AR
    omega
  · intro x hxU w' hw'
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw').2⟩
  · -- new pairs come from matched mates
    intro p q hpq hnP
    obtain ⟨hp, hq, hne, hre⟩ := hpq
    obtain ⟨hpW, hpJ⟩ := mem_unmatchedBy.mp hp
    obtain ⟨p', hp'⟩ := h.path.pairing.exists hpW
    refine ⟨p', hp', mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    by_contra hp'J
    set T : Set (Cube d × Cube m) := {p, p'}
    have hT : ∀ a ∈ T, ∀ b, (P ⊔ J1).Adj a b → b ∈ T := by
      intro a ha b hab
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl
      · rcases hab with h1 | h1
        · exact Or.inr (h.path.pairing.eq h1 hp')
        · exact absurd ⟨b, h1⟩ hpJ
      · rcases hab with h1 | h1
        · exact Or.inl (h.path.pairing.eq h1 hp'.symm)
        · exact absurd ⟨b, h1⟩ hp'J
    have hqT := reach_closed hT (by simp [T]) hre
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hqT
    rcases hqT with rfl | rfl
    · exact hne rfl
    · exact hnP hp'

end X1362
