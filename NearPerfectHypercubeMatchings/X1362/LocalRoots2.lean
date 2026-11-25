import X1362.LocalRoots1

/-!
# Local root selection

`tree-splice.md` l. 17–44. Take an intact subcube `Q` of dimension
`ℓ = |Λ| > 16` of the common labels of two adjacent rows `a, b`, with
arbitrary matchings `PA, PB` in the two children. Let the rows together omit
at most `D` labels of `Q`, with `2^{ℓ-3} > D + 2`. Then there are two
parallel `Q`-edges in opposite phases of a common light direction. They are
live and free in both rows, and acyclically suppressible in both children.
-/

namespace X1362

open SimpleGraph Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

lemma flip_ne_of_false {j : Fin m} {w w' : Cube m} (h : w j = false) (h' : w' j = false) :
    w ≠ flip j w' := by
  intro e; have := congrFun e j; rw [flip_apply_self, h'] at this; rw [h] at this; simp at this

/-- **Local root selection.** -/
theorem local_roots {PA PB : SimpleGraph (ι × Cube m)} (hA : IsMatchingGraph PA)
    (hB : IsMatchingGraph PB) (a b : ι) (Λ : Finset (Fin m)) (ζ : Cube m) (hℓ : 16 < Λ.card)
    (Del : Finset (Cube m)) {D : ℕ} (hD : (Del.filter fun w => w ∈ rowOf Λᶜ ζ).card ≤ D)
    (hroom : D + 2 < 2 ^ (Λ.card - 3)) :
    ∃ j ∈ Λ, ∃ w₁ w₂ : Cube m, w₁ ∈ rowOf Λᶜ ζ ∧ w₂ ∈ rowOf Λᶜ ζ ∧
      w₁ j = false ∧ w₂ j = false ∧ IsEven w₁ ∧ ¬ IsEven w₂ ∧
      (∀ w ∈ rootGroup w₁ (flip j w₁) w₂ (flip j w₂), w ∉ Del) ∧
      ¬ PA.Adj (a, w₁) (a, flip j w₁) ∧ ¬ PA.Adj (a, w₂) (a, flip j w₂) ∧
      ¬ PB.Adj (b, w₁) (b, flip j w₁) ∧ ¬ PB.Adj (b, w₂) (b, flip j w₂) ∧
      (PA ⊔ rootGraph a w₁ (flip j w₁) w₂ (flip j w₂)).IsAcyclic ∧
      (PB ⊔ rootGraph b w₁ (flip j w₁) w₂ (flip j w₂)).IsAcyclic := by
  classical
  set Q := rowOf Λᶜ ζ
  set ℓ := Λ.card
  -- a light direction
  set Ha := Λ.filter fun j => 2 ^ (ℓ - 4) < (prescIn PA a Q j).card
  set Hb := Λ.filter fun j => 2 ^ (ℓ - 4) < (prescIn PB b Q j).card
  have hHa : Ha.card ≤ 7 := card_heavy_lt hA a Λ ζ (by omega)
  have hHb : Hb.card ≤ 7 := card_heavy_lt hB b Λ ζ (by omega)
  obtain ⟨j, hjΛ, hjH⟩ : ∃ j ∈ Λ, j ∉ Ha ∪ Hb := by
    by_contra h; push Not at h
    have := card_le_card (show Λ ⊆ Ha ∪ Hb from h)
    have := card_union_le Ha Hb
    omega
  have hjQ : j ∉ Λᶜ := by simpa using hjΛ
  have hla : (prescIn PA a Q j).card ≤ 2 ^ (ℓ - 4) := by
    by_contra h; push Not at h; exact hjH (mem_union_left _ (mem_filter.mpr ⟨hjΛ, h⟩))
  have hlb : (prescIn PB b Q j).card ≤ 2 ^ (ℓ - 4) := by
    by_contra h; push Not at h; exact hjH (mem_union_right _ (mem_filter.mpr ⟨hjΛ, h⟩))
  -- candidates in a phase
  obtain ⟨j', hj'Λ, hjj'⟩ : ∃ j' ∈ Λ, j' ≠ j := by
    by_contra h; push Not at h
    have : Λ ⊆ {j} := fun x hx => mem_singleton.mpr (h x hx)
    have := card_le_card this; simp at this; omega
  set Cand : Bool → Finset (Cube m) := fun e => Q.filter fun w => w j = false ∧ (IsEven w ↔ e = true)
  have hCand : ∀ e, 4 * (Cand e).card = 2 ^ ℓ := by
    intro e
    have := card_rowHalf ζ hjQ (by simpa using hj'Λ) (Ne.symm hjj') e
    rw [card_compl, Fintype.card_fin] at this
    rwa [show m - (m - ℓ) = ℓ by have := card_le_univ Λ; simp at this; omega] at this
  -- labels touching a deleted label
  set Tch : Finset (Cube m) := Q.filter fun w => w j = false ∧ (w ∈ Del ∨ flip j w ∈ Del)
  have hTch : Tch.card ≤ D := by
    refine le_trans ?_ hD
    apply card_le_card_of_injOn (fun w => if w ∈ Del then w else flip j w)
    · intro w hw
      obtain ⟨hwQ, hwj, hwD⟩ := mem_filter.mp (mem_coe.mp hw)
      by_cases h : w ∈ Del
      · simp only [h, ite_true]; exact mem_coe.mpr (mem_filter.mpr ⟨h, hwQ⟩)
      · simp only [h, ite_false]
        exact mem_coe.mpr (mem_filter.mpr ⟨hwD.resolve_left h, flip_mem_rowOf hjQ hwQ⟩)
    · intro w hw w' hw' h
      have hj1 := (mem_filter.mp (mem_coe.mp hw)).2.1
      have hj2 := (mem_filter.mp (mem_coe.mp hw')).2.1
      simp only at h
      split_ifs at h with h1 h2 h2
      · exact h
      · exact absurd h (flip_ne_of_false hj1 hj2)
      · exact absurd h.symm (flip_ne_of_false hj2 hj1)
      · exact flip_injective j h
  -- powers of two in terms of `t = 2^{ℓ-5}`
  set t := 2 ^ (ℓ - 5)
  have p0 : 2 ^ ℓ = 32 * t := by
    rw [show ℓ = (ℓ - 5) + 5 by omega, pow_add]; simp only [t]; norm_num [Nat.add_sub_cancel]; ring
  have p3 : 2 ^ (ℓ - 3) = 4 * t := by
    rw [show ℓ - 3 = (ℓ - 5) + 2 by omega, pow_add]; ring
  have p4 : 2 ^ (ℓ - 4) = 2 * t := by
    rw [show ℓ - 4 = (ℓ - 5) + 1 by omega, pow_add]; ring
  -- the first root
  set Bad := prescIn PA a Q j ∪ prescIn PB b Q j ∪ Tch
  obtain ⟨w₁, hw₁C, hw₁B⟩ : ∃ w ∈ Cand true, w ∉ Bad := by
    by_contra h; push Not at h
    have h1 : (Cand true).card ≤ Bad.card := card_le_card (fun w hw => h w hw)
    have h2 : Bad.card ≤ (prescIn PA a Q j ∪ prescIn PB b Q j).card + Tch.card :=
      card_union_le _ _
    have h3 := card_union_le (prescIn PA a Q j) (prescIn PB b Q j)
    have hc : 4 * (Cand true).card = 32 * t := (hCand true).trans p0
    omega
  -- the excluded second edges: at most one per child
  have hex : ∀ (P : SimpleGraph (ι × Cube m)) (c : ι), IsMatchingGraph P →
      ((Cand false).filter fun w => (P.Adj (c, w₁) (c, w) ∧ P.Adj (c, flip j w₁) (c, flip j w)) ∨
        (P.Adj (c, w₁) (c, flip j w) ∧ P.Adj (c, flip j w₁) (c, w))).card ≤ 1 := by
    intro P c hP
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨hxC, hx⟩ := mem_filter.mp hx
    obtain ⟨hyC, hy⟩ := mem_filter.mp hy
    have hxj := (mem_filter.mp hxC).2.1
    have hyj := (mem_filter.mp hyC).2.1
    rcases hx with ⟨hx1, -⟩ | ⟨hx1, -⟩ <;> rcases hy with ⟨hy1, -⟩ | ⟨hy1, -⟩
    · exact (Prod.mk.inj (hP _ _ _ hx1 hy1)).2
    · exact absurd (Prod.mk.inj (hP _ _ _ hx1 hy1)).2 (flip_ne_of_false hxj hyj)
    · exact absurd (Prod.mk.inj (hP _ _ _ hy1 hx1)).2 (flip_ne_of_false hyj hxj)
    · exact flip_injective j (Prod.mk.inj (hP _ _ _ hx1 hy1)).2
  set exA := (Cand false).filter fun w => (PA.Adj (a, w₁) (a, w) ∧
    PA.Adj (a, flip j w₁) (a, flip j w)) ∨ (PA.Adj (a, w₁) (a, flip j w) ∧
    PA.Adj (a, flip j w₁) (a, w))
  set exB := (Cand false).filter fun w => (PB.Adj (b, w₁) (b, w) ∧
    PB.Adj (b, flip j w₁) (b, flip j w)) ∨ (PB.Adj (b, w₁) (b, flip j w) ∧
    PB.Adj (b, flip j w₁) (b, w))
  have hexA : exA.card ≤ 1 := hex PA a hA
  have hexB : exB.card ≤ 1 := hex PB b hB
  obtain ⟨w₂, hw₂C, hw₂B⟩ : ∃ w ∈ Cand false, w ∉ Bad ∪ exA ∪ exB := by
    by_contra h; push Not at h
    have h1 : (Cand false).card ≤ (Bad ∪ exA ∪ exB).card := card_le_card (fun w hw => h w hw)
    have h2 : (Bad ∪ exA ∪ exB).card ≤ Bad.card + exA.card + exB.card := by
      have := card_union_le (Bad ∪ exA) exB; have := card_union_le Bad exA; omega
    have h3 : Bad.card ≤ (prescIn PA a Q j ∪ prescIn PB b Q j).card + Tch.card :=
      card_union_le _ _
    have h4 := card_union_le (prescIn PA a Q j) (prescIn PB b Q j)
    have hc : 4 * (Cand false).card = 32 * t := (hCand false).trans p0
    omega
  -- unpack
  obtain ⟨hw₁Q, hw₁j, hw₁e⟩ := mem_filter.mp hw₁C
  obtain ⟨hw₂Q, hw₂j, hw₂e⟩ := mem_filter.mp hw₂C
  simp only [Bad, mem_union, not_or] at hw₁B hw₂B
  obtain ⟨⟨hw₁a, hw₁b⟩, hw₁T⟩ := hw₁B
  obtain ⟨⟨⟨⟨hw₂a, hw₂b⟩, hw₂T⟩, hw₂A⟩, hw₂B'⟩ := hw₂B
  have hfree : ∀ (P : SimpleGraph (ι × Cube m)) (c : ι) (w : Cube m), w ∈ Q → w j = false →
      w ∉ prescIn P c Q j → ¬ P.Adj (c, w) (c, flip j w) := by
    intro P c w hwQ hwj h hP
    exact h (mem_filter.mpr ⟨hwQ, hwj, hP⟩)
  have hlive : ∀ w, w ∈ Q → w j = false → w ∉ Tch → w ∉ Del ∧ flip j w ∉ Del := by
    intro w hwQ hwj h
    constructor
    · intro hd; exact h (mem_filter.mpr ⟨hwQ, hwj, Or.inl hd⟩)
    · intro hd; exact h (mem_filter.mpr ⟨hwQ, hwj, Or.inr hd⟩)
  have hev₁ : IsEven w₁ := by simpa using hw₁e
  have hev₂ : ¬ IsEven w₂ := by simpa using hw₂e
  have h12 : w₁ ≠ w₂ := fun h => hev₂ (h ▸ hev₁)
  have hd : w₁ ≠ w₂ ∧ w₁ ≠ flip j w₂ ∧ flip j w₁ ≠ w₂ ∧ flip j w₁ ≠ flip j w₂ :=
    ⟨h12, flip_ne_of_false hw₁j hw₂j, fun h => flip_ne_of_false hw₂j hw₁j h.symm,
      fun h => h12 (flip_injective j h)⟩
  have hpair : ∀ c : ι, (c, w₁) ≠ (c, flip j w₁) ∧ (c, w₂) ≠ (c, flip j w₂) ∧
      ((c, w₁) ≠ (c, w₂) ∧ (c, w₁) ≠ (c, flip j w₂) ∧ (c, flip j w₁) ≠ (c, w₂) ∧
        (c, flip j w₁) ≠ (c, flip j w₂)) := by
    intro c
    refine ⟨fun h => flip_ne_self j w₁ (Prod.mk.inj h).2.symm,
      fun h => flip_ne_self j w₂ (Prod.mk.inj h).2.symm, ?_, ?_, ?_, ?_⟩
    · exact fun h => hd.1 (Prod.mk.inj h).2
    · exact fun h => hd.2.1 (Prod.mk.inj h).2
    · exact fun h => hd.2.2.1 (Prod.mk.inj h).2
    · exact fun h => hd.2.2.2 (Prod.mk.inj h).2
  have hacyc : ∀ (P : SimpleGraph (ι × Cube m)) (c : ι), IsMatchingGraph P →
      ¬ P.Adj (c, w₁) (c, flip j w₁) → ¬ P.Adj (c, w₂) (c, flip j w₂) →
      w₂ ∉ ((Cand false).filter fun w => (P.Adj (c, w₁) (c, w) ∧
        P.Adj (c, flip j w₁) (c, flip j w)) ∨ (P.Adj (c, w₁) (c, flip j w) ∧
        P.Adj (c, flip j w₁) (c, w))) →
      (P ⊔ rootGraph c w₁ (flip j w₁) w₂ (flip j w₂)).IsAcyclic := by
    intro P c hP h1 h2 hx
    have hx' : ¬ ((P.Adj (c, w₁) (c, w₂) ∧ P.Adj (c, flip j w₁) (c, flip j w₂)) ∨
        (P.Adj (c, w₁) (c, flip j w₂) ∧ P.Adj (c, flip j w₁) (c, w₂))) :=
      fun h => hx (mem_filter.mpr ⟨hw₂C, h⟩)
    push Not at hx'
    obtain ⟨hp1, hp2, hp3⟩ := hpair c
    have := isAcyclic_two_roots hP hp1 hp2 hp3 h1 h2
      (fun h => hx'.1 h.1 h.2) (fun h => hx'.2 h.1 h.2)
    unfold rootGraph; rwa [← sup_assoc]
  have hl₁ := hlive w₁ hw₁Q hw₁j hw₁T
  have hl₂ := hlive w₂ hw₂Q hw₂j hw₂T
  refine ⟨j, hjΛ, w₁, w₂, hw₁Q, hw₂Q, hw₁j, hw₂j, hev₁, hev₂, ?_,
    hfree PA a w₁ hw₁Q hw₁j hw₁a, hfree PA a w₂ hw₂Q hw₂j hw₂a,
    hfree PB b w₁ hw₁Q hw₁j hw₁b, hfree PB b w₂ hw₂Q hw₂j hw₂b,
    hacyc PA a hA (hfree PA a w₁ hw₁Q hw₁j hw₁a) (hfree PA a w₂ hw₂Q hw₂j hw₂a) hw₂A,
    hacyc PB b hB (hfree PB b w₁ hw₁Q hw₁j hw₁b) (hfree PB b w₂ hw₂Q hw₂j hw₂b) hw₂B'⟩
  intro w hw
  simp only [rootGroup, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  exacts [hl₁.1, hl₁.2, hl₂.1, hl₂.2]

end X1362
