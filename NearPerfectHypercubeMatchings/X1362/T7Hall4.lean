import X1362.T7Hall3

/-!
# Theorem 7, stage H: one deficient physical phase across projections

`sparse-signed-completion.md` l. 187–204.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {d' : ℕ}

lemma bufEven_flip_mem {S : Finset (Fin n)} {k : Fin n} (hk : k ∈ S) (x : Cube n) :
    IsEven (bufProj S (flip k x)) ↔ IsEven (bufProj S x) := by
  rw [flip_bufProj_of_mem hk]

lemma bufEven_flip_notMem {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S) (x : Cube n) :
    IsEven (bufProj S (flip k x)) ↔ ¬ IsEven (bufProj S x) := by
  rw [flip_bufProj_of_notMem hk, isEven_flip]

open Classical in
/-- The classes of labels by the buffer parities of two bases. -/
noncomputable def bufClass (S₁ S₂ : Finset (Fin n)) (a b : Bool) : Finset (Cube n) :=
  univ.filter fun x => (IsEven (bufProj S₁ x) ↔ a = true) ∧ (IsEven (bufProj S₂ x) ↔ b = true)

lemma bufClass_flip {S₁ S₂ : Finset (Fin n)} {k : Fin n} (a b : Bool) :
    (bufClass S₁ S₂ a b).card = (bufClass S₁ S₂ (if k ∈ S₁ then a else !a)
      (if k ∈ S₂ then b else !b)).card := by
  classical
  apply card_eq_of_flip k
  · intro x hx
    obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · by_cases hk : k ∈ S₁
      · rw [if_pos hk, bufEven_flip_mem hk]; exact h1
      · rw [if_neg hk, bufEven_flip_notMem hk, h1]; cases a <;> simp
    · by_cases hk : k ∈ S₂
      · rw [if_pos hk, bufEven_flip_mem hk]; exact h2
      · rw [if_neg hk, bufEven_flip_notMem hk, h2]; cases b <;> simp
  · intro x hx
    obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · by_cases hk : k ∈ S₁
      · rw [if_pos hk] at h1; rw [bufEven_flip_mem hk]; exact h1
      · rw [if_neg hk] at h1; rw [bufEven_flip_notMem hk, h1]; cases a <;> simp
    · by_cases hk : k ∈ S₂
      · rw [if_pos hk] at h2; rw [bufEven_flip_mem hk]; exact h2
      · rw [if_neg hk] at h2; rw [bufEven_flip_notMem hk, h2]; cases b <;> simp

lemma sum_bufClass (S₁ S₂ : Finset (Fin n)) :
    (bufClass S₁ S₂ false false).card + (bufClass S₁ S₂ false true).card +
      (bufClass S₁ S₂ true false).card + (bufClass S₁ S₂ true true).card = 2 ^ n := by
  classical
  rw [← card_cube n]
  have hu : (univ : Finset (Cube n)) = bufClass S₁ S₂ false false ∪ bufClass S₁ S₂ false true ∪
      bufClass S₁ S₂ true false ∪ bufClass S₁ S₂ true true := by
    ext x; simp only [bufClass, mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : IsEven (bufProj S₁ x) <;> by_cases h2 : IsEven (bufProj S₂ x) <;> simp [h1, h2]
  rw [hu, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  all_goals
    try rw [disjoint_union_left]
    try rw [disjoint_union_left]
  all_goals
    try refine ⟨?_, ?_⟩
  all_goals
    try refine ⟨?_, ?_⟩
  all_goals
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [bufClass, mem_filter, mem_univ, true_and] at hx hx'
    by_cases h1 : IsEven (bufProj S₁ x) <;> by_cases h2 : IsEven (bufProj S₂ x) <;> simp_all

lemma bufClass_equal {S₁ S₂ : Finset (Fin n)}
    (hA : ∀ a b, (bufClass S₁ S₂ a b).card = (bufClass S₁ S₂ (!a) b).card)
    (hB : ∀ a b, (bufClass S₁ S₂ a b).card = (bufClass S₁ S₂ a (!b)).card) (a b : Bool) :
    4 * (bufClass S₁ S₂ a b).card = 2 ^ n := by
  have := sum_bufClass S₁ S₂
  have e1 := hA false false; have e2 := hB false false; have e3 := hA false true
  simp only [Bool.not_false, Bool.not_true] at e1 e2 e3
  cases a <;> cases b <;> omega

/-- Two different bases: the four buffer-parity classes are equal. -/
lemma bufClass_quarter {S₁ S₂ : Finset (Fin n)} (hne : S₁ ≠ S₂) (h₁ : S₁ᶜ.Nonempty)
    (h₂ : S₂ᶜ.Nonempty) (a b : Bool) : 4 * (bufClass S₁ S₂ a b).card = 2 ^ n := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, ¬ (k ∈ S₁ ↔ k ∈ S₂) := by
    by_contra h; push Not at h; exact hne (Finset.ext h)
  by_cases hk1 : k ∈ S₁
  · have hk2 : k ∉ S₂ := fun h => hk ⟨fun _ => h, fun _ => hk1⟩
    have hB : ∀ a b, (bufClass S₁ S₂ a b).card = (bufClass S₁ S₂ a (!b)).card := by
      intro a b; have := bufClass_flip (k := k) (S₁ := S₁) (S₂ := S₂) a b
      rwa [if_pos hk1, if_neg hk2] at this
    obtain ⟨k', hk'⟩ := h₁
    have hk'1 : k' ∉ S₁ := mem_compl.mp hk'
    refine bufClass_equal ?_ hB a b
    intro a b
    have := bufClass_flip (k := k') (S₁ := S₁) (S₂ := S₂) a b
    rw [if_neg hk'1] at this
    by_cases hk'2 : k' ∈ S₂
    · rwa [if_pos hk'2] at this
    · rw [if_neg hk'2] at this; rw [this, ← hB]
  · have hk2 : k ∈ S₂ := by by_contra h; exact hk ⟨fun h' => absurd h' hk1, fun h' => absurd h' h⟩
    have hA : ∀ a b, (bufClass S₁ S₂ a b).card = (bufClass S₁ S₂ (!a) b).card := by
      intro a b; have := bufClass_flip (k := k) (S₁ := S₁) (S₂ := S₂) a b
      rwa [if_neg hk1, if_pos hk2] at this
    obtain ⟨k', hk'⟩ := h₂
    have hk'2 : k' ∉ S₂ := mem_compl.mp hk'
    refine bufClass_equal hA ?_ a b
    intro a b
    have := bufClass_flip (k := k') (S₁ := S₁) (S₂ := S₂) a b
    rw [if_neg hk'2] at this
    by_cases hk'1 : k' ∈ S₁
    · rwa [if_pos hk'1] at this
    · rw [if_neg hk'1] at this; rw [this, ← hA]

/-- One base: the class of a buffer parity is half the cube. -/
lemma bufClass_same {S : Finset (Fin n)} (h : Sᶜ.Nonempty) (a : Bool) :
    2 * (bufClass S S a a).card = 2 ^ n := by
  classical
  obtain ⟨k, hk⟩ := h
  have hk1 : k ∉ S := mem_compl.mp hk
  have h1 := bufClass_flip (k := k) (S₁ := S) (S₂ := S) a a
  rw [if_neg hk1] at h1
  have h0 : ∀ c, (bufClass S S c (!c)).card = 0 := by
    intro c; rw [card_eq_zero]; ext x
    simp only [bufClass, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    intro h1 h2; rw [h1] at h2; cases c <;> simp at h2
  have := sum_bufClass S S
  have h2 := h0 false; have h3 := h0 true
  simp only [Bool.not_false, Bool.not_true] at h1 h2 h3
  cases a <;> simp only [Bool.not_false, Bool.not_true] at h1 <;> omega

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Two slices on different heavy axes meet in `2^n / 16` labels**
(l. 202–208). -/
theorem card_slices {S₁ S₂ : Finset (Fin n)} {I₁ I₂ : Fin n} (hI : I₁ ≠ I₂)
    (h₁ : I₁ ∈ S₁ ∧ I₁ ∈ S₂) (h₂ : I₂ ∈ S₁ ∧ I₂ ∈ S₂) (hc₁ : S₁ᶜ.Nonempty) (hc₂ : S₂ᶜ.Nonempty)
    {q₁ q₂ : Bool} (hcons : S₁ = S₂ → q₁ = q₂) (e₁ e₂ : Bool) :
    2 ^ n ≤ 16 * (univ.filter fun x : Cube n => inPhase I₁ e₁ x ∧
      (IsEven (bufProj S₁ x) ↔ q₁ = true) ∧ inPhase I₂ e₂ x ∧
      (IsEven (bufProj S₂ x) ↔ q₂ = true)).card := by
  have hY : 2 ^ n ≤ 4 * (bufClass S₁ S₂ q₁ q₂).card := by
    by_cases hS : S₁ = S₂
    · have hq := hcons hS
      subst hS; subst hq
      have := bufClass_same hc₁ q₁; omega
    · have := bufClass_quarter hS hc₁ hc₂ q₁ q₂; omega
  set Y := bufClass S₁ S₂ q₁ q₂
  -- the four phase classes inside `Y` are equal
  let Z : Bool → Bool → Finset (Cube n) := fun c₁ c₂ =>
    Y.filter fun x => inPhase I₁ c₁ x ∧ inPhase I₂ c₂ x
  have hflip₂ : ∀ c₁ c₂, (Z c₁ c₂).card = (Z (!c₁) c₂).card := by
    intro c₁ c₂
    apply card_eq_of_flip I₂
    · intro x hx
      have hxY := (mem_filter.mp hx).1
      have hp1 := (mem_filter.mp hx).2.1
      have hp2 := (mem_filter.mp hx).2.2
      obtain ⟨hb1, hb2⟩ := (mem_filter.mp hxY).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [bufEven_flip_mem h₂.1]; exact hb1,
        by rw [bufEven_flip_mem h₂.2]; exact hb2⟩, ?_, inPhase_flip_self.mpr hp2⟩
      rw [inPhase_flip_other (Ne.symm hI)]
      unfold inPhase at hp1 ⊢; cases c₁ <;> simp_all
    · intro x hx
      have hxY := (mem_filter.mp hx).1
      have hp1 := (mem_filter.mp hx).2.1
      have hp2 := (mem_filter.mp hx).2.2
      obtain ⟨hb1, hb2⟩ := (mem_filter.mp hxY).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [bufEven_flip_mem h₂.1]; exact hb1,
        by rw [bufEven_flip_mem h₂.2]; exact hb2⟩, ?_, inPhase_flip_self.mpr hp2⟩
      rw [inPhase_flip_other (Ne.symm hI)]
      unfold inPhase at hp1 ⊢; cases c₁ <;> simp_all
  have hflip₁ : ∀ c₁ c₂, (Z c₁ c₂).card = (Z c₁ (!c₂)).card := by
    intro c₁ c₂
    apply card_eq_of_flip I₁
    · intro x hx
      have hxY := (mem_filter.mp hx).1
      have hp1 := (mem_filter.mp hx).2.1
      have hp2 := (mem_filter.mp hx).2.2
      obtain ⟨hb1, hb2⟩ := (mem_filter.mp hxY).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [bufEven_flip_mem h₁.1]; exact hb1,
        by rw [bufEven_flip_mem h₁.2]; exact hb2⟩, inPhase_flip_self.mpr hp1, ?_⟩
      rw [inPhase_flip_other hI]
      unfold inPhase at hp2 ⊢; cases c₂ <;> simp_all
    · intro x hx
      have hxY := (mem_filter.mp hx).1
      have hp1 := (mem_filter.mp hx).2.1
      have hp2 := (mem_filter.mp hx).2.2
      obtain ⟨hb1, hb2⟩ := (mem_filter.mp hxY).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [bufEven_flip_mem h₁.1]; exact hb1,
        by rw [bufEven_flip_mem h₁.2]; exact hb2⟩, inPhase_flip_self.mpr hp1, ?_⟩
      rw [inPhase_flip_other hI]
      unfold inPhase at hp2 ⊢; cases c₂ <;> simp_all
  have hsplit : Y.card = (Z e₁ e₂).card + (Z e₁ (!e₂)).card + (Z (!e₁) e₂).card +
      (Z (!e₁) (!e₂)).card := by
    have hu : Y = Z e₁ e₂ ∪ Z e₁ (!e₂) ∪ Z (!e₁) e₂ ∪ Z (!e₁) (!e₂) := by
      ext x; simp only [Z, mem_union, mem_filter, inPhase]
      cases e₁ <;> cases e₂ <;> by_cases h1 : outEven I₁ x <;> by_cases h2 : outEven I₂ x <;>
        simp [h1, h2]
    rw [hu, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
    all_goals
      try rw [disjoint_union_left]
      try rw [disjoint_union_left]
    all_goals
      try refine ⟨?_, ?_⟩
    all_goals
      try refine ⟨?_, ?_⟩
    all_goals
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨-, a1, a2⟩ := Finset.mem_filter.mp hx
      obtain ⟨-, b1, b2⟩ := Finset.mem_filter.mp hx'
      unfold inPhase at a1 a2 b1 b2
      revert a1 a2 b1 b2
      by_cases h1 : outEven I₁ x <;> by_cases h2 : outEven I₂ x <;> cases e₁ <;> cases e₂ <;>
        simp [h1, h2]
  have e1 := hflip₂ e₁ e₂; have e2 := hflip₁ e₁ e₂; have e3 := hflip₁ (!e₁) e₂
  have : (univ.filter fun x : Cube n => inPhase I₁ e₁ x ∧
      (IsEven (bufProj S₁ x) ↔ q₁ = true) ∧ inPhase I₂ e₂ x ∧
      (IsEven (bufProj S₂ x) ↔ q₂ = true)) = Z e₁ e₂ := by
    ext x; simp only [Z, Y, bufClass, mem_filter, mem_univ, true_and]; tauto
  rw [this]
  omega

section Unique

variable {H A : Finset (Cube n)} {P : SimpleGraph (SignedVert H A)} {r : ℕ} {s : ℤ}

lemma demand_pos_of_deficient {F : Finset (Cube d')} {D : SimpleGraph (Cube d')} {j : Fin d'}
    {β : Bool} {dem : ℤ} (hdef : (cB F D j β : ℤ) < bB F j β - aB F j β)
    (hdem : (bB F j β : ℤ) - aB F j β = dem) : 0 < dem := by
  have : (0 : ℤ) ≤ cB F D j β := Nat.cast_nonneg _
  omega

open Classical in
/-- **At most one physical phase is deficient across all admissible projections**
(l. 187–222). -/
theorem deficiency_unique (hyp : T7Hyp H A s r) (hP : IsPairing P)
    {E₁ E₂ : Finset (Cube n)} {Ev₁ Ev₂ : Finset (SignedVert H A)} {S₁ S₂ : Finset (Fin n)}
    {dir₁ dir₂ : Cube n → Fin n} {q₁ q₂ : Bool}
    (h₁ : PrepOK P E₁ Ev₁ r S₁ dir₁ q₁) (h₂ : PrepOK P E₂ Ev₂ r S₂ dir₂ q₂)
    (j₁ : Fin S₁.card) (β₁ : Bool)
    (hdef₁ : (cB (termRows H A S₁ dir₁) (blockedGraph P S₁ q₁ (termRows H A S₁ dir₁) fun _ _ => False)
      j₁ β₁ : ℤ) < bB (termRows H A S₁ dir₁) j₁ β₁ - aB (termRows H A S₁ dir₁) j₁ β₁)
    (j₂ : Fin S₂.card) (β₂ : Bool)
    (hdef₂ : (cB (termRows H A S₂ dir₂) (blockedGraph P S₂ q₂ (termRows H A S₂ dir₂) fun _ _ => False)
      j₂ β₂ : ℤ) < bB (termRows H A S₂ dir₂) j₂ β₂ - aB (termRows H A S₂ dir₂) j₂ β₂) :
    (baseEquiv S₁ j₁ : Fin n) = baseEquiv S₂ j₂ ∧ phaseOf β₁ q₁ = phaseOf β₂ q₂ := by
  have hh₁ := deficient_heavy hyp hP h₁ j₁ β₁ hdef₁
  have hh₂ := deficient_heavy hyp hP h₂ j₂ β₂ hdef₂
  have hd₁ := demand_pos_of_deficient hdef₁ (deficient_demand hyp h₁ j₁ β₁ hh₁)
  have hd₂ := demand_pos_of_deficient hdef₂ (deficient_demand hyp h₂ j₂ β₂ hh₂)
  have hs2 : (H.card : ℤ) - A.card = 2 * s := by
    have := s_eq hyp; have := hyp.hr; omega
  by_cases hI : (baseEquiv S₁ j₁ : Fin n) = (baseEquiv S₂ j₂ : Fin n)
  · refine ⟨hI, ?_⟩
    by_contra hne
    have he : phaseOf β₂ q₂ = !(phaseOf β₁ q₁) := by
      cases h : phaseOf β₁ q₁ <;> cases h' : phaseOf β₂ q₂ <;> simp_all
    have := demand_add H A hs2 (baseEquiv S₁ j₁ : Fin n) (phaseOf β₁ q₁)
    rw [← he] at this
    rw [← hI] at hd₂
    omega
  · exfalso
    have hc₁ : S₁ᶜ.Nonempty := by
      rw [← card_pos]; have := h₁.card_hi; have := hyp.hn
      have h := card_compl S₁; simp only [Fintype.card_fin, Bstar] at *; omega
    have hc₂ : S₂ᶜ.Nonempty := by
      rw [← card_pos]; have := h₂.card_hi; have := hyp.hn
      have h := card_compl S₂; simp only [Fintype.card_fin, Bstar] at *; omega
    have hcons : S₁ = S₂ → q₁ = q₂ := by
      intro hS
      obtain ⟨x, hx⟩ : (H ∪ A).Nonempty := by
        rw [← card_pos]; have := hyp.hr; have := hyp.r1
        have := card_union_of_disjoint hyp.disj; omega
      have hx' : x ∈ H ∪ A ∪ E₁ ∪ centersOf H dir₁ := mem_union_left _ (mem_union_left _ hx)
      have hx'' : x ∈ H ∪ A ∪ E₂ ∪ centersOf H dir₂ := mem_union_left _ (mem_union_left _ hx)
      have p1 := h₁.par x hx'; have p2 := h₂.par x hx''
      subst hS
      cases q₁ <;> cases q₂ <;> simp_all
    have hZ := card_slices hI ⟨h₁.heavy _ hh₁, h₂.heavy _ hh₁⟩ ⟨h₁.heavy _ hh₂, h₂.heavy _ hh₂⟩
      hc₁ hc₂ hcons (phaseOf β₁ q₁) (phaseOf β₂ q₂)
    have hE₁ := deficient_exceptions hyp h₁ j₁ β₁ hdef₁
    have hE₂ := deficient_exceptions hyp h₂ j₂ β₂ hdef₂
    have hsub : (univ.filter fun x : Cube n => inPhase (baseEquiv S₁ j₁ : Fin n) (phaseOf β₁ q₁) x ∧
        (IsEven (bufProj S₁ x) ↔ q₁ = true) ∧ inPhase (baseEquiv S₂ j₂ : Fin n) (phaseOf β₂ q₂) x ∧
        (IsEven (bufProj S₂ x) ↔ q₂ = true)) ⊆
        (univ.filter fun x : Cube n => inPhase (baseEquiv S₁ j₁ : Fin n) (phaseOf β₁ q₁) x ∧
          (IsEven (bufProj S₁ x) ↔ q₁ = true) ∧ ¬ origAdj P x (flip (baseEquiv S₁ j₁ : Fin n) x)) ∪
        (univ.filter fun x : Cube n => inPhase (baseEquiv S₂ j₂ : Fin n) (phaseOf β₂ q₂) x ∧
          (IsEven (bufProj S₂ x) ↔ q₂ = true) ∧ ¬ origAdj P x (flip (baseEquiv S₂ j₂ : Fin n) x)) := by
      intro x hx
      obtain ⟨a1, a2, a3, a4⟩ := (mem_filter.mp hx).2
      by_cases o1 : origAdj P x (flip (baseEquiv S₁ j₁ : Fin n) x)
      · by_cases o2 : origAdj P x (flip (baseEquiv S₂ j₂ : Fin n) x)
        · exact absurd (flip_eq_flip_iff.mp (origAdj_unique hP o1 o2)) hI
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a3, a4, o2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, a1, a2, o1⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega

end Unique

end X1362
