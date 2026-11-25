import X1362.ClockOpen

/-!
# Phases and orientations of the open paths

`clock-opening.md` l. 31–40 and l. 89–96. Each pair `{v, y}` of the pairing
`P` (an open path) has a representative `rep v = rep y ∈ {v, y}`. A random
variable `ω (rep v) ∈ Z/L × Bool` gives the path its phase and orientation:
`exitF ω v` says whether `v` is the exit end. A host edge `{a, b}` is
*eligible* if it joins the exit of one path to the entry of a different path
whose phase is one later.

`card_exits_ge`: if every edge of a matching `S` is eligible, every closed
component of `P ∪ S` has at least `L` exits. (Following the component from
an exit, the next exit has phase one higher.)
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The representative of the pair of `v`. -/
noncomputable def rep (P : SimpleGraph V) (v : V) : V :=
  if h : ∃ y, P.Adj v y ∧ (Fintype.equivFin V y : ℕ) < Fintype.equivFin V v then h.choose else v

lemma rep_pair {P : SimpleGraph V} (hP : IsMatchingGraph P) {v y : V} (hvy : P.Adj v y) :
    (rep P v = y ∧ rep P y = y) ∨ (rep P v = v ∧ rep P y = v) := by
  classical
  have hne : (Fintype.equivFin V y : ℕ) ≠ Fintype.equivFin V v := by
    intro h; exact hvy.ne ((Fintype.equivFin V).injective (Fin.ext h)).symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · left
    have h1 : ∃ z, P.Adj v z ∧ (Fintype.equivFin V z : ℕ) < Fintype.equivFin V v := ⟨y, hvy, hlt⟩
    constructor
    · unfold rep; rw [dif_pos h1]; exact hP _ _ _ h1.choose_spec.1 hvy
    · unfold rep
      rw [dif_neg]
      rintro ⟨z, hz, hzl⟩
      have := hP _ _ _ hz hvy.symm; subst this; omega
  · right
    have h1 : ∃ z, P.Adj y z ∧ (Fintype.equivFin V z : ℕ) < Fintype.equivFin V y := ⟨v, hvy.symm, hlt⟩
    constructor
    · unfold rep
      rw [dif_neg]
      rintro ⟨z, hz, hzl⟩
      have := hP _ _ _ hz hvy; subst this; omega
    · unfold rep; rw [dif_pos h1]; exact hP _ _ _ h1.choose_spec.1 hvy.symm

variable {L : ℕ}

/-- Whether `v` is the exit end of its path. -/
noncomputable def exitF (P : SimpleGraph V) (ω : V → Fin L × Bool) (v : V) : Bool :=
  xor (decide (rep P v = v)) (ω (rep P v)).2

/-- The phase of the path of `v`. -/
noncomputable def phase (P : SimpleGraph V) (ω : V → Fin L × Bool) (v : V) : Fin L := (ω (rep P v)).1

lemma rep_eq_of_adj {P : SimpleGraph V} (hP : IsMatchingGraph P) {v y : V} (hvy : P.Adj v y) :
    rep P y = rep P v := by
  rcases rep_pair hP hvy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]

lemma phase_mate {P : SimpleGraph V} (hP : IsMatchingGraph P) (ω : V → Fin L × Bool) {v y : V}
    (hvy : P.Adj v y) : phase P ω y = phase P ω v := by
  unfold phase; rw [rep_eq_of_adj hP hvy]

lemma exitF_mate {P : SimpleGraph V} (hP : IsMatchingGraph P) (ω : V → Fin L × Bool) {v y : V}
    (hvy : P.Adj v y) : exitF P ω y = !exitF P ω v := by
  unfold exitF
  rw [rep_eq_of_adj hP hvy]
  have hne := hvy.ne
  rcases rep_pair hP hvy with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]; simp [Ne.symm hne]
  · rw [h1]; simp [hne]

/-- Eligibility of the host edge `{a, b}`. -/
def Elig [NeZero L] (P : SimpleGraph V) (ω : V → Fin L × Bool) (a b : V) : Prop :=
  rep P a ≠ rep P b ∧
    ((exitF P ω a = true ∧ exitF P ω b = false ∧ phase P ω b = phase P ω a + 1) ∨
     (exitF P ω a = false ∧ exitF P ω b = true ∧ phase P ω a = phase P ω b + 1))

lemma Elig.symm [NeZero L] {P : SimpleGraph V} {ω : V → Fin L × Bool} {a b : V} (h : Elig P ω a b) :
    Elig P ω b a := by
  obtain ⟨hne, h1 | h1⟩ := h
  · exact ⟨hne.symm, Or.inr ⟨h1.2.1, h1.1, h1.2.2⟩⟩
  · exact ⟨hne.symm, Or.inl ⟨h1.2.1, h1.1, h1.2.2⟩⟩

open Classical Fin.NatCast in
/-- **Closed components are long.** -/
theorem card_exits_ge [NeZero L] {W : Finset V} {P S : SimpleGraph V} (hP : IsPairingOn W P)
    (hSW : ∀ x y, S.Adj x y → x ∈ W) (ω : V → Fin L × Bool)
    (hel : ∀ a b, S.Adj a b → Elig P ω a b) {v : V} (hv : v ∈ W) (hcl : ClosedV P S v) :
    L ≤ (univ.filter fun a => (P ⊔ S).Reachable v a ∧ exitF P ω a = true).card := by
  classical
  have hPm := hP.isMatchingGraph
  choose! pm hpm using fun x (hx : x ∈ W) => hP.exists hx
  have hRW : ∀ a, (P ⊔ S).Reachable v a → a ∈ W := fun a h => reach_mem_of_pairing hP hSW hv h
  choose! sm hsm using fun a (h : (P ⊔ S).Reachable v a) => hcl a h
  set g : V → V := fun a => pm (sm a)
  have hstep : ∀ a, (P ⊔ S).Reachable v a → exitF P ω a = true →
      (P ⊔ S).Reachable v (g a) ∧ exitF P ω (g a) = true ∧ phase P ω (g a) = phase P ω a + 1 := by
    intro a ha hex
    have h1 := hsm a ha
    have hb : (P ⊔ S).Reachable v (sm a) := ha.trans (Adj.reachable (Or.inr h1))
    have hbW := hRW _ hb
    have h2 := hpm _ hbW
    obtain ⟨-, h3 | h3⟩ := hel _ _ h1
    · refine ⟨hb.trans (Adj.reachable (Or.inl h2)), ?_, ?_⟩
      · rw [exitF_mate hPm ω h2, h3.2.1]; rfl
      · rw [phase_mate hPm ω h2, h3.2.2]
    · rw [hex] at h3; exact absurd h3.1 (by simp)
  -- an exit in the component
  obtain ⟨a, ha, hex⟩ : ∃ a, (P ⊔ S).Reachable v a ∧ exitF P ω a = true := by
    by_cases h : exitF P ω v = true
    · exact ⟨v, Reachable.refl _, h⟩
    · refine ⟨pm v, Adj.reachable (Or.inl (hpm v hv)), ?_⟩
      rw [exitF_mate hPm ω (hpm v hv)]; simpa using h
  have hit : ∀ j : ℕ, (P ⊔ S).Reachable v (g^[j] a) ∧ exitF P ω (g^[j] a) = true ∧
      phase P ω (g^[j] a) = phase P ω a + (j : Fin L) := by
    intro j
    induction j with
    | zero => simp [ha, hex]
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hstep _ ih.1 ih.2.1
      rw [Function.iterate_succ_apply']
      refine ⟨h1, h2, ?_⟩
      rw [h3, ih.2.2, Nat.cast_succ, add_assoc]
  have hinj : Set.InjOn (fun j : Fin L => g^[j] a) (univ : Finset (Fin L)) := by
    intro i _ j _ hij
    have e1 := (hit i.val).2.2
    have e2 := (hit j.val).2.2
    simp only at hij
    rw [hij] at e1
    have := e1.symm.trans e2
    have h' : ((i : ℕ) : Fin L) = ((j : ℕ) : Fin L) := add_left_cancel this
    have h'' := congrArg Fin.val h'
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h''
    exact Fin.ext h''
  have := card_le_card_of_injOn (s := (univ : Finset (Fin L)))
    (t := univ.filter fun a => (P ⊔ S).Reachable v a ∧ exitF P ω a = true)
    (fun j : Fin L => g^[j] a) (fun j _ => by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(hit j.val).1, (hit j.val).2.1⟩) hinj
  rwa [card_univ, Fintype.card_fin] at this

end X1362
