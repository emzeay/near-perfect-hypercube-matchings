import X1362.ForestSuppress

/-!
# Opening the closed components (pairing level)

`clock-opening.md` l. 121–135. Let `S` be a host matching on the ends `W`,
disjoint from the pairing `P`. A component of `P ∪ S` is *closed* if every
vertex in it is matched by `S`. Choose cut edges `C ≤ S`, lying in closed
components, at least one in each closed component. Attach every end of a
cut edge to an `S`-unmatched end (`Att`), with at most one attached end in
each open component. Then `J = (S \ C) ∪ Att` satisfies the suppression
hypothesis `ends`: every vertex reaches a `J`-unmatched end.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A set with a fixed-point-free involution has even size. -/
lemma even_card_of_invol (f : V → V) :
    ∀ Z : Finset V, (∀ x ∈ Z, f x ∈ Z ∧ f x ≠ x ∧ f (f x) = x) → Even Z.card := by
  intro Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
  intro hZ
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  obtain ⟨hfx, hne, hff⟩ := hZ x hx
  set Z' := (Z.erase x).erase (f x)
  have hZ' : Z' ⊂ Z := by
    refine (erase_subset _ _).trans_ssubset (erase_ssubset hx)
  have hcard : Z.card = Z'.card + 2 := by
    have h1 : f x ∈ Z.erase x := mem_erase.mpr ⟨hne, hfx⟩
    rw [card_erase_of_mem h1, card_erase_of_mem hx]
    have : 2 ≤ Z.card := by
      have := card_le_card (show ({x, f x} : Finset V) ⊆ Z by
        intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption)
      rw [card_pair hne.symm] at this; exact this
    omega
  have hev := ih Z' hZ' (by
    intro y hy
    obtain ⟨hy1, hy2⟩ := mem_erase.mp hy
    obtain ⟨hy3, hy4⟩ := mem_erase.mp hy2
    obtain ⟨hfy, hney, hffy⟩ := hZ y hy4
    refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hfy⟩⟩, hney, hffy⟩
    · intro h; apply hy3; rw [← hffy, h, hff]
    · intro h; apply hy1; rw [← hffy, h])
  rw [hcard]; exact hev.add even_two

omit [Fintype V] [DecidableEq V] in
lemma reach_transfer_aux {G H : SimpleGraph V} {v : V}
    (hR : ∀ x y, G.Reachable v x → G.Adj x y → H.Adj x y) :
    ∀ {x u : V} (_q : G.Walk x u), G.Reachable v x → H.Reachable x u
  | _, _, .nil => fun _ => Reachable.refl _
  | _, _, .cons hadj q => fun hx =>
    (Adj.reachable (hR _ _ hx hadj)).trans (reach_transfer_aux hR q (hx.trans hadj.reachable))

omit [Fintype V] [DecidableEq V] in
/-- Transfer of reachability when every edge met from `v` is an `H`-edge. -/
lemma reach_transfer {G H : SimpleGraph V} {v u : V}
    (hR : ∀ x y, G.Reachable v x → G.Adj x y → H.Adj x y) (h : G.Reachable v u) : H.Reachable v u := by
  obtain ⟨q⟩ := h
  exact reach_transfer_aux hR q (Reachable.refl _)

omit [Fintype V] [DecidableEq V] in
lemma reach_first_cut_aux {G C : SimpleGraph V} {v : V} :
    ∀ {x a : V} (_q : G.Walk x a), (∃ b, C.Adj a b) → (G \ C).Reachable v x →
      ∃ x, (∃ b, C.Adj x b) ∧ (G \ C).Reachable v x
  | _, _, .nil => fun ha hx => ⟨_, ha, hx⟩
  | x, _, .cons (v := y) hadj q => fun ha hx => by
    by_cases hc : C.Adj x y
    · exact ⟨x, ⟨y, hc⟩, hx⟩
    · exact reach_first_cut_aux q ha (hx.trans (Adj.reachable ⟨hadj, hc⟩))

omit [Fintype V] [DecidableEq V] in
/-- The first deleted edge on a walk. -/
lemma reach_first_cut {G C : SimpleGraph V} {v a : V} (ha : ∃ b, C.Adj a b) (h : G.Reachable v a) :
    ∃ x, (∃ b, C.Adj x b) ∧ (G \ C).Reachable v x := by
  obtain ⟨q⟩ := h
  exact reach_first_cut_aux q ha (Reachable.refl _)

/-- `v`'s component is closed: every vertex reachable in `P ⊔ S` is `S`-matched. -/
def ClosedV (P S : SimpleGraph V) (v : V) : Prop := ∀ w, (P ⊔ S).Reachable v w → ∃ y, S.Adj w y

/-- Opening data. -/
structure OpenData (W : Finset V) (P S C Att : SimpleGraph V) : Prop where
  pairing : IsPairingOn W P
  smatch : IsMatchingGraph S
  sW : ∀ x y, S.Adj x y → x ∈ W
  cle : C ≤ S
  cclosed : ∀ a b, C.Adj a b → ClosedV P S a
  ccover : ∀ v ∈ W, ClosedV P S v → ∃ a, (∃ b, C.Adj a b) ∧ (P ⊔ S).Reachable v a
  att : ∀ a, (∃ b, C.Adj a b) → ∃ r, Att.Adj a r
  attW : ∀ a r, Att.Adj a r → (∃ b, C.Adj a b) → r ∈ W ∧ ¬ ∃ y, S.Adj r y
  attOne : ∀ r r', (∃ y, Att.Adj r y) → (∃ y, Att.Adj r' y) → (¬ ∃ y, S.Adj r y) →
    (¬ ∃ y, S.Adj r' y) → (P ⊔ S).Reachable r r' → r = r'

namespace OpenData

variable {W : Finset V} {P S C Att : SimpleGraph V} (h : OpenData W P S C Att)
include h

omit h in
lemma closed_of_reach {x v : V} (hx : ClosedV P S x) (hxv : (P ⊔ S).Reachable x v) : ClosedV P S v :=
  fun w hw => hx w (hxv.trans hw)

/-- Open components contain a `J`-unmatched end reachable avoiding cut edges. -/
lemma open_end {v : V} (hv : v ∈ W) (hno : ¬ ClosedV P S v) :
    ∃ u ∈ unmatchedBy ((S \ C) ⊔ Att) W, (P ⊔ ((S \ C) ⊔ Att)).Reachable v u := by
  classical
  have hP := h.pairing
  set Z := univ.filter fun w => (P ⊔ S).Reachable v w
  have hZW : ∀ w ∈ Z, w ∈ W := fun w hw => reach_mem_of_pairing hP h.sW hv (mem_filter.mp hw).2
  choose! pm hpm using fun x (hx : x ∈ W) => hP.exists hx
  choose! sm hsm using fun x (hx : ∃ y, S.Adj x y) => hx
  have hZev : Even Z.card := by
    apply even_card_of_invol pm
    intro x hx
    have hxW := hZW x hx
    refine ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans (Adj.reachable (Or.inl (hpm x hxW)))⟩,
      (hpm x hxW).ne.symm, ?_⟩
    exact hP.eq (hpm _ (hP.mem_right (hpm x hxW))) (hpm x hxW).symm
  set Zm := Z.filter fun w => ∃ y, S.Adj w y
  have hZmev : Even Zm.card := by
    apply even_card_of_invol sm
    intro x hx
    obtain ⟨hxZ, hxS⟩ := mem_filter.mp hx
    have h1 := hsm x hxS
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hxZ).2.trans (Adj.reachable (Or.inr h1))⟩, ⟨x, h1.symm⟩⟩, h1.ne.symm, ?_⟩
    exact h.smatch _ _ _ (hsm _ ⟨x, h1.symm⟩) h1.symm
  set Zu := Z.filter fun w => ¬ ∃ y, S.Adj w y
  have hsplit := card_filter_add_card_filter_not (s := Z) (fun w => ∃ y, S.Adj w y)
  have hZuev : Even Zu.card := by
    have : Zu.card = Z.card - Zm.card := by
      have e : Zm.card + Zu.card = Z.card := hsplit
      omega
    rw [this]; exact Nat.even_sub (card_filter_le _ _) |>.mpr (iff_of_true hZev hZmev)
  -- an `S`-unmatched vertex of the component
  have hne : Zu.Nonempty := by
    simp only [ClosedV, not_forall] at hno
    obtain ⟨w, hw, hwS⟩ := hno
    exact ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw⟩, hwS⟩⟩
  -- one which is not attached
  have hfree : ∃ u ∈ Zu, ¬ ∃ y, Att.Adj u y := by
    by_contra hc
    push Not at hc
    obtain ⟨w, hw⟩ := hne
    have h2 : 2 ≤ Zu.card := by
      obtain ⟨k, hk⟩ := hZuev
      have := Finset.card_pos.mpr ⟨w, hw⟩
      omega
    obtain ⟨w', hw', hww'⟩ := exists_mem_ne h2 w
    obtain ⟨hwZ, hwS⟩ := mem_filter.mp hw
    obtain ⟨hw'Z, hw'S⟩ := mem_filter.mp hw'
    exact hww' (h.attOne w' w (hc w' hw') (hc w hw) hw'S hwS
      (((mem_filter.mp hw'Z).2.symm).trans (mem_filter.mp hwZ).2))
  obtain ⟨u, hu, huA⟩ := hfree
  obtain ⟨huZ, huS⟩ := mem_filter.mp hu
  refine ⟨u, mem_unmatchedBy.mpr ⟨hZW u huZ, ?_⟩, ?_⟩
  · rintro ⟨y, (⟨hy, -⟩ | hy)⟩
    · exact huS ⟨y, hy⟩
    · exact huA ⟨y, hy⟩
  · apply reach_transfer _ (mem_filter.mp huZ).2
    intro x y hx hxy
    rcases hxy with hxy | hxy
    · exact Or.inl hxy
    · refine Or.inr (Or.inl ⟨hxy, fun hc => hno ?_⟩)
      exact closed_of_reach (h.cclosed x y hc) hx.symm

/-- **Every end reaches a `J`-unmatched end.** -/
theorem ends : ∀ v ∈ W, ∃ u ∈ unmatchedBy ((S \ C) ⊔ Att) W, (P ⊔ ((S \ C) ⊔ Att)).Reachable v u := by
  intro v hv
  by_cases hcl : ClosedV P S v
  · obtain ⟨a, ha, hva⟩ := h.ccover v hv hcl
    obtain ⟨x, hx, hvx⟩ := reach_first_cut ha hva
    obtain ⟨r, hr⟩ := h.att x hx
    obtain ⟨hrW, hrS⟩ := h.attW x r hr hx
    have hrno : ¬ ClosedV P S r := fun hc => hrS (hc r (Reachable.refl _))
    obtain ⟨u, hu, hru⟩ := h.open_end hrW hrno
    refine ⟨u, hu, ?_⟩
    have h1 : (P ⊔ ((S \ C) ⊔ Att)).Reachable v x := by
      apply hvx.mono
      intro a b hab
      rcases hab with ⟨hab | hab, hc⟩
      · exact Or.inl hab
      · exact Or.inr (Or.inl ⟨hab, hc⟩)
    exact h1.trans ((Adj.reachable (Or.inr (Or.inr hr))).trans hru)
  · exact h.open_end hv hcl

end OpenData

end X1362
