import X1362.PacketRealize
import X1362.MarkedAxis
import X1362.GuardSelect

/-!
# Designating the guards of a row

`guarded-pure-deletions.md` l. 100–108. A row's inner direction is *marked*
when `P` contains more than half the rungs of one of its half-layers
(`markAxis`). There is at most one such direction (`marked_unique`). Every
half-layer of an unmarked direction has at least `2^{m-3}` rungs missing
from `P`. In every phase of every unmarked direction, designate `G`
missing rungs on live labels, with endpoints disjoint across the whole row
(`greedy_select`).
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- The marked axis of a row pairing. -/
noncomputable def markAxis (Px : SimpleGraph (Cube m)) : Option (Fin m) := by
  classical exact if h : ∃ j e, 2 ^ m < 8 * (halfCnt Px j e).card then some h.choose else none

lemma unmarked_light {Px : SimpleGraph (Cube m)} (hPx : IsMatchingGraph Px) (hm : 2 ≤ m) {j : Fin m}
    (hj : markAxis Px ≠ some j) (e : Bool) : 8 * (halfCnt Px j e).card ≤ 2 ^ m := by
  classical
  by_contra h
  push Not at h
  unfold markAxis at hj
  split_ifs at hj with hex
  · obtain ⟨e₀, he₀⟩ := hex.choose_spec
    have hne : hex.choose ≠ j := fun h' => hj (by rw [h'])
    exact marked_unique hPx hm hne e₀ e he₀ h
  · exact hex ⟨j, e, h⟩

lemma card_halfLayer_phase (hm : 2 ≤ m) (j : Fin m) (e : Bool) :
    4 * (univ.filter fun w : Cube m => w j = false ∧ inPhase j e w).card = 2 ^ m := by
  classical
  rw [← card_halfLayer hm j e]
  congr 2; ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by unfold inPhase at h2; rwa [outEven_of_false h1] at h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by unfold inPhase; rwa [outEven_of_false h1]⟩

open Classical in
/-- Guard candidates of the phase `(j, e)`, named by direction and low end. -/
noncomputable def guardCand (A : Finset (Cube m)) (Px : SimpleGraph (Cube m)) (k : Fin m × Bool) :
    Finset (Fin m × Cube m) :=
  (univ.filter fun w : Cube m => w k.1 = false ∧ inPhase k.1 k.2 w ∧ w ∉ A ∧ flip k.1 w ∉ A ∧
    ¬ Px.Adj w (flip k.1 w)).image fun w => (k.1, w)

/-- The two ends of a named rung. -/
def rungEnds (p : Fin m × Cube m) : Finset (Cube m) := {p.2, flip p.1 p.2}

lemma mem_guardCand {A : Finset (Cube m)} {Px : SimpleGraph (Cube m)} {k : Fin m × Bool}
    {p : Fin m × Cube m} :
    p ∈ guardCand A Px k ↔ p.1 = k.1 ∧ p.2 k.1 = false ∧ inPhase k.1 k.2 p.2 ∧ p.2 ∉ A ∧
      flip k.1 p.2 ∉ A ∧ ¬ Px.Adj p.2 (flip k.1 p.2) := by
  classical
  unfold guardCand
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨rfl, hw⟩
  · rintro ⟨h1, hw⟩; exact ⟨p.2, hw, by rw [← h1]⟩

lemma card_guardCand (hm : 3 ≤ m) {A : Finset (Cube m)} {Px : SimpleGraph (Cube m)}
    (hPx : IsMatchingGraph Px) {k : Fin m × Bool} (hk : markAxis Px ≠ some k.1) :
    2 ^ (m - 3) ≤ (guardCand A Px k).card + 2 * A.card := by
  classical
  set Hl := univ.filter fun w : Cube m => w k.1 = false ∧ inPhase k.1 k.2 w
  have hHl : 4 * Hl.card = 2 ^ m := card_halfLayer_phase (by omega) k.1 k.2
  have hlight := unmarked_light hPx (by omega) hk k.2
  have h8 : (2 : ℕ) ^ m = 8 * 2 ^ (m - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have hsub : Hl ⊆ (guardCand A Px k).image Prod.snd ∪ (halfCnt Px k.1 k.2 ∪ (A ∪ A.image (flip k.1))) := by
    intro w hw
    obtain ⟨h1, h2⟩ := (mem_filter.mp hw).2
    by_cases hA : w ∈ A
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ hA))
    by_cases hfA : flip k.1 w ∈ A
    · exact mem_union_right _ (mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨_, hfA, flip_flip _ _⟩)))
    by_cases hP : Px.Adj w (flip k.1 w)
    · refine mem_union_right _ (mem_union_left _ ?_)
      unfold halfCnt; exact mem_filter.mpr ⟨mem_univ _, h1, h2, hP⟩
    · exact mem_union_left _ (mem_image.mpr ⟨(k.1, w), mem_guardCand.mpr ⟨rfl, h1, h2, hA, hfA, hP⟩, rfl⟩)
  have := card_le_card hsub
  have u1 := card_union_le ((guardCand A Px k).image Prod.snd) (halfCnt Px k.1 k.2 ∪ (A ∪ A.image (flip k.1)))
  have u2 := card_union_le (halfCnt Px k.1 k.2) (A ∪ A.image (flip k.1))
  have u3 := card_union_le A (A.image (flip k.1))
  have i1 := card_image_le (s := guardCand A Px k) (f := Prod.snd)
  have i2 := card_image_le (s := A) (f := flip k.1)
  omega

open Classical in
/-- **Guards of a row** (l. 100–108). -/
theorem row_guards (hm : 3 ≤ m) (x : Cube d) (A : Finset (Cube m)) (P : SimpleGraph (Cube d × Cube m))
    (hP : IsMatchingGraph P) (G : ℕ) (hroom : 4 * m * G + G + 2 * A.card ≤ 2 ^ (m - 3)) :
    ∃ H : Fin m → Bool → Finset (Sym2 (Cube d × Cube m)),
      (∀ j e, markAxis (P.comap (rowEmb x)) ≠ some j →
        RowGuards x A j e (H j e) ∧ G ≤ ((H j e).filter fun g => g ∉ P.edgeSet).card) ∧
      (∀ j e j' e', markAxis (P.comap (rowEmb x)) ≠ some j → markAxis (P.comap (rowEmb x)) ≠ some j' →
        ∀ g₁ ∈ H j e, ∀ g₂ ∈ H j' e', ((j, e) ≠ (j', e') ∨ g₁ ≠ g₂) → ∀ v ∈ g₁, v ∉ g₂) ∧
      (∀ j e, (H j e).card ≤ G) ∧
      (∀ j e, ∀ g ∈ H j e, ∀ v ∈ g, v.1 = x) := by
  classical
  set Px := P.comap (rowEmb x)
  have hPx : IsMatchingGraph Px := fun a b c h1 h2 => (rowEmb x).injective (hP _ _ _ h1 h2)
  set Ks := (univ : Finset (Fin m × Bool)).filter fun k => markAxis Px ≠ some k.1
  have hKs : Ks.card ≤ 2 * m := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  have hends : ∀ p : Fin m × Cube m, (rungEnds p).card ≤ 2 := fun p => card_le_two
  have hclass : ∀ k v, ((guardCand A Px k).filter fun p => v ∈ rungEnds p).card ≤ 1 := by
    intro k v
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    obtain ⟨ep, fp, -⟩ := mem_guardCand.mp hp1
    obtain ⟨eq, fq, -⟩ := mem_guardCand.mp hq1
    apply Prod.ext (ep.trans eq.symm)
    simp only [rungEnds, mem_insert, mem_singleton] at hp2 hq2
    rw [ep] at hp2; rw [eq] at hq2
    rcases hp2 with h | h <;> rcases hq2 with h' | h'
    · exact h.symm.trans h'
    · exfalso; have := congrFun (h.symm.trans h') k.1
      rw [flip_apply_self, fp, fq] at this; simp at this
    · exfalso; have := congrFun (h.symm.trans h') k.1
      rw [flip_apply_self, fp, fq] at this; simp at this
    · exact flip_injective _ (h.symm.trans h')
  obtain ⟨sel, hsel, hsdisj⟩ := greedy_select (guardCand A Px) rungEnds hends hclass G Ks ∅ (by
    intro k hk
    have hk' : markAxis Px ≠ some k.1 := (mem_filter.mp hk).2
    have := card_guardCand hm (A := A) hPx hk'
    have : 2 * G * Ks.card ≤ 4 * m * G := by nlinarith
    simp only [card_empty, zero_add]; omega)
  let toG : Fin m × Cube m → Sym2 (Cube d × Cube m) := fun p => s((x, p.2), (x, flip p.1 p.2))
  have hmemG : ∀ p v, v ∈ toG p → v.1 = x ∧ v.2 ∈ rungEnds p := by
    intro p v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨rfl, by simp [rungEnds]⟩
    · exact ⟨rfl, by simp [rungEnds]⟩
  have hinjG : ∀ k ∈ Ks, Set.InjOn toG (sel k : Set _) := by
    intro k hk p hp q hq h
    have hp' := mem_guardCand.mp ((hsel k hk).1 hp)
    have hq' := mem_guardCand.mp ((hsel k hk).1 hq)
    have hpq : p.1 = q.1 := hp'.1.trans hq'.1.symm
    apply Prod.ext hpq
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact (Prod.ext_iff.mp h1).2
    · exfalso
      have e : p.2 = flip q.1 q.2 := (Prod.ext_iff.mp h1).2
      have hpj : p.2 k.1 = false := hp'.2.1
      have hqj : q.2 k.1 = false := hq'.2.1
      have := congrFun e k.1
      rw [hq'.1, flip_apply_self, hqj, hpj] at this
      simp at this
  refine ⟨fun j e => if markAxis Px ≠ some j then (sel (j, e)).image toG else ∅, ?_, ?_, ?_, ?_⟩
  · intro j e hj
    have hk : (j, e) ∈ Ks := mem_filter.mpr ⟨mem_univ _, hj⟩
    simp only [if_pos hj]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro g₁ h₁ g₂ h₂ hne v hv1 hv2
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h₁
      obtain ⟨q, hq, rfl⟩ := mem_image.mp h₂
      have hpq : p ≠ q := fun h => hne (h ▸ rfl)
      have := hsdisj _ hk _ hk p hp q hq hpq
      obtain ⟨-, a1⟩ := hmemG p v hv1
      obtain ⟨-, a2⟩ := hmemG q v hv2
      exact Finset.disjoint_left.mp this a1 a2
    · intro g hg
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hg
      obtain ⟨e1, -, e3, e4, e5, -⟩ := mem_guardCand.mp ((hsel _ hk).1 hp)
      simp only at e1
      refine ⟨p.2, e3, e4, e5, ?_⟩
      simp only [toG, e1]
    · have hmiss : ((sel (j, e)).image toG).filter (fun g => g ∉ P.edgeSet) = (sel (j, e)).image toG := by
        apply filter_true_of_mem
        intro g hg
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hg
        obtain ⟨e1, -, -, -, -, e6⟩ := mem_guardCand.mp ((hsel _ hk).1 hp)
        simp only at e1
        show ¬ P.Adj (x, p.2) (x, flip p.1 p.2)
        rw [e1]; exact e6
      rw [hmiss, card_image_of_injOn (hinjG _ hk), (hsel _ hk).2.1]
  · intro j e j' e' hj hj' g₁ h₁ g₂ h₂ hne v hv1 hv2
    have hk : (j, e) ∈ Ks := mem_filter.mpr ⟨mem_univ _, hj⟩
    have hk' : (j', e') ∈ Ks := mem_filter.mpr ⟨mem_univ _, hj'⟩
    simp only [if_pos hj, if_pos hj'] at h₁ h₂
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h₁
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h₂
    have hpq : p ≠ q := by
      rintro rfl
      rcases hne with hne | hne
      · apply hne
        obtain ⟨e1, -, e3, -⟩ := mem_guardCand.mp ((hsel _ hk).1 hp)
        obtain ⟨e1', -, e3', -⟩ := mem_guardCand.mp ((hsel _ hk').1 hq)
        simp only at e1 e1' e3 e3'
        have hjj : j = j' := e1.symm.trans e1'
        subst hjj
        have : e = e' := by
          unfold inPhase at e3 e3'
          cases e <;> cases e' <;> simp_all
        rw [this]
      · exact hne rfl
    have := hsdisj _ hk _ hk' p hp q hq hpq
    obtain ⟨-, a1⟩ := hmemG p v hv1
    obtain ⟨-, a2⟩ := hmemG q v hv2
    exact Finset.disjoint_left.mp this a1 a2
  · intro j e
    by_cases hj : markAxis Px ≠ some j
    · have hk : (j, e) ∈ Ks := mem_filter.mpr ⟨mem_univ _, hj⟩
      simp only [if_pos hj]
      exact card_image_le.trans (hsel _ hk).2.1.le
    · simp only [if_neg hj, card_empty, Nat.zero_le]
  · intro j e g hg v hv
    by_cases hj : markAxis Px ≠ some j
    · simp only [if_pos hj] at hg
      obtain ⟨p, -, rfl⟩ := mem_image.mp hg
      exact (hmemG p v hv).1
    · simp only [if_neg hj] at hg; simp at hg

end X1362
