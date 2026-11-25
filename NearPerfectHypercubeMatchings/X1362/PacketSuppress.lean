import X1362.MomentBalance

/-!
# Suppressing placed packets

`packet-transport.md` l. 214–216 ("the selected rungs can be suppressed as in
the row-routing section"). With good supports, the positions of a packet
carry distinct labels. The rungs of all placed packets then form a host
matching, and no pair of `P` joins two of its ends. So suppression applies.
-/

namespace X1362

open SimpleGraph Finset

variable {m : ℕ}

/-- **Distinct positions carry distinct labels** under good supports. -/
lemma labelOf_injOn_positions {f : Fin m → Fin 5}
    (hgood : ∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s) (z : Cube m)
    (neg : Bool) : Set.InjOn (fun J => labelOf z J f) (positions neg : Set (Finset (Fin 5))) := by
  classical
  intro J hJ J' hJ' h
  by_contra hne
  obtain ⟨-, h0, -, -⟩ := positions_ok neg J hJ
  obtain ⟨-, h0', -, -⟩ := positions_ok neg J' hJ'
  -- a symbol in exactly one of the two sets
  obtain ⟨c, hc⟩ : ∃ c, (c ∈ J ∧ c ∉ J') ∨ (c ∈ J' ∧ c ∉ J) := by
    by_contra hc; push Not at hc
    apply hne
    ext c
    constructor
    · intro h; exact (hc c).1 h
    · intro h; by_contra h'; exact h' ((hc c).2 h)
  have hc0 : c ≠ 0 := by rintro rfl; rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩ <;> contradiction
  have hcs : c ∈ suppSyms := by simp [suppSyms, hc0]
  -- the support of `c` is nonempty
  obtain ⟨i, hi⟩ : ∃ i, f i = c := by
    have := (hgood c hcs).2
    have hpos : 0 < suppSize f c := by omega
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    exact ⟨i, (mem_filter.mp hi).2⟩
  have := congrFun h i
  simp only [labelOf, hi] at this
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] at this

variable {d : ℕ} {Rq : Type*}

/-- The rungs of the placed packets. -/
def rungG (req : Rq → PacketReq (Cube d) m) (f : Rq → Fin m → Fin 5) :
    SimpleGraph (Cube d × Cube m) where
  Adj p q := p ≠ q ∧ ∃ r, ∃ J ∈ positions (req r).neg,
    (p = ((req r).src, labelOf (req r).z J (f r)) ∧ q = ((req r).dst, labelOf (req r).z J (f r))) ∨
    (p = ((req r).dst, labelOf (req r).z J (f r)) ∧ q = ((req r).src, labelOf (req r).z J (f r)))
  symm := ⟨fun _ _ ⟨hne, r, J, hJ, h⟩ => ⟨hne.symm, r, J, hJ,
    h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma rung_mem_ends (q : PacketReq (Cube d) m) (f : Fin m → Fin 5) {J : Finset (Fin 5)}
    (hJ : J ∈ positions q.neg) :
    (q.src, labelOf q.z J f) ∈ q.ends f ∧ (q.dst, labelOf q.z J f) ∈ q.ends f := by
  classical
  have hl : labelOf q.z J f ∈ q.labs f := mem_image_of_mem _ hJ
  exact ⟨mem_union_left _ (mem_image_of_mem _ hl), mem_union_right _ (mem_image_of_mem _ hl)⟩

lemma rungG_end {req : Rq → PacketReq (Cube d) m} {f : Rq → Fin m → Fin 5} {p q : Cube d × Cube m}
    (h : (rungG req f).Adj p q) : ∃ r, p ∈ (req r).ends (f r) ∧ q ∈ (req r).ends (f r) := by
  classical
  obtain ⟨-, r, J, hJ, h⟩ := h
  have hl : labelOf (req r).z J (f r) ∈ (req r).labs (f r) := mem_image_of_mem _ hJ
  refine ⟨r, ?_⟩
  unfold PacketReq.ends
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨mem_union_left _ (mem_image_of_mem _ hl), mem_union_right _ (mem_image_of_mem _ hl)⟩
  · exact ⟨mem_union_right _ (mem_image_of_mem _ hl), mem_union_left _ (mem_image_of_mem _ hl)⟩

/-- **Suppression data for placed packets.** -/
theorem packet_suppData [Fintype Rq] (req : Rq → PacketReq (Cube d) m) (f : Rq → Fin m → Fin 5)
    {W : Finset (Cube d × Cube m)} {P : SimpleGraph (Cube d × Cube m)} (hP : IsPairingOn W P)
    (hadj : ∀ r, (cubeGraph d).Adj (req r).src (req r).dst)
    (hadm : ∀ r, (req r).Adm P (f r))
    (hcross : ∀ r r', r ≠ r' → ∀ p ∈ (req r).ends (f r), ∀ p' ∈ (req r').ends (f r'),
      p ≠ p' ∧ ¬ P.Adj p p')
    (hW : ∀ r, ∀ p ∈ (req r).ends (f r), p ∈ W) :
    SuppData (boxHost d m) W P (rungG req f) := by
  classical
  -- a vertex lies in at most one packet, at a unique position
  have hinj := fun r => labelOf_injOn_positions (hadm r).1 (req r).z (req r).neg
  have hsd : ∀ r, (req r).src ≠ (req r).dst := fun r => (hadj r).ne
  have hjm : IsMatchingGraph (rungG req f) := by
    intro p q q' h h'
    obtain ⟨_, r, J, hJ, hr⟩ := id h
    obtain ⟨_, r', J', hJ', hr'⟩ := id h'
    -- the packets agree
    have hrr : r = r' := by
      by_contra hne
      have hp : p ∈ (req r).ends (f r) := by
        rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [(rung_mem_ends _ _ hJ).1, (rung_mem_ends _ _ hJ).2]
      have hp' : p ∈ (req r').ends (f r') := by
        rcases hr' with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [(rung_mem_ends _ _ hJ').1, (rung_mem_ends _ _ hJ').2]
      exact ((hcross r r' hne p hp p hp').1) rfl
    subst hrr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr' with ⟨he, rfl⟩ | ⟨he, rfl⟩ <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
    · rw [hinj r hJ hJ' h2]
    · exact absurd h1 (hsd r)
    · exact absurd h1.symm (hsd r)
    · rw [hinj r hJ hJ' h2]
  refine ⟨hP, ?_, hjm, ?_, ?_, ends_of_no_pair hP ?_⟩
  · -- rungs are box edges
    rintro p q ⟨-, r, J, -, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact boxProd_adj.mpr (Or.inl ⟨hadj r, rfl⟩)
    · exact boxProd_adj.mpr (Or.inl ⟨(hadj r).symm, rfl⟩)
  · intro p q h
    obtain ⟨r, hp, -⟩ := rungG_end h
    exact hW r p hp
  · rw [disjoint_iff_inf_le]
    rintro p q ⟨hPpq, h⟩
    obtain ⟨r, hp, hq⟩ := rungG_end h
    exact (hadm r).2.2 p hp q hq hPpq
  · -- no pair of `P` has both ends on rungs
    rintro x y hxy ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨r, hx, -⟩ := rungG_end hu
    obtain ⟨r', hy, -⟩ := rungG_end hv
    by_cases hrr : r = r'
    · subst hrr; exact (hadm r).2.2 x hx y hy hxy
    · exact (hcross r r' hrr x hx y hy).2 hxy

end X1362
