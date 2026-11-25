import X1362.PacketMoment

/-!
# Designating guards

`guarded-pure-deletions.md` l. 108–121. In every unmarked phase of an
exceptional row designate `G` missing rungs, disjoint in endpoints across
the designations of that row. Deleting `≤ |Fb|` labels and discarding the
endpoints of earlier choices excludes at most `|Fb| + 4mG` edges of a phase,
so the designation is possible when the phase has at least
`|Fb| + 4mG + G` candidates.

Abstractly: classes `k` carry candidate edges that form a matching within
each class; edges have at most two ends.
-/

namespace X1362

open Finset

variable {K E V : Type*} [DecidableEq K] [DecidableEq E] [DecidableEq V]

/-- **Greedy guard selection.** -/
theorem greedy_select (cand : K → Finset E) (ends : E → Finset V)
    (hends : ∀ e, (ends e).card ≤ 2)
    (hclass : ∀ k v, ((cand k).filter fun e => v ∈ ends e).card ≤ 1) (G : ℕ) :
    ∀ (Ks : Finset K) (Fb : Finset V), (∀ k ∈ Ks, Fb.card + 2 * G * Ks.card + G ≤ (cand k).card) →
      ∃ sel : K → Finset E, (∀ k ∈ Ks, sel k ⊆ cand k ∧ (sel k).card = G ∧
        ∀ e ∈ sel k, Disjoint (ends e) Fb) ∧
        ∀ k ∈ Ks, ∀ k' ∈ Ks, ∀ e ∈ sel k, ∀ e' ∈ sel k', e ≠ e' → Disjoint (ends e) (ends e') := by
  intro Ks
  induction Ks using Finset.induction_on with
  | empty => intro Fb _; exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert k₀ Ks hk₀ ih =>
    intro Fb hbig
    have hcard : (insert k₀ Ks).card = Ks.card + 1 := card_insert_of_notMem hk₀
    obtain ⟨sel, hsel, hdisj⟩ := ih Fb (fun k hk => by
      have := hbig k (mem_insert_of_mem hk); rw [hcard] at this; nlinarith)
    -- the vertices to avoid in class `k₀`
    set used := Ks.biUnion fun k => (sel k).biUnion ends
    have hused : used.card ≤ 2 * G * Ks.card := by
      refine card_biUnion_le.trans ?_
      calc ∑ k ∈ Ks, ((sel k).biUnion ends).card ≤ ∑ _k ∈ Ks, 2 * G := by
            apply sum_le_sum; intro k hk
            refine card_biUnion_le.trans ?_
            calc ∑ e ∈ sel k, (ends e).card ≤ ∑ _e ∈ sel k, 2 := sum_le_sum fun e _ => hends e
              _ = 2 * G := by rw [sum_const, (hsel k hk).2.1, smul_eq_mul, mul_comm]
        _ = 2 * G * Ks.card := by rw [sum_const, smul_eq_mul, mul_comm]
    set Fb' := Fb ∪ used
    set avail := (cand k₀).filter fun e => Disjoint (ends e) Fb'
    have hbad : ((cand k₀).filter fun e => ¬ Disjoint (ends e) Fb').card ≤ Fb'.card := by
      calc ((cand k₀).filter fun e => ¬ Disjoint (ends e) Fb').card
          ≤ (Fb'.biUnion fun v => (cand k₀).filter fun e => v ∈ ends e).card := by
            apply card_le_card
            intro e he
            obtain ⟨heC, hnd⟩ := mem_filter.mp he
            obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnd
            exact mem_biUnion.mpr ⟨v, hv2, mem_filter.mpr ⟨heC, hv1⟩⟩
        _ ≤ ∑ v ∈ Fb', ((cand k₀).filter fun e => v ∈ ends e).card := card_biUnion_le
        _ ≤ ∑ _v ∈ Fb', 1 := sum_le_sum fun v _ => hclass k₀ v
        _ = Fb'.card := by simp
    have hFb' : Fb'.card ≤ Fb.card + 2 * G * Ks.card := (card_union_le _ _).trans (by omega)
    have hsplit := card_filter_add_card_filter_not (s := cand k₀) (fun e => Disjoint (ends e) Fb')
    have hk0 := hbig k₀ (mem_insert_self _ _)
    rw [hcard] at hk0
    have havail : G ≤ avail.card := by
      simp only [avail]; nlinarith
    obtain ⟨S, hSa, hSc⟩ := exists_subset_card_eq havail
    have hSC : S ⊆ cand k₀ := hSa.trans (filter_subset _ _)
    have hSd : ∀ e ∈ S, Disjoint (ends e) Fb' := fun e he => (mem_filter.mp (hSa he)).2
    refine ⟨Function.update sel k₀ S, ?_, ?_⟩
    · intro k hk
      by_cases hkk : k = k₀
      · subst hkk
        simp only [Function.update_self]
        exact ⟨hSC, hSc, fun e he => (hSd e he).mono_right subset_union_left⟩
      · have hkKs : k ∈ Ks := (mem_insert.mp hk).resolve_left hkk
        simp only [Function.update_of_ne hkk]; exact hsel k hkKs
    · intro k hk k' hk' e he e' he' hne
      -- the same-class case
      have same : ∀ e e', e ∈ S → e' ∈ S → e ≠ e' → Disjoint (ends e) (ends e') := by
        intro e e' h1 h2 hne'
        rw [Finset.disjoint_left]
        intro v hv hv'
        have := hclass k₀ v
        rw [card_le_one] at this
        exact hne' (this e (mem_filter.mpr ⟨hSC h1, hv⟩) e' (mem_filter.mpr ⟨hSC h2, hv'⟩))
      have cross : ∀ e e' k', e ∈ S → k' ∈ Ks → e' ∈ sel k' → Disjoint (ends e) (ends e') := by
        intro e e' k' h1 hk' h2
        refine (hSd e h1).mono_right (subset_union_right.trans' ?_)
        intro v hv
        exact mem_biUnion.mpr ⟨k', hk', mem_biUnion.mpr ⟨e', h2, hv⟩⟩
      by_cases hkk : k = k₀ <;> by_cases hkk' : k' = k₀
      · subst hkk; subst hkk'
        simp only [Function.update_self] at he he'
        exact same e e' he he' hne
      · subst hkk
        simp only [Function.update_self, Function.update_of_ne hkk'] at he he'
        exact cross e e' k' he ((mem_insert.mp hk').resolve_left hkk') he'
      · subst hkk'
        simp only [Function.update_self, Function.update_of_ne hkk] at he he'
        exact (cross e' e k he' ((mem_insert.mp hk).resolve_left hkk) he).symm
      · simp only [Function.update_of_ne hkk, Function.update_of_ne hkk'] at he he'
        exact hdisj k ((mem_insert.mp hk).resolve_left hkk) k' ((mem_insert.mp hk').resolve_left hkk')
          e he e' he' hne

end X1362
