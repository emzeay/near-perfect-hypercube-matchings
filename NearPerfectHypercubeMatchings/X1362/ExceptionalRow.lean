import X1362.GuardCapacity

/-!
# Completing an exceptional row

`guarded-pure-deletions.md` l. 186–196. Take a row of `Q_m` with a
parity-balanced deleted set `D`, `|D| ≤ 2R`, `m ≥ 64R + 256`. In each phase,
either the demand is nonpositive (the reserve is nonnegative), or the phase
carries `2R` endpoint-disjoint missing rungs (guards) on live labels. Then a
pairing that pairs no guard has a companion: the guards give acyclic
capacity at least `R`, which is at least any demand.
-/

namespace X1362

open SimpleGraph Finset

variable {m : ℕ}

/-- The guards of a phase: a matching of rungs of `(j, e)` on live labels. -/
structure PhaseGuards (D : Finset (Cube m)) (j : Fin m) (e : Bool) (Gd : SimpleGraph (Cube m)) :
    Prop where
  rung : ∀ x y, Gd.Adj x y → (y = flip j x ∨ x = flip j y) ∧ inPhase j e x
  live : ∀ x y, Gd.Adj x y → x ∉ D
  matching : IsMatchingGraph Gd

open Classical in
/-- **An exceptional row is completed by Theorem 7** (l. 186–196). -/
theorem exceptional_row (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {R : ℕ}
    (D : Finset (Cube m)) (hpar : (D.filter fun x => IsEven x).card = (D.filter fun x => ¬ IsEven x).card)
    (hD : D.card ≤ 2 * R) (hm : 64 * R + 256 ≤ m)
    (Gd : Fin m → Bool → SimpleGraph (Cube m))
    (hphase : ∀ j e, (D.filter fun x => IsEven x : Finset _).card ≤ (D.filter (inPhase j e)).card ∨
      (PhaseGuards D j e (Gd j e) ∧ 2 * R ≤ (Gd j e).edgeFinset.card))
    (Q : SimpleGraph (Cube m)) (hQ : IsPairingOn (univ \ D) Q)
    (hfree : ∀ j e x y, (Gd j e).Adj x y → ¬ Q.Adj x y) :
    ∃ C, IsCompanionOn (cubeGraph m) (univ \ D) Q C := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hne
  · rw [sdiff_empty] at hQ ⊢
    obtain ⟨C, hC⟩ := hFink m (by omega) Q (isPairingOn_univ_iff.mp hQ)
    exact ⟨C, ⟨hC.le_host, isPairingOn_univ_iff.mpr hC.perfect, hC.disjoint,
      fun u _ v _ => hC.connected.preconnected u v⟩⟩
  set φ := pureEmb D
  have hmap := map_pureEmb D
  set P' := Q.comap φ
  have hP' : IsPairing P' := by
    intro x
    have hx : φ x ∈ univ \ D := by rw [← hmap]; exact mem_map_of_mem _ (mem_univ _)
    obtain ⟨y, hy, hyu⟩ := hQ.unique _ hx
    have hyA : y ∈ univ \ D := hQ.mem_right hy
    rw [← hmap] at hyA
    obtain ⟨y', -, rfl⟩ := mem_map.mp hyA
    exact ⟨y', hy, fun z hz => φ.injective (hyu _ hz)⟩
  set k := (D.filter fun x => IsEven x).card
  have hsplit := card_filter_add_card_filter_not (s := D) (fun x => IsEven x)
  have hk : 1 ≤ k := by
    by_contra h; push Not at h
    exact hne.ne_empty (card_eq_zero.mp (by omega))
  obtain ⟨C, hC⟩ := theorem7Sufficiency_holds hFink hFM m ∅ D (-k) k (by simp)
    (Finset.disjoint_empty_left _) (by simp [k]) (by simp; omega) (by simp; omega) hk
    (by omega) P' hP' (by
      intro j e hpos
      rcases hphase j e with hle | ⟨hG, hcard⟩
      · exfalso; unfold demand at hpos; simp only [filter_empty, card_empty, Nat.cast_zero,
          zero_sub] at hpos; omega
      · -- capacity from the guards
        set G' := (Gd j e).comap φ
        have hG'm : IsMatchingGraph G' := fun x y z h1 h2 =>
          φ.injective (hG.matching _ _ _ h1 h2)
        have hdisj : Disjoint P' G' := by
          rw [disjoint_iff_inf_le]
          rintro x y ⟨h1, h2⟩
          exact hfree j e _ _ h2 h1
        have hmate : ∀ x y, G'.Adj x y → ∃ z, P'.Adj x z := fun x _ _ => hP' x |>.exists
        obtain ⟨T, hTsub, hTac, hTcard⟩ := guard_capacity (P := P') (Gd := G')
          (fun x y z h1 h2 => hP' x |>.unique h1 h2) hG'm hdisj hmate
        refine ⟨fromEdgeSet (T : Set _), ⟨?_, ?_, ?_, ?_, hTac⟩, ?_⟩
        · intro x y h
          have : s(x, y) ∈ G'.edgeFinset := hTsub ((fromEdgeSet_adj _).mp h).1
          rw [mem_edgeFinset, mem_edgeSet] at this
          have hr := (hG.rung _ _ this).1
          show (cubeGraph m).Adj (φ x) (φ y)
          rcases hr with h | h
          · rw [h]; exact adj_flip _ _
          · rw [h]; exact (adj_flip _ _).symm
        · intro x y h
          have : s(x, y) ∈ G'.edgeFinset := hTsub ((fromEdgeSet_adj _).mp h).1
          rw [mem_edgeFinset, mem_edgeSet] at this
          exact hG.rung _ _ this
        · intro x y z h1 h2
          have e1 : s(x, y) ∈ G'.edgeFinset := hTsub ((fromEdgeSet_adj _).mp h1).1
          have e2 : s(x, z) ∈ G'.edgeFinset := hTsub ((fromEdgeSet_adj _).mp h2).1
          rw [mem_edgeFinset, mem_edgeSet] at e1 e2
          exact hG'm _ _ _ e1 e2
        · refine hdisj.mono_right ?_
          intro x y h
          have : s(x, y) ∈ G'.edgeFinset := hTsub ((fromEdgeSet_adj _).mp h).1
          rwa [mem_edgeFinset, mem_edgeSet] at this
        · -- the demand is at most `R ≤ |T|`
          have hGc : (Gd j e).edgeFinset.card ≤ G'.edgeFinset.card := by
            apply card_le_card_of_surjOn (Sym2.map φ)
            intro g hg
            induction g using Sym2.ind with
            | h x y =>
            have hxy : (Gd j e).Adj x y := by
              rw [mem_coe, mem_edgeFinset, mem_edgeSet] at hg; exact hg
            have hx : x ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _, hG.live _ _ hxy⟩
            have hy : y ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _, hG.live _ _ hxy.symm⟩
            rw [← hmap] at hx hy
            obtain ⟨x', -, rfl⟩ := mem_map.mp hx
            obtain ⟨y', -, rfl⟩ := mem_map.mp hy
            refine ⟨s(x', y'), ?_, by simp [φ]⟩
            rw [mem_coe, mem_edgeFinset, mem_edgeSet]; exact hxy
          have hkR : k ≤ R := by omega
          unfold demand
          simp only [filter_empty, card_empty, Nat.cast_zero, zero_sub, neg_neg]
          have : ((D.filter (inPhase j e)).card : ℤ) ≥ 0 := Int.natCast_nonneg _
          have h2 : (2 * R : ℤ) ≤ 2 * T.card := by
            have := hcard.trans (hGc.trans hTcard); exact_mod_cast this
          have h3 : (k : ℤ) ≤ R := by exact_mod_cast hkR
          refine le_trans (show _ ≤ (T.card : ℤ) by linarith) ?_
          have hsubT : ∀ g ∈ T, g ∈ (fromEdgeSet (T : Set (Sym2 (SignedVert (∅ : Finset (Cube m)) D)))).edgeSet := by
            intro g hg
            rw [edgeSet_fromEdgeSet]
            refine ⟨mem_coe.mpr hg, ?_⟩
            have := hTsub hg; rw [mem_edgeFinset] at this
            exact G'.not_isDiag_of_mem_edgeSet this
          have hle := card_le_card (s := T)
            (t := (fromEdgeSet (T : Set (Sym2 (SignedVert (∅ : Finset (Cube m)) D)))).edgeFinset)
            (fun g hg => SimpleGraph.mem_edgeFinset.mpr (hsubT g hg))
          have hle' := (Nat.cast_le (α := ℤ)).mpr hle
          convert hle' using 3
          ext g; simp only [SimpleGraph.mem_edgeFinset])
  -- push the companion to the row
  have hC' : IsCompanionOn (signedHost (cubeGraph m) (∅ : Finset (Cube m)) D) univ P' C :=
    ⟨hC.le_host, isPairingOn_univ_iff.mpr hC.perfect, hC.disjoint,
      fun u _ v _ => hC.connected.preconnected u v⟩
  have hL : IsPairingOn ((univ : Finset _).map φ) Q := by rw [hmap]; exact hQ
  have := companion_map φ (signedHost (cubeGraph m) ∅ D) (cubeGraph m) (fun a b h => h) hL hC'
  rw [hmap] at this
  exact ⟨_, this⟩

end X1362
