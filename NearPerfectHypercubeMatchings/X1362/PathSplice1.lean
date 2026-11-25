import X1362.BalancedGroup
import X1362.T7Fin9

/-!
# The path case of tree splicing, part 1: purely deleted rows

`tree-splice.md` l. 88–94. A row of `Q_m` with a phase-balanced deleted set
`A`, `1 ≤ |A| ≤ 2R`, `m ≥ 64R + 256`, is pairing-Hamiltonian by Theorem 7:
all phase demands are zero. A row with no deletions uses Fink's theorem.
-/

namespace X1362

open SimpleGraph Finset

variable {m : ℕ}

/-- Phase balance (`guarded-pure-deletions.md` l. 3–6): equal counts of the
two parities, and in every direction equal counts in the two phases. -/
def PhaseBal (A : Finset (Cube m)) : Prop :=
  (A.filter fun x => IsEven x).card = (A.filter fun x => ¬ IsEven x).card ∧
    ∀ j e, (A.filter fun x => inPhase j e x).card = (A.filter fun x => inPhase j (!e) x).card

/-- The label embedding of a purely deleted signed host. -/
def pureEmb (A : Finset (Cube m)) : SignedVert (∅ : Finset (Cube m)) A ↪ Cube m :=
  ⟨SignedVert.proj, fun x y h => by
    rcases x with ⟨a, ha⟩ | ⟨a, ha⟩
    · rcases y with ⟨b, hb⟩ | ⟨b, hb⟩
      · simp only [SignedVert.proj] at h; subst h; rfl
      · exact absurd hb (Finset.notMem_empty _)
    · exact absurd ha (Finset.notMem_empty _)⟩

lemma map_pureEmb (A : Finset (Cube m)) : (univ : Finset _).map (pureEmb A) = univ \ A := by
  ext v
  simp only [mem_map, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ha
    · exact absurd ha (Finset.notMem_empty _)
  · intro hv; exact ⟨origV v hv, rfl⟩

/-- **Pure deletions**: a pairing-Hamiltonian purely deleted signed host gives
companions in `Q_m - A`. -/
theorem pure_companion (A : Finset (Cube m))
    (hPH : PairingHamiltonian (signedHost (cubeGraph m) (∅ : Finset (Cube m)) A))
    (P : SimpleGraph (Cube m)) (hP : IsPairingOn (univ \ A) P) :
    ∃ C, IsCompanionOn (cubeGraph m) (univ \ A) P C := by
  classical
  set φ := pureEmb A
  have hmap := map_pureEmb A
  have hQ : IsPairing (P.comap φ) := by
    intro x
    have hx : φ x ∈ univ \ A := by rw [← hmap]; exact mem_map_of_mem _ (mem_univ _)
    obtain ⟨y, hy, hyu⟩ := hP.unique _ hx
    have hyA : y ∈ univ \ A := hP.mem_right hy
    rw [← hmap] at hyA
    obtain ⟨y', -, rfl⟩ := mem_map.mp hyA
    exact ⟨y', hy, fun z hz => φ.injective (hyu _ hz)⟩
  obtain ⟨C, hC⟩ := hPH _ hQ
  have hC' : IsCompanionOn (signedHost (cubeGraph m) (∅ : Finset (Cube m)) A) univ
      (P.comap φ) C :=
    ⟨hC.le_host, isPairingOn_univ_iff.mpr hC.perfect, hC.disjoint,
      fun u _ v _ => hC.connected.preconnected u v⟩
  have hL : IsPairingOn ((univ : Finset _).map φ) P := by rw [hmap]; exact hP
  have := companion_map φ (signedHost (cubeGraph m) ∅ A) (cubeGraph m)
    (fun a b h => h) hL hC'
  rw [hmap] at this
  exact ⟨_, this⟩

lemma phase_split (A : Finset (Cube m)) (j : Fin m) (e : Bool) :
    (A.filter fun x => inPhase j e x).card + (A.filter fun x => inPhase j (!e) x).card =
      A.card := by
  classical
  rw [← card_filter_add_card_filter_not (s := A) (fun x => inPhase j e x)]
  congr 2; ext x; simp only [mem_filter, inPhase]; cases e <;> simp

/-- **A phase-balanced purely deleted row is pairing-Hamiltonian**
(`tree-splice.md` l. 88–94), by Fink when `A = ∅` and otherwise by
Theorem 7 with all demands zero. -/
theorem phaseBal_row (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {R : ℕ}
    (A : Finset (Cube m)) (hbal : PhaseBal A) (hA : A.card ≤ 2 * R) (hm : 64 * R + 256 ≤ m)
    (P : SimpleGraph (Cube m)) (hP : IsPairingOn (univ \ A) P) :
    ∃ C, IsCompanionOn (cubeGraph m) (univ \ A) P C := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [sdiff_empty] at hP ⊢
    obtain ⟨C, hC⟩ := hFink m (by omega) P (isPairingOn_univ_iff.mp hP)
    exact ⟨C, ⟨hC.le_host, isPairingOn_univ_iff.mpr hC.perfect, hC.disjoint,
      fun u _ v _ => hC.connected.preconnected u v⟩⟩
  -- Theorem 7 with `H = ∅`
  apply pure_companion A _ P hP
  intro Q hQ
  have hsplit := card_filter_add_card_filter_not (s := A) (fun x => IsEven x)
  obtain ⟨hE, hph⟩ := hbal
  set k := (A.filter fun x => IsEven x).card
  have hk : 1 ≤ k := by
    by_contra h; push Not at h
    have : A.card = 0 := by omega
    exact hne.ne_empty (card_eq_zero.mp this)
  refine theorem7Sufficiency_holds hFink hFM m ∅ A (-k) k (by simp)
    (Finset.disjoint_empty_left _) (by simp [k]) (by simp; omega) (by simp; omega) hk
    (by omega) Q hQ ?_
  intro j e hpos
  exfalso
  unfold demand at hpos
  have h1 : (A.filter (inPhase j e)).card + (A.filter (inPhase j (!e))).card = A.card :=
    phase_split A j e
  have h2 : (A.filter (inPhase j e)).card = (A.filter (inPhase j (!e))).card := hph j e
  simp only [filter_empty, card_empty, Nat.cast_zero, zero_sub] at hpos
  omega

end X1362
