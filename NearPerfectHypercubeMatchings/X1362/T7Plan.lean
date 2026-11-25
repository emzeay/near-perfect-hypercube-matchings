import X1362.T7Prep
import X1362.Suppression

/-!
# Theorem 7, sufficiency: the two remaining stages as named statements

`sparse-signed-completion.md` l. 165–287.

* `T7Hall` (l. 165–241): after the preparation, either the base Hall test of
  Lemma 3 passes, or the deficient phase is unique; a witness selection in it
  is fixed, the preparation is repeated, and the base perfect matching of the
  nonterminal rows exists using regular interfaces and witness interfaces.
* `T7Finish` (l. 243–287): from such a base matching, the relocations and
  used witnesses are suppressed, Lemma 5 supplies `F₀`, Lemma 6 gives a
  companion of the prepared pairing, and expansion gives a companion of `P`.

These are **unproved internal claims**, recorded as `Prop`s; they are not
assumed anywhere except in `theorem7Sufficiency_of_stages`.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

open Classical in
/-- Vertices met by a selection. -/
noncomputable def endVerts (Jw : SimpleGraph (SignedVert H A)) : Finset (SignedVert H A) :=
  univ.filter fun x => ∃ y, Jw.Adj x y

/-- Labels of the vertices met by a selection. -/
noncomputable def endLabels (Jw : SimpleGraph (SignedVert H A)) : Finset (Cube n) :=
  (endVerts Jw).image SignedVert.proj

open Classical in
/-- Original rungs at the interface `ρ ρ'` of buffer parity `q'` outside the
original `P` (rungs at missing labels count as outside, l. 172–174). -/
noncomputable def outsideCount (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n))
    (ρ ρ' : Cube S.card) (q' : Bool) : ℕ :=
  (univ.filter fun a : Cube Sᶜ.card => (IsEven a ↔ q' = true) ∧
    ¬ origAdj P (assemble S (ρ, a)) (assemble S (ρ', a))).card

/-- An interface is blocked in a buffer parity (l. 171–172): fewer than `W/64`
of its `W = 2^{m-1}` original rungs in that parity are outside `P`. -/
def Blocked (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n)) (ρ ρ' : Cube S.card)
    (q' : Bool) : Prop :=
  64 * outsideCount P S ρ ρ' q' < 2 ^ (Sᶜ.card - 1)

/-- The terminal rows: rows of the deleted labels and of the centers. -/
noncomputable def termRows (H A : Finset (Cube n)) (S : Finset (Fin n)) (dir : Cube n → Fin n) :
    Finset (Cube S.card) :=
  (A ∪ centersOf H dir).image (baseProj S)

/-- A base perfect matching of the nonterminal rows using regular interfaces
of buffer parity `q` and witness interfaces (l. 236–241). -/
structure BaseMatchOK (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n))
    (dir : Cube n → Fin n) (q : Bool) (Jw : SimpleGraph (SignedVert H A))
    (Mb : SimpleGraph (Cube S.card)) : Prop where
  le : Mb ≤ cubeGraph S.card
  pm : IsPairingOn (univ \ termRows H A S dir) Mb
  allowed : ∀ ρ ρ', Mb.Adj ρ ρ' → ¬ Blocked P S ρ ρ' q ∨
    ∃ x y, Jw.Adj x y ∧ baseProj S x.proj = ρ ∧ baseProj S y.proj = ρ'

/-- The hypotheses of Theorem 7 on the signed host. -/
structure T7Hyp (H A : Finset (Cube n)) (s : ℤ) (r : ℕ) : Prop where
  indep : ∀ u ∈ H, ∀ v ∈ H, ¬ (cubeGraph n).Adj u v
  disj : Disjoint H A
  balE : ((H.filter fun x => IsEven x).card : ℤ) - (A.filter fun x => IsEven x).card = s
  balO : ((H.filter fun x => ¬ IsEven x).card : ℤ) - (A.filter fun x => ¬ IsEven x).card = s
  hr : 2 * r = H.card + A.card
  r1 : 1 ≤ r
  hn : 64 * r + 256 ≤ n

open Classical in
/-- **Stage H** (l. 165–241), an internal claim not yet formalized. -/
def T7Hall : Prop :=
  ∀ (n : ℕ) (H A : Finset (Cube n)) (s : ℤ) (r : ℕ), T7Hyp H A s r →
    ∀ P : SimpleGraph (SignedVert H A), IsPairing P →
      (∀ j e, 0 < demand H A s j e →
        ∃ Jm, AcyclicSel P j e Jm ∧ demand H A s j e ≤ (Jm.edgeFinset.card : ℤ)) →
      ∃ (Jw : SimpleGraph (SignedVert H A)) (j : Fin n) (e : Bool), AcyclicSel P j e Jw ∧
        ((∃ x y, Jw.Adj x y) → Heavy P j) ∧ Jw.edgeFinset.card ≤ r ∧
        ∃ S dir q, PrepOK P (endLabels Jw) (endVerts Jw) r S dir q ∧
          ∃ Mb, BaseMatchOK P S dir q Jw Mb

open Classical in
/-- **Stage F** (l. 243–287), an internal claim not yet formalized. -/
def T7Finish : Prop :=
  ∀ (n : ℕ) (H A : Finset (Cube n)) (s : ℤ) (r : ℕ), T7Hyp H A s r →
    ∀ P : SimpleGraph (SignedVert H A), IsPairing P →
      ∀ (Jw : SimpleGraph (SignedVert H A)) (j : Fin n) (e : Bool), AcyclicSel P j e Jw →
        ((∃ x y, Jw.Adj x y) → Heavy P j) → Jw.edgeFinset.card ≤ r →
        ∀ S dir q, PrepOK P (endLabels Jw) (endVerts Jw) r S dir q →
        ∀ Mb, BaseMatchOK P S dir q Jw Mb →
          ∃ F, IsCompanion (signedHost (cubeGraph n) H A) P F

/-- Theorem 7 sufficiency from the two stages. -/
theorem theorem7Sufficiency_of_stages (hH : T7Hall) (hF : T7Finish) : Theorem7Sufficiency := by
  intro n H A s r hind hdisj hse hso hr hr1 hn P hP hcap
  have hyp : T7Hyp H A s r := ⟨hind, hdisj, hse, hso, hr, hr1, hn⟩
  obtain ⟨Jw, j, e, hsel, hheavy, hcard, S, dir, q, hprep, Mb, hMb⟩ := hH n H A s r hyp P hP hcap
  exact hF n H A s r hyp P hP Jw j e hsel hheavy hcard S dir q hprep Mb hMb

end X1362
