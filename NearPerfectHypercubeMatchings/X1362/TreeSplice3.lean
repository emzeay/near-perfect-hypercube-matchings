import X1362.TreeSplice2

/-!
# Lemma 10, part 3: the setting

`tree-splice.md` l. 46–58. Rows are copies of `Q_m` indexed by `ι`. The
physical host has the cube edges in each row and the aligned rungs across
each interface `Tr.Adj a b`. Each row carries a fault set from an admissible
family `Adm`.
-/

namespace X1362

open SimpleGraph Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The physical host of a tree of rows. -/
def rowHost (Tr : SimpleGraph ι) (m : ℕ) : SimpleGraph (ι × Cube m) where
  Adj p q := (p.1 = q.1 ∧ (cubeGraph m).Adj p.2 q.2) ∨ (Tr.Adj p.1 q.1 ∧ p.2 = q.2)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
    (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.ne rfl) (fun h => h.1.ne rfl)⟩

/-- The live labels of the rows in `A` under faults `F`. -/
noncomputable def liveSet {m : ℕ} (F : ι → Finset (Cube m)) (A : Finset ι) :
    Finset (ι × Cube m) := by
  classical exact univ.filter fun p => p.1 ∈ A ∧ p.2 ∉ F p.1

lemma mem_liveSet {m : ℕ} {F : ι → Finset (Cube m)} {A : Finset ι} {p : ι × Cube m} :
    p ∈ liveSet F A ↔ p.1 ∈ A ∧ p.2 ∉ F p.1 := by
  classical simp [liveSet]

/-- Every admissible row (with any number `g` of inherited groups) has even
order at least four and is pairing-Hamiltonian. -/
def RowGood {m : ℕ} (Adm : ι → ℕ → Finset (Cube m) → Prop) : Prop :=
  ∀ a g Fa, Adm a g Fa → 4 ≤ (univ \ Fa).card ∧ Even (univ \ Fa).card ∧
    ∀ P, IsPairingOn (univ \ Fa) P → ∃ C, IsCompanionOn (cubeGraph m) (univ \ Fa) P C

/-- The two root edges in row `a`. -/
def rootGraph {m : ℕ} (a : ι) (w₁ w₁' w₂ w₂' : Cube m) : SimpleGraph (ι × Cube m) :=
  pairGraph (a, w₁) (a, w₁') ⊔ pairGraph (a, w₂) (a, w₂')

/-- The four-label group of two roots. -/
def rootGroup {m : ℕ} (w₁ w₁' w₂ w₂' : Cube m) : Finset (Cube m) := {w₁, w₁', w₂, w₂'}

/-- **Two common roots at an interface** `a b` (l. 51–55): two disjoint tag
edges, live in both rows and free there, that can be suppressed acyclically
in both children, and whose group keeps both rows admissible. -/
structure RootsOK {m : ℕ} (Adm : ι → ℕ → Finset (Cube m) → Prop) (F : ι → Finset (Cube m))
    (g : ι → ℕ) (a b : ι) (PA PB : SimpleGraph (ι × Cube m)) (w₁ w₁' w₂ w₂' : Cube m) :
    Prop where
  adj₁ : (cubeGraph m).Adj w₁ w₁'
  adj₂ : (cubeGraph m).Adj w₂ w₂'
  distinct : w₁ ≠ w₂ ∧ w₁ ≠ w₂' ∧ w₁' ≠ w₂ ∧ w₁' ≠ w₂'
  liveA : ∀ w ∈ rootGroup w₁ w₁' w₂ w₂', w ∉ F a
  liveB : ∀ w ∈ rootGroup w₁ w₁' w₂ w₂', w ∉ F b
  freeA : ¬ PA.Adj (a, w₁) (a, w₁') ∧ ¬ PA.Adj (a, w₂) (a, w₂')
  freeB : ¬ PB.Adj (b, w₁) (b, w₁') ∧ ¬ PB.Adj (b, w₂) (b, w₂')
  acycA : (PA ⊔ rootGraph a w₁ w₁' w₂ w₂').IsAcyclic
  acycB : (PB ⊔ rootGraph b w₁ w₁' w₂ w₂').IsAcyclic
  admA : Adm a (g a + 1) (F a ∪ rootGroup w₁ w₁' w₂ w₂')
  admB : Adm b (g b + 1) (F b ∪ rootGroup w₁ w₁' w₂ w₂')

/-- **The selection property** (l. 51–58): at each interface, for admissible
faults and arbitrary pairings in the two separated children, two common
roots exist while both rows still have room for a group (`g + 1 ≤ cap`). -/
def SelProp (Tr : SimpleGraph ι) {m : ℕ} (Adm : ι → ℕ → Finset (Cube m) → Prop)
    (cap : ι → ℕ) : Prop :=
  ∀ a b, Tr.Adj a b → ∀ (F : ι → Finset (Cube m)) (g : ι → ℕ), (∀ c, Adm c (g c) (F c)) →
    g a + 1 ≤ cap a → g b + 1 ≤ cap b →
    ∀ A B : Finset ι, Disjoint A B → a ∈ A → b ∈ B →
    ∀ PA PB, IsPairingOn (liveSet F A) PA → IsPairingOn (liveSet F B) PB →
      ∃ w₁ w₁' w₂ w₂', RootsOK Adm F g a b PA PB w₁ w₁' w₂ w₂'

/-- Row sets grown from one row by adding a neighbouring row at a time. -/
inductive Grown (Tr : SimpleGraph ι) : Finset ι → Prop
  | single (a : ι) : Grown Tr {a}
  | step {A : Finset ι} {a b : ι} : Grown Tr A → a ∈ A → b ∉ A → Tr.Adj a b →
      Grown Tr (insert b A)

open Classical in
/-- The statement proved by induction: with admissible faults and enough room
for the groups of the interfaces inside `A`, every pairing of the live labels
of `A` has a companion in the host. -/
def SpliceClaim (Tr : SimpleGraph ι) {m : ℕ} (Adm : ι → ℕ → Finset (Cube m) → Prop)
    (cap : ι → ℕ) (A : Finset ι) : Prop :=
  ∀ (F : ι → Finset (Cube m)) (g : ι → ℕ), (∀ c, Adm c (g c) (F c)) →
    (∀ c ∈ A, g c + (A.filter fun d => Tr.Adj c d).card ≤ cap c) →
    ∀ P, IsPairingOn (liveSet F A) P → ∃ C, IsCompanionOn (rowHost Tr m) (liveSet F A) P C

/-! ## One row -/

section Row

variable {m : ℕ}

/-- The row embedding. -/
def rowEmbed (a : ι) : Cube m ↪ ι × Cube m := ⟨fun w => (a, w), fun _ _ h => (Prod.mk.inj h).2⟩

lemma liveSet_single (F : ι → Finset (Cube m)) (a : ι) :
    liveSet F {a} = (univ \ F a).map (rowEmbed a) := by
  ext ⟨c, w⟩
  rw [mem_liveSet, mem_map]
  simp only [mem_singleton, mem_sdiff, mem_univ, true_and, rowEmbed]
  constructor
  · rintro ⟨rfl, hw⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w', hw', he⟩
    have he' : (a, w') = (c, w) := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'; exact ⟨rfl, hw'⟩

/-- **One row** (l. 53, base case): an admissible row is pairing-Hamiltonian
in the host. -/
theorem splice_single (Tr : SimpleGraph ι) {Adm : ι → ℕ → Finset (Cube m) → Prop}
    (cap : ι → ℕ) (hrow : RowGood Adm) (a : ι) : SpliceClaim Tr Adm cap {a} := by
  intro F g hF _ P hP
  rw [liveSet_single] at hP ⊢
  have hPc : IsPairingOn (univ \ F a) (P.comap (rowEmbed a)) := by
    constructor
    · intro w w' h
      have := hP.supp _ _ h
      obtain ⟨w'', hw'', he⟩ := mem_map.mp this
      have : w'' = w := (rowEmbed a).injective he
      subst this; exact hw''
    · intro w hw
      obtain ⟨q, hq, hqu⟩ := hP.unique _ (mem_map_of_mem _ hw)
      obtain ⟨w', -, rfl⟩ := mem_map.mp (hP.mem_right hq)
      exact ⟨w', hq, fun y hy => (rowEmbed a).injective (hqu _ hy)⟩
  obtain ⟨C, hC⟩ := (hrow a (g a) (F a) (hF a)).2.2 _ hPc
  exact ⟨_, companion_map (rowEmbed a) (cubeGraph m) (rowHost Tr m)
    (fun w w' h => Or.inl ⟨rfl, h⟩) hP hC⟩

end Row

end X1362
