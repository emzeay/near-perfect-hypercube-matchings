import X1362.T7Fin6
import X1362.BaseMatching

/-!
# Theorem 7, stage F: the whole-base matching `F₀`

`sparse-signed-completion.md` l. 261–267. Components of `𝒬 ∪ F₁` have an even
number of rows. Every blocked interface in buffer parity `1-q` still contains
a crossing pair. Lemma 5 then gives `F₀`.
-/

namespace X1362

open SimpleGraph Finset

/-- A set closed under a pairing has even size. -/
lemma even_card_of_closed {α : Type*} [Fintype α] [DecidableEq α] {W T : Finset α}
    {P : SimpleGraph α} (hP : IsPairingOn W P) (hT : T ⊆ W)
    (hcl : ∀ x y, P.Adj x y → x ∈ T → y ∈ T) : Even T.card := by
  classical
  let Q : SimpleGraph α :=
    { Adj := fun x y => P.Adj x y ∧ x ∈ T
      symm := ⟨fun x y h => ⟨h.1.symm, hcl x y h.1 h.2⟩⟩
      loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have hQ : IsPairingOn T Q := by
    constructor
    · intro x y h; exact h.2
    · intro x hx
      obtain ⟨y, hy, hu⟩ := hP.unique x (hT hx)
      exact ⟨y, ⟨hy, hx⟩, fun z hz => hu z hz.1⟩
  have := hQ.two_mul_card_edgeFinset
  exact ⟨Q.edgeFinset.card, by omega⟩

variable {n : ℕ} {H A : Finset (Cube n)}

/-- The interfaces blocked in buffer parity `1-q`. -/
def blockedOpp (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n)) (q : Bool) :
    SimpleGraph (Cube S.card) where
  Adj ρ ρ' := (cubeGraph S.card).Adj ρ ρ' ∧ Blocked P S ρ ρ' (!q)
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, blocked_symm h2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

section Base

variable {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
  (hP : IsPairing P) {Jw : SimpleGraph (SignedVert H A)} {I : Fin n} {e : Bool}
  (hJw : AcyclicSel P I e Jw) {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool}
  (hprep : PrepOK P (endLabels Jw) (endVerts Jw) r S dir q) {Mb : SimpleGraph (Cube S.card)}

/-- `𝒬 ∪ F₁`. -/
abbrev Kgraph (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n)) (dir : Cube n → Fin n)
    (q : Bool) (Jw : SimpleGraph (SignedVert H A)) (Mb : SimpleGraph (Cube S.card)) :
    SimpleGraph (Cube S.card) :=
  rowCross (boxP P S dir q Jw Mb) ⊔ regMb P S q Mb

open Classical in
include hyp hP hJw hprep in
/-- **Row-level evenness**: every component of `𝒬 ∪ F₁` has an even number of
rows. -/
theorem kgraph_even (hMb : BaseMatchOK P S dir q Jw Mb) (hm : 1 ≤ Sᶜ.card)
    (c : (Kgraph P S dir q Jw Mb).ConnectedComponent) :
    Even (univ.filter fun x => (Kgraph P S dir q Jw Mb).connectedComponentMk x = c).card := by
  set C := univ.filter fun x => (Kgraph P S dir q Jw Mb).connectedComponentMk x = c
  set L := liveBox P S dir q Jw Mb
  set Full := fullRows P S dir q Jw Mb
  set Lc := L.filter fun p => p.1 ∈ C
  set Fc := Full.filter fun ρ => ρ ∈ C
  set Miss := (C.filter fun ρ => ρ ∉ Full).image fun ρ => (ρ, misOf P S dir q Jw Mb ρ)
  have hpair := boxP_pairing (Mb := Mb) hyp hP hJw hprep
  -- live positions in the component's rows pair up
  have hLc : Even Lc.card := by
    refine even_card_of_closed hpair (filter_subset _ _) ?_
    intro p p' hpp hp
    obtain ⟨hpL, hpC⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hpair.mem_right hpp, ?_⟩
    have hc : (Kgraph P S dir q Jw Mb).connectedComponentMk p.1 = c := (mem_filter.mp hpC).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases heq : p.1 = p'.1
    · rw [← heq]; exact hc
    · rw [← hc]
      apply ConnectedComponent.sound
      apply Adj.reachable
      exact Or.inl ⟨Ne.symm heq, p'.2, p.2, hpp.symm⟩
  -- full rows of the component pair up
  have hFc : Even Fc.card := by
    refine even_card_of_closed (regMb_pairing hMb) (filter_subset _ _) ?_
    intro ρ ρ' h hρ
    refine mem_filter.mpr ⟨(regMb_pairing hMb).mem_right h, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [← (mem_filter.mp (mem_filter.mp hρ).2).2]
    exact (ConnectedComponent.sound (Adj.reachable (Or.inr h))).symm
  -- count the positions in the component's rows
  have hsplit : C ×ˢ (univ : Finset (Cube Sᶜ.card)) = Lc ∪ Miss := by
    ext ⟨ρ, a⟩
    simp only [mem_product, mem_univ, and_true, mem_union, mem_filter, Lc, Miss, mem_image]
    constructor
    · intro hρ
      by_cases hL : (ρ, a) ∈ L
      · exact Or.inl ⟨hL, hρ⟩
      · right
        rw [liveBox_iff hyp hJw hprep] at hL
        push Not at hL
        exact ⟨ρ, ⟨hρ, hL.1⟩, by rw [hL.2]⟩
    · rintro (⟨-, h⟩ | ⟨ρ', ⟨h, -⟩, he⟩)
      · exact h
      · rw [Prod.mk.injEq] at he; rw [← he.1]; exact h
  have hdisj : Disjoint Lc Miss := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hp'
    have := (liveBox_iff hyp hJw hprep _ _).mp (mem_filter.mp hp).1
    rcases this with h | h
    · exact (mem_filter.mp hρ).2 h
    · exact h rfl
  have hMiss : Miss.card = (C.filter fun ρ => ρ ∉ Full).card :=
    card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
  have hcount : C.card * 2 ^ Sᶜ.card = Lc.card + (C.filter fun ρ => ρ ∉ Full).card := by
    rw [← hMiss, ← card_union_of_disjoint hdisj, ← hsplit, card_product, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hCF : C.card = Fc.card + (C.filter fun ρ => ρ ∉ Full).card := by
    have : Fc.card = (C.filter fun ρ => ρ ∈ Full).card := by
      congr 1; ext ρ; simp [Fc, and_comm]
    rw [this]; exact (card_filter_add_card_filter_not _).symm
  have h2m : Even (2 ^ Sᶜ.card) := (Nat.even_pow' (by omega)).mpr even_two
  have hmiss_even : Even (C.filter fun ρ => ρ ∉ Full).card := by
    have h1 : Even (C.card * 2 ^ Sᶜ.card) := h2m.mul_left _
    rw [hcount] at h1
    exact (Nat.even_add.mp h1).mp hLc
  rw [hCF]
  exact hFc.add hmiss_even

lemma compl_card_add (S : Finset (Fin n)) : S.card + Sᶜ.card = n := by
  rw [card_compl, Fintype.card_fin]; have := card_le_univ S; simp at this; omega

open Classical in
include hyp hP hJw hprep in
/-- **Blocked interfaces keep a crossing pair** (l. 261–266). -/
theorem blockedOpp_cross (hJwc : Jw.edgeFinset.card ≤ r) {ρ ρ' : Cube S.card}
    (h : (blockedOpp P S q).Adj ρ ρ') : (rowCross (boxP P S dir q Jw Mb)).Adj ρ ρ' := by
  have hm := one_le_compl_card hyp hprep
  set Cl := univ.filter fun a : Cube Sᶜ.card => (IsEven a ↔ (!q) = true)
  set Out := univ.filter fun a : Cube Sᶜ.card => (IsEven a ↔ (!q) = true) ∧
    ¬ origAdj P (assemble S (ρ, a)) (assemble S (ρ', a))
  set Bad := univ.filter fun a : Cube Sᶜ.card => ¬ CleanL P S dir q Jw Mb (assemble S (ρ, a))
  have hCl : 2 * Cl.card = 2 ^ Sᶜ.card := card_bufClass hm (!q)
  have hW : 2 ^ Sᶜ.card = 2 * 2 ^ (Sᶜ.card - 1) := by rw [← pow_succ']; congr 1; omega
  have hOut : 64 * Out.card < 2 ^ (Sᶜ.card - 1) := h.2
  have hBad : Bad.card ≤ 16 * r := by
    refine le_trans ?_ (card_notClean (Mb := Mb) hyp hP hJw hprep hJwc)
    apply card_le_card_of_injOn (fun a => assemble S (ρ, a))
    · intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp ha)).2⟩
    · intro a _ b _ h
      exact (Prod.mk.inj (assemble_injective S h)).2
  have hbig := big_W hyp.r1 hyp.hn hprep.card_hi (compl_card_add S)
  obtain ⟨a, haC, ha⟩ : ∃ a ∈ Cl, a ∉ Out ∪ Bad := by
    by_contra hc
    push Not at hc
    have := (card_le_card hc).trans (card_union_le _ _)
    have hpos : 0 ≤ 5 * 2 ^ S.card * n ^ 2 := Nat.zero_le _
    omega
  have hpar := (mem_filter.mp haC).2
  have horig : origAdj P (assemble S (ρ, a)) (assemble S (ρ', a)) := by
    by_contra hc; exact ha (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hpar, hc⟩))
  have hclean : CleanL P S dir q Jw Mb (assemble S (ρ, a)) := by
    by_contra hc; exact ha (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hc⟩))
  obtain ⟨w', hw', hbox⟩ := clean_pair hprep hclean
  have := origAdj_unique hP hw' horig
  subst this
  rw [splitEquiv_assemble, splitEquiv_assemble] at hbox
  exact ⟨h.1.ne, a, a, hbox⟩

open Classical in
include hyp hP hJw hprep in
/-- **The whole-base matching** (l. 266–267), by Lemma 5. -/
theorem exists_F₀ (hFink : FinkPerfectPairing) (hMb : BaseMatchOK P S dir q Jw Mb)
    (hJwc : Jw.edgeFinset.card ≤ r) :
    ∃ F₀ : SimpleGraph (Cube S.card), F₀ ≤ cubeGraph S.card ∧ IsPairing F₀ ∧
      Disjoint (blockedOpp P S q) F₀ ∧ (Kgraph P S dir q Jw Mb ⊔ F₀).Connected := by
  have hm := one_le_compl_card hyp hprep
  have hd : 2 ≤ S.card := by have := hprep.card_lo; omega
  refine lemma5_abstract hFink hd _ (kgraph_even hyp hP hJw hprep hMb hm) _ ?_ ?_
  · rintro x y z ⟨_, h1⟩ ⟨_, h2⟩
    exact blocked_unique hP hm h1 h2
  · intro x y h
    exact Adj.reachable (Or.inl (blockedOpp_cross hyp hP hJw hprep hJwc h))

end Base

end X1362
