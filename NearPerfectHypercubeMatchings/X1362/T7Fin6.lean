import X1362.T7Fin5
import X1362.Lemma6

/-!
# Theorem 7, stage F: the regular base matching and free stock

`sparse-signed-completion.md` l. 256–260, 268–272. `F₁` is the part of the
base matching at unblocked interfaces, and it pairs exactly the full rows.
An interface that is not blocked in a buffer parity keeps more than `4V`
free rungs in that parity.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

/-- The regular part of the base matching. -/
def regMb (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n)) (q : Bool)
    (Mb : SimpleGraph (Cube S.card)) : SimpleGraph (Cube S.card) where
  Adj ρ ρ' := Mb.Adj ρ ρ' ∧ ¬ Blocked P S ρ ρ' q
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (blocked_symm h)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

section Stock

variable {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
  (hP : IsPairing P) {Jw : SimpleGraph (SignedVert H A)} {I : Fin n} {e : Bool}
  (hJw : AcyclicSel P I e Jw) {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool}
  (hprep : PrepOK P (endLabels Jw) (endVerts Jw) r S dir q) {Mb : SimpleGraph (Cube S.card)}

lemma termRows_sub_remRows : termRows H A S dir ⊆ remRows P S dir q Jw Mb := by
  intro ρ hρ
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hρ
  exact mem_image.mpr ⟨v, mem_union_left _ hv, rfl⟩

lemma mem_fullRows {ρ : Cube S.card} :
    ρ ∈ fullRows P S dir q Jw Mb ↔ ρ ∉ remRows P S dir q Jw Mb := by
  simp [fullRows]

/-- A row of a used witness end is not full. -/
lemma used_row_notMem {x z : SignedVert H A} (h : (usedW P S q Jw Mb).Adj x z) :
    baseProj S x.proj ∈ remRows P S dir q Jw Mb := by
  classical
  exact mem_image.mpr ⟨x.proj, mem_union_right _
    (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, z, h⟩, rfl⟩), rfl⟩

/-- **`F₁` pairs the full rows** (l. 256–260). -/
lemma regMb_pairing (hMb : BaseMatchOK P S dir q Jw Mb) :
    IsPairingOn (fullRows P S dir q Jw Mb) (regMb P S q Mb) := by
  classical
  have hpm := hMb.pm
  constructor
  · rintro ρ ρ' ⟨hM, hnb⟩
    rw [mem_fullRows]
    intro hρ
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hρ
    rcases mem_union.mp hv with h | h
    · exact (mem_sdiff.mp (hpm.supp _ _ hM)).2 (mem_image.mpr ⟨v, h, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      obtain ⟨z, hz⟩ := (mem_filter.mp hw).2
      have := hpm.eq hM hz.2.1
      exact hnb (this ▸ hz.2.2)
  · intro ρ hρ
    rw [mem_fullRows] at hρ
    have hρT : ρ ∈ univ \ termRows H A S dir :=
      mem_sdiff.mpr ⟨mem_univ _, fun h => hρ (termRows_sub_remRows h)⟩
    obtain ⟨ρ', hρ', hu⟩ := hpm.unique ρ hρT
    refine ⟨ρ', ⟨hρ', fun hb => ?_⟩, fun y hy => hu y hy.1⟩
    rcases hMb.allowed ρ ρ' hρ' with h | ⟨x, y, hxy, hx, hy⟩
    · exact h hb
    · apply hρ
      rw [← hx]
      exact used_row_notMem ⟨hxy, by rw [hx, hy]; exact hρ', by rw [hx, hy]; exact hb⟩

lemma regMb_le (hMb : BaseMatchOK P S dir q Jw Mb) : regMb P S q Mb ≤ cubeGraph S.card :=
  fun _ _ h => hMb.le h.1

/-- The image of a box position is that position. -/
lemma splitEquiv_assemble (p : Cube S.card × Cube Sᶜ.card) : splitEquiv S (assemble S p) = p :=
  (splitEquiv S).right_inv p

open Classical in
include hyp hP hJw hprep in
/-- **Free stock** (l. 268–272): an interface whose outside rungs in a buffer
parity are at least `W/64` keeps more than `4V` free rungs there. -/
theorem free_stock (hJwc : Jw.edgeFinset.card ≤ r) {ρ ρ' : Cube S.card} (q' : Bool)
    (hout : 2 ^ (Sᶜ.card - 1) ≤ 64 * outsideCount P S ρ ρ' q') :
    4 * 2 ^ S.card < (univ.filter fun a => (IsEven a ↔ q' = true) ∧
      FreeRung (liveBox P S dir q Jw Mb) (boxP P S dir q Jw Mb) ρ ρ' a).card := by
  set Out := univ.filter fun a : Cube Sᶜ.card => (IsEven a ↔ q' = true) ∧
    ¬ origAdj P (assemble S (ρ, a)) (assemble S (ρ', a))
  set Free := univ.filter fun a => (IsEven a ↔ q' = true) ∧
      FreeRung (liveBox P S dir q Jw Mb) (boxP P S dir q Jw Mb) ρ ρ' a
  set Bad := univ.filter fun a : Cube Sᶜ.card => ¬ CleanL P S dir q Jw Mb (assemble S (ρ, a))
  have hsub : Out ⊆ Free ∪ {misOf P S dir q Jw Mb ρ, misOf P S dir q Jw Mb ρ'} ∪ Bad := by
    intro a ha
    obtain ⟨hpar, hout⟩ := (mem_filter.mp ha).2
    by_cases hb : CleanL P S dir q Jw Mb (assemble S (ρ, a))
    · by_cases h1 : a = misOf P S dir q Jw Mb ρ
      · exact mem_union_left _ (mem_union_right _ (by simp [h1]))
      by_cases h2 : a = misOf P S dir q Jw Mb ρ'
      · exact mem_union_left _ (mem_union_right _ (by simp [h2]))
      refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hpar,
        (liveBox_iff hyp hJw hprep ρ a).mpr (Or.inr h1),
        (liveBox_iff hyp hJw hprep ρ' a).mpr (Or.inr h2), fun hadj => ?_⟩))
      obtain ⟨w', hw', hbox⟩ := clean_pair hprep hb
      rw [splitEquiv_assemble] at hbox
      have hpair := boxP_pairing (Mb := Mb) hyp hP hJw hprep
      have := hpair.eq hbox hadj
      have hw'eq : w' = assemble S (ρ', a) := by
        rw [← this]; exact ((splitEquiv S).left_inv w').symm
      exact hout (hw'eq ▸ hw')
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hb⟩)
  have hBad : Bad.card ≤ 16 * r := by
    refine le_trans ?_ (card_notClean (Mb := Mb) hyp hP hJw hprep hJwc)
    apply card_le_card_of_injOn (fun a => assemble S (ρ, a))
    · intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp ha)).2⟩
    · intro a _ b _ h
      exact (Prod.mk.inj (assemble_injective S h)).2
  have hOut : Out.card = outsideCount P S ρ ρ' q' := rfl
  have h1 := card_le_card hsub
  have h2 := card_union_le (Free ∪ {misOf P S dir q Jw Mb ρ, misOf P S dir q Jw Mb ρ'}) Bad
  have h3 := card_union_le Free {misOf P S dir q Jw Mb ρ, misOf P S dir q Jw Mb ρ'}
  have h4 : ({misOf P S dir q Jw Mb ρ, misOf P S dir q Jw Mb ρ'} : Finset _).card ≤ 2 :=
    card_le_two
  have hdm : S.card + Sᶜ.card = n := by rw [card_compl, Fintype.card_fin]; have := card_le_univ S; simp at this; omega
  have hbig := big_W hyp.r1 hyp.hn (hprep.card_hi.trans (le_of_eq rfl)) hdm
  have hpos : 0 ≤ 5 * 2 ^ S.card * n ^ 2 := Nat.zero_le _
  omega

end Stock

end X1362
