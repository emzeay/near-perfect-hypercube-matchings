import X1362.T7Hall5

/-!
# Theorem 7, stage H: assembly

`sparse-signed-completion.md` l. 165–241: the first projection either passes
the Hall test of Lemma 3, or exactly one base half is deficient; that half
lies on a heavy axis, the capacity hypothesis supplies witness rungs, and the
second projection (separating the witness ends) passes the Hall test.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

lemma one_le_compl_card {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
    {E : Finset (Cube n)} {Ev : Finset (SignedVert H A)} {S : Finset (Fin n)}
    {dir : Cube n → Fin n} {q : Bool} (hprep : PrepOK P E Ev r S dir q) : 1 ≤ Sᶜ.card := by
  have h1 := hprep.card_hi
  have h2 := hyp.hn
  rw [card_compl, Fintype.card_fin]
  unfold Bstar at h1
  omega

lemma blockedGraph_mono {P : SimpleGraph (SignedVert H A)} {S : Finset (Fin n)} {q : Bool}
    {F : Finset (Cube S.card)} {WI : Cube S.card → Cube S.card → Prop} {ρ ρ' : Cube S.card}
    (h : (blockedGraph P S q F WI).Adj ρ ρ') : (blockedGraph P S q F fun _ _ => False).Adj ρ ρ' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, not_false, not_false⟩

lemma cSet_mono {d : ℕ} {F : Finset (Cube d)} {D D' : SimpleGraph (Cube d)} (hD : D ≤ D')
    (j : Fin d) (β : Bool) : cSet F D' j β ⊆ cSet F D j β := by
  intro x hx
  rw [mem_cSet] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun h => hx.2.2.2.2 (hD h)⟩

/-- `b_B` is at most the number of odd faults. -/
lemma bB_le {d : ℕ} (F : Finset (Cube d)) (j : Fin d) (β : Bool) :
    bB F j β ≤ (F.filter fun x => ¬ IsEven x).card := by
  unfold bB
  apply card_le_card
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩

/-- A residual perfect matching of the reduced blocking matching is a base
matching in the sense of `BaseMatchOK`. -/
lemma baseMatchOK_of_pm {P : SimpleGraph (SignedVert H A)} {S : Finset (Fin n)}
    {dir : Cube n → Fin n} {q : Bool} {Jw : SimpleGraph (SignedVert H A)}
    {M : SimpleGraph (Cube S.card)}
    (hM : M ≤ residual (termRows H A S dir) (blockedGraph P S q (termRows H A S dir)
      (fun ρ ρ' => ∃ x y, Jw.Adj x y ∧ baseProj S x.proj = ρ ∧ baseProj S y.proj = ρ')))
    (hMu : ∀ x, x ∉ termRows H A S dir → ∃! y, M.Adj x y) :
    BaseMatchOK P S dir q Jw M := by
  refine ⟨fun x y h => (hM h).1, ⟨fun x y h => ?_, fun x hx => hMu x ?_⟩, ?_⟩
  · exact mem_sdiff.mpr ⟨mem_univ _, (hM h).2.1⟩
  · exact (mem_sdiff.mp hx).2
  · intro ρ ρ' h
    obtain ⟨hc, hρ, hρ', hD⟩ := hM h
    by_cases hb : Blocked P S ρ ρ' q
    · right
      by_contra hW
      apply hD
      refine ⟨hc, hρ, hρ', hb, hW, ?_⟩
      rintro ⟨x, y, hxy, hx, hy⟩
      exact hW ⟨y, x, hxy.symm, hy, hx⟩
    · left; exact hb

open Classical in
/-- **Stage H** (l. 165–241). -/
theorem t7Hall : T7Hall := by
  intro n H A s r hyp P hP hcap
  -- first projection, with no extra separated labels
  obtain ⟨S₁, dir₁, q₁, h₁⟩ := prep_exists hP hyp.r1 hyp.hr.symm hyp.hn ∅ (by simp) ∅ (by simp)
  obtain ⟨hF₁, hF₁e, hF₁o⟩ := termRows_card hyp h₁
  set F₁ := termRows H A S₁ dir₁
  have hm₁ := one_le_compl_card hyp h₁
  have hd₁ := h₁.card_lo
  by_cases hall : ∀ j β, (bB F₁ j β : ℤ) - aB F₁ j β ≤
      cB F₁ (blockedGraph P S₁ q₁ F₁ fun _ _ => False) j β
  · -- the Hall test passes: no witnesses
    obtain ⟨M, hM, hMu⟩ := (lemma3 hF₁e hF₁o hyp.r1 (by omega)
      (isFaultMatching_blocked hP hm₁ q₁ F₁ fun _ _ => False)).mpr hall
    have hn0 : 0 < n := by have := hyp.hn; omega
    refine ⟨⊥, ⟨0, hn0⟩, false, ⟨bot_le, fun _ _ h => h.elim, fun _ _ _ h => h.elim,
      disjoint_bot_right, ?_⟩, fun ⟨_, _, h⟩ => h.elim, by simp [SimpleGraph.edgeFinset], S₁, dir₁, q₁, ?_, M, ?_⟩
    · rw [sup_bot_eq]; exact isAcyclic_of_matching (fun _ _ _ h h' => hP.unique h h')
    · rw [endLabels_bot, endVerts_bot]; exact h₁
    · apply baseMatchOK_of_pm _ hMu
      refine hM.trans ?_
      intro x y hxy
      exact ⟨hxy.1, hxy.2.1, hxy.2.2.1, fun h => hxy.2.2.2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        not_false, not_false⟩⟩
  -- a deficient half
  push Not at hall
  obtain ⟨j, β, hdef⟩ := hall
  have hheavy := deficient_heavy hyp hP h₁ j β hdef
  set I := (baseEquiv S₁ j : Fin n)
  set e := phaseOf β q₁
  have hdem : (bB F₁ j β : ℤ) - aB F₁ j β = demand H A s I e :=
    deficient_demand hyp h₁ j β hheavy
  have hpos := demand_pos_of_deficient hdef hdem
  obtain ⟨Jm, hJm, hJmc⟩ := hcap I e hpos
  set Δ := (demand H A s I e).toNat
  have hΔ : (Δ : ℤ) = demand H A s I e := Int.toNat_of_nonneg hpos.le
  have hΔr : Δ ≤ r := by
    have h1 : bB F₁ j β ≤ r := hF₁o ▸ bB_le F₁ j β
    have : (aB F₁ j β : ℤ) ≥ 0 := Int.natCast_nonneg _
    omega
  obtain ⟨Jw, hJw, hJwc⟩ := hJm.trim (k := Δ) (by omega)
  -- second projection, separating the witness ends
  have hEv : (endVerts Jw).card ≤ 2 * r := (card_endVerts_le Jw).trans (by omega)
  have hE : (endLabels Jw).card ≤ 2 * r := card_image_le.trans hEv
  obtain ⟨S₂, dir₂, q₂, h₂⟩ := prep_exists hP hyp.r1 hyp.hr.symm hyp.hn _ hE _ hEv
  obtain ⟨hF₂, hF₂e, hF₂o⟩ := termRows_card hyp h₂
  set F₂ := termRows H A S₂ dir₂
  have hm₂ := one_le_compl_card hyp h₂
  have hd₂ := h₂.card_lo
  set WI : Cube S₂.card → Cube S₂.card → Prop :=
    fun ρ ρ' => ∃ x y, Jw.Adj x y ∧ baseProj S₂ x.proj = ρ ∧ baseProj S₂ y.proj = ρ'
  have hall₂ : ∀ j' β', (bB F₂ j' β' : ℤ) - aB F₂ j' β' ≤
      cB F₂ (blockedGraph P S₂ q₂ F₂ WI) j' β' := by
    intro j' β'
    have hmono : cB F₂ (blockedGraph P S₂ q₂ F₂ fun _ _ => False) j' β' ≤
        cB F₂ (blockedGraph P S₂ q₂ F₂ WI) j' β' :=
      card_le_card (cSet_mono (fun _ _ h => blockedGraph_mono h) j' β')
    by_cases hdef₂ : (cB F₂ (blockedGraph P S₂ q₂ F₂ fun _ _ => False) j' β' : ℤ) <
        bB F₂ j' β' - aB F₂ j' β'
    · obtain ⟨hI, hph⟩ := deficiency_unique hyp hP h₁ h₂ j β hdef j' β' hdef₂
      have hheavy₂ := deficient_heavy hyp hP h₂ j' β' hdef₂
      have hdem₂ := deficient_demand hyp h₂ j' β' hheavy₂
      have hJw' : AcyclicSel P (baseEquiv S₂ j') (phaseOf β' q₂) Jw := by
        rw [← hI, ← hph]; exact hJw
      have hwc := witness_count hyp h₂ j' β' hJw' rfl
      unfold cB
      rw [hdem₂, ← hI, ← hph]
      change demand H A s I e ≤ _
      rw [← hΔ, ← hJwc]
      exact_mod_cast hwc
    · push Not at hdef₂
      exact hdef₂.trans (by exact_mod_cast hmono)
  obtain ⟨M, hM, hMu⟩ := (lemma3 hF₂e hF₂o hyp.r1 (by omega)
    (isFaultMatching_blocked hP hm₂ q₂ F₂ WI)).mpr hall₂
  exact ⟨Jw, I, e, hJw, fun _ => hheavy, hJwc ▸ hΔr, S₂, dir₂, q₂, h₂, M,
    baseMatchOK_of_pm hM hMu⟩

end X1362
