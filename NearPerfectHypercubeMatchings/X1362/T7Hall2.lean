import X1362.T7Hall1

/-!
# Theorem 7, stage H: terminal rows and blocked interfaces

`sparse-signed-completion.md` l. 165–176, 192–199.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

lemma outsideCount_symm (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n))
    (ρ ρ' : Cube S.card) (q' : Bool) : outsideCount P S ρ ρ' q' = outsideCount P S ρ' ρ q' := by
  classical
  unfold outsideCount
  congr 1; ext a
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (origAdj_symm h)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 (origAdj_symm h)⟩⟩

lemma blocked_symm {P : SimpleGraph (SignedVert H A)} {S : Finset (Fin n)} {ρ ρ' : Cube S.card}
    {q' : Bool} (h : Blocked P S ρ ρ' q') : Blocked P S ρ' ρ q' := by
  unfold Blocked at *; rwa [outsideCount_symm]

open Classical in
/-- Each buffer parity class of `Q_m` has `2^{m-1}` labels. -/
lemma card_bufClass {m : ℕ} (hm : 1 ≤ m) (q' : Bool) :
    2 * (univ.filter fun a : Cube m => (IsEven a ↔ q' = true)).card = 2 ^ m := by
  have := card_colour (isProper_oddCol (d := m)) hm (!q')
  convert this using 3
  ext a; simp only [mem_filter, mem_univ, true_and, oddCol]
  cases q' <;> by_cases h : IsEven a <;> simp [h]

open Classical in
/-- **Blocked interfaces in a fixed parity form a matching** (l. 174–176). -/
theorem blocked_unique {P : SimpleGraph (SignedVert H A)} (hP : IsPairing P)
    {S : Finset (Fin n)} (hm : 1 ≤ Sᶜ.card) {ρ ρ₁ ρ₂ : Cube S.card} {q' : Bool}
    (h₁ : Blocked P S ρ ρ₁ q') (h₂ : Blocked P S ρ ρ₂ q') : ρ₁ = ρ₂ := by
  set C := univ.filter fun a : Cube Sᶜ.card => (IsEven a ↔ q' = true)
  have hC : 2 * C.card = 2 ^ Sᶜ.card := card_bufClass hm q'
  have hW : 2 ^ Sᶜ.card = 2 * 2 ^ (Sᶜ.card - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨a, haC, ha₁, ha₂⟩ : ∃ a ∈ C, origAdj P (assemble S (ρ, a)) (assemble S (ρ₁, a)) ∧
      origAdj P (assemble S (ρ, a)) (assemble S (ρ₂, a)) := by
    by_contra hc
    push Not at hc
    have hsub : C ⊆ (univ.filter fun a : Cube Sᶜ.card => (IsEven a ↔ q' = true) ∧
        ¬ origAdj P (assemble S (ρ, a)) (assemble S (ρ₁, a))) ∪
        (univ.filter fun a : Cube Sᶜ.card => (IsEven a ↔ q' = true) ∧
        ¬ origAdj P (assemble S (ρ, a)) (assemble S (ρ₂, a))) := by
      intro a ha
      have hq := (mem_filter.mp ha).2
      by_cases h : origAdj P (assemble S (ρ, a)) (assemble S (ρ₁, a))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hq, hc a ha h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hq, h⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    unfold Blocked outsideCount at h₁ h₂
    omega
  have := origAdj_unique hP ha₁ ha₂
  have := congrArg (splitEquiv S) this
  simp only [splitEquiv, Equiv.coe_fn_mk] at this
  have h1 := (splitEquiv S).right_inv (ρ₁, a)
  have h2 := (splitEquiv S).right_inv (ρ₂, a)
  simp only [splitEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] at h1 h2
  rw [h1, h2] at this
  exact (Prod.mk.inj this).1

/-! ## Terminal rows -/

variable {P : SimpleGraph (SignedVert H A)} {E : Finset (Cube n)} {Ev : Finset (SignedVert H A)}
  {r : ℕ} {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool} {s : ℤ}

lemma baseProj_injOn_of_sep {D : Finset (Cube n)} (hsep : Separates S D) :
    Set.InjOn (baseProj S) D := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨i, hi, h⟩ := hsep x hx y hy hne
  apply h
  have := congrFun hxy ((baseEquiv S).symm ⟨i, hi⟩)
  simpa [baseProj] using this

lemma terminals_sub (hprep : PrepOK P E Ev r S dir q) :
    A ∪ centersOf H dir ⊆ H ∪ A ∪ E ∪ centersOf H dir := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
  · exact mem_union_right _ h

open Classical in
/-- **The terminal rows** (l. 95–96, 165–170): `2r` distinct rows, `r` of each
base parity. -/
theorem termRows_card (hyp : T7Hyp H A s r) (hprep : PrepOK P E Ev r S dir q) :
    (termRows H A S dir).card = 2 * r ∧
      ((termRows H A S dir).filter fun ρ => IsEven ρ).card = r ∧
      ((termRows H A S dir).filter fun ρ => ¬ IsEven ρ).card = r := by
  have hsepT : Separates S (A ∪ centersOf H dir) := fun x hx y hy hxy =>
    hprep.sep x (terminals_sub hprep hx) y (terminals_sub hprep hy) hxy
  have hinj := baseProj_injOn_of_sep hsepT
  -- the centers
  have hcinj : Set.InjOn (fun u => flip (dir u) u) H := fun u hu u' hu' h =>
    hprep.centers_inj u hu u' hu' h
  have hcA : Disjoint A (centersOf H dir) := by
    rw [Finset.disjoint_left]; intro x hxA hxc
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hxc
    exact (hprep.centers u hu).1 (mem_union_left _ (mem_union_right _ hxA))
  have hTm : (A ∪ centersOf H dir).card = 2 * r := by
    rw [card_union_of_disjoint hcA, centersOf, card_image_of_injOn hcinj]
    have := hyp.hr; omega
  -- parities of centers
  have hceven : ((centersOf H dir).filter fun x => IsEven x).card =
      (H.filter fun x => ¬ IsEven x).card := by
    unfold centersOf
    rw [filter_image, card_image_of_injOn (hcinj.mono (filter_subset _ _))]
    congr 1; ext u; simp [isEven_flip]
  have hcodd : ((centersOf H dir).filter fun x => ¬ IsEven x).card =
      (H.filter fun x => IsEven x).card := by
    unfold centersOf
    rw [filter_image, card_image_of_injOn (hcinj.mono (filter_subset _ _))]
    congr 1; ext u; simp [isEven_flip]
  have hTe : ((A ∪ centersOf H dir).filter fun x => IsEven x).card = r := by
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hcA), hceven]
    have := hyp.balE; have := hyp.balO; have := hyp.hr
    have h1 := card_filter_add_card_filter_not (s := H) (fun x => IsEven x)
    have h2 := card_filter_add_card_filter_not (s := A) (fun x => IsEven x)
    omega
  have hTo : ((A ∪ centersOf H dir).filter fun x => ¬ IsEven x).card = r := by
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hcA), hcodd]
    have := hyp.balE; have := hyp.balO; have := hyp.hr
    have h1 := card_filter_add_card_filter_not (s := H) (fun x => IsEven x)
    have h2 := card_filter_add_card_filter_not (s := A) (fun x => IsEven x)
    omega
  -- rows of terminals
  have hrowpar : ∀ t ∈ A ∪ centersOf H dir, (IsEven (baseProj S t) ↔ (IsEven t ↔ q = true)) := by
    intro t ht
    have hbuf := hprep.par t (terminals_sub hprep ht)
    rw [isEven_iff_parity, isEven_iff_parity, parity_split S t]
    rw [isEven_iff_parity] at hbuf
    rcases zmod2_cases (parity (baseProj S t)) with h1 | h1 <;>
      rcases zmod2_cases (parity (bufProj S t)) with h2 | h2 <;>
      (rw [h2] at hbuf; rw [h1, h2]; cases q <;> revert hbuf <;> decide)
  refine ⟨by rw [termRows, card_image_of_injOn hinj, hTm], ?_, ?_⟩
  · rw [termRows, filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _))]
    cases hq : q
    · rw [← hTo]; congr 1; ext t
      simp only [mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by have := hrowpar t h1; simp_all⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by have := hrowpar t h1; simp_all⟩⟩
    · rw [← hTe]; congr 1; ext t
      simp only [mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by have := hrowpar t h1; simp_all⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by have := hrowpar t h1; simp_all⟩⟩
  · rw [termRows, filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _))]
    cases hq : q
    · rw [← hTe]; congr 1; ext t
      simp only [mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by have := hrowpar t h1; simp_all⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by have := hrowpar t h1; simp_all⟩⟩
    · rw [← hTo]; congr 1; ext t
      simp only [mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by have := hrowpar t h1; simp_all⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by have := hrowpar t h1; simp_all⟩⟩

end X1362
