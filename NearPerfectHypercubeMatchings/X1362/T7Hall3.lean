import X1362.T7Hall2

/-!
# Theorem 7, stage H: a deficient base half

`sparse-signed-completion.md` l. 178–191 and l. 194–222.  For the base Hall test
(Lemma 3) with the terminal rows as faults and the blocked interfaces of buffer
parity `q` as the matching `D`, a deficient half has a heavy axis, its demand is
the demand `Δ_L` of the corresponding physical phase, and its slice of
`2^n / 4` labels has at most `5 · 2^n / 512` exceptions.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ}

lemma baseProj_assemble (S : Finset (Fin n)) (p : Cube S.card × Cube Sᶜ.card) :
    baseProj S (assemble S p) = p.1 := by
  have := (splitEquiv S).right_inv p
  simp only [splitEquiv, Equiv.coe_fn_mk] at this
  exact (Prod.mk.inj this).1

lemma bufProj_assemble (S : Finset (Fin n)) (p : Cube S.card × Cube Sᶜ.card) :
    bufProj S (assemble S p) = p.2 := by
  have := (splitEquiv S).right_inv p
  simp only [splitEquiv, Equiv.coe_fn_mk] at this
  exact (Prod.mk.inj this).2

lemma assemble_proj (S : Finset (Fin n)) (x : Cube n) :
    assemble S (baseProj S x, bufProj S x) = x := (splitEquiv S).left_inv x

lemma flip_assemble (S : Finset (Fin n)) (j : Fin S.card) (p : Cube S.card × Cube Sᶜ.card) :
    flip (baseEquiv S j) (assemble S p) = assemble S (flip j p.1, p.2) := by
  apply (splitEquiv S).injective
  simp only [splitEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  have hj : (baseEquiv S j : Fin n) ∈ S := (baseEquiv S j).2
  refine ⟨?_, ?_⟩
  · rw [flip_baseProj_of_mem hj, baseProj_assemble, baseProj_assemble]
    congr 1; simp
  · rw [flip_bufProj_of_mem hj, bufProj_assemble, bufProj_assemble]

lemma assemble_injective (S : Finset (Fin n)) : Function.Injective (assemble S) :=
  (splitEquiv S).symm.injective

variable {H A : Finset (Cube n)}

/-- The blocked interfaces of buffer parity `q` between nonterminal rows, except
those satisfying `WI` (the witness interfaces). -/
def blockedGraph (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n)) (q : Bool)
    (F : Finset (Cube S.card)) (WI : Cube S.card → Cube S.card → Prop) :
    SimpleGraph (Cube S.card) where
  Adj ρ ρ' := (cubeGraph S.card).Adj ρ ρ' ∧ ρ ∉ F ∧ ρ' ∉ F ∧ Blocked P S ρ ρ' q ∧
    ¬ WI ρ ρ' ∧ ¬ WI ρ' ρ
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1.symm, h3, h2, blocked_symm h4, h6, h5⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma isFaultMatching_blocked {P : SimpleGraph (SignedVert H A)} (hP : IsPairing P)
    {S : Finset (Fin n)} (hm : 1 ≤ Sᶜ.card) (q : Bool) (F : Finset (Cube S.card))
    (WI : Cube S.card → Cube S.card → Prop) :
    IsFaultMatching F (blockedGraph P S q F WI) :=
  ⟨fun _ _ h => h.1, fun _ _ h => ⟨h.2.1, h.2.2.1⟩,
    fun _ _ _ h₁ h₂ => blocked_unique hP hm h₁.2.2.2.1 h₂.2.2.2.1⟩

section Deficient

variable {P : SimpleGraph (SignedVert H A)} {E : Finset (Cube n)} {Ev : Finset (SignedVert H A)}
  {r : ℕ} {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool} {s : ℤ}

lemma two_pow_d_ge (hprep : PrepOK P E Ev r S dir q) : 512 * r ≤ 2 ^ S.card := by
  have h1 := hprep.card_lo
  have h2 : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self
  calc 512 * r ≤ 2 ^ 9 * 2 ^ r := by norm_num; omega
    _ = 2 ^ (9 + r) := by rw [pow_add]
    _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) (by omega)

open Classical in
/-- The even rows of a base half. -/
noncomputable def evenHalf (d : ℕ) (j : Fin d) (β : Bool) : Finset (Cube d) :=
  univ.filter fun ρ => IsEven ρ ∧ ρ j = β

lemma card_evenHalf {d : ℕ} (hd : 2 ≤ d) (j : Fin d) (β : Bool) :
    4 * (evenHalf d j β).card = 2 ^ d := by
  classical
  have := card_half_colour (isProper_oddCol (d := d)) j β false hd
  convert this using 3
  ext ρ; simp [evenHalf, and_comm]

open Classical in
/-- Parity-`q` buffer labels at the interface of `ρ` across `j` paired by the
original `P`. -/
noncomputable def goodLabels (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n))
    (j : Fin S.card) (q : Bool) (ρ : Cube S.card) : Finset (Cube Sᶜ.card) :=
  univ.filter fun a => (IsEven a ↔ q = true) ∧
    origAdj P (assemble S (ρ, a)) (assemble S (flip j ρ, a))

lemma card_goodLabels (P : SimpleGraph (SignedVert H A)) {S : Finset (Fin n)} (hm : 1 ≤ Sᶜ.card)
    (j : Fin S.card) (q : Bool) (ρ : Cube S.card) :
    (goodLabels P S j q ρ).card + outsideCount P S ρ (flip j ρ) q = 2 ^ (Sᶜ.card - 1) := by
  classical
  have hC := card_bufClass hm q
  have hW : 2 ^ Sᶜ.card = 2 * 2 ^ (Sᶜ.card - 1) := by rw [← pow_succ']; congr 1; omega
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun a : Cube Sᶜ.card => (IsEven a ↔ q = true))
    (fun a => origAdj P (assemble S (ρ, a)) (assemble S (flip j ρ, a)))
  simp only [filter_filter] at hsplit
  unfold goodLabels outsideCount
  omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- **A deficient half has a heavy axis** (l. 178–186). -/
theorem deficient_heavy (hyp : T7Hyp H A s r) (hP : IsPairing P)
    (hprep : PrepOK P E Ev r S dir q) (j : Fin S.card) (β : Bool)
    (hdef : (cB (termRows H A S dir) (blockedGraph P S q (termRows H A S dir) fun _ _ => False)
      j β : ℤ) < bB (termRows H A S dir) j β - aB (termRows H A S dir) j β) :
    Heavy P (baseEquiv S j) := by
  obtain ⟨hF2, hFe, hFo⟩ := termRows_card hyp hprep
  set F := termRows H A S dir
  set D := blockedGraph P S q F fun _ _ => False
  have hd9 := hprep.card_lo
  have hSn : S.card ≤ n := by have := card_le_univ S; simpa using this
  have hdm : S.card + Sᶜ.card = n := by
    have h := card_compl S; simp only [Fintype.card_fin] at h; omega
  have hm : 1 ≤ Sᶜ.card := by
    have := hprep.card_hi; have := hyp.hn; simp only [Bstar] at *; omega
  have h512 := two_pow_d_ge hprep
  -- the interfaces of the half
  set Ev := evenHalf S.card j β
  have hEv : 4 * Ev.card = 2 ^ S.card := card_evenHalf (by omega : 2 ≤ S.card) j β
  set T₁ := Ev.filter fun ρ => ρ ∈ F ∨ flip j ρ ∈ F
  set T₂ := Ev.filter fun ρ => ¬ (ρ ∈ F ∨ flip j ρ ∈ F) ∧ D.Adj ρ (flip j ρ)
  have hT₁ : T₁.card ≤ 2 * r := by
    have hsub : T₁ ⊆ (Ev.filter fun ρ => ρ ∈ F) ∪ (Ev.filter fun ρ => flip j ρ ∈ F) := by
      intro ρ hρ; obtain ⟨h1, h2 | h2⟩ := mem_filter.mp hρ
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h1, h2⟩)
    have hdisj : Disjoint ((Ev.filter fun ρ => ρ ∈ F)) ((Ev.filter fun ρ => flip j ρ ∈ F).image
        (flip j)) := by
      rw [Finset.disjoint_left]; intro ρ h1 h2
      obtain ⟨ρ', h3, rfl⟩ := mem_image.mp h2
      have he1 := (mem_filter.mp (mem_filter.mp h1).1).2.1
      have he2 := (mem_filter.mp (mem_filter.mp h3).1).2.1
      rw [isEven_flip] at he1; exact he1 he2
    have hsubF : (Ev.filter fun ρ => ρ ∈ F) ∪ (Ev.filter fun ρ => flip j ρ ∈ F).image (flip j) ⊆ F := by
      intro ρ hρ; rcases mem_union.mp hρ with h | h
      · exact (mem_filter.mp h).2
      · obtain ⟨ρ', h3, rfl⟩ := mem_image.mp h; exact (mem_filter.mp h3).2
    have h1 := card_le_card hsubF
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (flip_injective j)] at h1
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hT₃ : (cSet F D j β).card < r := by
    have := hdef; unfold cB at this
    have hb : bB F j β ≤ r := by
      rw [← hFo]; exact card_le_card (fun ρ hρ => mem_filter.mpr ⟨(mem_filter.mp hρ).1,
        (mem_filter.mp hρ).2.1⟩)
    omega
  have hcover : Ev ⊆ T₁ ∪ T₂ ∪ cSet F D j β := by
    intro ρ hρ
    obtain ⟨he, hj⟩ := (mem_filter.mp hρ).2
    by_cases h1 : ρ ∈ F ∨ flip j ρ ∈ F
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hρ, h1⟩))
    · by_cases h2 : D.Adj ρ (flip j ρ)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hρ, h1, h2⟩))
      · push Not at h1
        exact mem_union_right _ (mem_cSet.mpr ⟨he, hj, h1.1, h1.2, h2⟩)
  have hT₂ : Ev.card ≤ T₁.card + T₂.card + (cSet F D j β).card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  -- the original pairs across the blocked interfaces
  set I : Fin n := (baseEquiv S j : Fin n)
  let low : Cube S.card × Cube Sᶜ.card → Cube n := fun p =>
    if β = false then assemble S (p.1, p.2) else assemble S (flip j p.1, p.2)
  set X := (T₂ ×ˢ univ).filter fun p : Cube S.card × Cube Sᶜ.card => p.2 ∈ goodLabels P S j q p.1
  have hXsub : X.image low ⊆ univ.filter fun u : Cube n => u I = false ∧ origAdj P u (flip I u) := by
    intro u hu
    obtain ⟨⟨ρ, a⟩, hp, rfl⟩ := mem_image.mp hu
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    have hρT : ρ ∈ T₂ := (mem_product.mp hp1).1
    have hρj : ρ j = β := ((mem_filter.mp (mem_filter.mp hρT).1).2).2
    have hgood := ((mem_filter.mp hp2).2).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · simp only [low]
      split_ifs with hβ
      · show assemble S (ρ, a) (baseEquiv S j) = false
        have := congrFun (baseProj_assemble S (ρ, a)) j
        simp only [baseProj] at this; rw [this, hρj, hβ]
      · show assemble S (flip j ρ, a) (baseEquiv S j) = false
        have := congrFun (baseProj_assemble S (flip j ρ, a)) j
        simp only [baseProj] at this; rw [this, flip_apply_self, hρj]; simpa using hβ
    · simp only [low]
      split_ifs with hβ
      · rw [flip_assemble]; exact hgood
      · rw [flip_assemble, flip_flip]; exact origAdj_symm hgood
  have hXinj : Set.InjOn low X := by
    rintro ⟨ρ, a⟩ _ ⟨ρ', a'⟩ _ h
    simp only [low] at h
    split_ifs at h
    · have := assemble_injective S h; simpa using this
    · have := assemble_injective S h
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (flip_injective j this.1) this.2
  have hXcard : X.card = ∑ ρ ∈ T₂, (goodLabels P S j q ρ).card := by
    rw [card_filter, sum_product]
    apply sum_congr rfl; intro ρ _
    simp only []
    rw [Finset.sum_boole]
    simp
  have hgood : ∀ ρ ∈ T₂, 63 * 2 ^ (Sᶜ.card - 1) ≤ 64 * (goodLabels P S j q ρ).card := by
    intro ρ hρ
    have hbl : Blocked P S ρ (flip j ρ) q := ((mem_filter.mp hρ).2.2).2.2.2.1
    have := card_goodLabels P hm j q ρ
    unfold Blocked at hbl
    omega
  have hsum : T₂.card * (63 * 2 ^ (Sᶜ.card - 1)) ≤ 64 * X.card := by
    rw [hXcard, mul_sum]
    calc T₂.card * (63 * 2 ^ (Sᶜ.card - 1)) = ∑ _ρ ∈ T₂, 63 * 2 ^ (Sᶜ.card - 1) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ ρ ∈ T₂, 64 * (goodLabels P S j q ρ).card := sum_le_sum hgood
  have hdc : X.card ≤ dirCount P I := by
    rw [← card_image_of_injOn hXinj]
    unfold dirCount
    exact card_le_card hXsub
  -- `16 · dirCount ≥ 2^n`
  unfold Heavy
  have h2n : 2 ^ n = 2 ^ S.card * (2 * 2 ^ (Sᶜ.card - 1)) := by
    rw [← pow_succ', Nat.sub_add_cancel hm, ← pow_add, hdm]
  have hW : 1 ≤ 2 ^ (Sᶜ.card - 1) := Nat.one_le_two_pow
  rw [h2n]
  have : 32 * 2 ^ S.card ≤ 63 * (4 * T₂.card) := by omega
  nlinarith

end Deficient

section Deficient2

variable {P : SimpleGraph (SignedVert H A)} {E : Finset (Cube n)} {Ev : Finset (SignedVert H A)}
  {r : ℕ} {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool} {s : ℤ}

lemma s_eq (hyp : T7Hyp H A s r) : s = (H.card : ℤ) - r := by
  have h1 := card_filter_add_card_filter_not (s := H) (fun x => IsEven x)
  have h2 := card_filter_add_card_filter_not (s := A) (fun x => IsEven x)
  have := hyp.balE; have := hyp.balO; have := hyp.hr
  omega

open Classical in
/-- **The base demand is the physical demand** (l. 205–222): for a heavy axis,
the demand `b_B - a_B` of the base half equals `Δ_L` of the corresponding
physical phase. -/
theorem deficient_demand (hyp : T7Hyp H A s r) (hprep : PrepOK P E Ev r S dir q)
    (j : Fin S.card) (β : Bool) (hheavy : Heavy P (baseEquiv S j)) :
    (bB (termRows H A S dir) j β : ℤ) - aB (termRows H A S dir) j β =
      demand H A s (baseEquiv S j) (phaseOf β q) := by
  obtain ⟨hF2, hFe, hFo⟩ := termRows_card hyp hprep
  set I : Fin n := (baseEquiv S j : Fin n)
  set e := phaseOf β q
  set Tm := A ∪ centersOf H dir
  have hsepT : Separates S Tm := fun x hx y hy hxy =>
    hprep.sep x (terminals_sub hprep hx) y (terminals_sub hprep hy) hxy
  have hinj := baseProj_injOn_of_sep hsepT
  -- terminal rows in the base phase
  have hphase : ((termRows H A S dir).filter (InBasePhase j β)).card =
      (Tm.filter (inPhase I e)).card := by
    rw [termRows, filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _))]
    congr 1; ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht, (inPhase_iff_inBasePhase S j β q (hprep.par t (terminals_sub hprep ht))).mpr h⟩
    · rintro ⟨ht, h⟩
      exact ⟨ht, (inPhase_iff_inBasePhase S j β q (hprep.par t (terminals_sub hprep ht))).mp h⟩
  have hsplit : ((termRows H A S dir).filter (InBasePhase j β)).card =
      aB (termRows H A S dir) j β +
        ((termRows H A S dir).filter fun ρ => ¬ IsEven ρ ∧ ρ j ≠ β).card := by
    unfold aB
    rw [← card_union_of_disjoint]
    · congr 1; ext ρ; simp only [mem_filter, mem_union, InBasePhase]; tauto
    · exact disjoint_filter.mpr fun ρ _ h1 h2 => h2.1 h1.1
  have hodd : ((termRows H A S dir).filter fun ρ => ¬ IsEven ρ ∧ ρ j ≠ β).card +
      bB (termRows H A S dir) j β = r := by
    unfold bB
    rw [← hFo, ← card_union_of_disjoint]
    · congr 1; ext ρ; simp only [mem_filter, mem_union]
      constructor
      · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; by_cases h : ρ j = β
        · exact Or.inr ⟨h1, h2, h⟩
        · exact Or.inl ⟨h1, h2, h⟩
    · exact disjoint_filter.mpr fun ρ _ h1 h2 => h1.2 h2.2
  -- terminals in the physical phase
  have hcA : Disjoint A (centersOf H dir) := by
    rw [Finset.disjoint_left]; intro x hxA hxc
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hxc
    exact (hprep.centers u hu).1 (mem_union_left _ (mem_union_right _ hxA))
  have hcinj : Set.InjOn (fun u => flip (dir u) u) H := fun u hu u' hu' h =>
    hprep.centers_inj u hu u' hu' h
  have hcen : ((centersOf H dir).filter (inPhase I e)).card = (H.filter fun u => ¬ inPhase I e u).card := by
    unfold centersOf
    rw [filter_image, card_image_of_injOn (hcinj.mono (filter_subset _ _))]
    congr 1; ext u
    simp only [mem_filter]
    constructor
    · rintro ⟨hu, h⟩
      have hne : dir u ≠ I := fun h' => hprep.dir_light u hu (h' ▸ hheavy)
      exact ⟨hu, (inPhase_flip_other hne e u).mp h⟩
    · rintro ⟨hu, h⟩
      have hne : dir u ≠ I := fun h' => hprep.dir_light u hu (h' ▸ hheavy)
      exact ⟨hu, (inPhase_flip_other hne e u).mpr h⟩
  have hTm : (Tm.filter (inPhase I e)).card =
      (A.filter (inPhase I e)).card + ((centersOf H dir).filter (inPhase I e)).card := by
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hcA)]
  have hH := card_filter_add_card_filter_not (s := H) (inPhase I e)
  have hs := s_eq hyp
  unfold demand
  omega

end Deficient2

section Deficient3

variable {P : SimpleGraph (SignedVert H A)} {E : Finset (Cube n)} {Ev : Finset (SignedVert H A)}
  {r : ℕ} {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool} {s : ℤ}

open Classical in
lemma card_touch {d : ℕ} (F : Finset (Cube d)) (j : Fin d) (β : Bool) :
    ((evenHalf d j β).filter fun ρ => ρ ∈ F ∨ flip j ρ ∈ F).card ≤ F.card := by
  set Ev := evenHalf d j β
  have hsub : (Ev.filter fun ρ => ρ ∈ F ∨ flip j ρ ∈ F) ⊆
      (Ev.filter fun ρ => ρ ∈ F) ∪ (Ev.filter fun ρ => flip j ρ ∈ F) := by
    intro ρ hρ; obtain ⟨h1, h2 | h2⟩ := mem_filter.mp hρ
    · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h1, h2⟩)
  have hdisj : Disjoint ((Ev.filter fun ρ => ρ ∈ F)) ((Ev.filter fun ρ => flip j ρ ∈ F).image
      (flip j)) := by
    rw [Finset.disjoint_left]; intro ρ h1 h2
    obtain ⟨ρ', h3, rfl⟩ := mem_image.mp h2
    have he1 := (mem_filter.mp (mem_filter.mp h1).1).2.1
    have he2 := (mem_filter.mp (mem_filter.mp h3).1).2.1
    rw [isEven_flip] at he1; exact he1 he2
  have hsubF : (Ev.filter fun ρ => ρ ∈ F) ∪ (Ev.filter fun ρ => flip j ρ ∈ F).image (flip j) ⊆ F := by
    intro ρ hρ; rcases mem_union.mp hρ with h | h
    · exact (mem_filter.mp h).2
    · obtain ⟨ρ', h3, rfl⟩ := mem_image.mp h; exact (mem_filter.mp h3).2
  have h1 := card_le_card hsubF
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (flip_injective j)] at h1
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The slice of a deficient phase has few exceptions** (l. 194–200): at most
`5 · 2^n / 512` labels of the slice lack an original `P` edge along the axis. -/
theorem deficient_exceptions (hyp : T7Hyp H A s r) (hprep : PrepOK P E Ev r S dir q)
    (j : Fin S.card) (β : Bool)
    (hdef : (cB (termRows H A S dir) (blockedGraph P S q (termRows H A S dir) fun _ _ => False)
      j β : ℤ) < bB (termRows H A S dir) j β - aB (termRows H A S dir) j β) :
    512 * (univ.filter fun x : Cube n => inPhase (baseEquiv S j) (phaseOf β q) x ∧
      (IsEven (bufProj S x) ↔ q = true) ∧ ¬ origAdj P x (flip (baseEquiv S j) x)).card ≤
      5 * 2 ^ n := by
  obtain ⟨hF2, hFe, hFo⟩ := termRows_card hyp hprep
  set F := termRows H A S dir
  set D := blockedGraph P S q F fun _ _ => False
  have hd9 := hprep.card_lo
  have hSn : S.card ≤ n := by have := card_le_univ S; simpa using this
  have hdm : S.card + Sᶜ.card = n := by
    have h := card_compl S; simp only [Fintype.card_fin] at h; omega
  have hm : 1 ≤ Sᶜ.card := by
    have := hprep.card_hi; have := hyp.hn; simp only [Bstar] at *; omega
  have h512 := two_pow_d_ge hprep
  set Ev := evenHalf S.card j β
  have hEv : 4 * Ev.card = 2 ^ S.card := card_evenHalf (by omega : 2 ≤ S.card) j β
  set I : Fin n := (baseEquiv S j : Fin n)
  set W := 2 ^ (Sᶜ.card - 1)
  -- the interfaces that are not blocked between nonterminal rows
  set T₂ := Ev.filter fun ρ => ¬ (ρ ∈ F ∨ flip j ρ ∈ F) ∧ D.Adj ρ (flip j ρ)
  have hrest : (Ev.filter fun ρ => ¬ (¬ (ρ ∈ F ∨ flip j ρ ∈ F) ∧ D.Adj ρ (flip j ρ))).card ≤ 3 * r := by
    have hT₃ : (cSet F D j β).card < r := by
      have := hdef; unfold cB at this
      have hb : bB F j β ≤ r := by
        rw [← hFo]; exact card_le_card (fun ρ hρ => mem_filter.mpr ⟨(mem_filter.mp hρ).1,
          (mem_filter.mp hρ).2.1⟩)
      omega
    have hsub : (Ev.filter fun ρ => ¬ (¬ (ρ ∈ F ∨ flip j ρ ∈ F) ∧ D.Adj ρ (flip j ρ))) ⊆
        (Ev.filter fun ρ => ρ ∈ F ∨ flip j ρ ∈ F) ∪ cSet F D j β := by
      intro ρ hρ
      obtain ⟨hρE, hn⟩ := mem_filter.mp hρ
      obtain ⟨he, hj⟩ := (mem_filter.mp hρE).2
      by_cases h1 : ρ ∈ F ∨ flip j ρ ∈ F
      · exact mem_union_left _ (mem_filter.mpr ⟨hρE, h1⟩)
      · have h2 : ¬ D.Adj ρ (flip j ρ) := fun h => hn ⟨h1, h⟩
        push Not at h1
        exact mem_union_right _ (mem_cSet.mpr ⟨he, hj, h1.1, h1.2, h2⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have : (Ev.filter fun ρ => ρ ∈ F ∨ flip j ρ ∈ F).card ≤ F.card := card_touch F j β
    omega
  -- bad rungs at the interfaces
  set Y := (Ev ×ˢ (univ : Finset (Cube Sᶜ.card))).filter fun p =>
    (IsEven p.2 ↔ q = true) ∧ ¬ origAdj P (assemble S (p.1, p.2)) (assemble S (flip j p.1, p.2))
  have hYcard : Y.card = ∑ ρ ∈ Ev, outsideCount P S ρ (flip j ρ) q := by
    rw [card_filter, sum_product]
    apply sum_congr rfl; intro ρ _
    simp only []
    rw [Finset.sum_boole]
    unfold outsideCount
    congr 1
  have hoc_le : ∀ ρ, outsideCount P S ρ (flip j ρ) q ≤ W := by
    intro ρ
    have := card_goodLabels P hm j q ρ; omega
  have hYbound : 64 * Y.card ≤ Ev.card * W + 64 * (3 * r) * W := by
    rw [hYcard, ← sum_filter_add_sum_filter_not Ev
      (fun ρ => ¬ (ρ ∈ F ∨ flip j ρ ∈ F) ∧ D.Adj ρ (flip j ρ)), mul_add]
    have h1 : 64 * ∑ ρ ∈ T₂, outsideCount P S ρ (flip j ρ) q ≤ T₂.card * W := by
      rw [mul_sum]
      calc ∑ ρ ∈ T₂, 64 * outsideCount P S ρ (flip j ρ) q ≤ ∑ _ρ ∈ T₂, W := by
            apply sum_le_sum; intro ρ hρ
            have hbl : Blocked P S ρ (flip j ρ) q := ((mem_filter.mp hρ).2.2).2.2.2.1
            unfold Blocked at hbl; exact hbl.le
        _ = T₂.card * W := by rw [sum_const, smul_eq_mul]
    have h2 : ∑ ρ ∈ Ev.filter (fun ρ => ¬ (¬ (ρ ∈ F ∨ flip j ρ ∈ F) ∧ D.Adj ρ (flip j ρ))),
        outsideCount P S ρ (flip j ρ) q ≤ (3 * r) * W := by
      calc _ ≤ ∑ _ρ ∈ Ev.filter (fun ρ => ¬ (¬ (ρ ∈ F ∨ flip j ρ ∈ F) ∧ D.Adj ρ (flip j ρ))), W :=
            sum_le_sum fun ρ _ => hoc_le ρ
        _ = _ * W := by rw [sum_const, smul_eq_mul]
        _ ≤ (3 * r) * W := Nat.mul_le_mul_right _ hrest
    have h3 : T₂.card ≤ Ev.card := card_le_card (filter_subset _ _)
    have h4 : T₂.card * W ≤ Ev.card * W := Nat.mul_le_mul_right _ h3
    nlinarith
  -- every exceptional label is an end of a bad rung
  have hsub : (univ.filter fun x : Cube n => inPhase I (phaseOf β q) x ∧
      (IsEven (bufProj S x) ↔ q = true) ∧ ¬ origAdj P x (flip I x)) ⊆
      Y.image (fun p => assemble S (p.1, p.2)) ∪ Y.image (fun p => assemble S (flip j p.1, p.2)) := by
    intro x hx
    obtain ⟨hph, hbuf, hno⟩ := (mem_filter.mp hx).2
    have hrow := (inPhase_iff_inBasePhase S j β q hbuf).mp hph
    set ρ := baseProj S x
    set a := bufProj S x
    have hx' : assemble S (ρ, a) = x := assemble_proj S x
    rcases hrow with ⟨he, hj⟩ | ⟨he, hj⟩
    · refine mem_union_left _ (mem_image.mpr ⟨(ρ, a), ?_, hx'⟩)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, he, hj⟩, mem_univ _⟩,
        by rw [← bufProj_assemble S (ρ, a), hx']; exact hbuf, ?_⟩
      rw [← flip_assemble, hx']; exact hno
    · have he' : IsEven (flip j ρ) := (isEven_flip j ρ).mpr he
      have hj' : flip j ρ j = β := by rw [flip_apply_self]; cases h : ρ j <;> cases β <;> simp_all
      refine mem_union_right _ (mem_image.mpr ⟨(flip j ρ, a), ?_, ?_⟩)
      · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, he', hj'⟩,
          mem_univ _⟩, by rw [← bufProj_assemble S (ρ, a), hx']; exact hbuf, ?_⟩
        simp only [flip_flip]
        have hfa : assemble S (flip j ρ, a) = flip I x := by rw [← hx', flip_assemble]
        rw [hfa, hx']; exact fun h => hno (origAdj_symm h)
      · simp only [flip_flip]; exact hx'
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  have h2n : 2 ^ n = 2 ^ S.card * (2 * W) := by
    rw [← pow_succ', Nat.sub_add_cancel hm, ← pow_add, hdm]
  have : 3072 * r ≤ 6 * 2 ^ S.card := by omega
  have hW1 : 1 ≤ W := Nat.one_le_two_pow
  rw [h2n]
  nlinarith

end Deficient3

end X1362
