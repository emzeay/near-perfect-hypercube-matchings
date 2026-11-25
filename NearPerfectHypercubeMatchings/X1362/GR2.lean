import Mathlib

/-!
# Grid rounding, part 2: reduction of a bipartite weight to a forest

Survivor-capacity section, paragraph "Round the concentrated edge weights to
the grid of denominator `q`" ("Cancel positive support cycles by alternating
additions and subtractions ... until a forest remains, keeping all degree
sums. This still uses only the old support.").

We do the cycle cancellation on the real weights *before* rounding; rounding
(`GR3`) only shrinks the support, and the forest certificate is monotone.

* `IsCirc E s`: `s` is a real weight supported on the edge set `E` with all
  row and column sums zero (a signed combination of alternating cycles).
* `RankCert E r`: a rank function in which every vertex has at most one
  `E`-neighbour of smaller rank and no neighbour of equal rank; this is the
  rooted-forest certificate (`rooted_of_rank`).
* `exists_circ`: if no vertex has `E`-degree one, a nonzero `IsCirc` exists
  (dimension count on the incidence map).
* `rank_of_noCirc`: leaf peeling gives a `RankCert` when no nonzero circulation
  exists.
* `forest_reduce`: cancel circulations until none is left, keeping all row and
  column sums, nonnegativity and the support inclusion.
-/

namespace X1362.GR

open Finset

set_option linter.unusedSectionVars false

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A zero-sum signed weight supported on `E`. -/
def IsCirc (E : Finset (A × B)) (s : A → B → ℝ) : Prop :=
  (∀ a b, (a, b) ∉ E → s a b = 0) ∧ (∀ a, ∑ b, s a b = 0) ∧ (∀ b, ∑ a, s a b = 0)

/-- `E` carries no nonzero circulation. -/
def NoCirc (E : Finset (A × B)) : Prop := ∀ s, IsCirc E s → s = 0

/-- A rank certificate of acyclicity: no edge joins equal ranks, and each
vertex has at most one neighbour of smaller rank. -/
def RankCert (E : Finset (A × B)) (r : A ⊕ B → ℕ) : Prop :=
  (∀ a b, (a, b) ∈ E → r (Sum.inl a) ≠ r (Sum.inr b)) ∧
  (∀ a b b', (a, b) ∈ E → (a, b') ∈ E → r (Sum.inr b) < r (Sum.inl a) →
      r (Sum.inr b') < r (Sum.inl a) → b = b') ∧
  (∀ b a a', (a, b) ∈ E → (a', b) ∈ E → r (Sum.inl a) < r (Sum.inr b) →
      r (Sum.inl a') < r (Sum.inr b) → a = a')

lemma RankCert.mono {E E' : Finset (A × B)} {r : A ⊕ B → ℕ} (h : RankCert E r)
    (hs : E' ⊆ E) : RankCert E' r :=
  ⟨fun a b hab => h.1 a b (hs hab), fun a b b' h1 h2 => h.2.1 a b b' (hs h1) (hs h2),
   fun b a a' h1 h2 => h.2.2 b a a' (hs h1) (hs h2)⟩

lemma NoCirc.mono {E E' : Finset (A × B)} (h : NoCirc E) (hs : E' ⊆ E) : NoCirc E' :=
  fun s hs' => h s ⟨fun a b hab => hs'.1 a b (fun h' => hab (hs h')), hs'.2.1, hs'.2.2⟩

/-- **Without leaves there is a circulation.** If `E` is nonempty and no
vertex has `E`-degree exactly one, then `E` carries a nonzero circulation. -/
lemma exists_circ (E : Finset (A × B)) (hne : E.Nonempty)
    (hA : ∀ a, (E.filter fun x => x.1 = a).card ≠ 1)
    (hB : ∀ b, (E.filter fun x => x.2 = b).card ≠ 1) :
    ∃ s, IsCirc E s ∧ s ≠ 0 := by
  classical
  set TA := E.image Prod.fst with hTAdef
  set TB := E.image Prod.snd with hTBdef
  have hTA : 2 * TA.card ≤ E.card := by
    rw [card_eq_sum_card_image Prod.fst E]
    calc 2 * TA.card = ∑ _a ∈ TA, 2 := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        have h1 : 1 ≤ (E.filter fun y => y.1 = x.1).card :=
          card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
        have := hA x.1
        omega
  have hTB : 2 * TB.card ≤ E.card := by
    rw [card_eq_sum_card_image Prod.snd E]
    calc 2 * TB.card = ∑ _b ∈ TB, 2 := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
        have h1 : 1 ≤ (E.filter fun y => y.2 = x.2).card :=
          card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
        have := hB x.2
        omega
  obtain ⟨x0, hx0⟩ := hne
  set b0 := x0.2
  have hb0 : b0 ∈ TB := mem_image_of_mem _ hx0
  set TB' := TB.erase b0
  have hTB' : TB'.card = TB.card - 1 := card_erase_of_mem hb0
  have hTBpos : 1 ≤ TB.card := card_pos.mpr ⟨b0, hb0⟩
  -- extension by zero
  let ext : (E → ℝ) → A → B → ℝ := fun σ a b => if h : (a, b) ∈ E then σ ⟨(a, b), h⟩ else 0
  have hext_add : ∀ σ τ a b, ext (σ + τ) a b = ext σ a b + ext τ a b := by
    intro σ τ a b; simp only [ext]; split_ifs <;> simp
  have hext_smul : ∀ (c : ℝ) σ a b, ext (c • σ) a b = c * ext σ a b := by
    intro c σ a b; simp only [ext]; split_ifs <;> simp
  let Φ : (E → ℝ) →ₗ[ℝ] (TA → ℝ) × (TB' → ℝ) :=
    { toFun := fun σ => (fun a => ∑ b, ext σ a.1 b, fun b => ∑ a, ext σ a b.1)
      map_add' := by
        intro σ τ
        refine Prod.ext (funext fun a => ?_) (funext fun b => ?_) <;>
          simp [hext_add, sum_add_distrib]
      map_smul' := by
        intro c σ
        refine Prod.ext (funext fun a => ?_) (funext fun b => ?_) <;>
          simp [hext_smul, mul_sum] }
  have hrank : Module.finrank ℝ ((TA → ℝ) × (TB' → ℝ)) < Module.finrank ℝ (E → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hTB']
    omega
  obtain ⟨σ, hσ, hσ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hrank)
  rw [LinearMap.mem_ker] at hσ
  have hrow : ∀ a ∈ TA, ∑ b, ext σ a b = 0 := fun a ha =>
    congrFun (congrArg Prod.fst hσ) ⟨a, ha⟩
  have hcol : ∀ b ∈ TB', ∑ a, ext σ a b = 0 := fun b hb =>
    congrFun (congrArg Prod.snd hσ) ⟨b, hb⟩
  have hoff : ∀ a b, (a, b) ∉ E → ext σ a b = 0 := by
    intro a b h; simp [ext, h]
  have hrow' : ∀ a, ∑ b, ext σ a b = 0 := by
    intro a
    by_cases ha : a ∈ TA
    · exact hrow a ha
    · apply sum_eq_zero; intro b _
      apply hoff; intro h; exact ha (mem_image.mpr ⟨(a, b), h, rfl⟩)
  have hcol' : ∀ b, b ≠ b0 → ∑ a, ext σ a b = 0 := by
    intro b hb
    by_cases hbT : b ∈ TB
    · exact hcol b (mem_erase.mpr ⟨hb, hbT⟩)
    · apply sum_eq_zero; intro a _
      apply hoff; intro h; exact hbT (mem_image.mpr ⟨(a, b), h, rfl⟩)
  refine ⟨ext σ, ⟨hoff, hrow', fun b => ?_⟩, ?_⟩
  · by_cases hb : b = b0
    · have htot : ∑ b, ∑ a, ext σ a b = 0 := by
        rw [sum_comm]; exact sum_eq_zero fun a _ => hrow' a
      rw [sum_eq_single b0 (fun b _ hb => hcol' b hb) (fun h => absurd (mem_univ _) h)] at htot
      rw [hb]; exact htot
    · exact hcol' b hb
  · intro h
    apply hσ0
    funext e
    have := congrFun (congrFun h e.1.1) e.1.2
    simpa [ext, e.2] using this

/-- **Leaf peeling.** An edge set without nonzero circulation has a rank
certificate. -/
theorem rank_of_noCirc : ∀ E : Finset (A × B), NoCirc E → ∃ r, RankCert E r := by
  intro E
  induction E using Finset.strongInduction with
  | H E ih =>
  intro hE
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, by simp [RankCert]⟩
  by_cases hleaf : (∃ a, (E.filter fun x => x.1 = a).card = 1) ∨
      (∃ b, (E.filter fun x => x.2 = b).card = 1)
  swap
  · push Not at hleaf
    obtain ⟨s, hs, hs0⟩ := exists_circ E hne hleaf.1 hleaf.2
    exact absurd (hE s hs) hs0
  rcases hleaf with ⟨a, ha⟩ | ⟨b, hb⟩
  · obtain ⟨x, hx⟩ := card_eq_one.mp ha
    have hxmem : x ∈ E.filter fun x => x.1 = a := by rw [hx]; exact mem_singleton_self x
    have hxE : x ∈ E := (mem_filter.mp hxmem).1
    have hxa : x.1 = a := (mem_filter.mp hxmem).2
    obtain ⟨r', hr'⟩ := ih (E.erase x) (erase_ssubset hxE) (hE.mono (erase_subset x E))
    set M := univ.sup r'
    have hM : ∀ v, r' v ≤ M := fun v => le_sup (mem_univ v)
    have hfib : ∀ b, (a, b) ∈ E → (a, b) = x := fun b hb => by
      have : (a, b) ∈ E.filter (fun x => x.1 = a) := mem_filter.mpr ⟨hb, rfl⟩
      rw [hx] at this; exact mem_singleton.mp this
    have hEr : ∀ a1 b1, a1 ≠ a → (a1, b1) ∈ E → (a1, b1) ∈ E.erase x := by
      intro a1 b1 h h1
      refine mem_erase.mpr ⟨fun he => h ?_, h1⟩
      rw [← he] at hxa; exact hxa
    refine ⟨fun v => if v = Sum.inl a then M + 1 else r' v, ?_, ?_, ?_⟩
    · intro a1 b1 h1
      by_cases h : a1 = a
      · subst h; have := hM (Sum.inr b1); simp; omega
      · simpa [h] using hr'.1 a1 b1 (hEr a1 b1 h h1)
    · intro a1 b1 b1' h1 h2 hl1 hl2
      by_cases h : a1 = a
      · subst h
        have e1 := hfib b1 h1; have e2 := hfib b1' h2
        rw [← e2] at e1; exact (Prod.mk.inj e1).2
      · simp only [Sum.inl.injEq, h, ↓reduceIte, reduceCtorEq] at hl1 hl2
        exact hr'.2.1 a1 b1 b1' (hEr a1 b1 h h1) (hEr a1 b1' h h2) hl1 hl2
    · intro b1 a1 a1' h1 h2 hl1 hl2
      have hM1 := hM (Sum.inr b1)
      have ha1 : a1 ≠ a := by
        rintro rfl; simp at hl1; omega
      have ha1' : a1' ≠ a := by
        rintro rfl; simp at hl2; omega
      simp only [Sum.inl.injEq, ha1, ha1', ↓reduceIte, reduceCtorEq] at hl1 hl2
      exact hr'.2.2 b1 a1 a1' (hEr a1 b1 ha1 h1) (hEr a1' b1 ha1' h2) hl1 hl2
  · obtain ⟨x, hx⟩ := card_eq_one.mp hb
    have hxmem : x ∈ E.filter fun x => x.2 = b := by rw [hx]; exact mem_singleton_self x
    have hxE : x ∈ E := (mem_filter.mp hxmem).1
    have hxb : x.2 = b := (mem_filter.mp hxmem).2
    obtain ⟨r', hr'⟩ := ih (E.erase x) (erase_ssubset hxE) (hE.mono (erase_subset x E))
    set M := univ.sup r'
    have hM : ∀ v, r' v ≤ M := fun v => le_sup (mem_univ v)
    have hfib : ∀ a, (a, b) ∈ E → (a, b) = x := fun a ha => by
      have : (a, b) ∈ E.filter (fun x => x.2 = b) := mem_filter.mpr ⟨ha, rfl⟩
      rw [hx] at this; exact mem_singleton.mp this
    have hEr : ∀ a1 b1, b1 ≠ b → (a1, b1) ∈ E → (a1, b1) ∈ E.erase x := by
      intro a1 b1 h h1
      refine mem_erase.mpr ⟨fun he => h ?_, h1⟩
      rw [← he] at hxb; exact hxb
    refine ⟨fun v => if v = Sum.inr b then M + 1 else r' v, ?_, ?_, ?_⟩
    · intro a1 b1 h1
      by_cases h : b1 = b
      · subst h; have := hM (Sum.inl a1); simp; omega
      · simpa [h] using hr'.1 a1 b1 (hEr a1 b1 h h1)
    · intro a1 b1 b1' h1 h2 hl1 hl2
      have hM1 := hM (Sum.inl a1)
      have hb1 : b1 ≠ b := by
        rintro rfl; simp at hl1; omega
      have hb1' : b1' ≠ b := by
        rintro rfl; simp at hl2; omega
      simp only [Sum.inr.injEq, hb1, hb1', ↓reduceIte, reduceCtorEq] at hl1 hl2
      exact hr'.2.1 a1 b1 b1' (hEr a1 b1 hb1 h1) (hEr a1 b1' hb1' h2) hl1 hl2
    · intro b1 a1 a1' h1 h2 hl1 hl2
      by_cases h : b1 = b
      · subst h
        have e1 := hfib a1 h1; have e2 := hfib a1' h2
        rw [← e2] at e1; exact (Prod.mk.inj e1).1
      · simp only [Sum.inr.injEq, h, ↓reduceIte, reduceCtorEq] at hl1 hl2
        exact hr'.2.2 b1 a1 a1' (hEr a1 b1 h h1) (hEr a1' b1 h h2) hl1 hl2

/-- The support of a weight. -/
noncomputable def supp (w : A → B → ℝ) : Finset (A × B) := univ.filter fun x => w x.1 x.2 ≠ 0

lemma mem_supp {w : A → B → ℝ} {a : A} {b : B} : (a, b) ∈ supp w ↔ w a b ≠ 0 := by
  simp [supp]

/-- **Cycle cancellation.** A nonnegative bipartite weight can be replaced by
one with the same row and column sums, inside the old support, whose support
has a rank (rooted-forest) certificate. -/
theorem forest_reduce (w : A → B → ℝ) (hw : ∀ a b, 0 ≤ w a b) :
    ∃ w' : A → B → ℝ, (∀ a b, 0 ≤ w' a b) ∧ supp w' ⊆ supp w ∧
      (∀ a, ∑ b, w' a b = ∑ b, w a b) ∧ (∀ b, ∑ a, w' a b = ∑ a, w a b) ∧
      ∃ r, RankCert (supp w') r := by
  suffices H : ∀ N, ∀ w : A → B → ℝ, (∀ a b, 0 ≤ w a b) → (supp w).card = N →
      ∃ w' : A → B → ℝ, (∀ a b, 0 ≤ w' a b) ∧ supp w' ⊆ supp w ∧
        (∀ a, ∑ b, w' a b = ∑ b, w a b) ∧ (∀ b, ∑ a, w' a b = ∑ a, w a b) ∧
        ∃ r, RankCert (supp w') r from H _ w hw rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro w hw hN
  by_cases hnc : NoCirc (supp w)
  · exact ⟨w, hw, subset_rfl, fun _ => rfl, fun _ => rfl, rank_of_noCirc _ hnc⟩
  simp only [NoCirc, not_forall] at hnc
  obtain ⟨s, hs, hs0⟩ := hnc
  have hneg : ∃ s', IsCirc (supp w) s' ∧ ∃ x : A × B, s' x.1 x.2 < 0 := by
    obtain ⟨a, b, hab⟩ : ∃ a b, s a b ≠ 0 := by
      by_contra h; push Not at h; exact hs0 (funext fun a => funext fun b => h a b)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨s, hs, (a, b), h⟩
    · refine ⟨-s, ⟨fun a b h' => by simp [hs.1 a b h'], fun a => by simp [hs.2.1 a],
        fun b => by simp [hs.2.2 b]⟩, (a, b), by simpa using h⟩
  clear hs hs0 s
  obtain ⟨s, hs, x0, hx0⟩ := hneg
  have hins : ∀ a b, s a b ≠ 0 → (a, b) ∈ supp w := by
    intro a b h; by_contra h'; exact h (hs.1 a b h')
  set Nn := (supp w).filter fun x => s x.1 x.2 < 0
  have hx0N : x0 ∈ Nn := mem_filter.mpr ⟨hins _ _ (ne_of_lt hx0), hx0⟩
  obtain ⟨y, hyN, hymin⟩ := Nn.exists_min_image (fun x => w x.1 x.2 / (-s x.1 x.2)) ⟨x0, hx0N⟩
  have hys : s y.1 y.2 < 0 := (mem_filter.mp hyN).2
  set t := w y.1 y.2 / (-s y.1 y.2) with ht
  have ht0 : 0 ≤ t := div_nonneg (hw _ _) (by linarith)
  set w2 : A → B → ℝ := fun a b => w a b + t * s a b with hw2def
  have hw2 : ∀ a b, 0 ≤ w2 a b := by
    intro a b
    by_cases hsab : s a b < 0
    · have hin : (a, b) ∈ Nn := mem_filter.mpr ⟨hins _ _ (ne_of_lt hsab), hsab⟩
      have h1 := hymin (a, b) hin
      have h2 : t * (-s a b) ≤ w a b := by
        rw [le_div_iff₀ (by linarith)] at h1; exact h1
      simp only [w2]; nlinarith
    · push Not at hsab; simp only [w2]; nlinarith [hw a b]
  have hy0 : w2 y.1 y.2 = 0 := by
    have hne : s y.1 y.2 ≠ 0 := ne_of_lt hys
    simp only [w2, t]
    field_simp
    ring
  have hsub : supp w2 ⊆ (supp w).erase y := by
    intro x hx
    have hx' : w2 x.1 x.2 ≠ 0 := (mem_filter.mp hx).2
    refine mem_erase.mpr ⟨fun h => hx' (by rw [h]; exact hy0), ?_⟩
    by_contra h
    apply hx'
    have hsx : s x.1 x.2 = 0 := hs.1 x.1 x.2 h
    have hwx : w x.1 x.2 = 0 := by
      by_contra h'; exact h (mem_supp.mpr h')
    simp only [w2, hsx, hwx, mul_zero, add_zero]
  have hcard : (supp w2).card < N := by
    rw [← hN]
    calc _ ≤ ((supp w).erase y).card := card_le_card hsub
      _ < _ := card_erase_lt_of_mem (mem_filter.mp hyN).1
  obtain ⟨w', hw'0, hw's, hrow, hcol, hr⟩ := ih _ hcard w2 hw2 rfl
  refine ⟨w', hw'0, hw's.trans (hsub.trans (erase_subset _ _)), fun a => ?_, fun b => ?_, hr⟩
  · rw [hrow a]; simp only [w2, sum_add_distrib, ← mul_sum, hs.2.1 a, mul_zero, add_zero]
  · rw [hcol b]; simp only [w2, sum_add_distrib, ← mul_sum, hs.2.2 b, mul_zero, add_zero]

/-- Adjacency in the bipartite graph with edge set `E` on `A ⊕ B`. -/
def EAdj (E : Finset (A × B)) : A ⊕ B → A ⊕ B → Prop
  | Sum.inl a, Sum.inr b => (a, b) ∈ E
  | Sum.inr b, Sum.inl a => (a, b) ∈ E
  | _, _ => False

/-- **A rooting from a rank certificate.** The parent of a vertex is its
unique neighbour of smaller rank; the rank is the depth. -/
theorem rooted_of_rank {E : Finset (A × B)} {r : A ⊕ B → ℕ} (h : RankCert E r) :
    ∃ par : A ⊕ B → Option (A ⊕ B),
      (∀ v u, par v = some u → r u < r v ∧ EAdj E u v) ∧
      ∀ a b, (a, b) ∈ E →
        par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a) := by
  classical
  let par : A ⊕ B → Option (A ⊕ B) := fun v => match v with
    | Sum.inl a => if hb : ∃ b, (a, b) ∈ E ∧ r (Sum.inr b) < r (Sum.inl a) then
        some (Sum.inr hb.choose) else none
    | Sum.inr b => if ha : ∃ a, (a, b) ∈ E ∧ r (Sum.inl a) < r (Sum.inr b) then
        some (Sum.inl ha.choose) else none
  refine ⟨par, ?_, ?_⟩
  · intro v u hv
    rcases v with a | b
    · simp only [par] at hv
      split_ifs at hv with hb
      obtain rfl := Option.some.inj hv
      exact ⟨hb.choose_spec.2, hb.choose_spec.1⟩
    · simp only [par] at hv
      split_ifs at hv with ha
      obtain rfl := Option.some.inj hv
      exact ⟨ha.choose_spec.2, ha.choose_spec.1⟩
  · intro a b hab
    rcases lt_or_gt_of_ne (h.1 a b hab) with hlt | hlt
    · right
      have he : ∃ a', (a', b) ∈ E ∧ r (Sum.inl a') < r (Sum.inr b) := ⟨a, hab, hlt⟩
      simp only [par, he, ↓reduceDIte]
      rw [h.2.2 b _ _ he.choose_spec.1 hab he.choose_spec.2 hlt]
    · left
      have he : ∃ b', (a, b') ∈ E ∧ r (Sum.inr b') < r (Sum.inl a) := ⟨b, hab, hlt⟩
      simp only [par, he, ↓reduceDIte]
      rw [h.2.1 a _ _ he.choose_spec.1 hab he.choose_spec.2 hlt]

end X1362.GR
