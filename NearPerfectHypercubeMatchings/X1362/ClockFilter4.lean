import X1362.ClockFilter3

/-!
# The filter on open paths: all tests pass

`clock-opening.md` l. 62–68. A test uses the path variables of its own
labels and of the labels joined to them; each variable occurs in boundedly
many tests. The symmetric local lemma then gives one choice of phases and
orientations passing every source, target and row test.
-/

namespace X1362

open Finset

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Type*} [Fintype I] [DecidableEq I]

/-- The dependency degree is at most `|vbl k|` times the maximal occurrence. -/
lemma card_depNbr_le (vbl : I → Finset ι) {s : ℕ} (hs : ∀ i, (univ.filter fun j => i ∈ vbl j).card ≤ s)
    (k : I) : (depNbr vbl k).card ≤ (vbl k).card * s := by
  classical
  have hsub : depNbr vbl k ⊆ (vbl k).biUnion fun i => univ.filter fun j => i ∈ vbl j := by
    intro j hj
    unfold depNbr at hj
    obtain ⟨-, -, hd⟩ := mem_filter.mp hj
    rw [not_disjoint_iff] at hd
    obtain ⟨i, hij, hik⟩ := hd
    exact mem_biUnion.mpr ⟨i, hik, mem_filter.mpr ⟨mem_univ _, hij⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ i ∈ vbl k, (univ.filter fun j => i ∈ vbl j).card ≤ ∑ _i ∈ vbl k, s := sum_le_sum fun i _ => hs i
    _ = (vbl k).card * s := by rw [sum_const, smul_eq_mul]

end Count

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Fintype R] [DecidableEq R] {L : ℕ}
  [NeZero L] {P : SimpleGraph V} {Asrc : Finset V} {Rext : Finset R} {row : V → R}
  {w : V → V → ℝ} {η κ : ℝ}

lemma elig_update_ne {ω : V → Fin L × Bool} {i a b : V} (x : Fin L × Bool) (ha : rep P a ≠ i)
    (hb : rep P b ≠ i) : Elig P (Function.update ω i x) a b ↔ Elig P ω a b :=
  elig_congr (Function.update_of_ne ha _ _) (Function.update_of_ne hb _ _)

open Classical in
/-- **The filter.** -/
theorem clock_filter (h : FilterHyp P Asrc Rext row w η κ) (hη : 0 < η) {τ : ℝ} (hκ0 : 0 ≤ κ)
    (hτκ : κ < τ) {Δo Δi Rs : ℕ}
    (hdo : ∀ a, (univ.filter fun b => w a b ≠ 0).card ≤ Δo)
    (hdi : ∀ b, (univ.filter fun a => w a b ≠ 0).card ≤ Δi)
    (hrs : ∀ y, (univ.filter fun b => row b = y).card ≤ Rs)
    (hL : Real.exp 1 * Real.exp (-(τ - κ) ^ 2 / η) *
      ((((1 + Δo + Δi + Rs + Rs * Δi) * (6 + 2 * Δi + 4 * Δo) : ℕ) : ℝ) + 2) ≤ 1) :
    ∃ ω : V → Fin L × Bool, (∀ a ∈ Asrc, 1 / (2 * L) - τ ≤ sOut P w ω a) ∧
      (∀ b, sIn P w ω b ≤ 1 / (2 * L) * (∑ a, w a b) + τ) ∧
      (∀ y ∈ Rext, sRow P w row ω y ≤ 1 / (2 * L) * (∑ q ∈ arcsTo w row y, w q.1 q.2) + τ) := by
  set c : ℝ := 1 / (2 * L)
  set Nout : V → Finset V := fun a => univ.filter fun b => w a b ≠ 0
  set Nin : V → Finset V := fun b => univ.filter fun a => w a b ≠ 0
  set RowS : R → Finset V := fun y => univ.filter fun b => row b = y
  set E : V ⊕ (V ⊕ R) → (V → Fin L × Bool) → Prop := fun k ω => match k with
    | Sum.inl a => a ∈ Asrc ∧ sOut P w ω a < c - τ
    | Sum.inr (Sum.inl b) => c * (∑ a, w a b) + τ < sIn P w ω b
    | Sum.inr (Sum.inr y) => y ∈ Rext ∧ c * (∑ q ∈ arcsTo w row y, w q.1 q.2) + τ < sRow P w row ω y
  set vbl : V ⊕ (V ⊕ R) → Finset V := fun k => match k with
    | Sum.inl a => (insert a (Nout a)).image (rep P)
    | Sum.inr (Sum.inl b) => (insert b (Nin b)).image (rep P)
    | Sum.inr (Sum.inr y) => (RowS y ∪ (arcsTo w row y).image Prod.fst).image (rep P)
  -- determination
  have hdet : ∀ k, DetBy (Ω := fun _ : V => Fin L × Bool) (vbl k) (E k) := by
    intro k ω i x hi
    rcases k with a | b | y
    · have hsame : sOut P w (Function.update ω i x) a = sOut P w ω a := by
        unfold sOut; apply sum_congr rfl; intro b _
        by_cases hw : w a b = 0
        · simp [hw]
        · have ha : rep P a ≠ i := fun e => hi (mem_image.mpr ⟨a, mem_insert_self _ _, e⟩)
          have hb : rep P b ≠ i := fun e => hi (mem_image.mpr ⟨b, mem_insert_of_mem
            (mem_filter.mpr ⟨mem_univ _, hw⟩), e⟩)
          simp only [elig_update_ne x ha hb]
      simp only [E, hsame]
    · have hsame : sIn P w (Function.update ω i x) b = sIn P w ω b := by
        unfold sIn; apply sum_congr rfl; intro a _
        by_cases hw : w a b = 0
        · simp [hw]
        · have hb : rep P b ≠ i := fun e => hi (mem_image.mpr ⟨b, mem_insert_self _ _, e⟩)
          have ha : rep P a ≠ i := fun e => hi (mem_image.mpr ⟨a, mem_insert_of_mem
            (mem_filter.mpr ⟨mem_univ _, hw⟩), e⟩)
          simp only [elig_update_ne x ha hb]
      simp only [E, hsame]
    · have hsame : sRow P w row (Function.update ω i x) y = sRow P w row ω y := by
        unfold sRow; apply sum_congr rfl; intro q hq
        have ha : rep P q.1 ≠ i := fun e => hi (mem_image.mpr ⟨q.1, mem_union_right _
          (mem_image.mpr ⟨q, hq, rfl⟩), e⟩)
        have hb : rep P q.2 ≠ i := fun e => hi (mem_image.mpr ⟨q.2, mem_union_left _
          (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2.1⟩), e⟩)
        simp only [elig_update_ne x ha hb]
      simp only [E, hsame]
  -- probabilities
  have hsq : Real.exp (-τ ^ 2 / η) ≤ Real.exp (-(τ - κ) ^ 2 / η) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_right _ hη.le
    nlinarith
  have hτ : 0 < τ := lt_of_le_of_lt hκ0 hτκ
  have hq : ∀ k, pPr (unifP V L) (E k) ≤ Real.exp (-(τ - κ) ^ 2 / η) := by
    intro k
    rcases k with a | b | y
    · by_cases ha : a ∈ Asrc
      · refine le_trans (le_of_eq ?_) ((prob_out (L := L) h hη hτ ha).trans hsq)
        unfold pPr; congr 1; funext ω; simp only [E, ha, true_and, c]
      · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
        rw [show E (Sum.inl a) = fun _ => False from funext fun ω => by simp [E, ha]]
        exact pPr_false'
    · exact (prob_in (L := L) h hη hτ b).trans hsq
    · by_cases hy : y ∈ Rext
      · refine le_trans (le_of_eq ?_) (prob_row (L := L) h hη hκ0 hτκ hy)
        unfold pPr; congr 1; funext ω; simp only [E, hy, true_and, c]
      · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
        rw [show E (Sum.inr (Sum.inr y)) = fun _ => False from funext fun ω => by simp [E, hy]]
        exact pPr_false'
  -- degrees
  have hFi : ∀ i, (univ.filter fun v => rep P v = i).card ≤ 2 := fun i => card_rep_fiber_le h.pm i
  have harcs : ∀ y, (arcsTo w row y).card ≤ Rs * Δi := by
    intro y
    have hsub : arcsTo w row y ⊆ (RowS y).biUnion fun b => (Nin b).image fun a => (a, b) := by
      intro q hq
      obtain ⟨-, h1, h2⟩ := mem_filter.mp hq
      exact mem_biUnion.mpr ⟨q.2, mem_filter.mpr ⟨mem_univ _, h1⟩,
        mem_image.mpr ⟨q.1, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ b ∈ RowS y, ((Nin b).image fun a => (a, b)).card ≤ ∑ _b ∈ RowS y, Δi :=
          sum_le_sum fun b _ => card_image_le.trans (hdi b)
      _ = (RowS y).card * Δi := by rw [sum_const, smul_eq_mul]
      _ ≤ Rs * Δi := Nat.mul_le_mul_right _ (hrs y)
  have hvbl : ∀ k, (vbl k).card ≤ 1 + Δo + Δi + Rs + Rs * Δi := by
    intro k
    rcases k with a | b | y
    · have h1 := card_image_le (s := insert a (Nout a)) (f := rep P)
      have h2 := card_insert_le a (Nout a)
      have h3 : (Nout a).card ≤ Δo := hdo a
      simp only [vbl]; omega
    · have h1 := card_image_le (s := insert b (Nin b)) (f := rep P)
      have h2 := card_insert_le b (Nin b)
      have h3 : (Nin b).card ≤ Δi := hdi b
      simp only [vbl]; omega
    · have h1 := card_image_le (s := RowS y ∪ (arcsTo w row y).image Prod.fst) (f := rep P)
      have h2 := card_union_le (RowS y) ((arcsTo w row y).image Prod.fst)
      have h3 := (card_image_le (s := arcsTo w row y) (f := Prod.fst)).trans (harcs y)
      have h4 : (RowS y).card ≤ Rs := hrs y
      simp only [vbl]; omega
  have hocc : ∀ i, (univ.filter fun k => i ∈ vbl k).card ≤ 6 + 2 * Δi + 4 * Δo := by
    intro i
    set Fi := univ.filter fun v => rep P v = i
    have hA : (univ.filter fun a => i ∈ vbl (Sum.inl a)).card ≤ 2 + 2 * Δi := by
      have hsub : (univ.filter fun a => i ∈ vbl (Sum.inl a)) ⊆ Fi ∪ Fi.biUnion Nin := by
        intro a ha
        obtain ⟨v, hv, hvi⟩ := mem_image.mp (mem_filter.mp ha).2
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hvi⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hvi⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩⟩)
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      have : (Fi.biUnion Nin).card ≤ 2 * Δi := by
        refine card_biUnion_le.trans ?_
        calc ∑ v ∈ Fi, (Nin v).card ≤ ∑ _v ∈ Fi, Δi := sum_le_sum fun v _ => hdi v
          _ = Fi.card * Δi := by rw [sum_const, smul_eq_mul]
          _ ≤ 2 * Δi := Nat.mul_le_mul_right _ (hFi i)
      have : Fi.card ≤ 2 := hFi i
      omega
    have hB : (univ.filter fun b => i ∈ vbl (Sum.inr (Sum.inl b))).card ≤ 2 + 2 * Δo := by
      have hsub : (univ.filter fun b => i ∈ vbl (Sum.inr (Sum.inl b))) ⊆ Fi ∪ Fi.biUnion Nout := by
        intro b hb
        obtain ⟨v, hv, hvi⟩ := mem_image.mp (mem_filter.mp hb).2
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hvi⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hvi⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩⟩)
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      have : (Fi.biUnion Nout).card ≤ 2 * Δo := by
        refine card_biUnion_le.trans ?_
        calc ∑ v ∈ Fi, (Nout v).card ≤ ∑ _v ∈ Fi, Δo := sum_le_sum fun v _ => hdo v
          _ = Fi.card * Δo := by rw [sum_const, smul_eq_mul]
          _ ≤ 2 * Δo := Nat.mul_le_mul_right _ (hFi i)
      have : Fi.card ≤ 2 := hFi i
      omega
    have hC : (univ.filter fun y => i ∈ vbl (Sum.inr (Sum.inr y))).card ≤ 2 + 2 * Δo := by
      have hsub : (univ.filter fun y => i ∈ vbl (Sum.inr (Sum.inr y))) ⊆
          (Fi ∪ Fi.biUnion Nout).image row := by
        intro y hy
        obtain ⟨v, hv, hvi⟩ := mem_image.mp (mem_filter.mp hy).2
        have hvF : v ∈ Fi := mem_filter.mpr ⟨mem_univ _, hvi⟩
        rcases mem_union.mp hv with hv | hv
        · exact mem_image.mpr ⟨v, mem_union_left _ hvF, (mem_filter.mp hv).2⟩
        · obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
          obtain ⟨-, h1, h2⟩ := mem_filter.mp hq
          exact mem_image.mpr ⟨q.2, mem_union_right _ (mem_biUnion.mpr ⟨q.1, hvF,
            mem_filter.mpr ⟨mem_univ _, h2⟩⟩), h1⟩
      refine (card_le_card hsub).trans (card_image_le.trans ((card_union_le _ _).trans ?_))
      have : (Fi.biUnion Nout).card ≤ 2 * Δo := by
        refine card_biUnion_le.trans ?_
        calc ∑ v ∈ Fi, (Nout v).card ≤ ∑ _v ∈ Fi, Δo := sum_le_sum fun v _ => hdo v
          _ = Fi.card * Δo := by rw [sum_const, smul_eq_mul]
          _ ≤ 2 * Δo := Nat.mul_le_mul_right _ (hFi i)
      have : Fi.card ≤ 2 := hFi i
      omega
    have hsplit : (univ.filter fun k => i ∈ vbl k).card =
        (univ.filter fun a => i ∈ vbl (Sum.inl a)).card +
        ((univ.filter fun b => i ∈ vbl (Sum.inr (Sum.inl b))).card +
          (univ.filter fun y => i ∈ vbl (Sum.inr (Sum.inr y))).card) := by
      simp only [card_filter]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rw [hsplit]; omega
  have hdeg : ∀ k, (depNbr vbl k).card ≤ (1 + Δo + Δi + Rs + Rs * Δi) * (6 + 2 * Δi + 4 * Δo) :=
    fun k => (card_depNbr_le vbl hocc k).trans (Nat.mul_le_mul_right _ (hvbl k))
  obtain ⟨ω, hω⟩ := lll_symm (Ω := fun _ : V => Fin L × Bool) unifP_nonneg unifP_sum hdet hdeg hq hL
  refine ⟨ω, fun a ha => ?_, fun b => ?_, fun y hy => ?_⟩
  · have := hω (Sum.inl a); simp only [E, not_and, not_lt] at this; exact this ha
  · have := hω (Sum.inr (Sum.inl b)); simp only [E, not_lt] at this; exact this
  · have := hω (Sum.inr (Sum.inr y)); simp only [E, not_and, not_lt] at this; exact this hy

end X1362
