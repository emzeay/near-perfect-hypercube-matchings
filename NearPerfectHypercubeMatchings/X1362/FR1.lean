import X1362.ProbLLL
import X1362.ClockFilter1

/-!
# Flat reserve, part 1: the local lemma with conditional bounds

`X1362-proof.md` l. 2754–2775 ("The conditional bound for a single flag then
gives probability at most `2ρ` that it is set, conditional on all tests
succeeding. Conditional expectations bound ... Markov's inequality ...").

* `lll_peel`, `lll_claim`: the two steps of the local lemma, exposed
  (copied from the proof of `lll`).
* **`lll_cond`**: for an event `A` determined by the coordinates `T`,
  `Pr(A ∧ no bad event) · ∏_{k meets T} (1 - x_k) ≤ Pr(A) · Pr(no bad event)`.
* **`lll_symm_cond`**: the symmetric version (`x_k = 1/(Δ+2)`): if at most
  `Δ` events meet `T`, then `Pr(A ∧ no bad event) ≤ e · Pr(A) · Pr(no bad event)`.
* `bernF`: independent Bernoulli(`ρ`) flags.
* **`lll_avg`**: Bernoulli flags, bad events with the symmetric local lemma
  condition, every flag in at most `Δ` events. Then for any finite family of
  counting functionals `Z_j(ω) = #{b ∈ items j : some flag of B b is set}`,
  `j < m`, there is an outcome avoiding all bad events with
  `Z_j ≤ m · e · ρ · Σ_{b ∈ items j} |B b|` for every `j`.
  (This is the conditional-expectation-plus-Markov step; the manuscript's
  constant `2ρ` becomes `e ρ`.)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace X1362

open Finset

section Cond

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)]
variable {p : ∀ i, Ω i → ℝ} {I : Type*} [Fintype I] [DecidableEq I]
  {E : I → (∀ i, Ω i) → Prop} {vbl : I → Finset ι}

open Classical in
/-- The peeling step of the local lemma. -/
lemma lll_peel (hp0 : ∀ i x, 0 ≤ p i x) (x : I → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1) :
    ∀ (S₀ T : Finset I), Disjoint S₀ T →
      (∀ S', S₀ ⊆ S' → S' ⊆ S₀ ∪ T → ∀ k, k ∈ T → k ∉ S' →
        pPr p (fun ω => E k ω ∧ avoidAll E S' ω) ≤ x k * pPr p (avoidAll E S')) →
      (∏ j ∈ T, (1 - x j)) * pPr p (avoidAll E S₀) ≤ pPr p (avoidAll E (S₀ ∪ T)) := by
  intro S₀ T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | insert j T hjT ih =>
    intro hdisj hC
    have hdisj' : Disjoint S₀ T := Finset.disjoint_of_subset_right (subset_insert _ _) hdisj
    have hjS : j ∉ S₀ ∪ T := by
      rw [mem_union, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hdisj h (mem_insert_self j T), hjT⟩
    have hIH := ih hdisj' (fun S' h1 h2 k hk hkS => hC S' h1 (h2.trans (union_subset_union_right
      (subset_insert _ _))) k (mem_insert_of_mem hk) hkS)
    have hCj := hC (S₀ ∪ T) subset_union_left (union_subset_union_right (subset_insert _ _)) j
      (mem_insert_self j T) hjS
    have hsplit := pPr_split (p := p) (avoidAll E (S₀ ∪ T)) (E j)
    have heq : pPr p (fun ω => avoidAll E (S₀ ∪ T) ω ∧ ¬ E j ω) =
        pPr p (avoidAll E (S₀ ∪ insert j T)) := by
      congr 1; funext ω; apply propext
      unfold avoidAll
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases mem_union.mp hi with h | h
        · exact h1 i (mem_union_left _ h)
        · rcases mem_insert.mp h with rfl | h
          · exact h2
          · exact h1 i (mem_union_right _ h)
      · intro h
        exact ⟨fun i hi => h i (union_subset_union_right (subset_insert _ _) hi),
          h j (mem_union_right _ (mem_insert_self j T))⟩
    have hcomm : pPr p (fun ω => avoidAll E (S₀ ∪ T) ω ∧ E j ω) =
        pPr p (fun ω => E j ω ∧ avoidAll E (S₀ ∪ T) ω) := by
      congr 1; funext ω; exact propext and_comm
    rw [prod_insert hjT]
    have hxj := hx j
    have hnn := pPr_nonneg hp0 (avoidAll E S₀)
    have hprod : 0 ≤ ∏ i ∈ T, (1 - x i) := prod_nonneg fun i _ => by linarith [(hx i).2]
    calc (1 - x j) * (∏ i ∈ T, (1 - x i)) * pPr p (avoidAll E S₀)
        = (1 - x j) * ((∏ i ∈ T, (1 - x i)) * pPr p (avoidAll E S₀)) := by ring
      _ ≤ (1 - x j) * pPr p (avoidAll E (S₀ ∪ T)) :=
          mul_le_mul_of_nonneg_left hIH (by linarith)
      _ ≤ pPr p (avoidAll E (S₀ ∪ insert j T)) := by
          rw [← heq]; linarith

open Classical in
/-- The main claim of the local lemma. -/
lemma lll_claim (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (hdet : ∀ k, DetBy (vbl k) (E k)) (x : I → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (hb : ∀ k, pPr p (E k) ≤ x k * ∏ j ∈ depNbr vbl k, (1 - x j)) :
    ∀ S : Finset I, ∀ k ∉ S,
      pPr p (fun ω => E k ω ∧ avoidAll E S ω) ≤ x k * pPr p (avoidAll E S) := by
  have key : ∀ n, ∀ S : Finset I, S.card = n → ∀ k ∉ S,
      pPr p (fun ω => E k ω ∧ avoidAll E S ω) ≤ x k * pPr p (avoidAll E S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro S hSn k hkS
    set S₁ := S.filter fun j => j ∈ depNbr vbl k
    set S₂ := S.filter fun j => j ∉ depNbr vbl k
    have hS : S₂ ∪ S₁ = S := by
      ext j; simp only [S₁, S₂, mem_union, mem_filter]; tauto
    have hdisj12 : Disjoint S₂ S₁ := Finset.disjoint_filter.mpr fun j _ h1 h2 => h1 h2
    have hvbl : Disjoint (vbl k) (S₂.biUnion vbl) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      obtain ⟨hjS, hjN⟩ := mem_filter.mp hj
      have hjk : j ≠ k := fun h => hkS (h ▸ hjS)
      by_contra hnd
      apply hjN
      unfold depNbr
      exact mem_filter.mpr ⟨mem_univ _, hjk, fun h => hnd h.symm⟩
    have hind := pPr_and_indep hp1 hvbl (hdet k) (avoidAll_detBy hdet S₂)
    have h1 : pPr p (fun ω => E k ω ∧ avoidAll E S ω) ≤
        pPr p (fun ω => E k ω ∧ avoidAll E S₂ ω) :=
      pPr_mono hp0 fun ω ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 j (mem_filter.mp hj).1⟩
    have hpeel := lll_peel hp0 x hx S₂ S₁ hdisj12 (fun S' h1 h2 k' hk' hk'S => by
      have hlt : S'.card < n := by
        rw [← hSn]
        apply card_lt_card
        refine ⟨by rw [hS] at h2; exact h2, fun h => hk'S (h (mem_filter.mp hk').1)⟩
      exact ih _ hlt S' rfl k' hk'S)
    rw [hS] at hpeel
    have hprodle : ∏ j ∈ depNbr vbl k, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) := by
      have hsub : S₁ ⊆ depNbr vbl k := fun j hj => (mem_filter.mp hj).2
      rw [← prod_sdiff hsub]
      have h1 : ∏ j ∈ depNbr vbl k \ S₁, (1 - x j) ≤ 1 :=
        prod_le_one₀ (fun j _ => by linarith [(hx j).2]) (fun j _ => by linarith [(hx j).1])
      have h2 : 0 ≤ ∏ j ∈ S₁, (1 - x j) := prod_nonneg fun j _ => by linarith [(hx j).2]
      nlinarith
    have hnn2 := pPr_nonneg hp0 (avoidAll E S₂)
    calc pPr p (fun ω => E k ω ∧ avoidAll E S ω) ≤ pPr p (E k) * pPr p (avoidAll E S₂) := by
          rw [← hind]; exact h1
      _ ≤ x k * (∏ j ∈ depNbr vbl k, (1 - x j)) * pPr p (avoidAll E S₂) :=
          mul_le_mul_of_nonneg_right (hb k) hnn2
      _ ≤ x k * ((∏ j ∈ S₁, (1 - x j)) * pPr p (avoidAll E S₂)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprodle hnn2) (hx k).1
      _ ≤ x k * pPr p (avoidAll E S) := mul_le_mul_of_nonneg_left hpeel (hx k).1
  intro S k hk
  exact key _ S rfl k hk

open Classical in
/-- **The local lemma with a conditional bound.** For an event `A` determined
by `T`, with `N` the bad events whose variables meet `T`. -/
theorem lll_cond (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (hdet : ∀ k, DetBy (vbl k) (E k)) (x : I → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (hb : ∀ k, pPr p (E k) ≤ x k * ∏ j ∈ depNbr vbl k, (1 - x j))
    {T : Finset ι} {A : (∀ i, Ω i) → Prop} (hA : DetBy T A) :
    pPr p (fun ω => A ω ∧ avoidAll E univ ω) *
        ∏ k ∈ univ.filter (fun k => ¬ Disjoint (vbl k) T), (1 - x k) ≤
      pPr p A * pPr p (avoidAll E univ) := by
  set N := univ.filter (fun k => ¬ Disjoint (vbl k) T)
  set S₀ := univ \ N
  have hdisj : Disjoint S₀ N := sdiff_disjoint
  have hunion : S₀ ∪ N = univ := sdiff_union_of_subset (subset_univ _)
  have hpeel := lll_peel hp0 x hx S₀ N hdisj (fun S' _ _ k _ hk =>
    lll_claim hp0 hp1 hdet x hx hb S' k hk)
  rw [hunion] at hpeel
  have hvbl : Disjoint T (S₀.biUnion vbl) := by
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    have : j ∉ N := (mem_sdiff.mp hj).2
    simp only [N, mem_filter, mem_univ, true_and, not_not] at this
    exact this.symm
  have hind := pPr_and_indep hp1 hvbl hA (avoidAll_detBy hdet S₀)
  have h1 : pPr p (fun ω => A ω ∧ avoidAll E univ ω) ≤ pPr p (fun ω => A ω ∧ avoidAll E S₀ ω) :=
    pPr_mono hp0 fun ω ⟨h1, h2⟩ => ⟨h1, fun j _ => h2 j (mem_univ j)⟩
  have hprod : 0 ≤ ∏ k ∈ N, (1 - x k) := prod_nonneg fun k _ => by linarith [(hx k).2]
  have hA0 := pPr_nonneg hp0 A
  calc pPr p (fun ω => A ω ∧ avoidAll E univ ω) * ∏ k ∈ N, (1 - x k)
      ≤ pPr p A * pPr p (avoidAll E S₀) * ∏ k ∈ N, (1 - x k) := by
        rw [← hind]; exact mul_le_mul_of_nonneg_right h1 hprod
    _ = pPr p A * ((∏ k ∈ N, (1 - x k)) * pPr p (avoidAll E S₀)) := by ring
    _ ≤ pPr p A * pPr p (avoidAll E univ) := mul_le_mul_of_nonneg_left hpeel hA0

open Classical in
/-- **The symmetric local lemma with a conditional bound.** -/
theorem lll_symm_cond (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (hdet : ∀ k, DetBy (vbl k) (E k)) {q : ℝ} {Δ : ℕ}
    (hdeg : ∀ k, (depNbr vbl k).card ≤ Δ) (hq : ∀ k, pPr p (E k) ≤ q)
    (hqD : Real.exp 1 * q * ((Δ : ℝ) + 2) ≤ 1) :
    0 < pPr p (avoidAll E univ) ∧
    ∀ {T : Finset ι} {A : (∀ i, Ω i) → Prop}, DetBy T A →
      (univ.filter (fun k => ¬ Disjoint (vbl k) T)).card ≤ Δ →
      pPr p (fun ω => A ω ∧ avoidAll E univ ω) ≤ Real.exp 1 * pPr p A * pPr p (avoidAll E univ) := by
  set x : ℝ := 1 / ((Δ : ℝ) + 2)
  have hD : (0 : ℝ) < (Δ : ℝ) + 2 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [div_lt_one hD]; linarith [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)]
  have hqx : q ≤ x * Real.exp (-1) := by
    have e : x * Real.exp (-1) = 1 / (Real.exp 1 * ((Δ : ℝ) + 2)) := by
      simp only [x]; rw [Real.exp_neg]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hpowΔ : Real.exp (-1) ≤ (1 - x) ^ Δ := one_sub_inv_pow_ge Δ
  have hb : ∀ k, pPr p (E k) ≤ (fun _ => x) k * ∏ _j ∈ depNbr vbl k, (1 - (fun _ => x) _j) := by
    intro k
    simp only
    rw [prod_const]
    have h1 : (1 - x) ^ Δ ≤ (1 - x) ^ (depNbr vbl k).card :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (hdeg k)
    calc pPr p (E k) ≤ q := hq k
      _ ≤ x * Real.exp (-1) := hqx
      _ ≤ x * (1 - x) ^ Δ := mul_le_mul_of_nonneg_left hpowΔ hx0
      _ ≤ x * (1 - x) ^ (depNbr vbl k).card := mul_le_mul_of_nonneg_left h1 hx0
  have hxx : ∀ k : I, 0 ≤ (fun _ => x) k ∧ (fun _ => x) k ≤ 1 := fun _ => ⟨hx0, hx1.le⟩
  refine ⟨?_, ?_⟩
  · have h := lll hp0 hp1 hdet (fun _ => x) hxx hb
    have hpos : 0 < ∏ _k : I, (1 - x) := prod_pos fun k _ => by linarith
    exact lt_of_lt_of_le hpos h
  · intro T A hA hN
    have h := lll_cond hp0 hp1 hdet (fun _ => x) hxx hb hA
    simp only [prod_const] at h
    have hpow : Real.exp (-1) ≤ (1 - x) ^ (univ.filter (fun k => ¬ Disjoint (vbl k) T)).card :=
      hpowΔ.trans (pow_le_pow_of_le_one (by linarith) (by linarith) hN)
    have hL0 := pPr_nonneg hp0 (fun ω => A ω ∧ avoidAll E univ ω)
    have hR0 := mul_nonneg (pPr_nonneg hp0 A) (pPr_nonneg hp0 (avoidAll E univ))
    have h2 : pPr p (fun ω => A ω ∧ avoidAll E univ ω) * Real.exp (-1) ≤
        pPr p A * pPr p (avoidAll E univ) :=
      le_trans (mul_le_mul_of_nonneg_left hpow hL0) h
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc pPr p (fun ω => A ω ∧ avoidAll E univ ω)
        = Real.exp 1 * (pPr p (fun ω => A ω ∧ avoidAll E univ ω) * Real.exp (-1)) := by
          rw [mul_comm (pPr p _), ← mul_assoc, he, one_mul]
      _ ≤ Real.exp 1 * (pPr p A * pPr p (avoidAll E univ)) :=
          mul_le_mul_of_nonneg_left h2 he0.le
      _ = Real.exp 1 * pPr p A * pPr p (avoidAll E univ) := by ring

end Cond

/-! ## Bernoulli flags -/

section Bern

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent Bernoulli(`ρ`) flags. -/
def bernF (ρ : ℝ) : ι → Bool → ℝ := fun _ b => if b then ρ else 1 - ρ

lemma bernF_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : ∀ (i : ι) x, 0 ≤ bernF ρ i x := by
  intro i x; cases x <;> simp [bernF] <;> linarith

lemma bernF_sum (ρ : ℝ) : ∀ i : ι, ∑ x, bernF ρ i x = 1 := by
  intro i; simp [bernF]

lemma pPr_flag (ρ : ℝ) (z : ι) : pPr (bernF ρ) (fun ω : ι → Bool => ω z = true) = ρ := by
  classical
  have := pE_coord (Ω := fun _ => Bool) (p := bernF ρ) (bernF_sum ρ) z (fun b => if b = true then 1 else 0)
  calc pPr (bernF ρ) (fun ω : ι → Bool => ω z = true)
      = pE (bernF ρ) (fun ω : ι → Bool => if ω z = true then 1 else 0) := by
        unfold pPr; congr 1; funext ω; by_cases h : ω z = true <;> simp [h]
    _ = ρ := by rw [this]; simp [bernF]

lemma detBy_flag (z : ι) : DetBy {z} (fun ω : ι → Bool => ω z = true) := by
  intro ω a x ha
  have : a ≠ z := fun h => ha (by simp [h])
  simp [Function.update_of_ne this.symm]

open Classical in
/-- **Selection after the local lemma, with averaged counting functionals.** -/
theorem lll_avg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {I : Type*} [Fintype I] [DecidableEq I]
    {E : I → (ι → Bool) → Prop} {vbl : I → Finset ι}
    (hdet : ∀ k, DetBy (vbl k) (E k)) {q : ℝ} {Δ : ℕ}
    (hdeg : ∀ k, (depNbr vbl k).card ≤ Δ) (hq : ∀ k, pPr (bernF ρ) (E k) ≤ q)
    (hqD : Real.exp 1 * q * ((Δ : ℝ) + 2) ≤ 1)
    (hvar : ∀ z : ι, (univ.filter (fun k => z ∈ vbl k)).card ≤ Δ)
    {m : ℕ} {β : Type*} (items : Fin m → Finset β) (B : β → Finset ι) :
    ∃ ω : ι → Bool, (∀ k, ¬ E k ω) ∧ ∀ j,
      (((items j).filter fun b => ∃ z ∈ B b, ω z = true).card : ℝ) ≤
        m * Real.exp 1 * ρ * ∑ b ∈ items j, ((B b).card : ℝ) := by
  have hp0 := bernF_nonneg (ι := ι) hρ0 hρ1
  have hp1 := bernF_sum (ι := ι) ρ
  obtain ⟨hpos, hcond⟩ := lll_symm_cond hp0 hp1 hdet hdeg hq hqD
  set P := pPr (bernF ρ) (avoidAll E univ)
  -- each flag, jointly with avoiding everything
  have hflag : ∀ z : ι, pPr (bernF ρ) (fun ω => ω z = true ∧ avoidAll E univ ω) ≤
      Real.exp 1 * ρ * P := by
    intro z
    have h := hcond (detBy_flag z) (by
      convert hvar z using 2; ext k; simp)
    rwa [pPr_flag] at h
  set W : Fin m → ℝ := fun j => ∑ b ∈ items j, ((B b).card : ℝ)
  set Z : Fin m → (ι → Bool) → ℝ := fun j ω =>
    (((items j).filter fun b => ∃ z ∈ B b, ω z = true).card : ℝ)
  have hW0 : ∀ j, 0 ≤ W j := fun j => sum_nonneg fun b _ => by positivity
  -- `Z_j ≤ Σ_b Σ_{z ∈ B b} [ω z]`
  have hZle : ∀ j ω, Z j ω ≤ ∑ b ∈ items j, ∑ z ∈ B b, (if ω z = true then (1 : ℝ) else 0) := by
    intro j ω
    simp only [Z]
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_le_sum; intro b _
    split_ifs with h
    · obtain ⟨z, hz, hzω⟩ := h
      push_cast
      calc (1 : ℝ) = if ω z = true then 1 else 0 := by simp [hzω]
        _ ≤ _ := single_le_sum (f := fun z => if ω z = true then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hz
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  set J := univ.filter fun j : Fin m => 0 < W j
  set Y : (ι → Bool) → ℝ := fun ω => ∑ j ∈ J, Z j ω / W j
  -- the expectation of `Y` on the good event
  set ind : (ι → Bool) → ℝ := fun ω => if avoidAll E univ ω then 1 else 0
  have hEY : pE (bernF ρ) (fun ω => Y ω * ind ω) ≤ m * (Real.exp 1 * ρ * P) := by
    have hZW : ∀ j ∈ J, pE (bernF ρ) (fun ω => Z j ω / W j * ind ω) ≤ Real.exp 1 * ρ * P := by
      intro j hj
      have hWj : 0 < W j := (mem_filter.mp hj).2
      have h1 : pE (bernF ρ) (fun ω => Z j ω / W j * ind ω) ≤
          pE (bernF ρ) (fun ω => (∑ b ∈ items j, ∑ z ∈ B b,
            (if ω z = true ∧ avoidAll E univ ω then (1 : ℝ) else 0)) / W j) := by
        apply pE_mono hp0; intro ω
        simp only [ind]
        split_ifs with hav
        · rw [mul_one]
          apply div_le_div_of_nonneg_right _ hWj.le
          refine (hZle j ω).trans (le_of_eq ?_)
          apply sum_congr rfl; intro b _; apply sum_congr rfl; intro z _
          by_cases hz : ω z = true <;> simp [hz, hav]
        · rw [mul_zero]
          apply div_nonneg _ hWj.le
          exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
      refine h1.trans ?_
      have e : pE (bernF ρ) (fun ω => (∑ b ∈ items j, ∑ z ∈ B b,
            (if ω z = true ∧ avoidAll E univ ω then (1 : ℝ) else 0)) / W j) =
          (∑ b ∈ items j, ∑ z ∈ B b,
            pPr (bernF ρ) (fun ω => ω z = true ∧ avoidAll E univ ω)) / W j := by
        rw [show (fun ω => (∑ b ∈ items j, ∑ z ∈ B b,
            (if ω z = true ∧ avoidAll E univ ω then (1 : ℝ) else 0)) / W j) =
            fun ω => (1 / W j) * ∑ b ∈ items j, ∑ z ∈ B b,
            (if ω z = true ∧ avoidAll E univ ω then (1 : ℝ) else 0) from by
          funext ω; ring]
        rw [pE_mul_const, pE_sum]
        simp_rw [pE_sum]
        unfold pPr
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        congr 1; apply sum_congr rfl; intro b _; apply sum_congr rfl; intro z _
        congr 1; funext ω; by_cases h : ω z = true ∧ avoidAll E univ ω <;> simp only [h, ite_true, ite_false]
      rw [e, div_le_iff₀ hWj]
      calc ∑ b ∈ items j, ∑ z ∈ B b, pPr (bernF ρ) (fun ω => ω z = true ∧ avoidAll E univ ω)
          ≤ ∑ b ∈ items j, ∑ z ∈ B b, Real.exp 1 * ρ * P :=
            sum_le_sum fun b _ => sum_le_sum fun z _ => hflag z
        _ = Real.exp 1 * ρ * P * W j := by
            simp only [sum_const, nsmul_eq_mul, W]; rw [mul_sum]
            apply sum_congr rfl; intro b _; ring
    have e : pE (bernF ρ) (fun ω => Y ω * ind ω) =
        ∑ j ∈ J, pE (bernF ρ) (fun ω => Z j ω / W j * ind ω) := by
      rw [← pE_sum]; congr 1; funext ω; simp only [Y]; rw [sum_mul]
    rw [e]
    calc ∑ j ∈ J, pE (bernF ρ) (fun ω => Z j ω / W j * ind ω) ≤ ∑ j ∈ J, Real.exp 1 * ρ * P :=
          sum_le_sum hZW
      _ = J.card * (Real.exp 1 * ρ * P) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ m * (Real.exp 1 * ρ * P) := by
          apply mul_le_mul_of_nonneg_right _ (by have := Real.exp_pos 1; positivity)
          have : J.card ≤ m := (card_filter_le _ _).trans (by simp)
          exact_mod_cast this
  -- some good outcome has `Y ≤ m e ρ`
  have hex : ∃ ω, avoidAll E univ ω ∧ Y ω ≤ m * (Real.exp 1 * ρ) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ ω, (m * (Real.exp 1 * ρ)) * ind ω ≤ Y ω * ind ω := by
      intro ω; simp only [ind]; split_ifs with h
      · rw [mul_one, mul_one]; exact (hno ω h).le
      · simp
    -- strictness on some outcome of positive weight
    have hP : P = pE (bernF ρ) ind := rfl
    have : ∃ ω, avoidAll E univ ω ∧ 0 < pw (bernF ρ) ω := by
      by_contra h2
      push Not at h2
      have : P = 0 := by
        rw [hP]; unfold pE
        apply sum_eq_zero; intro ω _
        simp only [ind]; split_ifs with h
        · rw [le_antisymm (h2 ω h) (pw_nonneg hp0 ω)]; ring
        · ring
      linarith
    obtain ⟨ω₀, hω₀, hw₀⟩ := this
    have hstrict : pE (bernF ρ) (fun ω => (m * (Real.exp 1 * ρ)) * ind ω) <
        pE (bernF ρ) (fun ω => Y ω * ind ω) := by
      unfold pE
      apply sum_lt_sum
      · intro ω _; exact mul_le_mul_of_nonneg_left (hlt ω) (pw_nonneg hp0 ω)
      · refine ⟨ω₀, mem_univ _, ?_⟩
        apply mul_lt_mul_of_pos_left _ hw₀
        simp only [ind, if_pos hω₀, mul_one]; exact hno ω₀ hω₀
    rw [pE_mul_const, ← hP] at hstrict
    linarith
  obtain ⟨ω, hav, hY⟩ := hex
  refine ⟨ω, fun k => hav k (mem_univ k), fun j => ?_⟩
  by_cases hj : j ∈ J
  · have hWj : 0 < W j := (mem_filter.mp hj).2
    have hZ0 : ∀ j, 0 ≤ Z j ω := fun j => by positivity
    have h1 : Z j ω / W j ≤ Y ω :=
      single_le_sum (f := fun j => Z j ω / W j) (fun j' hj' =>
        div_nonneg (hZ0 j') (mem_filter.mp hj').2.le) hj
    have h2 : Z j ω ≤ m * (Real.exp 1 * ρ) * W j := by
      rw [div_le_iff₀ hWj] at h1; nlinarith
    show Z j ω ≤ _
    calc Z j ω ≤ m * (Real.exp 1 * ρ) * W j := h2
      _ = _ := by simp only [W]; ring
  · have hW : W j = 0 := by
      have := hW0 j
      simp only [J, mem_filter, mem_univ, true_and, not_lt] at hj
      linarith
    have hB : ∀ b ∈ items j, B b = ∅ := by
      intro b hb
      have := (sum_eq_zero_iff_of_nonneg (fun b _ => by positivity)).mp hW b hb
      exact card_eq_zero.mp (by exact_mod_cast this)
    have : Z j ω = 0 := by
      simp only [Z, Nat.cast_eq_zero, card_eq_zero]
      apply filter_eq_empty_iff.mpr
      intro b hb ⟨z, hz, _⟩
      rw [hB b hb] at hz; exact absurd hz (notMem_empty z)
    show Z j ω ≤ _
    rw [this]
    have := hW0 j
    have : 0 ≤ (m : ℝ) * Real.exp 1 * ρ := by have := Real.exp_pos 1; positivity
    simp only [W] at hW
    rw [hW]; simp

end Bern

end X1362
