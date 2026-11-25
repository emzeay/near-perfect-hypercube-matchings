import X1362.ProbFin

/-!
# The local lemma in independent variables

`X1362-proof.md` l. 257–291. Over a finite product of independent
coordinates:
* `pE_mul_indep`: functions depending on disjoint coordinate sets are
  independent;
* `lll`: bad events determined by variable sets `vbl k`, with
  `Pr(E_k) ≤ x_k ∏_{j ∈ Γ(k)} (1 - x_j)`, are avoided together with
  probability at least `∏ (1 - x_k)`, which is positive.
-/

namespace X1362

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)]

lemma dependsOn_mono {S T : Finset ι} {Z : (∀ i, Ω i) → ℝ} (h : DependsOn S Z) (hST : S ⊆ T) :
    DependsOn T Z := fun ω a x ha => h ω a x (fun h' => ha (hST h'))

lemma avgAt_mul_left {p : ∀ i, Ω i → ℝ} {a : ι} {K H : (∀ i, Ω i) → ℝ}
    (hK : ∀ ω x, K (Function.update ω a x) = K ω) (ω : ∀ i, Ω i) :
    avgAt p a (fun ω => K ω * H ω) ω = K ω * avgAt p a H ω := by
  unfold avgAt
  rw [mul_sum]; apply sum_congr rfl; intro x _; simp only; rw [hK]; ring

/-- **Independence over disjoint coordinates.** -/
theorem pE_mul_indep {p : ∀ i, Ω i → ℝ} (hp1 : ∀ i, ∑ x, p i x = 1) {Tk : Finset ι}
    {K : (∀ i, Ω i) → ℝ} (hK : DependsOn Tk K) :
    ∀ (T : Finset ι) (H : (∀ i, Ω i) → ℝ), Disjoint T Tk → DependsOn T H →
      pE p (fun ω => K ω * H ω) = pE p K * pE p H := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro H _ hH
    rcases isEmpty_or_nonempty (∀ i, Ω i) with he | ⟨⟨ω₀⟩⟩
    · unfold pE; simp
    · have hc : ∀ ω, H ω = H ω₀ := fun ω => const_of_dependsOn_empty hH ω ω₀
      have : (fun ω => K ω * H ω) = fun ω => H ω₀ * K ω := by funext ω; rw [hc]; ring
      rw [this, pE_mul_const, show H = fun _ => H ω₀ from funext hc, pE_const hp1]; ring
  | insert a T haT ih =>
    intro H hdisj hH
    have haK : a ∉ Tk := fun h => Finset.disjoint_left.mp hdisj (mem_insert_self a T) h
    have hKa : ∀ ω x, K (Function.update ω a x) = K ω := fun ω x => hK ω a x haK
    rw [← pE_avgAt hp1 a (fun ω => K ω * H ω)]
    have e : avgAt p a (fun ω => K ω * H ω) = fun ω => K ω * avgAt p a H ω :=
      funext fun ω => avgAt_mul_left hKa ω
    rw [e, ih (avgAt p a H) (Finset.disjoint_of_subset_left (subset_insert a T) hdisj)
      (avgAt_dependsOn hH), pE_avgAt hp1]

/-- The probability of an event. -/
noncomputable def pPr (p : ∀ i, Ω i → ℝ) (E : (∀ i, Ω i) → Prop) : ℝ := by
  classical exact pE p (fun ω => if E ω then 1 else 0)

/-- An event determined by a set of coordinates. -/
def DetBy (T : Finset ι) (E : (∀ i, Ω i) → Prop) : Prop :=
  ∀ ω a x, a ∉ T → (E (Function.update ω a x) ↔ E ω)

lemma detBy_ind {T : Finset ι} {E : (∀ i, Ω i) → Prop} [DecidablePred E] (h : DetBy T E) :
    DependsOn T (fun ω => if E ω then (1 : ℝ) else 0) := by
  intro ω a x ha
  simp only [h ω a x ha]

section Pr

variable {p : ∀ i, Ω i → ℝ}

lemma pPr_nonneg (hp0 : ∀ i x, 0 ≤ p i x) (F : (∀ i, Ω i) → Prop) : 0 ≤ pPr p F := by
  classical
  unfold pPr pE
  exact sum_nonneg fun ω _ => mul_nonneg (pw_nonneg hp0 ω) (by dsimp only; split_ifs <;> norm_num)

lemma pPr_mono (hp0 : ∀ i x, 0 ≤ p i x) {F G : (∀ i, Ω i) → Prop} (h : ∀ ω, F ω → G ω) :
    pPr p F ≤ pPr p G := by
  classical
  unfold pPr
  apply pE_mono hp0
  intro ω
  by_cases hF : F ω
  · rw [if_pos hF, if_pos (h ω hF)]
  · rw [if_neg hF]; split_ifs <;> norm_num

lemma pPr_split (F G : (∀ i, Ω i) → Prop) :
    pPr p F = pPr p (fun ω => F ω ∧ G ω) + pPr p (fun ω => F ω ∧ ¬ G ω) := by
  classical
  unfold pPr pE
  rw [← sum_add_distrib]; apply sum_congr rfl; intro ω _
  by_cases hF : F ω <;> by_cases hG : G ω <;> simp [hF, hG]

lemma pPr_true (hp1 : ∀ i, ∑ x, p i x = 1) : pPr p (fun _ => True) = 1 := by
  classical
  unfold pPr; simp only [if_true]; exact pE_const hp1 1

lemma exists_of_pPr_pos {F : (∀ i, Ω i) → Prop} (h : 0 < pPr p F) : ∃ ω, F ω := by
  classical
  by_contra hno
  push Not at hno
  unfold pPr pE at h
  simp only [hno, if_false, mul_zero, sum_const_zero] at h
  exact lt_irrefl 0 h

lemma pPr_and_indep (hp1 : ∀ i, ∑ x, p i x = 1) {T T' : Finset ι} (hTT : Disjoint T T')
    {F G : (∀ i, Ω i) → Prop} (hF : DetBy T F) (hG : DetBy T' G) :
    pPr p (fun ω => F ω ∧ G ω) = pPr p F * pPr p G := by
  classical
  unfold pPr
  have := pE_mul_indep hp1 (detBy_ind hF) T' (fun ω => if G ω then 1 else 0) hTT.symm (detBy_ind hG)
  rw [← this]
  congr 1; funext ω
  by_cases h1 : F ω <;> by_cases h2 : G ω <;> simp [h1, h2]

end Pr

section LLL

variable {p : ∀ i, Ω i → ℝ} {I : Type*} [Fintype I] [DecidableEq I]
  (E : I → (∀ i, Ω i) → Prop) (vbl : I → Finset ι)

/-- The dependency neighbourhood. -/
def depNbr (k : I) : Finset I := by
  classical exact univ.filter fun j => j ≠ k ∧ ¬ Disjoint (vbl j) (vbl k)

/-- Avoiding the events of `S`. -/
def avoidAll (S : Finset I) (ω : ∀ i, Ω i) : Prop := ∀ j ∈ S, ¬ E j ω

variable {E vbl}

lemma avoidAll_detBy (hdet : ∀ k, DetBy (vbl k) (E k)) (S : Finset I) :
    DetBy (S.biUnion vbl) (avoidAll E S) := by
  intro ω a x ha
  unfold avoidAll
  constructor
  · intro h j hj hE
    exact h j hj ((hdet j ω a x (fun h' => ha (mem_biUnion.mpr ⟨j, hj, h'⟩))).mpr hE)
  · intro h j hj hE
    exact h j hj ((hdet j ω a x (fun h' => ha (mem_biUnion.mpr ⟨j, hj, h'⟩))).mp hE)

open Classical in
/-- **The local lemma.** -/
theorem lll (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (hdet : ∀ k, DetBy (vbl k) (E k)) (x : I → ℝ) (hx : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    (hb : ∀ k, pPr p (E k) ≤ x k * ∏ j ∈ depNbr vbl k, (1 - x j)) :
    (∏ k, (1 - x k)) ≤ pPr p (avoidAll E univ) := by
  classical
  -- peeling, given the claim on the intermediate sets
  have peel : ∀ (S₀ T : Finset I), Disjoint S₀ T →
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
      have heq : pPr p (fun ω => avoidAll E (S₀ ∪ T) ω ∧ ¬ E j ω) = pPr p (avoidAll E (S₀ ∪ insert j T)) := by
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
  -- the claim, by strong induction on the size of the conditioning set
  have claim : ∀ n, ∀ S : Finset I, S.card = n → ∀ k ∉ S,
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
    -- `E k` is independent of avoiding `S₂`
    have hvbl : Disjoint (vbl k) (S₂.biUnion vbl) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      obtain ⟨hjS, hjN⟩ := mem_filter.mp hj
      have hjk : j ≠ k := fun h => hkS (h ▸ hjS)
      by_contra hnd
      apply hjN
      exact mem_filter.mpr ⟨mem_univ _, hjk, fun h => hnd h.symm⟩
    have hind := pPr_and_indep hp1 hvbl (hdet k) (avoidAll_detBy hdet S₂)
    have h1 : pPr p (fun ω => E k ω ∧ avoidAll E S ω) ≤ pPr p (fun ω => E k ω ∧ avoidAll E S₂ ω) :=
      pPr_mono hp0 fun ω ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 j (mem_filter.mp hj).1⟩
    -- peel `S₁` off `S₂`
    have hpeel := peel S₂ S₁ hdisj12 (fun S' h1 h2 k' hk' hk'S => by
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
  have := peel ∅ univ (disjoint_empty_left _) (fun S' _ _ k _ hk => claim _ S' rfl k hk)
  rw [empty_union] at this
  have h0 : pPr p (avoidAll E (∅ : Finset I)) = 1 := by
    rw [← pPr_true hp1]; congr 1; funext ω; apply propext; simp [avoidAll]
  rw [h0, mul_one] at this
  exact this

end LLL

section SymLLL

variable {p : ∀ i, Ω i → ℝ} {I : Type*} [Fintype I] [DecidableEq I]
  {E : I → (∀ i, Ω i) → Prop} {vbl : I → Finset ι}

lemma one_sub_inv_pow_ge (D : ℕ) : Real.exp (-1) ≤ (1 - 1 / ((D : ℝ) + 2)) ^ D := by
  have hD : (0 : ℝ) < (D : ℝ) + 2 := by positivity
  set y : ℝ := 1 / ((D : ℝ) + 1)
  have hy : 0 < y := by positivity
  -- `(1 + y)^(D+1) ≤ e`
  have hb : (1 + y) ^ (D + 1) ≤ Real.exp 1 := by
    calc (1 + y) ^ (D + 1) ≤ (Real.exp y) ^ (D + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) _
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; simp only [y]; push_cast; field_simp
  have hq : (1 - 1 / ((D : ℝ) + 2)) = (1 + y)⁻¹ := by
    simp only [y]; field_simp; ring
  have hq1 : (1 + y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hq0 : 0 ≤ (1 + y)⁻¹ := by positivity
  rw [hq]
  calc Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ ((1 + y) ^ (D + 1))⁻¹ := inv_anti₀ (by positivity) hb
    _ = (1 + y)⁻¹ ^ (D + 1) := by rw [inv_pow]
    _ ≤ (1 + y)⁻¹ ^ D := pow_le_pow_of_le_one hq0 hq1 (by omega)

open Classical in
/-- **The symmetric local lemma.** -/
theorem lll_symm (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (hdet : ∀ k, DetBy (vbl k) (E k)) {q : ℝ} {D : ℕ}
    (hdeg : ∀ k, (depNbr vbl k).card ≤ D) (hq : ∀ k, pPr p (E k) ≤ q)
    (hqD : Real.exp 1 * q * ((D : ℝ) + 2) ≤ 1) : ∃ ω, ∀ k, ¬ E k ω := by
  classical
  set x : ℝ := 1 / ((D : ℝ) + 2)
  have hD : (0 : ℝ) < (D : ℝ) + 2 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [div_lt_one hD]; linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have hqx : q ≤ x * Real.exp (-1) := by
    have e : x * Real.exp (-1) = 1 / (Real.exp 1 * ((D : ℝ) + 2)) := by
      simp only [x]; rw [Real.exp_neg]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hb : ∀ k, pPr p (E k) ≤ x * ∏ _j ∈ depNbr vbl k, (1 - x) := by
    intro k
    rw [prod_const]
    have h1 : (1 - x) ^ D ≤ (1 - x) ^ (depNbr vbl k).card :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (hdeg k)
    calc pPr p (E k) ≤ q := hq k
      _ ≤ x * Real.exp (-1) := hqx
      _ ≤ x * (1 - x) ^ D := mul_le_mul_of_nonneg_left (one_sub_inv_pow_ge D) hx0
      _ ≤ x * (1 - x) ^ (depNbr vbl k).card := mul_le_mul_of_nonneg_left h1 hx0
  have h := lll hp0 hp1 hdet (fun _ => x) (fun _ => ⟨hx0, hx1.le⟩) hb
  have hpos : 0 < ∏ _k : I, (1 - x) := prod_pos fun k _ => by linarith
  obtain ⟨ω, hω⟩ := exists_of_pPr_pos (lt_of_lt_of_le hpos h)
  exact ⟨ω, fun k => hω k (mem_univ k)⟩

end SymLLL

end X1362
