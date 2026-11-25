import X1362.T7Fin7

/-!
# Theorem 7, stage F: no dangerous half-layer at a punctured row

`sparse-signed-completion.md` l. 273–285. At a terminal row every half-layer
missed more than `R_*` original pairs, so more than `R_* - 16r > D` prepared
ones. At the end row of a used witness, the blocked interface takes all but
`W/64` labels of parity `q` across the row. So every internal half-layer
misses at least `W/2 - W/64 - 16r > D` prepared pairs.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

/-- The routing deficit of Lemma 6. -/
def routD (d m : ℕ) : ℕ := (2 * m - 1) * ((2 ^ d - 1) * (m + 1) + 2) + 2 ^ d

lemma baseProj_of_mem_rowOf {S : Finset (Fin n)} {t y : Cube n} (hy : y ∈ rowOf S t) :
    baseProj S y = baseProj S t := by
  funext k
  exact mem_rowOf.mp hy _ (baseEquiv S k).2

lemma bufEquiv_symm (S : Finset (Fin n)) (j : Fin Sᶜ.card) :
    (bufEquiv S).symm ⟨(bufEquiv S j : Fin n), mem_compl.mpr (mem_compl.mp (bufEquiv S j).2)⟩ =
      j := by simp

lemma flip_split_notMem (S : Finset (Fin n)) (j : Fin Sᶜ.card) (y : Cube n) :
    splitEquiv S (flip (bufEquiv S j : Fin n) y) = (baseProj S y, flip j (bufProj S y)) := by
  have hk : (bufEquiv S j : Fin n) ∉ S := mem_compl.mp (bufEquiv S j).2
  simp only [splitEquiv, Equiv.coe_fn_mk]
  rw [flip_baseProj_of_notMem hk, flip_bufProj_of_notMem hk]
  simp

section Dang

variable {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
  (hP : IsPairing P) {Jw : SimpleGraph (SignedVert H A)} {I : Fin n} {e : Bool}
  (hJw : AcyclicSel P I e Jw) {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool}
  (hprep : PrepOK P (endLabels Jw) (endVerts Jw) r S dir q) {Mb : SimpleGraph (Cube S.card)}

include hyp hprep in
lemma D_bound : routD S.card Sᶜ.card ≤ 5 * 2 ^ S.card * n ^ 2 := by
  have hdm := compl_card_add S
  have h1 := hprep.card_hi
  have h2 := hyp.hn
  unfold Bstar at h1
  exact routing_D_le (by omega) (by omega)

open Classical in
include hyp hP hJw hprep in
/-- **Terminal rows** (l. 276–277, 281–283). -/
theorem term_missCount (hJwc : Jw.edgeFinset.card ≤ r) {t : Cube n}
    (ht : t ∈ A ∪ centersOf H dir) (j : Fin Sᶜ.card) (e' : Bool) :
    routD S.card Sᶜ.card < missCount (boxP P S dir q Jw Mb) (baseProj S t) j e' := by
  set k : Fin n := (bufEquiv S j : Fin n)
  have hk : k ∉ S := mem_compl.mp (bufEquiv S j).2
  set T := (rowOf S t).filter fun y => y k = false ∧ (IsEven (bufProj S y) ↔ e' = true) ∧
    ¬ origAdj P y (flip k y)
  have hT : Rstar n r < T.card := hprep.term t ht k hk e'
  set Bad := univ.filter fun w => ¬ CleanL P S dir q Jw Mb w
  have hBad : Bad.card ≤ 16 * r := card_notClean hyp hP hJw hprep hJwc
  have hsub : T \ Bad ⊆ T := sdiff_subset
  have hcard : T.card ≤ (T \ Bad).card + Bad.card := by
    have := card_sdiff_add_card_inter T Bad
    have := card_le_card (inter_subset_right (s₁ := T) (s₂ := Bad))
    omega
  have hmiss : (T \ Bad).card ≤ missCount (boxP P S dir q Jw Mb) (baseProj S t) j e' := by
    unfold missCount
    apply card_le_card_of_injOn (bufProj S)
    · intro y hy
      obtain ⟨hyT, hyB⟩ := mem_sdiff.mp (mem_coe.mp hy)
      obtain ⟨hyr, hyk, hypar, hyo⟩ := mem_filter.mp hyT
      have hclean : CleanL P S dir q Jw Mb y := by
        by_contra hc; exact hyB (mem_filter.mpr ⟨mem_univ _, hc⟩)
      have hrow := baseProj_of_mem_rowOf hyr
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hyk, hypar, fun hadj => ?_⟩)
      obtain ⟨w', hw', hbox⟩ := clean_pair hprep hclean
      have hpair := boxP_pairing (Mb := Mb) hyp hP hJw hprep
      have h1 : splitEquiv S y = (baseProj S t, bufProj S y) := by
        simp [splitEquiv, hrow]
      have h2 : splitEquiv S (flip k y) = (baseProj S t, flip j (bufProj S y)) := by
        rw [flip_split_notMem, hrow]
      rw [h1] at hbox
      rw [← h2] at hadj
      have := hpair.eq hbox hadj
      have : w' = flip k y := (splitEquiv S).injective this
      exact hyo (this ▸ hw')
    · intro y hy y' hy' h
      have hr := baseProj_of_mem_rowOf (mem_filter.mp (mem_sdiff.mp (mem_coe.mp hy)).1).1
      have hr' := baseProj_of_mem_rowOf (mem_filter.mp (mem_sdiff.mp (mem_coe.mp hy')).1).1
      rw [← assemble_proj S y, ← assemble_proj S y', hr, hr', h]
  have hD := D_bound hyp hprep
  have hR : 8 * 2 ^ S.card * n ^ 2 ≤ Rstar n r := by
    unfold Rstar
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hprep.card_hi
    nlinarith
  have h512 := two_pow_d_ge hprep
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by have := hyp.hn; omega)
  have hVn : 2 ^ S.card ≤ 2 ^ S.card * n ^ 2 := Nat.le_mul_of_pos_right _ hn2
  have hD' : routD S.card Sᶜ.card ≤ 5 * (2 ^ S.card * n ^ 2) := by rw [← mul_assoc]; exact hD
  have hR' : 8 * (2 ^ S.card * n ^ 2) ≤ Rstar n r := by rw [← mul_assoc]; exact hR
  generalize 2 ^ S.card * n ^ 2 = X at *
  omega

open Classical in
/-- A buffer half-layer has a quarter of the labels. -/
lemma card_bufHalf {m : ℕ} (hm : 2 ≤ m) (j : Fin m) (e' : Bool) :
    4 * (univ.filter fun v : Cube m => v j = false ∧ (IsEven v ↔ e' = true)).card = 2 ^ m := by
  have hE := card_evenHalf hm j false
  have hO := half_even_eq_odd hm j false
  unfold evenHalf at hE
  cases e'
  · rw [← hE, hO]; congr 2; ext v; simp [and_comm]
  · rw [← hE]; congr 2; ext v; simp [and_comm]

open Classical in
include hyp hP hJw hprep in
/-- **End rows of used witnesses** (l. 277–283). -/
theorem sparse_missCount (hJwc : Jw.edgeFinset.card ≤ r) {x z : SignedVert H A}
    (hxz : (usedW P S q Jw Mb).Adj x z) (j : Fin Sᶜ.card) (e' : Bool) :
    routD S.card Sᶜ.card < missCount (boxP P S dir q Jw Mb) (baseProj S x.proj) j e' := by
  set ρ := baseProj S x.proj
  set ρ'' := baseProj S z.proj
  obtain ⟨-, hM, hB⟩ := hxz
  have hne : ρ ≠ ρ'' := hM.ne
  have hm := one_le_compl_card hyp hprep
  have hdm := compl_card_add S
  have hm2 : 2 ≤ Sᶜ.card := by have := hprep.card_hi; have := hyp.hn; unfold Bstar at *; omega
  set Hj := univ.filter fun v : Cube Sᶜ.card => v j = false ∧ (IsEven v ↔ e' = true)
  have hHj : 4 * Hj.card = 2 ^ Sᶜ.card := card_bufHalf hm2 j e'
  let uOf : Cube Sᶜ.card → Cube Sᶜ.card := fun v => if e' = q then v else flip j v
  have huinj : Function.Injective uOf := by
    intro a b h
    by_cases he : e' = q
    · simpa [uOf, he] using h
    · simp only [uOf, he, ite_false] at h; exact flip_injective j h
  set Out := univ.filter fun a : Cube Sᶜ.card => (IsEven a ↔ q = true) ∧
    ¬ origAdj P (assemble S (ρ, a)) (assemble S (ρ'', a))
  have hOut : 64 * Out.card < 2 ^ (Sᶜ.card - 1) := hB
  set Bad := univ.filter fun a : Cube Sᶜ.card => ¬ CleanL P S dir q Jw Mb (assemble S (ρ, a))
  have hBad : Bad.card ≤ 16 * r := by
    refine le_trans ?_ (card_notClean (Mb := Mb) hyp hP hJw hprep hJwc)
    apply card_le_card_of_injOn (fun a => assemble S (ρ, a))
    · intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp ha)).2⟩
    · intro a _ b _ h
      exact (Prod.mk.inj (assemble_injective S h)).2
  set Mi := univ.filter fun v : Cube Sᶜ.card => v j = false ∧ (IsEven v ↔ e' = true) ∧
    ¬ (boxP P S dir q Jw Mb).Adj (ρ, v) (ρ, flip j v)
  have hMi : Mi.card = missCount (boxP P S dir q Jw Mb) ρ j e' := rfl
  have hpair := boxP_pairing (Mb := Mb) hyp hP hJw hprep
  have hsub : Hj ⊆ Mi ∪ (Hj.filter fun v => uOf v ∈ Out) ∪ (Hj.filter fun v => uOf v ∈ Bad) := by
    intro v hv
    obtain ⟨hvj, hvpar⟩ := (mem_filter.mp hv).2
    by_cases h1 : uOf v ∈ Out
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, h1⟩))
    by_cases h2 : uOf v ∈ Bad
    · exact mem_union_right _ (mem_filter.mpr ⟨hv, h2⟩)
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hvj, hvpar, ?_⟩))
    intro hadj
    have hupar : IsEven (uOf v) ↔ q = true := by
      by_cases he : e' = q
      · simp only [uOf, he, ite_true]; rw [← he]; exact hvpar
      · simp only [uOf, he, ite_false]; rw [isEven_flip, hvpar]
        cases e' <;> cases q <;> simp_all
    have horig : origAdj P (assemble S (ρ, uOf v)) (assemble S (ρ'', uOf v)) := by
      by_contra hc; exact h1 (mem_filter.mpr ⟨mem_univ _, hupar, hc⟩)
    have hclean : CleanL P S dir q Jw Mb (assemble S (ρ, uOf v)) := by
      by_contra hc; exact h2 (mem_filter.mpr ⟨mem_univ _, hc⟩)
    obtain ⟨w', hw', hbox⟩ := clean_pair hprep hclean
    have := origAdj_unique hP hw' horig
    subst this
    rw [splitEquiv_assemble, splitEquiv_assemble] at hbox
    by_cases he : e' = q
    · have hu : uOf v = v := by simp [uOf, he]
      rw [hu] at hbox
      have := hpair.eq hbox hadj
      exact hne (congrArg Prod.fst this).symm
    · have hu : uOf v = flip j v := by simp [uOf, he]
      rw [hu] at hbox
      have := hpair.eq hbox hadj.symm
      exact hne (congrArg Prod.fst this).symm
  have hc1 : (Hj.filter fun v => uOf v ∈ Out).card ≤ Out.card :=
    card_le_card_of_injOn uOf (fun v hv => (mem_filter.mp (mem_coe.mp hv)).2)
      (huinj.injOn)
  have hc2 : (Hj.filter fun v => uOf v ∈ Bad).card ≤ Bad.card :=
    card_le_card_of_injOn uOf (fun v hv => (mem_filter.mp (mem_coe.mp hv)).2)
      (huinj.injOn)
  have h1 := card_le_card hsub
  have h2 := card_union_le (Mi ∪ (Hj.filter fun v => uOf v ∈ Out)) (Hj.filter fun v => uOf v ∈ Bad)
  have h3 := card_union_le Mi (Hj.filter fun v => uOf v ∈ Out)
  have hW : 2 ^ Sᶜ.card = 2 * 2 ^ (Sᶜ.card - 1) := by rw [← pow_succ']; congr 1; omega
  have hbig := big_W hyp.r1 hyp.hn hprep.card_hi hdm
  have hD := D_bound hyp hprep
  have hD' : routD S.card Sᶜ.card ≤ 5 * (2 ^ S.card * n ^ 2) := by rw [← mul_assoc]; exact hD
  have hbig' : 64 * (5 * (2 ^ S.card * n ^ 2) + 4 * 2 ^ S.card + 16 * r + 2) <
      2 ^ (Sᶜ.card - 1) := by rw [← mul_assoc]; exact hbig
  rw [← hMi]
  generalize 2 ^ S.card * n ^ 2 = X at *
  omega

end Dang

end X1362
