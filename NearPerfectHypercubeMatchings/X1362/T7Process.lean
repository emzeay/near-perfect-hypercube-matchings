import X1362.T7Base

/-!
# Theorem 7, preparation: promotions

`sparse-signed-completion.md` l. 112–143.  The temporary base is
`Perm ∪ Res` (permanent and reserved axes).  At a terminal position `t`:

1. if its row has an internal half-layer missing at most `R` original `P`
   edges, its direction becomes permanent (`Test₁`);
2. if a reserved direction has at most `R` original `P` edges missing among the
   rungs from one parity class of the row to its neighbour row, that direction
   becomes permanent (`Test₂`), with at most one replacement reserved axis.

Each promotion records one saturated parity class of the terminal's row.  A
class can be saturated only once, so each terminal causes at most two
promotions; this bounds the temporary base and the process terminates.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

section Counts

variable (P : SimpleGraph (SignedVert H A))

open Classical in
/-- Labels of a parity class of the row not paired along `k`. -/
noncomputable def satCount (T : Finset (Fin n)) (t : Cube n) (k : Fin n) (p : Bool) : ℕ :=
  (((rowOf T t).filter fun y => (IsEven y ↔ p = true)).filter
    fun y => ¬ origAdj P y (flip k y)).card

open Classical in
/-- Edges of the internal half-layer `(k, e)` of the row missing from `P`. -/
noncomputable def halfMiss (T : Finset (Fin n)) (t : Cube n) (k : Fin n) (e : Bool) : ℕ :=
  ((rowOf T t).filter fun y => y k = false ∧ (IsEven y ↔ e = true) ∧
    ¬ origAdj P y (flip k y)).card

variable {P}

lemma satCount_anti {T T' : Finset (Fin n)} (h : T ⊆ T') (t : Cube n) (k : Fin n) (p : Bool) :
    satCount P T' t k p ≤ satCount P T t k p := by
  classical
  unfold satCount
  apply card_le_card
  intro y hy
  simp only [mem_filter] at hy ⊢
  exact ⟨⟨rowOf_anti h t hy.1.1, hy.1.2⟩, hy.2⟩

/-- After promoting a buffer direction with a nearly full half-layer, the new row
has a saturated class (l. 130). -/
lemma satCount_of_halfMiss {T : Finset (Fin n)} {t : Cube n} {k : Fin n} (hk : k ∉ T)
    (e : Bool) :
    satCount P (insert k T) t k (if t k = false then e else !e) ≤ halfMiss P T t k e := by
  classical
  unfold satCount halfMiss
  by_cases htk : t k = false
  · simp only [htk, ite_true]
    apply card_le_card
    intro y hy
    simp only [mem_filter, mem_rowOf, mem_insert, forall_eq_or_imp] at hy ⊢
    obtain ⟨⟨⟨hyk, hyT⟩, hye⟩, hyP⟩ := hy
    exact ⟨fun i hi => hyT i hi, by rw [hyk, htk], hye, hyP⟩
  · have htk' : t k = true := by simpa using htk
    simp only [htk, ite_false]
    apply card_le_card_of_injOn (flip k)
    · intro y hy
      simp only [coe_filter, mem_filter, mem_rowOf, mem_insert, forall_eq_or_imp,
        Set.mem_ofPred_eq] at hy ⊢
      obtain ⟨⟨⟨hyk, hyT⟩, hye⟩, hyP⟩ := hy
      refine ⟨fun i hi => ?_, ?_, ?_, ?_⟩
      · rw [flip_apply_ne (by rintro rfl; exact hk hi)]; exact hyT i hi
      · rw [flip_apply_self, hyk, htk']; rfl
      · rw [isEven_flip]; cases e <;> simp_all
      · rw [flip_flip]; exact fun h => hyP (origAdj_symm h)
    · intro y _ y' _ h; exact flip_injective k h

end Counts

/-- A state of the promotion process. -/
structure PState (n : ℕ) where
  perm : Finset (Fin n)
  res : Finset (Fin n)
  recs : Cube n → Finset (Bool × Fin n)

/-- The invariant of the promotion process. -/
structure PInv (P : SimpleGraph (SignedVert H A)) (Dl : Finset (Cube n)) (x₀ : Cube n)
    (Term : Finset (Cube n)) (Perm₀ : Finset (Fin n)) (R : ℕ) (st : PState n) : Prop where
  perm₀ : Perm₀ ⊆ st.perm
  res : ResOK Dl x₀ (univ \ st.perm) st.res
  perm_sub : st.perm ⊆ Perm₀ ∪ Term.biUnion fun t => (st.recs t).image Prod.snd
  one : ∀ t ∈ Term, ∀ a ∈ st.recs t, ∀ b ∈ st.recs t, a.1 = b.1 → a = b
  sat : ∀ t ∈ Term, ∀ a ∈ st.recs t, a.2 ∈ st.perm ∧ satCount P (st.perm ∪ st.res) t a.2 a.1 ≤ R

section Process

variable {P : SimpleGraph (SignedVert H A)} {Dl : Finset (Cube n)} {x₀ : Cube n}
  {Term : Finset (Cube n)} {Perm₀ : Finset (Fin n)} {R : ℕ}

lemma PInv.rec_card {st : PState n} (h : PInv P Dl x₀ Term Perm₀ R st) {t : Cube n}
    (ht : t ∈ Term) : (st.recs t).card ≤ 2 := by
  classical
  have : (st.recs t).card ≤ (univ : Finset Bool).card :=
    card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.mpr (mem_univ _))
      (fun a ha b hb hab => h.one t ht a ha b hb hab)
  simpa using this

/-- The temporary base stays below `|Perm₀| + 2|Term| + |Dl|`. -/
lemma PInv.card_le {st : PState n} (h : PInv P Dl x₀ Term Perm₀ R st) :
    (st.perm ∪ st.res).card ≤ Perm₀.card + 2 * Term.card + Dl.card := by
  classical
  have h1 := card_union_le st.perm st.res
  have h2 := card_le_card h.perm_sub
  have h3 := card_union_le Perm₀ (Term.biUnion fun t => (st.recs t).image Prod.snd)
  have h4 : (Term.biUnion fun t => (st.recs t).image Prod.snd).card ≤ 2 * Term.card := by
    refine card_biUnion_le.trans ?_
    calc ∑ t ∈ Term, ((st.recs t).image Prod.snd).card ≤ ∑ _t ∈ Term, 2 :=
          sum_le_sum fun t ht => card_image_le.trans (h.rec_card ht)
      _ = 2 * Term.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h5 := h.res.card_le
  omega

/-- A promotion test fires. -/
def Fires (P : SimpleGraph (SignedVert H A)) (Term : Finset (Cube n)) (R : ℕ) (st : PState n) :
    Prop :=
  (∃ t ∈ Term, ∃ k, k ∉ st.perm ∪ st.res ∧ ∃ e, halfMiss P (st.perm ∪ st.res) t k e ≤ R) ∨
  (∃ t ∈ Term, ∃ k ∈ st.res, ∃ p, satCount P (st.perm ∪ st.res) t k p ≤ R)

/-- **One promotion** (l. 115–137), under the size bound that makes every class
of every row larger than `4R`. -/
theorem PInv.step {st : PState n} (hP : IsPairing P) (h : PInv P Dl x₀ Term Perm₀ R st)
    (hsize : 4 * R < 2 ^ (n - (Perm₀.card + 2 * Term.card + Dl.card) - 1))
    (hroom : Perm₀.card + 2 * Term.card + Dl.card + 2 ≤ n) (hf : Fires P Term R st) :
    ∃ st', PInv P Dl x₀ Term Perm₀ R st' ∧ st.perm ⊂ st'.perm ∧
      st.perm ∪ st.res ⊆ st'.perm ∪ st'.res := by
  classical
  set T := st.perm ∪ st.res
  have hT : T.card ≤ Perm₀.card + 2 * Term.card + Dl.card := h.card_le
  -- every class of a row of `T` is large
  have hclass : ∀ (t : Cube n) (p : Bool),
      4 * R < ((rowOf T t).filter fun y => (IsEven y ↔ p = true)).card := by
    intro t p
    obtain ⟨k, hk⟩ : ∃ k, k ∉ T := by
      by_contra hc; push Not at hc
      have := card_le_card (show (univ : Finset (Fin n)) ⊆ T from fun k _ => hc k)
      rw [card_univ, Fintype.card_fin] at this; omega
    have h2 := card_rowClass (T := T) t hk p
    have h3 : 2 ^ (n - (Perm₀.card + 2 * Term.card + Dl.card) - 1) ≤ 2 ^ (n - T.card - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (n - T.card) = 2 * 2 ^ (n - T.card - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  -- two buffer directions
  have htwo : ∀ k, k ∉ T → ∃ k', k' ∉ T ∧ k' ≠ k := by
    intro k hk
    by_contra hc; push Not at hc
    have := card_le_card (show (univ : Finset (Fin n)) ⊆ insert k T from by
      intro i _; by_cases hi : i ∈ T
      · exact mem_insert_of_mem hi
      · rw [hc i hi]; exact mem_insert_self _ _)
    rw [card_univ, Fintype.card_fin] at this
    have := card_insert_le k T
    omega
  have hdisjPR : ∀ k ∈ st.res, k ∉ st.perm := fun k hk hkP =>
    (mem_sdiff.mp (h.res.1 hk)).2 hkP
  rcases hf with ⟨t, ht, k, hkT, e, hmiss⟩ | ⟨t, ht, k, hkR, p, hsat⟩
  · -- test 1: promote a buffer direction
    have hkP : k ∉ st.perm := fun h' => hkT (mem_union_left _ h')
    have hkR : k ∉ st.res := fun h' => hkT (mem_union_right _ h')
    set p' : Bool := if t k = false then e else !e
    refine ⟨⟨insert k st.perm, st.res, Function.update st.recs t (insert (p', k) (st.recs t))⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact h.perm₀.trans (subset_insert _ _)
    · have : univ \ insert k st.perm = (univ \ st.perm).erase k := by
        ext i; simp [and_comm]
      rw [this]; exact h.res.erase_buffer hkR
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, by simp⟩)
      · rcases mem_union.mp (h.perm_sub hi) with h1 | h1
        · exact mem_union_left _ h1
        · obtain ⟨t', ht', hi'⟩ := mem_biUnion.mp h1
          refine mem_union_right _ (mem_biUnion.mpr ⟨t', ht', ?_⟩)
          by_cases htt : t' = t
          · subst htt; simp only [Function.update_self]
            exact image_subset_image (subset_insert _ _) hi'
          · simpa [Function.update_of_ne htt] using hi'
    · intro t' ht' a ha b hb hab
      by_cases htt : t' = t
      · subst htt
        simp only [Function.update_self, mem_insert] at ha hb
        -- a new record cannot share its class with an old one
        have fresh : ∀ c ∈ st.recs t', c.1 ≠ p' := by
          intro c hc hcp
          obtain ⟨hcP, hcs⟩ := h.sat t' ht' c hc
          obtain ⟨k', hk'T, hk'k⟩ := htwo k hkT
          have hck : c.2 ≠ k := fun h' => hkP (h' ▸ hcP)
          apply sat_half_conflict hP t' hkT hk'T (Ne.symm hk'k) hck c.1 e (hclass t' c.1)
          · exact hcs
          · exact hmiss
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exact absurd hab.symm (fresh b hb)
        · exact absurd hab (fresh a ha)
        · exact h.one t' ht' a ha b hb hab
      · simp only [Function.update_of_ne htt] at ha hb
        exact h.one t' ht' a ha b hb hab
    · intro t' ht' a ha
      have hsub : T ⊆ insert k st.perm ∪ st.res := by
        intro i hi; rcases mem_union.mp hi with h1 | h1
        · exact mem_union_left _ (mem_insert_of_mem h1)
        · exact mem_union_right _ h1
      by_cases htt : t' = t
      · subst htt
        simp only [Function.update_self, mem_insert] at ha
        rcases ha with rfl | ha
        · refine ⟨mem_insert_self _ _, ?_⟩
          have heq : insert k st.perm ∪ st.res = insert k T := by
            ext i; simp [T, or_assoc]
          rw [heq]
          exact (satCount_of_halfMiss hkT e).trans hmiss
        · obtain ⟨h1, h2⟩ := h.sat t' ht' a ha
          exact ⟨mem_insert_of_mem h1, (satCount_anti hsub _ _ _).trans h2⟩
      · simp only [Function.update_of_ne htt] at ha
        obtain ⟨h1, h2⟩ := h.sat t' ht' a ha
        exact ⟨mem_insert_of_mem h1, (satCount_anti hsub _ _ _).trans h2⟩
    · exact ssubset_insert hkP
    · intro i hi; rcases mem_union.mp hi with h1 | h1
      · exact mem_union_left _ (mem_insert_of_mem h1)
      · exact mem_union_right _ h1
  · -- test 2: promote a reserved direction
    have hkP : k ∉ st.perm := hdisjPR k hkR
    obtain ⟨Res', hRes'sub, -, hRes'⟩ := h.res.erase_reserved hkR
    have hsub : T ⊆ insert k st.perm ∪ Res' := by
      intro i hi; rcases mem_union.mp hi with h1 | h1
      · exact mem_union_left _ (mem_insert_of_mem h1)
      · by_cases hik : i = k
        · subst hik; exact mem_union_left _ (mem_insert_self _ _)
        · exact mem_union_right _ (hRes'sub (mem_erase.mpr ⟨hik, h1⟩))
    refine ⟨⟨insert k st.perm, Res', Function.update st.recs t (insert (p, k) (st.recs t))⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hsub⟩
    · exact h.perm₀.trans (subset_insert _ _)
    · have : univ \ insert k st.perm = (univ \ st.perm).erase k := by
        ext i; simp [and_comm]
      rw [this]; exact hRes'
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_union_right _ (mem_biUnion.mpr ⟨t, ht, by simp⟩)
      · rcases mem_union.mp (h.perm_sub hi) with h1 | h1
        · exact mem_union_left _ h1
        · obtain ⟨t', ht', hi'⟩ := mem_biUnion.mp h1
          refine mem_union_right _ (mem_biUnion.mpr ⟨t', ht', ?_⟩)
          by_cases htt : t' = t
          · subst htt; simp only [Function.update_self]
            exact image_subset_image (subset_insert _ _) hi'
          · simpa [Function.update_of_ne htt] using hi'
    · intro t' ht' a ha b hb hab
      by_cases htt : t' = t
      · subst htt
        simp only [Function.update_self, mem_insert] at ha hb
        have fresh : ∀ c ∈ st.recs t', c.1 ≠ p := by
          intro c hc hcp
          obtain ⟨hcP, hcs⟩ := h.sat t' ht' c hc
          have hck : c.2 ≠ k := fun h' => hkP (h' ▸ hcP)
          apply hck
          have hcs' : satCount P T t' c.2 p ≤ R := hcp ▸ hcs
          unfold satCount at hcs' hsat
          exact sat_conflict hP _ (by have := hclass t' p; omega) hcs' hsat
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exact absurd hab.symm (fresh b hb)
        · exact absurd hab (fresh a ha)
        · exact h.one t' ht' a ha b hb hab
      · simp only [Function.update_of_ne htt] at ha hb
        exact h.one t' ht' a ha b hb hab
    · intro t' ht' a ha
      by_cases htt : t' = t
      · subst htt
        simp only [Function.update_self, mem_insert] at ha
        rcases ha with rfl | ha
        · exact ⟨mem_insert_self _ _, (satCount_anti hsub _ _ _).trans hsat⟩
        · obtain ⟨h1, h2⟩ := h.sat t' ht' a ha
          exact ⟨mem_insert_of_mem h1, (satCount_anti hsub _ _ _).trans h2⟩
      · simp only [Function.update_of_ne htt] at ha
        obtain ⟨h1, h2⟩ := h.sat t' ht' a ha
        exact ⟨mem_insert_of_mem h1, (satCount_anti hsub _ _ _).trans h2⟩
    · exact ssubset_insert hkP

/-- **The promotions terminate** (l. 138–143). -/
theorem PInv.stable {st : PState n} (hP : IsPairing P) (h : PInv P Dl x₀ Term Perm₀ R st)
    (hsize : 4 * R < 2 ^ (n - (Perm₀.card + 2 * Term.card + Dl.card) - 1))
    (hroom : Perm₀.card + 2 * Term.card + Dl.card + 2 ≤ n) :
    ∃ st', PInv P Dl x₀ Term Perm₀ R st' ∧ ¬ Fires P Term R st' := by
  classical
  generalize hm : n - st.perm.card = m
  induction m using Nat.strong_induction_on generalizing st with
  | _ m ih =>
  by_cases hf : Fires P Term R st
  · obtain ⟨st', h', hlt, -⟩ := h.step hP hsize hroom hf
    have h1 := card_lt_card hlt
    have h2 : st'.perm.card ≤ n := by
      have := card_le_univ st'.perm; rwa [Fintype.card_fin] at this
    exact ih (n - st'.perm.card) (by omega) h' rfl
  · exact ⟨st, h, hf⟩

end Process

end X1362
