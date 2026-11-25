import X1362.SRBox
import X1362.SmallSurv
import X1362.Shores
import X1362.RG1
import X1362.RN2
import X1362.ClockGlue
import X1362.Avail
import X1362.ThickMk

/-!
# From the survivor output to a finish-ready forest, part 1: counting lemmas

Auxiliary counts for `finishReady_of_survReady` (`SR2.lean`):
* `card_rows_split`, `card_rowsOver`: labels over a set of rows, and the outer
  rows over a set of background addresses (`|rowsOver U| = 2^t |U|`);
* `internal_balanced`: from the exact slab balance of the exposed labels, the
  internal labels are parity balanced;
* `pairsDir_le`: prescribed pairs along an outer direction are rungs of `M` or new
  pairs;
* `rungsSigned_le`: prescribed rungs of one inner axis and one moment sign, bounded
  by two phases of rungs of `M` and the new pairs (for `avail_count`).
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ}

open Classical in
/-- Labels of `Q_n` over a set of rows of a split. -/
lemma card_rows_split (O : Finset (Fin n)) (U : Finset (Cube O.card)) :
    (univ.filter fun u : Cube n => (splitO O u).1 ∈ U).card = U.card * 2 ^ (n - O.card) := by
  rw [← card_reserve_labels (R := n - O.card) U, ← card_map (splitO O).toEmbedding]
  congr 1; ext q
  simp only [mem_map, Finset.mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · intro hq; exact ⟨(splitO O).symm q, by simpa using hq, by simp⟩

open Classical in
/-- **Outer rows over background addresses.** -/
lemma card_rowsOver {Ob O : Finset (Fin n)} (hOO : Ob ⊆ O) (U : Finset (Cube Ob.card)) :
    (rowsOver hOO U).card * 2 ^ (n - O.card) = U.card * 2 ^ (n - Ob.card) := by
  rw [← card_rows_split, ← card_rows_split]
  congr 1; ext u
  simp only [Finset.mem_filter, mem_univ, true_and, mem_rowsOver, rowMap_split]

open Classical in
/-- **The internal labels are parity balanced**, from the exact slab balance. -/
lemma internal_balanced (hn : 1 ≤ n) (Wn : Finset (Cube n)) (j : Fin n)
    (hbal : ∀ s : Bool, ∑ v ∈ univ.filter (fun v : Cube n => v j = s),
      (if v ∈ Wn then psg v else 0) = 0) :
    ((univ.filter fun u => u ∉ Wn).filter fun u => IsEven u).card =
      ((univ.filter fun u => u ∉ Wn).filter fun u => ¬ IsEven u).card := by
  have hWc : Wnᶜ = univ.filter fun u => u ∉ Wn := by ext u; simp
  rw [← hWc]
  have hall := sum_psg_univ hn
  rw [← sum_add_sum_compl Wn] at hall
  have hW0 : ∑ u ∈ Wn, psg u = 0 := by
    have h0 := hbal false; have h1 := hbal true
    have : ∑ u ∈ Wn, psg u = ∑ v ∈ univ.filter (fun v : Cube n => v j = false),
        (if v ∈ Wn then psg v else 0) + ∑ v ∈ univ.filter (fun v : Cube n => v j = true),
        (if v ∈ Wn then psg v else 0) := by
      rw [sum_ite_mem, sum_ite_mem, ← sum_union]
      · apply sum_congr _ (fun _ _ => rfl)
        ext v; simp only [mem_inter, mem_union, Finset.mem_filter, mem_univ, true_and]
        cases v j <;> simp
      · rw [Finset.disjoint_left]; intro v h1 h2
        simp only [mem_inter, Finset.mem_filter, mem_univ, true_and] at h1 h2
        rw [h1.1] at h2; exact absurd h2.1 (by simp)
    rw [this, h0, h1, add_zero]
  have hc : ∑ u ∈ Wnᶜ, psg u = 0 := by linarith
  unfold psg at hc
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg, mul_one] at hc
  have : ((Wnᶜ.filter fun u => IsEven u).card : ℤ) = (Wnᶜ.filter fun u => ¬ IsEven u).card := by
    linarith
  exact_mod_cast this

lemma inO_injective (O : Finset (Fin n)) : Function.Injective (inO O) := fun _ _ h =>
  (Fintype.equivFinOfCardEq (card_compl_O O)).symm.injective (Subtype.ext h)

/-- A flip of an inner coordinate is a flip of the inner part. -/
lemma splitO_flip_inner (O : Finset (Fin n)) (u : Cube n) (i : Fin (n - O.card)) :
    splitO O (flip (inO O i) u) = ((splitO O u).1, flip i (splitO O u).2) := by
  apply Prod.ext
  · funext i'
    show (splitO O (flip (inO O i) u)).1 i' = (splitO O u).1 i'
    rw [splitO_fst, flip_apply_ne, splitO_fst]
    intro e; exact inO_notMem O i (e ▸ outO_mem O i')
  · funext j
    show (splitO O (flip (inO O i) u)).2 j = flip i (splitO O u).2 j
    rw [splitO_snd]
    by_cases h : j = i
    · subst h; rw [flip_apply_self, flip_apply_self, splitO_snd]
    · rw [flip_apply_ne (fun e => h (inO_injective O e)), flip_apply_ne h, splitO_snd]

lemma splitO_symm_flip_in (O : Finset (Fin n)) (x : Cube O.card) (w : Cube (n - O.card))
    (i : Fin (n - O.card)) :
    (splitO O).symm (x, flip i w) = flip (inO O i) ((splitO O).symm (x, w)) := by
  apply (splitO O).injective
  rw [Equiv.apply_symm_apply, splitO_flip_inner, Equiv.apply_symm_apply]

open Classical in
/-- **Prescribed pairs along an outer direction**: rungs of `Mn` or pairs at the set `Nw`. -/
lemma pairsDir_le (O : Finset (Fin n)) (Pn Mn : SimpleGraph (Cube n)) (Nw : Finset (Cube n))
    (hsupp : ∀ x y, Pn.Adj x y → Mn.Adj x y ∨ x ∈ Nw) (i : Fin O.card) :
    pairsDir (Pn.comap (splitO O).symm) i ≤
      (univ.filter fun x => Mn.Adj x (flip (outO O i) x)).card + Nw.card := by
  unfold pairsDir
  set e := (splitO O).symm
  have himg : (univ.filter fun p : Cube O.card × Cube (n - O.card) =>
      (Pn.comap e).Adj p (flip i p.1, p.2)).image e ⊆
      (univ.filter fun x => Mn.Adj x (flip (outO O i) x)) ∪ Nw := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have hp' : Pn.Adj (e p) (flip (outO O i) (e p)) := by
      have := (Finset.mem_filter.mp hp).2
      simp only [comap_adj] at this
      have e1 : e (flip i p.1, p.2) = flip (outO O i) (e p) := by
        simp only [e]; rw [splitO_symm_flip]
      rwa [e1] at this
    rcases hsupp _ _ hp' with h | h
    · exact mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ h
  rw [← card_image_of_injective _ e.injective]
  exact (card_le_card himg).trans (card_union_le _ _)

open Classical in
/-- **Prescribed rungs of an inner axis with one moment sign.** -/
lemma rungsSigned_le (O : Finset (Fin n)) (Pn Mn : SimpleGraph (Cube n)) (Nw : Finset (Cube n))
    (hsupp : ∀ x y, Pn.Adj x y → Mn.Adj x y ∨ x ∈ Nw) (i : Fin (n - O.card)) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    ∃ c : Bool, (univ.filter fun q : Cube O.card × Cube (n - O.card) =>
      moment q.1 q.2 (some i) = s ∧ (Pn.comap (splitO O).symm).Adj q (q.1, flip i q.2)).card ≤
      2 * ((phaseSet (inO O i) c).filter fun x => Mn.Adj x (flip (inO O i) x)).card + Nw.card := by
  set e := (splitO O).symm
  set k := inO O i
  obtain ⟨c, hc⟩ : ∃ c : Bool, zsgn c = s := by
    rcases hs with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  refine ⟨c, ?_⟩
  set E := (phaseSet k c).filter fun x => Mn.Adj x (flip k x)
  -- the moment in `Q_n` coordinates
  have hmom : ∀ q : Cube O.card × Cube (n - O.card), moment q.1 q.2 (some i) = psgn (e q) * zsgn (e q k) := by
    intro q
    simp only [moment]
    have h1 := psgn_splitO O (e q)
    simp only [e, Equiv.apply_symm_apply] at h1
    rw [h1]
    congr 2
    have := splitO_snd O ((splitO O).symm q) i
    simp only [Equiv.apply_symm_apply] at this
    rw [this]
  have hzs : ∀ b : Bool, zsgn b = s → b = c := by
    intro b hb; rw [← hc] at hb
    cases b <;> cases c <;> first | rfl | (simp [zsgn] at hb)
  have himg : (univ.filter fun q : Cube O.card × Cube (n - O.card) =>
      moment q.1 q.2 (some i) = s ∧ (Pn.comap e).Adj q (q.1, flip i q.2)).image e ⊆
      (E ∪ E.image (flip k)) ∪ Nw := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    obtain ⟨hqm, hqP⟩ := (Finset.mem_filter.mp hq).2
    have hP' : Pn.Adj (e q) (flip k (e q)) := by
      simp only [comap_adj] at hqP
      have e1 : e (q.1, flip i q.2) = flip k (e q) := by
        simp only [e, k]; rw [splitO_symm_flip_in]
      rwa [e1] at hqP
    rw [hmom] at hqm
    rcases hsupp _ _ hP' with hM | hN
    · apply mem_union_left
      by_cases hev : IsEven (e q)
      · apply mem_union_left
        rw [(psgn_eq_one_iff _).mpr hev, one_mul] at hqm
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, hev, hzs _ hqm⟩, hM⟩
      · apply mem_union_right
        refine mem_image.mpr ⟨flip k (e q), ?_, flip_flip k _⟩
        have hpm : psgn (e q) = -1 := by
          rcases psgn_cases (e q) with h | h
          · exact absurd ((psgn_eq_one_iff _).mp h) hev
          · exact h
        rw [hpm] at hqm
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, (isEven_flip k _).mpr hev, ?_⟩, ?_⟩
        · apply hzs
          rw [flip_apply_self]
          cases h : e q k <;> rw [h] at hqm <;> simp [zsgn] at hqm ⊢ <;> omega
        · rw [flip_flip]; exact hM.symm
    · exact mem_union_right _ hN
  rw [← card_image_of_injective _ e.injective]
  refine (card_le_card himg).trans ((card_union_le _ _).trans ?_)
  have : (E ∪ E.image (flip k)).card ≤ 2 * E.card :=
    (card_union_le _ _).trans (by have := card_image_le (s := E) (f := flip k); omega)
  omega

end X1362
