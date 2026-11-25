import X1362.FinishSep

/-!
# Directed finish: marking and blocked interfaces

`directed-finish.md` l. 31–50, in the form recorded in `PLAN_HIGHHOLE.md`.
* `markAxis15`: a row's inner phase is marked when more than `15D/64` of its
  rungs belong to `P`. At most one axis is marked (`marked_unique`).
* `blockedArc P mk x y`: for some formal tag `t`, more than `D/16` of the
  even tail tags at `x` agreeing with `t` on the marked axes of both rows
  are prescribed. A row has at most seven blocked out-arcs and seven
  blocked in-arcs, so `blockG` has at most 14 edges per row. In each
  direction its rows number at most `16/D` times the prescribed pairs.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- The marked axis of a row, at threshold `15D/64`. -/
noncomputable def markAxis15 (Px : SimpleGraph (Cube m)) : Option (Fin m) := by
  classical exact if h : ∃ j e, 15 * 2 ^ m < 64 * (halfCnt Px j e).card then some h.choose else none

lemma unmarked15 {Px : SimpleGraph (Cube m)} (hPx : IsMatchingGraph Px) (hm : 2 ≤ m) {j : Fin m}
    (hj : markAxis15 Px ≠ some j) (e : Bool) : 64 * (halfCnt Px j e).card ≤ 15 * 2 ^ m := by
  classical
  by_contra h
  push Not at h
  unfold markAxis15 at hj
  split_ifs at hj with hex
  · obtain ⟨e₀, he₀⟩ := hex.choose_spec
    have hne : hex.choose ≠ j := fun h' => hj (by rw [h'])
    exact marked_unique hPx hm hne e₀ e (by omega) (by omega)
  · exact hex ⟨j, e, h⟩

/-- Agreement with a formal tag on an optional axis. -/
def agreeOn (o : Option (Fin m)) (t w : Cube m) : Prop :=
  match o with
  | none => True
  | some j => w j = t j

instance (o : Option (Fin m)) (t w : Cube m) : Decidable (agreeOn o t w) := by
  unfold agreeOn; cases o <;> infer_instance

open Classical in
/-- Prescribed even tail tags of the arc `x → y`. -/
noncomputable def presEven (P : SimpleGraph (Cube d × Cube m)) (x y : Cube d) : Finset (Cube m) :=
  univ.filter fun w => psgn x * psgn w = 1 ∧ P.Adj (x, w) (y, w)

open Classical in
/-- A blocked arc. -/
def blockedArc (P : SimpleGraph (Cube d × Cube m)) (mk : Cube d → Option (Fin m)) (x y : Cube d) :
    Prop :=
  ∃ t : Cube m, 2 ^ m < 16 * ((presEven P x y).filter fun w =>
    agreeOn (mk x) t w ∧ agreeOn (mk y) t w).card

/-- The blocked interfaces. -/
def blockG (P : SimpleGraph (Cube d × Cube m)) (mk : Cube d → Option (Fin m)) : SimpleGraph (Cube d) where
  Adj x y := (cubeGraph d).Adj x y ∧ (blockedArc P mk x y ∨ blockedArc P mk y x)
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => (cubeGraph d).loopless.irrefl x h.1⟩

lemma blockG_le (P : SimpleGraph (Cube d × Cube m)) (mk : Cube d → Option (Fin m)) :
    blockG P mk ≤ cubeGraph d := fun _ _ h => h.1

lemma blocked_card {P : SimpleGraph (Cube d × Cube m)} {mk : Cube d → Option (Fin m)} {x y : Cube d}
    (h : blockedArc P mk x y) : 2 ^ m < 16 * (presEven P x y).card := by
  classical
  obtain ⟨t, ht⟩ := h
  exact lt_of_lt_of_le ht (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

lemma card_psgn_half (hm : 1 ≤ m) (x : Cube d) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    2 * (univ.filter fun w : Cube m => psgn x * psgn w = s).card = 2 ^ m := by
  classical
  -- the flip of the first coordinate exchanges the two classes
  set i : Fin m := ⟨0, by omega⟩
  have hflip : ∀ w : Cube m, psgn (flip i w) = - psgn w := by
    intro w
    unfold psgn
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), flip_apply_self]
    rw [prod_congr rfl (fun k hk => by rw [flip_apply_ne (ne_of_mem_erase hk)])]
    cases w i <;> simp [zsgn]
  have hx : psgn x = 1 ∨ psgn x = -1 := psgn_cases x
  have hc : (univ.filter fun w : Cube m => psgn x * psgn w = s).card =
      (univ.filter fun w : Cube m => ¬ psgn x * psgn w = s).card := by
    apply card_nbij' (flip i) (flip i)
    · intro w hw
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
      rw [hflip]; rcases hx with h | h <;> rcases hs with h' | h' <;> rw [h] at hw ⊢ <;>
        subst h' <;> omega
    · intro w hw
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
      rw [hflip]
      rcases hx with h | h <;> rcases hs with h' | h' <;> rw [h] at hw ⊢ <;> subst h' <;>
        rcases psgn_cases w with h'' | h'' <;> rw [h''] at hw ⊢ <;> simp_all
    · intro w _; exact flip_flip i w
    · intro w _; exact flip_flip i w
  have := card_filter_add_card_filter_not (s := (univ : Finset (Cube m)))
    (fun w => psgn x * psgn w = s)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

/-- Counting blocked arcs among pairwise disjoint subsets of a class of size `2^{m-1}`. -/
lemma card_blocked_family (hm : 1 ≤ m) {ι : Type*} (I : Finset ι) (S : ι → Finset (Cube m))
    (C : Finset (Cube m)) (hC : 2 * C.card = 2 ^ m) (hSC : ∀ i ∈ I, S i ⊆ C)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (hbig : ∀ i ∈ I, 2 ^ m < 16 * (S i).card) : I.card ≤ 7 := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1 : ∑ i ∈ I, (S i).card ≤ C.card := by
    rw [← card_biUnion (fun i hi j hj hij => hdisj i hi j hj hij)]
    exact card_le_card (biUnion_subset.mpr hSC)
  have h2 : ∑ _i ∈ I, 2 ^ m < ∑ i ∈ I, 16 * (S i).card := sum_lt_sum_of_nonempty hne hbig
  rw [sum_const, smul_eq_mul, ← mul_sum] at h2
  have h3 : I.card * 2 ^ m < 8 * 2 ^ m := by omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right h3)

open Classical in
lemma blocked_out_le (hm : 1 ≤ m) {P : SimpleGraph (Cube d × Cube m)} (hP : IsMatchingGraph P)
    (mk : Cube d → Option (Fin m)) (x : Cube d) :
    (univ.filter fun i : Fin d => blockedArc P mk x (flip i x)).card ≤ 7 := by
  classical
  apply card_blocked_family hm _ (fun i => presEven P x (flip i x))
    (univ.filter fun w : Cube m => psgn x * psgn w = 1) (card_psgn_half hm x 1 (Or.inl rfl))
  · intro i _ w hw
    unfold presEven at hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.1⟩
  · intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro w h1 h2
    unfold presEven at h1 h2
    have := hP _ _ _ (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    exact hij (flip_eq_flip_iff.mp (congrArg Prod.fst this))
  · intro i hi; exact blocked_card (mem_filter.mp hi).2

open Classical in
lemma blocked_in_le (hm : 1 ≤ m) {P : SimpleGraph (Cube d × Cube m)} (hP : IsMatchingGraph P)
    (mk : Cube d → Option (Fin m)) (x : Cube d) :
    (univ.filter fun i : Fin d => blockedArc P mk (flip i x) x).card ≤ 7 := by
  classical
  apply card_blocked_family hm _ (fun i => presEven P (flip i x) x)
    (univ.filter fun w : Cube m => psgn x * psgn w = -1) (card_psgn_half hm x (-1) (Or.inr rfl))
  · intro i _ w hw
    unfold presEven at hw
    have h := (mem_filter.mp hw).2.1
    rw [psgn_flip] at h
    exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
  · intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro w h1 h2
    unfold presEven at h1 h2
    have := hP _ _ _ (mem_filter.mp h1).2.2.symm (mem_filter.mp h2).2.2.symm
    exact hij (flip_eq_flip_iff.mp (congrArg Prod.fst this))
  · intro i hi; exact blocked_card (mem_filter.mp hi).2

open Classical in
/-- **At most 14 blocked interfaces per row.** -/
theorem blockG_vertex_le (hm : 1 ≤ m) {P : SimpleGraph (Cube d × Cube m)} (hP : IsMatchingGraph P)
    (mk : Cube d → Option (Fin m)) (x : Cube d) :
    (univ.filter fun i : Fin d => (blockG P mk).Adj x (flip i x)).card ≤ 14 := by
  classical
  have hsub : (univ.filter fun i : Fin d => (blockG P mk).Adj x (flip i x)) ⊆
      (univ.filter fun i : Fin d => blockedArc P mk x (flip i x)) ∪
        (univ.filter fun i : Fin d => blockedArc P mk (flip i x) x) := by
    intro i hi
    rcases (mem_filter.mp hi).2.2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have := card_union_le (univ.filter fun i : Fin d => blockedArc P mk x (flip i x))
    (univ.filter fun i : Fin d => blockedArc P mk (flip i x) x)
  have := blocked_out_le hm hP mk x
  have := blocked_in_le hm hP mk x
  have := card_le_card hsub
  omega

open Classical in
/-- Prescribed pairs along an outer direction, counted from both ends. -/
noncomputable def pairsDir (P : SimpleGraph (Cube d × Cube m)) (i : Fin d) : ℕ :=
  (univ.filter fun p : Cube d × Cube m => P.Adj p (flip i p.1, p.2)).card

open Classical in
/-- **Blocked rows in one direction.** -/
theorem blockG_dir_le {P : SimpleGraph (Cube d × Cube m)} (mk : Cube d → Option (Fin m)) (i : Fin d) :
    (univ.filter fun x => (blockG P mk).Adj x (flip i x)).card * 2 ^ m ≤ 16 * pairsDir P i := by
  classical
  set Q : Cube d → Finset (Cube m) := fun x => univ.filter fun w => P.Adj (x, w) (flip i x, w)
  have hpt : ∀ x ∈ univ.filter (fun x => (blockG P mk).Adj x (flip i x)), 2 ^ m ≤ 16 * (Q x).card := by
    intro x hx
    rcases (mem_filter.mp hx).2.2 with h | h
    · have := blocked_card h
      have : presEven P x (flip i x) ⊆ Q x := by
        intro w hw; unfold presEven at hw; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.2⟩
      have := card_le_card this; omega
    · have := blocked_card h
      have : presEven P (flip i x) x ⊆ Q x := by
        intro w hw; unfold presEven at hw
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2.2.symm⟩
      have := card_le_card this; omega
  have h1 := sum_le_sum hpt
  rw [sum_const, smul_eq_mul, ← mul_sum] at h1
  have h2 : ∑ x ∈ univ.filter (fun x => (blockG P mk).Adj x (flip i x)), (Q x).card ≤ pairsDir P i := by
    refine (sum_le_sum_of_subset (filter_subset _ _)).trans (le_of_eq ?_)
    unfold pairsDir
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl; intro x _
    rw [← card_map (rowEmb x)]
    congr 1; ext ⟨y, w⟩
    simp only [Q, mem_map, mem_filter, mem_univ, true_and, rowEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨w', hw', he⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨hw', rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨w, h, rfl⟩
  exact h1.trans (Nat.mul_le_mul_left _ h2)

end X1362
