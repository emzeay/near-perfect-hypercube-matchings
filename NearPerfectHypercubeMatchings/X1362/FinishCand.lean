import X1362.FinishBlock

/-!
# Directed finish: candidate counts

* `card_class_ge`: for `m ≥ 3`, the tags with a prescribed physical sign at
  row `x` and up to two prescribed bits number at least `2^{m-3}`.
* `card_cross_cand`: an unblocked arc has at least `2^{m-4} - 4` free even
  tail tags agreeing with any formal tag on the marked axes.
* `card_repair_cand`: an unmarked phase has at least `2^m/64 - 4` free live
  rungs.
* `card_ball`: all Hamming balls of radius `ρ` have the same size.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

open Classical in
/-- **Class sizes.** -/
theorem card_class_ge (hm : 3 ≤ m) (x : Cube d) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (o₁ o₂ : Option (Fin m)) (t : Cube m) :
    2 ^ (m - 3) ≤ (univ.filter fun w : Cube m => psgn x * psgn w = s ∧ agreeOn o₁ t w ∧
      agreeOn o₂ t w).card := by
  classical
  -- a free coordinate `k` and a second free coordinate `k'`
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin m, o₁ ≠ some k ∧ o₂ ≠ some k := by
    by_contra h
    push Not at h
    have : (univ : Finset (Fin m)) ⊆ (o₁.toFinset ∪ o₂.toFinset) := by
      intro k _
      by_cases h1 : o₁ = some k
      · simp [h1]
      · simp [h k h1]
    have := card_le_card this
    rw [card_univ, Fintype.card_fin] at this
    have := card_union_le o₁.toFinset o₂.toFinset
    have h1 : o₁.toFinset.card ≤ 1 := by cases o₁ <;> simp
    have h2 : o₂.toFinset.card ≤ 1 := by cases o₂ <;> simp
    omega
  -- the bit-class
  set Cb := univ.filter fun w : Cube m => agreeOn o₁ t w ∧ agreeOn o₂ t w
  have hag : ∀ o : Option (Fin m), o ≠ some k → ∀ w, agreeOn o t (flip k w) ↔ agreeOn o t w := by
    intro o ho w
    cases o with
    | none => simp [agreeOn]
    | some j =>
      have : j ≠ k := fun h => ho (by rw [h])
      simp only [agreeOn]; rw [flip_apply_ne this]
  -- the bit-class has at least `2^{m-2}` labels
  have hCb : 2 ^ (m - 2) ≤ Cb.card := by
    -- count by the values outside the (at most two) constrained coordinates
    set S : Finset (Fin m) := o₁.toFinset ∪ o₂.toFinset
    have hS : S.card ≤ 2 := by
      show (o₁.toFinset ∪ o₂.toFinset).card ≤ 2
      have := card_union_le o₁.toFinset o₂.toFinset
      have h1 : o₁.toFinset.card ≤ 1 := by cases o₁ <;> simp
      have h2 : o₂.toFinset.card ≤ 1 := by cases o₂ <;> simp
      omega
    -- `rowOf S t ⊆ Cb` and `rowOf S t` has `2^{m - |S|}` labels
    have hsub : rowOf S t ⊆ Cb := by
      intro w hw
      rw [mem_rowOf] at hw
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · cases h : o₁ with
        | none => simp [agreeOn]
        | some j => simp only [agreeOn]; exact hw j (by simp [S, h])
      · cases h : o₂ with
        | none => simp [agreeOn]
        | some j => simp only [agreeOn]; exact hw j (by simp [S, h])
    have hrow := card_rowOf (n := m) S t
    have : 2 ^ (m - 2) ≤ 2 ^ (m - S.card) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := card_le_card hsub
    omega
  -- flipping `k` exchanges the two signs inside the bit-class
  have hsplit := card_filter_add_card_filter_not (s := Cb) (fun w => psgn x * psgn w = s)
  have hswap : (Cb.filter fun w => psgn x * psgn w = s).card = (Cb.filter fun w => ¬ psgn x * psgn w = s).card := by
    apply card_nbij' (flip k) (flip k)
    · intro w hw
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_univ, true_and, Cb] at hw ⊢
      refine ⟨⟨(hag o₁ hk1 w).mpr hw.1.1, (hag o₂ hk2 w).mpr hw.1.2⟩, ?_⟩
      rw [psgn_flip]
      rcases psgn_cases x with h | h <;> rcases psgn_cases w with h' | h' <;>
        rcases hs with rfl | rfl <;> simp_all
    · intro w hw
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_univ, true_and, Cb] at hw ⊢
      refine ⟨⟨(hag o₁ hk1 w).mpr hw.1.1, (hag o₂ hk2 w).mpr hw.1.2⟩, ?_⟩
      rw [psgn_flip]
      rcases psgn_cases x with h | h <;> rcases psgn_cases w with h' | h' <;>
        rcases hs with rfl | rfl <;> simp_all
    · intro w _; exact flip_flip k w
    · intro w _; exact flip_flip k w
  have e : (univ.filter fun w : Cube m => psgn x * psgn w = s ∧ agreeOn o₁ t w ∧ agreeOn o₂ t w) =
      Cb.filter fun w => psgn x * psgn w = s := by
    ext w; simp [Cb]; tauto
  rw [e]
  have h2 : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
    rw [← pow_succ']; congr 1; omega
  omega

open Classical in
/-- Crossing candidates. -/
noncomputable def crossCand (P : SimpleGraph (Cube d × Cube m)) (mk : Cube d → Option (Fin m))
    (A : Cube d → Finset (Cube m)) (x y : Cube d) (t : Cube m) : Finset (Cube m) :=
  univ.filter fun w => psgn x * psgn w = 1 ∧ agreeOn (mk x) t w ∧ agreeOn (mk y) t w ∧
    w ∉ A x ∧ w ∉ A y ∧ ¬ P.Adj (x, w) (y, w)

open Classical in
/-- **Crossing candidates are plentiful.** -/
theorem card_cross_cand (hm : 4 ≤ m) (P : SimpleGraph (Cube d × Cube m)) (mk : Cube d → Option (Fin m))
    (A : Cube d → Finset (Cube m)) {x y : Cube d} (t : Cube m) (hnb : ¬ blockedArc P mk x y)
    (hAx : (A x).card ≤ 2) (hAy : (A y).card ≤ 2) :
    2 ^ (m - 4) ≤ (crossCand P mk A x y t).card + 4 := by
  classical
  set C := univ.filter fun w : Cube m => psgn x * psgn w = 1 ∧ agreeOn (mk x) t w ∧ agreeOn (mk y) t w
  have hC : 2 ^ (m - 3) ≤ C.card := card_class_ge (by omega) x 1 (Or.inl rfl) (mk x) (mk y) t
  have hpres : 16 * ((presEven P x y).filter fun w => agreeOn (mk x) t w ∧ agreeOn (mk y) t w).card ≤ 2 ^ m := by
    by_contra h; push Not at h; exact hnb ⟨t, h⟩
  have hsub : C ⊆ crossCand P mk A x y t ∪ ((presEven P x y).filter fun w =>
      agreeOn (mk x) t w ∧ agreeOn (mk y) t w) ∪ (A x ∪ A y) := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hw).2
    by_cases hA : w ∈ A x ∨ w ∈ A y
    · exact mem_union_right _ (mem_union.mpr hA)
    push Not at hA
    by_cases hP : P.Adj (x, w) (y, w)
    · refine mem_union_left _ (mem_union_right _ ?_)
      unfold presEven; simp only [mem_filter, mem_univ, true_and]; exact ⟨⟨h1, hP⟩, h2, h3⟩
    · refine mem_union_left _ (mem_union_left _ ?_)
      unfold crossCand; simp only [mem_filter, mem_univ, true_and]; exact ⟨h1, h2, h3, hA.1, hA.2, hP⟩
  have := card_le_card hsub
  have u1 := card_union_le (crossCand P mk A x y t ∪ ((presEven P x y).filter fun w =>
      agreeOn (mk x) t w ∧ agreeOn (mk y) t w)) (A x ∪ A y)
  have u2 := card_union_le (crossCand P mk A x y t) ((presEven P x y).filter fun w =>
      agreeOn (mk x) t w ∧ agreeOn (mk y) t w)
  have u3 := card_union_le (A x) (A y)
  have h8 : 2 ^ (m - 3) = 2 * 2 ^ (m - 4) := by rw [← pow_succ']; congr 1; omega
  have h16 : 2 ^ m = 16 * 2 ^ (m - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  omega

open Classical in
/-- Repair candidates. -/
noncomputable def repCand (P : SimpleGraph (Cube d × Cube m)) (A : Cube d → Finset (Cube m))
    (x : Cube d) (i : Fin m) (e : Bool) : Finset (Cube m) :=
  univ.filter fun w => w i = false ∧ inPhase i e w ∧ w ∉ A x ∧ flip i w ∉ A x ∧
    ¬ P.Adj (x, w) (x, flip i w)

open Classical in
/-- **Repair candidates are plentiful.** -/
theorem card_repair_cand (hm : 3 ≤ m) {P : SimpleGraph (Cube d × Cube m)} (hP : IsMatchingGraph P)
    (A : Cube d → Finset (Cube m)) {x : Cube d} {i : Fin m}
    (hi : markAxis15 (P.comap (rowEmb x)) ≠ some i) (e : Bool) (hA : (A x).card ≤ 2) :
    2 ^ m ≤ 64 * ((repCand P A x i e).card + 4) := by
  classical
  set Px := P.comap (rowEmb x)
  have hPx : IsMatchingGraph Px := fun a b c h1 h2 => (rowEmb x).injective (hP _ _ _ h1 h2)
  have hl := unmarked15 hPx (by omega) hi e
  set Hl := univ.filter fun w : Cube m => w i = false ∧ inPhase i e w
  have hHl : 4 * Hl.card = 2 ^ m := card_halfLayer_phase (by omega) i e
  have hsub : Hl ⊆ repCand P A x i e ∪ halfCnt Px i e ∪ (A x ∪ (A x).image (flip i)) := by
    intro w hw
    obtain ⟨h1, h2⟩ := (mem_filter.mp hw).2
    by_cases hA1 : w ∈ A x
    · exact mem_union_right _ (mem_union_left _ hA1)
    by_cases hA2 : flip i w ∈ A x
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_, hA2, flip_flip _ _⟩))
    by_cases hP' : P.Adj (x, w) (x, flip i w)
    · refine mem_union_left _ (mem_union_right _ ?_)
      unfold halfCnt; exact mem_filter.mpr ⟨mem_univ _, h1, h2, hP'⟩
    · refine mem_union_left _ (mem_union_left _ ?_)
      unfold repCand; exact mem_filter.mpr ⟨mem_univ _, h1, h2, hA1, hA2, hP'⟩
  have := card_le_card hsub
  have u1 := card_union_le (repCand P A x i e ∪ halfCnt Px i e) (A x ∪ (A x).image (flip i))
  have u2 := card_union_le (repCand P A x i e) (halfCnt Px i e)
  have u3 := card_union_le (A x) ((A x).image (flip i))
  have u4 := card_image_le (s := A x) (f := flip i)
  omega

/-- The Hamming ball. -/
noncomputable def hball (q : Cube m) (ρ : ℕ) : Finset (Cube m) := by
  classical exact univ.filter fun w => hammingDist w q ≤ ρ

lemma card_hball (q : Cube m) (ρ : ℕ) : (hball q ρ).card = (hball (fun _ : Fin m => false) ρ).card := by
  classical
  unfold hball
  apply card_nbij' (fun w i => xor (w i) (q i)) (fun w i => xor (w i) (q i))
  · intro w hw
    simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
    refine le_trans (le_of_eq ?_) hw
    unfold hammingDist; congr 1; ext i; cases hw : w i <;> cases hq : q i <;> simp [hw, hq]
  · intro w hw
    simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
    refine le_trans (le_of_eq ?_) hw
    unfold hammingDist; congr 1; ext i; cases hw : w i <;> cases hq : q i <;> simp [hw, hq]
  · intro w _; funext i; simp
  · intro w _; funext i; simp

end X1362
