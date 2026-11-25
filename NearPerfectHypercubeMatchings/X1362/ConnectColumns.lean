import X1362.BlockCompletion
import X1362.BalancedGroup

/-!
# Columns for a connection pack

`guarded-pure-deletions.md` l. 151–166. At a boundary interface `x y`, choose
a light direction `j` and two inner rungs `w₁ w₁^j`, `w₂ w₂^j` in opposite
phases of `j`. The four labels avoid a prescribed set `Del` (old faults,
guard ends and their mates, representative ends), and no pair of the current
pairing joins two of them, in either row.
-/

namespace X1362

open SimpleGraph Finset

variable {m : ℕ}

open Classical in
/-- Rungs of `P` in direction `j`, counted by their `j = 0` end. -/
noncomputable def rungCount (P : SimpleGraph (Cube m)) (j : Fin m) : ℕ :=
  (univ.filter fun w : Cube m => w j = false ∧ P.Adj w (flip j w)).card

lemma flip_eq_flip_dir {i j : Fin m} {w : Cube m} (h : flip i w = flip j w) : i = j := by
  by_contra hne
  have := congrFun h i
  rw [flip_apply_self, flip_apply_ne hne] at this
  cases hw : w i <;> simp [hw] at this

lemma sum_rungCount_le {P : SimpleGraph (Cube m)} (hP : IsMatchingGraph P) :
    ∑ j, rungCount P j ≤ 2 ^ m := by
  classical
  unfold rungCount
  rw [← card_sigma, ← card_cube m]
  apply card_le_card_of_injOn (fun p => p.2) (fun _ _ => mem_coe.mpr (mem_univ _))
  rintro ⟨i, w⟩ hi ⟨j, w'⟩ hj (h : w = w')
  subst h
  simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, coe_filter, Set.mem_setOf_eq,
    true_and] at hi hj
  have := flip_eq_flip_dir (hP _ _ _ hi.2.2 hj.2.2)
  subst this; rfl

lemma exists_light_dir (hm : 1 ≤ m) {Px Py : SimpleGraph (Cube m)} (hx : IsMatchingGraph Px)
    (hy : IsMatchingGraph Py) : ∃ j, m * (rungCount Px j + rungCount Py j) ≤ 2 ^ (m + 1) := by
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hsum : ∑ j, m * (rungCount Px j + rungCount Py j) ≤ ∑ _j : Fin m, 2 ^ (m + 1) := by
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, pow_succ]
    have := sum_rungCount_le hx; have := sum_rungCount_le hy
    nlinarith
  obtain ⟨j, -, hj⟩ := exists_le_of_sum_le hne hsum
  exact ⟨j, hj⟩

open Classical in
lemma card_nbr_le_one {P : SimpleGraph (Cube m)} (hP : IsMatchingGraph P) (u : Cube m) :
    (univ.filter fun v => P.Adj u v).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro a ha b hb
  exact hP _ _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2

open Classical in
/-- A free rung avoiding `B` in a half-layer. -/
lemma exists_free_rung (hm : 2 ≤ m) {Px Py : SimpleGraph (Cube m)} (j : Fin m) (e : Bool)
    (B : Finset (Cube m)) (hroom : 2 * B.card + rungCount Px j + rungCount Py j < 2 ^ m / 4) :
    ∃ w, w j = false ∧ (IsEven w ↔ e = true) ∧ w ∉ B ∧ flip j w ∉ B ∧
      ¬ Px.Adj w (flip j w) ∧ ¬ Py.Adj w (flip j w) := by
  classical
  set half := univ.filter fun v : Cube m => v j = false ∧ (IsEven v ↔ e = true)
  set rx := univ.filter fun w : Cube m => w j = false ∧ Px.Adj w (flip j w)
  set ry := univ.filter fun w : Cube m => w j = false ∧ Py.Adj w (flip j w)
  have hhalf : 4 * half.card = 2 ^ m := card_halfLayer hm j e
  have hkill : (B ∪ B.image (flip j) ∪ rx ∪ ry).card ≤ 2 * B.card + rungCount Px j + rungCount Py j := by
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _).trans ?_
    have := card_image_le (s := B) (f := flip j)
    have hrx : rx.card = rungCount Px j := by unfold rungCount; convert rfl
    have hry : ry.card = rungCount Py j := by unfold rungCount; convert rfl
    omega
  have hlt : (B ∪ B.image (flip j) ∪ rx ∪ ry).card < half.card := by omega
  obtain ⟨w, hw, hwk⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hw1, hw2⟩ := (mem_filter.mp hw).2
  simp only [mem_union, mem_image, not_or] at hwk
  obtain ⟨⟨⟨hB, hBi⟩, hrx⟩, hry⟩ := hwk
  refine ⟨w, hw1, hw2, hB, fun h => hBi ⟨_, h, flip_flip j w⟩, fun h => hrx ?_, fun h => hry ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, hw1, h⟩
  · exact mem_filter.mpr ⟨mem_univ _, hw1, h⟩

/-- **Columns for a connection pack** (l. 151–166). -/
theorem connect_columns (hm : 16 ≤ m) {Px Py : SimpleGraph (Cube m)} (hx : IsMatchingGraph Px)
    (hy : IsMatchingGraph Py) (Del : Finset (Cube m)) (hroom : 2 * Del.card + 8 < 2 ^ (m - 3)) :
    ∃ j w₁ w₂, w₁ j = false ∧ w₂ j = false ∧ IsEven w₁ ∧ ¬ IsEven w₂ ∧
      (∀ w ∈ rootGroup w₁ (flip j w₁) w₂ (flip j w₂), w ∉ Del) ∧
      (∀ u ∈ rootGroup w₁ (flip j w₁) w₂ (flip j w₂), ∀ v ∈ rootGroup w₁ (flip j w₁) w₂ (flip j w₂),
        ¬ Px.Adj u v ∧ ¬ Py.Adj u v) := by
  classical
  obtain ⟨j, hj⟩ := exists_light_dir (by omega) hx hy
  set X := 2 ^ (m - 3)
  have h8 : 2 ^ m = 8 * X := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have h16 : 2 ^ (m + 1) = 16 * X := by rw [pow_succ, h8]; ring
  have hN : rungCount Px j + rungCount Py j ≤ X := by
    have : 16 * (rungCount Px j + rungCount Py j) ≤ m * (rungCount Px j + rungCount Py j) :=
      Nat.mul_le_mul_right _ hm
    omega
  have hq : 2 ^ m / 4 = 2 * X := by rw [h8]; omega
  obtain ⟨w₁, hj₁, he₁, hB₁, hfB₁, hr₁x, hr₁y⟩ := exists_free_rung (Px := Px) (Py := Py)
    (by omega) j true Del (by rw [hq]; omega)
  set M := univ.filter fun v => Px.Adj w₁ v ∨ Px.Adj (flip j w₁) v ∨ Py.Adj w₁ v ∨
    Py.Adj (flip j w₁) v
  have hM : M.card ≤ 4 := by
    have e : M = (univ.filter fun v => Px.Adj w₁ v) ∪ (univ.filter fun v => Px.Adj (flip j w₁) v) ∪
        (univ.filter fun v => Py.Adj w₁ v) ∪ (univ.filter fun v => Py.Adj (flip j w₁) v) := by
      ext v; simp [M, or_assoc]
    rw [e]
    have := card_nbr_le_one hx w₁; have := card_nbr_le_one hx (flip j w₁)
    have := card_nbr_le_one hy w₁; have := card_nbr_le_one hy (flip j w₁)
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _).trans ?_
    omega
  have hDM : (Del ∪ M).card ≤ Del.card + 4 := (card_union_le _ _).trans (by omega)
  obtain ⟨w₂, hj₂, he₂, hB₂, hfB₂, hr₂x, hr₂y⟩ := exists_free_rung (Px := Px) (Py := Py)
    (by omega) j false (Del ∪ M) (by rw [hq]; omega)
  have he₁' : IsEven w₁ := by simpa using he₁
  have he₂' : ¬ IsEven w₂ := by simpa using he₂
  have hnM : ∀ v, v ∉ M → ¬ Px.Adj w₁ v ∧ ¬ Px.Adj (flip j w₁) v ∧ ¬ Py.Adj w₁ v ∧
      ¬ Py.Adj (flip j w₁) v := by
    intro v hv; simp only [M, mem_filter, mem_univ, true_and, not_or] at hv; exact hv
  obtain ⟨a1, a2, a3, a4⟩ := hnM w₂ (fun h => hB₂ (mem_union_right _ h))
  obtain ⟨b1, b2, b3, b4⟩ := hnM (flip j w₂) (fun h => hfB₂ (mem_union_right _ h))
  refine ⟨j, w₁, w₂, hj₁, hj₂, he₁', he₂', ?_, ?_⟩
  · intro w hw
    simp only [rootGroup, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hB₁
    · exact hfB₁
    · exact fun h => hB₂ (mem_union_left _ h)
    · exact fun h => hfB₂ (mem_union_left _ h)
  · intro u hu v hv
    simp only [rootGroup, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      first
      | exact h.ne rfl
      | exact hr₁x h | exact hr₁x h.symm | exact hr₁y h | exact hr₁y h.symm
      | exact hr₂x h | exact hr₂x h.symm | exact hr₂y h | exact hr₂y h.symm
      | exact a1 h | exact a1 h.symm | exact a2 h | exact a2 h.symm
      | exact a3 h | exact a3 h.symm | exact a4 h | exact a4 h.symm
      | exact b1 h | exact b1 h.symm | exact b2 h | exact b2 h.symm
      | exact b3 h | exact b3 h.symm | exact b4 h | exact b4 h.symm

end X1362
