import X1362.SR4

/-!
# Weak axis, part 2: counts in the two slabs

Let `k` be a weak axis of a matching `Mn` of `Q_n`: more than `99/100 · 2^n/4` labels of the
phase `(k, c₀)` are matched along `k`.
* **`weak_slab_class`**: in each slab `s` (`u k = s`), the parity class `IsEven u ↔ s = c₀`
  (even in slab `c₀`, odd in the other slab) has at most `1/100 · 2^n/4` labels matched inside
  the slab.
* **`noweak_other`**: no other axis is weak (`n ≥ 3`).
* **`slab_internal_sum`**: from the exact slab balance of the exposed labels, the non-exposed
  labels of each slab have parity sum zero; hence the `k`-moment of the non-exposed labels
  vanishes (`internal_moment_k`).
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ}

lemma card_add_le_of_sub_sdiff {α : Type*} [DecidableEq α] {T X Y : Finset α} (hY : Y ⊆ X)
    (hT : T ⊆ X \ Y) : T.card + Y.card ≤ X.card := by
  have := card_le_card hT
  rw [card_sdiff_of_subset hY] at this
  have := card_le_card hY
  omega

open Classical in
/-- **The weak slabs.** -/
theorem weak_slab_class (Mn : SimpleGraph (Cube n)) (hM : IsMatchingGraph Mn) (hn : 2 ≤ n)
    (k : Fin n) (c₀ : Bool)
    (hw : 99 / 100 * ((2 : ℝ) ^ n / 4) < ((phaseSet k c₀).filter fun x => Mn.Adj x (flip k x)).card)
    (s : Bool) :
    ((univ.filter fun u : Cube n => u k = s ∧ (IsEven u ↔ s = c₀) ∧
      ∃ z, z k = s ∧ Mn.Adj u z).card : ℝ) ≤ 1 / 100 * (2 ^ n / 4) := by
  set A := (phaseSet k c₀).filter fun x => Mn.Adj x (flip k x)
  set T := univ.filter fun u : Cube n => u k = s ∧ (IsEven u ↔ s = c₀) ∧ ∃ z, z k = s ∧ Mn.Adj u z
  obtain ⟨l, hl⟩ : ∃ l : Fin n, l ≠ k := by
    by_cases h : k.1 = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  have hph := card_phaseSet k l hl.symm c₀
  have hA : A ⊆ phaseSet k c₀ := filter_subset _ _
  have key : T.card + A.card ≤ (phaseSet k c₀).card := by
    by_cases hs : s = c₀
    · subst hs
      apply card_add_le_of_sub_sdiff hA
      intro u hu
      obtain ⟨hk, he, z, hz, hMz⟩ := (Finset.mem_filter.mp hu).2
      refine mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, he.mpr rfl, hk⟩, fun huA => ?_⟩
      have h1 := (Finset.mem_filter.mp huA).2
      have := hM _ _ _ h1 hMz
      rw [← this, flip_apply_self, hk] at hz
      cases u k <;> simp at hz
    · -- the other slab: through `flip k`
      have hinj : Function.Injective (flip k : Cube n → Cube n) := flip_injective k
      have h1 : (phaseSet k c₀).card = ((phaseSet k c₀).image (flip k)).card :=
        (card_image_of_injective _ hinj).symm
      have h2 : A.card = (A.image (flip k)).card := (card_image_of_injective _ hinj).symm
      rw [h1, h2]
      apply card_add_le_of_sub_sdiff (image_subset_image hA)
      intro u hu
      obtain ⟨hk, he, z, hz, hMz⟩ := (Finset.mem_filter.mp hu).2
      have hne : ¬ IsEven u := fun h => hs (he.mp h)
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨flip k u, Finset.mem_filter.mpr ⟨mem_univ _,
        (isEven_flip k u).mpr hne, ?_⟩, flip_flip k u⟩, fun huA => ?_⟩
      · rw [flip_apply_self, hk]; cases s <;> cases c₀ <;> simp_all
      · obtain ⟨x, hxA, hxu⟩ := mem_image.mp huA
        have hx := (Finset.mem_filter.mp hxA).2
        rw [hxu] at hx
        have hxe : x = flip k u := by rw [← hxu, flip_flip]
        rw [hxe] at hx
        have := hM _ _ _ hx.symm hMz
        rw [← this, flip_apply_self, hk] at hz
        cases s <;> simp at hz
  have hT : (T.card : ℝ) + A.card ≤ (phaseSet k c₀).card := by exact_mod_cast key
  have hp : ((phaseSet k c₀).card : ℝ) = 2 ^ n / 4 := by
    have : ((phaseSet k c₀).card : ℝ) * 4 = 2 ^ n := by exact_mod_cast hph
    linarith
  linarith

open Classical in
/-- **No other weak axis.** -/
theorem noweak_other (Mn : SimpleGraph (Cube n)) (hM : IsMatchingGraph Mn) (hn : 3 ≤ n)
    (k : Fin n) (c₀ : Bool)
    (hw : 99 / 100 * ((2 : ℝ) ^ n / 4) < ((phaseSet k c₀).filter fun x => Mn.Adj x (flip k x)).card)
    (i : Fin n) (hik : i ≠ k) (c : Bool) :
    (((phaseSet i c).filter fun x => Mn.Adj x (flip i x)).card : ℝ) ≤ 99 / 100 * (2 ^ n / 4) := by
  have hT := weak_slab_class Mn hM (by omega) k c₀ hw c₀
  set T := univ.filter fun u : Cube n => u k = c₀ ∧ (IsEven u ↔ c₀ = c₀) ∧
    ∃ z, z k = c₀ ∧ Mn.Adj u z
  set Q := (phaseSet i c).filter fun x => x k ≠ c₀
  set Q' := (phaseSet i c).filter fun x => x k = c₀
  have hsub : ((phaseSet i c).filter fun x => Mn.Adj x (flip i x)) ⊆ T ∪ Q := by
    intro x hx
    obtain ⟨hxp, hxM⟩ := Finset.mem_filter.mp hx
    by_cases hk : x k = c₀
    · refine mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, hk, ?_, flip i x, ?_, hxM⟩)
      · simp only [iff_true]; exact (Finset.mem_filter.mp hxp).2.1
      · rw [flip_apply_ne (Ne.symm hik)]; exact hk
    · exact mem_union_right _ (Finset.mem_filter.mpr ⟨hxp, hk⟩)
  -- a third coordinate
  obtain ⟨l, -, hl⟩ : ∃ l ∈ (univ : Finset (Fin n)), l ∉ ({i, k} : Finset (Fin n)) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [card_univ, Fintype.card_fin]
    exact (card_le_two).trans_lt (by omega)
  simp only [mem_insert, mem_singleton, not_or] at hl
  obtain ⟨hli, hlk⟩ := hl
  have hQQ : Q.card = Q'.card := by
    apply card_bij (fun x _ => flip l (flip k x))
    · intro x hx
      obtain ⟨hxp, hk⟩ := Finset.mem_filter.mp hx
      obtain ⟨-, he, hi⟩ := Finset.mem_filter.mp hxp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [isEven_flip, isEven_flip, not_not]; exact he
      · rw [flip_apply_ne (Ne.symm hli), flip_apply_ne hik]; exact hi
      · rw [flip_apply_ne (Ne.symm hlk), flip_apply_self]
        cases h : x k <;> cases c₀ <;> simp_all
    · intro a _ b _ h
      exact flip_injective k (flip_injective l h)
    · intro y hy
      obtain ⟨hyp, hk⟩ := Finset.mem_filter.mp hy
      obtain ⟨-, he, hi⟩ := Finset.mem_filter.mp hyp
      refine ⟨flip k (flip l y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [isEven_flip, isEven_flip, not_not]; exact he
      · rw [flip_apply_ne hik, flip_apply_ne (Ne.symm hli)]; exact hi
      · rw [flip_apply_self, flip_apply_ne (Ne.symm hlk), hk]; cases c₀ <;> simp
      · rw [flip_flip, flip_flip]
  have hsplit := card_filter_add_card_filter_not (s := phaseSet i c) (fun x => x k = c₀)
  obtain ⟨j', hj'⟩ : ∃ j' : Fin n, j' ≠ i := ⟨k, Ne.symm hik⟩
  have hph := card_phaseSet i j' hj'.symm c
  have hQ : (Q.card : ℝ) ≤ 2 ^ n / 8 := by
    have h1 : Q'.card + Q.card = (phaseSet i c).card := hsplit
    have h2 : ((phaseSet i c).card : ℝ) * 4 = 2 ^ n := by exact_mod_cast hph
    have h3 : (Q'.card : ℝ) + Q.card = (phaseSet i c).card := by exact_mod_cast h1
    have h4 : (Q.card : ℝ) = Q'.card := by exact_mod_cast hQQ
    linarith
  have h1 : (((phaseSet i c).filter fun x => Mn.Adj x (flip i x)).card : ℝ) ≤ T.card + Q.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
  linarith

lemma psg_flip (i : Fin n) (u : Cube n) : psg (flip i u) = - psg u := by
  unfold psg
  by_cases h : IsEven u
  · have : ¬ IsEven (flip i u) := fun h' => (isEven_flip i u).mp h' h
    simp [h, this]
  · have : IsEven (flip i u) := (isEven_flip i u).mpr h
    simp [h, this]

open Classical in
/-- A slab has parity sum zero. -/
lemma slab_psg_sum (hn : 2 ≤ n) (k : Fin n) (s : Bool) :
    ∑ v ∈ univ.filter (fun v : Cube n => v k = s), psg v = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin n, l ≠ k := by
    by_cases h : k.1 = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  set S := univ.filter fun v : Cube n => v k = s
  have h : ∑ v ∈ S, psg v = ∑ v ∈ S, psg (flip l v) := by
    apply sum_nbij' (flip l) (flip l)
    · intro v hv
      simp only [S, Finset.mem_filter, mem_univ, true_and] at hv ⊢
      rw [flip_apply_ne (Ne.symm hl)]; exact hv
    · intro v hv
      simp only [S, Finset.mem_filter, mem_univ, true_and] at hv ⊢
      rw [flip_apply_ne (Ne.symm hl)]; exact hv
    · intro v _; exact flip_flip l v
    · intro v _; exact flip_flip l v
    · intro v _; rw [flip_flip]
  simp only [psg_flip, sum_neg_distrib] at h
  linarith

open Classical in
/-- **The non-exposed labels of each slab have parity sum zero.** -/
lemma slab_internal_sum (hn : 2 ≤ n) (Wn : Finset (Cube n)) (k : Fin n)
    (hbal : ∀ s : Bool, ∑ v ∈ univ.filter (fun v : Cube n => v k = s),
      (if v ∈ Wn then psg v else 0) = 0) (s : Bool) :
    ∑ v ∈ univ.filter (fun v : Cube n => v k = s ∧ v ∉ Wn), psg v = 0 := by
  have h1 := slab_psg_sum hn k s
  have h2 := hbal s
  have e : ∑ v ∈ univ.filter (fun v : Cube n => v k = s ∧ v ∉ Wn), psg v =
      ∑ v ∈ univ.filter (fun v : Cube n => v k = s), (if v ∈ Wn then 0 else psg v) := by
    rw [sum_ite, sum_const_zero, zero_add, filter_filter]
  have e2 : ∀ v, (if v ∈ Wn then (0 : ℤ) else psg v) = psg v - (if v ∈ Wn then psg v else 0) := by
    intro v; split_ifs <;> ring
  rw [e]; simp only [e2, sum_sub_distrib, h1, h2, sub_zero]

open Classical in
/-- The non-exposed labels of each slab are parity balanced. -/
lemma slab_internal_balanced (hn : 2 ≤ n) (Wn : Finset (Cube n)) (k : Fin n)
    (hbal : ∀ s : Bool, ∑ v ∈ univ.filter (fun v : Cube n => v k = s),
      (if v ∈ Wn then psg v else 0) = 0) (s : Bool) :
    ((univ.filter fun v : Cube n => v k = s ∧ v ∉ Wn).filter fun v => IsEven v).card =
      ((univ.filter fun v : Cube n => v k = s ∧ v ∉ Wn).filter fun v => ¬ IsEven v).card := by
  have hc := slab_internal_sum hn Wn k hbal s
  unfold psg at hc
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg, mul_one] at hc
  have : (((univ.filter fun v : Cube n => v k = s ∧ v ∉ Wn).filter fun v => IsEven v).card : ℤ) =
      ((univ.filter fun v : Cube n => v k = s ∧ v ∉ Wn).filter fun v => ¬ IsEven v).card := by
    linarith
  exact_mod_cast this

open Classical in
/-- **The `k`-moment of the non-exposed labels vanishes.** -/
lemma internal_moment_k (hn : 2 ≤ n) (Wn : Finset (Cube n)) (k : Fin n)
    (hbal : ∀ s : Bool, ∑ v ∈ univ.filter (fun v : Cube n => v k = s),
      (if v ∈ Wn then psg v else 0) = 0) :
    ∑ u ∈ Wnᶜ, psg u * zsgn (u k) = 0 := by
  rw [← sum_filter_add_sum_filter_not Wnᶜ (fun u => u k = true)]
  have h1 : ∑ u ∈ Wnᶜ.filter (fun u => u k = true), psg u * zsgn (u k) =
      - ∑ v ∈ univ.filter (fun v : Cube n => v k = true ∧ v ∉ Wn), psg v := by
    rw [← sum_neg_distrib]
    apply sum_congr
    · ext v; simp [and_comm]
    · intro v hv
      rw [(Finset.mem_filter.mp hv).2.1]; simp [zsgn]
  have h2 : ∑ u ∈ Wnᶜ.filter (fun u => ¬ u k = true), psg u * zsgn (u k) =
      ∑ v ∈ univ.filter (fun v : Cube n => v k = false ∧ v ∉ Wn), psg v := by
    apply sum_congr
    · ext v; simp [and_comm]
    · intro v hv
      have : v k = false := (Finset.mem_filter.mp hv).2.1
      rw [this]; simp [zsgn]
  rw [h1, h2, slab_internal_sum hn Wn k hbal, slab_internal_sum hn Wn k hbal]; simp

end X1362
