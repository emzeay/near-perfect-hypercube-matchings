import X1362.ExtendCut2

/-!
# Extending a nonreserve cut, part 3: routing and loads

Two unflagged neighbours `b^j, b^{j'}` of a flagged centre `b` are compared
along `b^j → b^{jj'} → b^{j'}` when `b^{jj'}` is unflagged, and otherwise
along the average of the detours `b^j → b^{ja} → b^{jj'a} → b^{j'a} → b^{j'}`
over the auxiliary directions `a`. Each term is attributed to a directed
unflagged edge; the fibres have size at most `s` (direct routes, aligned
edges) or `s D` (detours).
-/

namespace X1362

open Finset

variable {D : ℕ}

/-- **Fibre counting.** -/
lemma sum_le_fiber {α β : Type*} [DecidableEq β] (T : Finset α) (E : Finset β) (e : α → β)
    (he : ∀ t ∈ T, e t ∈ E) (φ : β → ℝ) (hφ : ∀ x, 0 ≤ φ x) (K : ℕ)
    (hK : ∀ x ∈ E, (T.filter fun t => e t = x).card ≤ K) :
    ∑ t ∈ T, φ (e t) ≤ K * ∑ x ∈ E, φ x := by
  rw [← sum_fiberwise_of_maps_to he, mul_sum]
  apply sum_le_sum; intro x hx
  rw [sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2]), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK x hx) (hφ x)

open Classical in
/-- The directed unflagged edges. -/
noncomputable def uEdges (F : Finset (Cube D)) : Finset (Cube D × Fin D) :=
  (Fᶜ ×ˢ univ).filter fun e => flip e.2 e.1 ∉ F

open Classical in
lemma nvar_eq (F : Finset (Cube D)) (f : Cube D → ℝ) :
    nvar F f = ∑ e ∈ uEdges F, |f e.1 - f (flip e.2 e.1)| := by
  unfold nvar uEdges
  rw [sum_filter, sum_product]
  apply sum_congr rfl; intro b _
  unfold freeD; rw [sum_filter]

open Classical in
/-- The auxiliary directions of a detour. -/
noncomputable def auxD (F : Finset (Cube D)) (b : Cube D) (j j' : Fin D) : Finset (Fin D) :=
  univ.filter fun a => a ≠ j ∧ a ≠ j' ∧ flip a (flip j b) ∉ F ∧ flip a (flip j' b) ∉ F ∧
    flip j' (flip a (flip j b)) ∉ F

lemma flip_flip_comm3 (i j k : Fin D) (x : Cube D) :
    flip j (flip k (flip i (flip j x))) = flip k (flip i x) := by
  rw [flip_comm' j k, flip_comm' j i, flip_flip]

open Classical in
lemma card_auxD_ge (F : Finset (Cube D)) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s) (b : Cube D)
    (j j' : Fin D) : D ≤ (auxD F b j j').card + 2 + 3 * s := by
  have hsub : (univ : Finset (Fin D)) ⊆ auxD F b j j' ∪ ({j, j'} ∪ (flagD F (flip j b) ∪
      (flagD F (flip j' b) ∪ flagD F (flip j' (flip j b))))) := by
    intro a _
    by_cases h : a ∈ auxD F b j j'
    · exact mem_union_left _ h
    · apply mem_union_right
      simp only [auxD, mem_filter, mem_univ, true_and, not_and, not_not] at h
      by_cases h1 : a = j
      · simp [h1]
      by_cases h2 : a = j'
      · simp [h2]
      by_cases h3 : flip a (flip j b) ∈ F
      · simp [flagD, h3]
      by_cases h4 : flip a (flip j' b) ∈ F
      · simp [flagD, h4]
      have h5 := h h1 h2 h3 h4
      have : flip a (flip j' (flip j b)) ∈ F := by rw [flip_comm' a j']; exact h5
      simp [flagD, this]
  have := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at this
  have c1 := card_union_le (auxD F b j j') ({j, j'} ∪ (flagD F (flip j b) ∪
      (flagD F (flip j' b) ∪ flagD F (flip j' (flip j b)))))
  have c2 := card_union_le ({j, j'} : Finset (Fin D)) (flagD F (flip j b) ∪
      (flagD F (flip j' b) ∪ flagD F (flip j' (flip j b))))
  have c3 := card_union_le (flagD F (flip j b)) (flagD F (flip j' b) ∪ flagD F (flip j' (flip j b)))
  have c4 := card_union_le (flagD F (flip j' b)) (flagD F (flip j' (flip j b)))
  have c5 : ({j, j'} : Finset (Fin D)).card ≤ 2 := card_le_two
  have := hs (flip j b); have := hs (flip j' b); have := hs (flip j' (flip j b))
  omega

open Classical in
/-- The route bound for two neighbours of a centre. -/
noncomputable def rtD (F : Finset (Cube D)) (f : Cube D → ℝ) (b : Cube D) (j j' : Fin D) : ℝ :=
    if (flip j' (flip j b) ∉ F) then
      |f (flip j b) - f (flip j' (flip j b))| + |f (flip j' (flip j b)) - f (flip j' b)|
    else (∑ a ∈ auxD F b j j', (|f (flip j b) - f (flip a (flip j b))| +
        |f (flip a (flip j b)) - f (flip j' (flip a (flip j b)))| +
        |f (flip j' (flip a (flip j b))) - f (flip a (flip j' b))| +
        |f (flip a (flip j' b)) - f (flip j' b)|)) / (auxD F b j j').card

lemma abs_le_rtD (F : Finset (Cube D)) (f : Cube D → ℝ) (b : Cube D) (j j' : Fin D)
    (hne : (auxD F b j j').Nonempty) : |f (flip j b) - f (flip j' b)| ≤ rtD F f b j j' := by
  classical
  unfold rtD
  by_cases h : flip j' (flip j b) ∈ F
  · rw [if_neg (not_not.mpr h)]
    have hc : (0 : ℝ) < (auxD F b j j').card := by exact_mod_cast hne.card_pos
    rw [le_div_iff₀ hc, mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro a _
    have t1 := abs_sub_le (f (flip j b)) (f (flip a (flip j b))) (f (flip j' b))
    have t2 := abs_sub_le (f (flip a (flip j b))) (f (flip j' (flip a (flip j b)))) (f (flip j' b))
    have t3 := abs_sub_le (f (flip j' (flip a (flip j b)))) (f (flip a (flip j' b))) (f (flip j' b))
    linarith
  · rw [if_pos h]; exact abs_sub_le _ _ _

open Classical in
lemma card_pairs_flag_le (F : Finset (Cube D)) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s)
    (g : Fin D → Cube D) :
    ((univ ×ˢ univ).filter fun p : Fin D × Fin D => p.2 ∈ flagD F (g p.1)).card ≤ D * s := by
  rw [card_filter, sum_product]
  calc ∑ x : Fin D, ∑ y : Fin D, (if y ∈ flagD F (g x) then 1 else 0)
      = ∑ x : Fin D, (flagD F (g x)).card := by
        apply sum_congr rfl; intro x _; rw [← card_filter]; congr 1; ext y; simp
    _ ≤ ∑ _x : Fin D, s := sum_le_sum fun x _ => hs _
    _ = D * s := by simp

lemma flip_alt (i j : Fin D) (x : Cube D) : flip i (flip j (flip i (flip j x))) = x := by
  rw [flip_comm' i j x, flip_flip, flip_flip]

lemma flip3 (i j k : Fin D) (x : Cube D) : flip i (flip j (flip k (flip i x))) = flip j (flip k x) := by
  rw [flip_comm' i j, flip_comm' i k, flip_flip]

open Classical in
/-- Triples `((b, j), j')` of a flagged centre and two unflagged directions. -/
noncomputable def tup0 (F : Finset (Cube D)) : Finset ((Cube D × Fin D) × Fin D) :=
  ((F ×ˢ univ) ×ˢ univ).filter fun t => t.1.2 ∈ freeD F t.1.1 ∧ t.2 ∈ freeD F t.1.1

open Classical in
noncomputable def tup1 (F : Finset (Cube D)) : Finset ((Cube D × Fin D) × Fin D) :=
  (tup0 F).filter fun t => flip t.2 (flip t.1.2 t.1.1) ∉ F

open Classical in
noncomputable def tup2 (F : Finset (Cube D)) : Finset ((Cube D × Fin D) × Fin D) :=
  (tup0 F).filter fun t => flip t.2 (flip t.1.2 t.1.1) ∈ F

open Classical in
noncomputable def tup2a (F : Finset (Cube D)) : Finset (((Cube D × Fin D) × Fin D) × Fin D) :=
  (tup2 F ×ˢ univ).filter fun u => u.2 ∈ auxD F u.1.1.1 u.1.1.2 u.1.2

/-- The difference across a directed edge. -/
def phiE (f : Cube D → ℝ) (e : Cube D × Fin D) : ℝ := |f e.1 - f (flip e.2 e.1)|

lemma phiE_nonneg (f : Cube D → ℝ) (e : Cube D × Fin D) : 0 ≤ phiE f e := abs_nonneg _

lemma mem_tup0 {F : Finset (Cube D)} {t : (Cube D × Fin D) × Fin D} :
    t ∈ tup0 F ↔ t.1.1 ∈ F ∧ flip t.1.2 t.1.1 ∉ F ∧ flip t.2 t.1.1 ∉ F := by
  classical
  simp [tup0, mem_freeD]

lemma mem_uEdges {F : Finset (Cube D)} {e : Cube D × Fin D} :
    e ∈ uEdges F ↔ e.1 ∉ F ∧ flip e.2 e.1 ∉ F := by
  classical simp [uEdges]

lemma mem_tup2a {F : Finset (Cube D)} {u : ((Cube D × Fin D) × Fin D) × Fin D} (hu : u ∈ tup2a F) :
    u.1.1.1 ∈ F ∧ flip u.1.1.2 u.1.1.1 ∉ F ∧ flip u.1.2 u.1.1.1 ∉ F ∧
      flip u.2 (flip u.1.1.2 u.1.1.1) ∉ F ∧ flip u.2 (flip u.1.2 u.1.1.1) ∉ F ∧
      flip u.1.2 (flip u.2 (flip u.1.1.2 u.1.1.1)) ∉ F := by
  classical
  simp only [tup2a, mem_filter, mem_product, mem_univ, and_true] at hu
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨-, -, a3, a4, a5⟩ := (mem_filter.mp hu2).2
  obtain ⟨b1, b2, b3⟩ := mem_tup0.mp (mem_filter.mp hu1).1
  exact ⟨b1, b2, b3, a3, a4, a5⟩

lemma flagD_mem {F : Finset (Cube D)} {c : Cube D} {i : Fin D} : i ∈ flagD F c ↔ flip i c ∈ F := by
  classical simp [flagD]

open Classical in
lemma tup0_sum (F : Finset (Cube D)) (G : (Cube D × Fin D) × Fin D → ℝ) :
    ∑ b ∈ F, ∑ j ∈ freeD F b, ∑ j' ∈ freeD F b, G ((b, j), j') = ∑ t ∈ tup0 F, G t := by
  unfold tup0
  rw [sum_filter, sum_product, sum_product]
  apply sum_congr rfl; intro b _
  unfold freeD
  simp only [sum_filter]
  apply sum_congr rfl; intro j _
  by_cases hj : flip j b ∈ F <;> simp [hj]

open Classical in
/-- **Direct routes.** -/
lemma direct_le (F : Finset (Cube D)) (f : Cube D → ℝ) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s) :
    ∑ t ∈ tup1 F, rtD F f t.1.1 t.1.2 t.2 ≤ 2 * s * nvar F f := by
  rw [nvar_eq]
  set e1 : (Cube D × Fin D) × Fin D → Cube D × Fin D := fun t => (flip t.1.2 t.1.1, t.2)
  set e2 : (Cube D × Fin D) × Fin D → Cube D × Fin D := fun t => (flip t.2 (flip t.1.2 t.1.1), t.1.2)
  have hsplit : ∀ t ∈ tup1 F, rtD F f t.1.1 t.1.2 t.2 = phiE f (e1 t) + phiE f (e2 t) := by
    intro t ht
    have h := (mem_filter.mp ht).2
    simp only [rtD, if_pos h, phiE, e1, e2]
    rw [flip_comm' t.1.2 t.2, flip_comm' t.1.2 t.1.2, flip_flip]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  have b1 : ∑ t ∈ tup1 F, phiE f (e1 t) ≤ s * ∑ e ∈ uEdges F, phiE f e := by
    apply sum_le_fiber (tup1 F) (uEdges F) e1 _ (phiE f) (phiE_nonneg f) s
    · intro x _
      refine (card_le_card_of_injOn (fun t => t.1.2) (t := flagD F x.1) ?_ ?_).trans (hs x.1)
      · intro t ht
        obtain ⟨ht1, hte⟩ := mem_filter.mp (mem_coe.mp ht)
        have hb := (mem_tup0.mp (mem_filter.mp ht1).1).1
        rw [mem_coe, flagD_mem, ← hte]; simp only [e1, flip_flip]; exact hb
      · intro t ht t' ht' hjj
        obtain ⟨-, hte⟩ := mem_filter.mp (mem_coe.mp ht)
        obtain ⟨-, hte'⟩ := mem_filter.mp (mem_coe.mp ht')
        simp only at hjj
        simp only [e1, Prod.ext_iff] at hte hte'
        have hb : t.1.1 = t'.1.1 := by
          rw [← flip_flip t.1.2 t.1.1, hte.1, hjj, ← hte'.1, flip_flip]
        exact Prod.ext (Prod.ext hb hjj) (hte.2.trans hte'.2.symm)
    · intro t ht
      obtain ⟨ht0, h⟩ := mem_filter.mp ht
      exact mem_uEdges.mpr ⟨(mem_tup0.mp ht0).2.1, h⟩
  have b2 : ∑ t ∈ tup1 F, phiE f (e2 t) ≤ s * ∑ e ∈ uEdges F, phiE f e := by
    apply sum_le_fiber (tup1 F) (uEdges F) e2 _ (phiE f) (phiE_nonneg f) s
    · intro x _
      refine (card_le_card_of_injOn (fun t => t.2) (t := flagD F (flip x.2 x.1)) ?_ ?_).trans (hs _)
      · intro t ht
        obtain ⟨ht1, hte⟩ := mem_filter.mp (mem_coe.mp ht)
        have hb := (mem_tup0.mp (mem_filter.mp ht1).1).1
        rw [mem_coe, flagD_mem, ← hte]; simp only [e2]; rw [flip_alt]; exact hb
      · intro t ht t' ht' hjj
        obtain ⟨-, hte⟩ := mem_filter.mp (mem_coe.mp ht)
        obtain ⟨-, hte'⟩ := mem_filter.mp (mem_coe.mp ht')
        simp only at hjj
        simp only [e2, Prod.ext_iff] at hte hte'
        have hj : t.1.2 = t'.1.2 := hte.2.trans hte'.2.symm
        have hb : t.1.1 = t'.1.1 := by
          rw [← flip_flip t.1.2 t.1.1, ← flip_flip t.2 (flip t.1.2 t.1.1), hte.1, hjj, ← hte'.1,
            hj, flip_flip, flip_flip]
        exact Prod.ext (Prod.ext hb hj) hjj
    · intro t ht
      obtain ⟨ht0, h⟩ := mem_filter.mp ht
      refine mem_uEdges.mpr ⟨h, ?_⟩
      simp only [e2]; rw [flip_comm' t.1.2 t.2, flip_comm' t.1.2 t.1.2, flip_flip]
      exact (mem_tup0.mp ht0).2.2
  have hphi : ∑ e ∈ uEdges F, phiE f e = ∑ e ∈ uEdges F, |f e.1 - f (flip e.2 e.1)| := rfl
  rw [hphi] at b1 b2
  linarith

open Classical in
lemma pairs_flag_card (F : Finset (Cube D)) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s)
    (g : Fin D → Cube D) {T : Finset (((Cube D × Fin D) × Fin D) × Fin D)}
    (m : ((Cube D × Fin D) × Fin D) × Fin D → Fin D × Fin D)
    (hm : ∀ u ∈ T, (m u).2 ∈ flagD F (g (m u).1)) (hinj : Set.InjOn m T) : T.card ≤ D * s :=
  (card_le_card_of_injOn m (t := (univ ×ˢ univ).filter fun p : Fin D × Fin D => p.2 ∈ flagD F (g p.1))
    (fun u hu => mem_coe.mpr (mem_filter.mpr ⟨by simp, hm u (mem_coe.mp hu)⟩)) hinj).trans
    (card_pairs_flag_le F hs g)

open Classical in
lemma detour3 (F : Finset (Cube D)) (f : Cube D → ℝ) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s) :
    ∑ u ∈ tup2a F, phiE f (flip u.1.1.2 u.1.1.1, u.2) ≤ (D * s : ℕ) * ∑ e ∈ uEdges F, phiE f e := by
  apply sum_le_fiber (tup2a F) (uEdges F) _ _ (phiE f) (phiE_nonneg f)
  · intro x _
    apply pairs_flag_card F hs (fun _ => x.1) (fun u => (u.1.2, u.1.1.2))
    · intro u hu
      obtain ⟨hu1, hue⟩ := mem_filter.mp hu
      rw [flagD_mem, ← hue]; simp only [flip_flip]; exact (mem_tup2a hu1).1
    · intro u hu u' hu' huu
      obtain ⟨-, hue⟩ := mem_filter.mp (mem_coe.mp hu)
      obtain ⟨-, hue'⟩ := mem_filter.mp (mem_coe.mp hu')
      simp only [Prod.ext_iff] at hue hue' huu
      have hb : u.1.1.1 = u'.1.1.1 := by
        rw [← flip_flip u.1.1.2 u.1.1.1, hue.1, huu.2, ← hue'.1, flip_flip]
      exact Prod.ext (Prod.ext (Prod.ext hb huu.2) huu.1) (hue.2.trans hue'.2.symm)
  · intro u hu
    obtain ⟨-, h2, -, h4, -, -⟩ := mem_tup2a hu
    exact mem_uEdges.mpr ⟨h2, h4⟩

open Classical in
lemma detour4 (F : Finset (Cube D)) (f : Cube D → ℝ) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s) :
    ∑ u ∈ tup2a F, phiE f (flip u.2 (flip u.1.1.2 u.1.1.1), u.1.2) ≤
      (D * s : ℕ) * ∑ e ∈ uEdges F, phiE f e := by
  apply sum_le_fiber (tup2a F) (uEdges F) _ _ (phiE f) (phiE_nonneg f)
  · intro x _
    apply pairs_flag_card F hs (fun a => flip a x.1) (fun u => (u.2, u.1.1.2))
    · intro u hu
      obtain ⟨hu1, hue⟩ := mem_filter.mp hu
      rw [flagD_mem, ← hue]; simp only [flip_flip]; exact (mem_tup2a hu1).1
    · intro u hu u' hu' huu
      obtain ⟨-, hue⟩ := mem_filter.mp (mem_coe.mp hu)
      obtain ⟨-, hue'⟩ := mem_filter.mp (mem_coe.mp hu')
      simp only [Prod.ext_iff] at hue hue' huu
      have hb : u.1.1.1 = u'.1.1.1 := by
        rw [← flip_flip u.1.1.2 u.1.1.1, ← flip_flip u.2 (flip u.1.1.2 u.1.1.1), hue.1, huu.1,
          huu.2, ← hue'.1, flip_flip, flip_flip]
      exact Prod.ext (Prod.ext (Prod.ext hb huu.2) (hue.2.trans hue'.2.symm)) huu.1
  · intro u hu
    obtain ⟨-, -, -, h4, -, h6⟩ := mem_tup2a hu
    exact mem_uEdges.mpr ⟨h4, h6⟩

open Classical in
lemma detour5 (F : Finset (Cube D)) (f : Cube D → ℝ) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s) :
    ∑ u ∈ tup2a F, phiE f (flip u.1.2 (flip u.2 (flip u.1.1.2 u.1.1.1)), u.1.1.2) ≤
      (D * s : ℕ) * ∑ e ∈ uEdges F, phiE f e := by
  apply sum_le_fiber (tup2a F) (uEdges F) _ _ (phiE f) (phiE_nonneg f)
  · intro x _
    apply pairs_flag_card F hs (fun j' => flip x.2 (flip j' x.1)) (fun u => (u.1.2, u.2))
    · intro u hu
      obtain ⟨hu1, hue⟩ := mem_filter.mp hu
      rw [flagD_mem, ← hue]; simp only
      rw [flip_flip, flip_comm' u.1.1.2 u.2, flip_flip, flip_flip]
      exact (mem_tup2a hu1).1
    · intro u hu u' hu' huu
      obtain ⟨-, hue⟩ := mem_filter.mp (mem_coe.mp hu)
      obtain ⟨-, hue'⟩ := mem_filter.mp (mem_coe.mp hu')
      simp only [Prod.ext_iff] at hue hue' huu
      have hj : u.1.1.2 = u'.1.1.2 := hue.2.trans hue'.2.symm
      have hb : u.1.1.1 = u'.1.1.1 := by
        rw [← flip_flip u.1.1.2 u.1.1.1, ← flip_flip u.2 (flip u.1.1.2 u.1.1.1),
          ← flip_flip u.1.2 (flip u.2 (flip u.1.1.2 u.1.1.1)), hue.1, huu.1, huu.2, hj, ← hue'.1,
          flip_flip, flip_flip, flip_flip]
      exact Prod.ext (Prod.ext (Prod.ext hb hj) huu.1) huu.2
  · intro u hu
    obtain ⟨-, -, -, -, h5, h6⟩ := mem_tup2a hu
    refine mem_uEdges.mpr ⟨h6, ?_⟩
    simp only
    rw [flip3 u.1.1.2 u.1.2 u.2 u.1.1.1, flip_comm' u.1.2 u.2]; exact h5

open Classical in
lemma detour6 (F : Finset (Cube D)) (f : Cube D → ℝ) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s) :
    ∑ u ∈ tup2a F, phiE f (flip u.2 (flip u.1.2 u.1.1.1), u.2) ≤
      (D * s : ℕ) * ∑ e ∈ uEdges F, phiE f e := by
  apply sum_le_fiber (tup2a F) (uEdges F) _ _ (phiE f) (phiE_nonneg f)
  · intro x _
    apply pairs_flag_card F hs (fun _ => flip x.2 x.1) (fun u => (u.1.1.2, u.1.2))
    · intro u hu
      obtain ⟨hu1, hue⟩ := mem_filter.mp hu
      rw [flagD_mem, ← hue]; simp only [flip_flip]; exact (mem_tup2a hu1).1
    · intro u hu u' hu' huu
      obtain ⟨-, hue⟩ := mem_filter.mp (mem_coe.mp hu)
      obtain ⟨-, hue'⟩ := mem_filter.mp (mem_coe.mp hu')
      simp only [Prod.ext_iff] at hue hue' huu
      have ha : u.2 = u'.2 := hue.2.trans hue'.2.symm
      have hb : u.1.1.1 = u'.1.1.1 := by
        rw [← flip_flip u.1.2 u.1.1.1, ← flip_flip u.2 (flip u.1.2 u.1.1.1), hue.1, huu.2, ha,
          ← hue'.1, flip_flip, flip_flip]
      exact Prod.ext (Prod.ext (Prod.ext hb huu.1) huu.2) ha
  · intro u hu
    obtain ⟨-, -, h3, -, h5, -⟩ := mem_tup2a hu
    exact mem_uEdges.mpr ⟨h5, by simp only [flip_flip]; exact h3⟩

open Classical in
/-- **Detours.** -/
lemma detour_le (F : Finset (Cube D)) (f : Cube D → ℝ) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s)
    (hD : 10 * s + 10 ≤ D) :
    ∑ t ∈ tup2 F, rtD F f t.1.1 t.1.2 t.2 ≤ 8 * s * nvar F f := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  set X : ((Cube D × Fin D) × Fin D) × Fin D → ℝ := fun u =>
    phiE f (flip u.1.1.2 u.1.1.1, u.2) + phiE f (flip u.2 (flip u.1.1.2 u.1.1.1), u.1.2) +
    phiE f (flip u.1.2 (flip u.2 (flip u.1.1.2 u.1.1.1)), u.1.1.2) +
    phiE f (flip u.2 (flip u.1.2 u.1.1.1), u.2)
  have hX0 : ∀ u, 0 ≤ X u := fun u => by
    simp only [X]
    have h1 := phiE_nonneg f (flip u.1.1.2 u.1.1.1, u.2)
    have h2 := phiE_nonneg f (flip u.2 (flip u.1.1.2 u.1.1.1), u.1.2)
    have h3 := phiE_nonneg f (flip u.1.2 (flip u.2 (flip u.1.1.2 u.1.1.1)), u.1.1.2)
    have h4 := phiE_nonneg f (flip u.2 (flip u.1.2 u.1.1.1), u.2)
    linarith
  have hpt : ∀ t ∈ tup2 F, rtD F f t.1.1 t.1.2 t.2 ≤ (2 / D) * ∑ a ∈ auxD F t.1.1 t.1.2 t.2, X (t, a) := by
    intro t ht
    have h := (mem_filter.mp ht).2
    have hcard := card_auxD_ge F hs t.1.1 t.1.2 t.2
    have hA : (D : ℝ) ≤ 2 * (auxD F t.1.1 t.1.2 t.2).card := by
      have : D ≤ 2 * (auxD F t.1.1 t.1.2 t.2).card := by omega
      exact_mod_cast this
    have hApos : (0 : ℝ) < (auxD F t.1.1 t.1.2 t.2).card := by linarith
    have e : ∀ a, (|f (flip t.1.2 t.1.1) - f (flip a (flip t.1.2 t.1.1))| +
        |f (flip a (flip t.1.2 t.1.1)) - f (flip t.2 (flip a (flip t.1.2 t.1.1)))| +
        |f (flip t.2 (flip a (flip t.1.2 t.1.1))) - f (flip a (flip t.2 t.1.1))| +
        |f (flip a (flip t.2 t.1.1)) - f (flip t.2 t.1.1)|) = X (t, a) := by
      intro a
      simp only [X, phiE]
      rw [flip3 t.1.2 t.2 a t.1.1, flip_comm' t.2 a t.1.1, flip_flip]
    simp only [rtD, if_neg (not_not.mpr h)]
    simp_rw [e]
    rw [div_le_iff₀ hApos]
    have hS : 0 ≤ ∑ a ∈ auxD F t.1.1 t.1.2 t.2, X (t, a) := sum_nonneg fun a _ => hX0 _
    have h1 : 1 ≤ (2 / (D : ℝ)) * (auxD F t.1.1 t.1.2 t.2).card := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hDpos]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hS
    linarith
  have hsum : ∑ t ∈ tup2 F, ∑ a ∈ auxD F t.1.1 t.1.2 t.2, X (t, a) = ∑ u ∈ tup2a F, X u := by
    unfold tup2a
    conv_rhs => rw [sum_filter, sum_product]
    apply sum_congr rfl; intro t _
    rw [← sum_filter]
    congr 1
    ext a; simp
  have hfam : ∑ u ∈ tup2a F, X u ≤ 4 * ((D * s : ℕ) * ∑ e ∈ uEdges F, phiE f e) := by
    simp only [X]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    have := detour3 F f hs; have := detour4 F f hs; have := detour5 F f hs; have := detour6 F f hs
    linarith
  have hnv : nvar F f = ∑ e ∈ uEdges F, phiE f e := nvar_eq F f
  calc ∑ t ∈ tup2 F, rtD F f t.1.1 t.1.2 t.2
      ≤ ∑ t ∈ tup2 F, (2 / D) * ∑ a ∈ auxD F t.1.1 t.1.2 t.2, X (t, a) := sum_le_sum hpt
    _ = (2 / D) * ∑ u ∈ tup2a F, X u := by rw [← mul_sum, hsum]
    _ ≤ (2 / D) * (4 * ((D * s : ℕ) * ∑ e ∈ uEdges F, phiE f e)) :=
        mul_le_mul_of_nonneg_left hfam (by positivity)
    _ = 8 * s * nvar F f := by rw [hnv]; push_cast; field_simp; ring

open Classical in
/-- **The total load of the routes.** -/
theorem rt_sum_le (F : Finset (Cube D)) (f : Cube D → ℝ) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s)
    (hD : 10 * s + 10 ≤ D) :
    ∑ b ∈ F, ∑ j ∈ freeD F b, ∑ j' ∈ freeD F b, rtD F f b j j' ≤ 10 * s * nvar F f := by
  rw [tup0_sum F (fun t => rtD F f t.1.1 t.1.2 t.2)]
  rw [← sum_filter_add_sum_filter_not (tup0 F) (fun t => flip t.2 (flip t.1.2 t.1.1) ∈ F)]
  have h1 := direct_le F f hs
  have h2 := detour_le F f hs hD
  have e1 : (tup0 F).filter (fun t => ¬ flip t.2 (flip t.1.2 t.1.1) ∈ F) = tup1 F := rfl
  have e2 : (tup0 F).filter (fun t => flip t.2 (flip t.1.2 t.1.1) ∈ F) = tup2 F := rfl
  rw [e1, e2]
  linarith

end X1362
