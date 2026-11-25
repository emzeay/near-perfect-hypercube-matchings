import X1362.BlockedTag

/-!
# Choosing the common tag

`packet-transport.md` l. 148–176. In the box `Q_d □ Q_m` with a matching `P`,
an interface `x x^i` has prescribed rung columns
`F_{x,i} = {w : P pairs (x,w) with (x^i,w)}` and blocking value
`L_{x,i}(z) = Σ_j T_{ρ_j} 1_{F_{x,i}}(z)`. Put
`f_i = (2/V) Σ_{x_i=0} 1_{F_{x,i}}`, with mean `ν_i`. If every outer axis is
light (`ν_i ≤ η`) and `16 η^{8/17} < (αβ)²`, there is a tag `z` at which:
- every row has at most `4/α` interfaces with `L ≥ α`;
- every direction has at most `βV/2` such interfaces (`βV` endpoints).
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- The prescribed rung columns of the interface `x x^i`. -/
noncomputable def presCol (P : SimpleGraph (Cube d × Cube m)) (x : Cube d) (i : Fin d) :
    Finset (Cube m) := by
  classical exact univ.filter fun w => P.Adj (x, w) (flip i x, w)

/-- The blocking value of an interface at a tag. -/
noncomputable def blockVal (P : SimpleGraph (Cube d × Cube m)) (x : Cube d) (i : Fin d)
    (z : Cube m) : ℝ := noiseSum (ind (presCol P x i)) z

/-- The normalized prescribed density of a direction. -/
noncomputable def dirDens (P : SimpleGraph (Cube d × Cube m)) (i : Fin d) (w : Cube m) : ℝ := by
  classical exact (2 / 2 ^ d) * ∑ x ∈ univ.filter (fun x : Cube d => x i = false), ind (presCol P x i) w

lemma ind_nonneg (S : Finset (Cube m)) (y : Cube m) : 0 ≤ ind S y := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (S : Finset (Cube m)) (y : Cube m) : ind S y ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma card_half_d {d : ℕ} (hd : 1 ≤ d) (i : Fin d) :
    2 * (univ.filter fun x : Cube d => x i = false).card = 2 ^ d := by
  classical
  have h := card_eq_of_flip i (s := univ.filter fun x : Cube d => x i = false)
    (t := univ.filter fun x : Cube d => x i = true)
    (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [flip_apply_self, hx]; rfl)
    (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [flip_apply_self, hx]; rfl)
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (Cube d))) (fun x => x i = false)
  rw [card_cube] at hs
  have : (univ.filter fun x : Cube d => ¬ x i = false) = univ.filter fun x => x i = true := by
    ext x; simp
  rw [this] at hs
  omega

lemma dirDens_nonneg (P : SimpleGraph (Cube d × Cube m)) (i : Fin d) (w : Cube m) :
    0 ≤ dirDens P i w := by
  unfold dirDens
  exact mul_nonneg (by positivity) (sum_nonneg fun x _ => ind_nonneg _ _)

lemma dirDens_le_one (hd : 1 ≤ d) (P : SimpleGraph (Cube d × Cube m)) (i : Fin d) (w : Cube m) :
    dirDens P i w ≤ 1 := by
  classical
  unfold dirDens
  have h1 : ∑ x ∈ univ.filter (fun x : Cube d => x i = false), ind (presCol P x i) w ≤
      (univ.filter fun x : Cube d => x i = false).card := by
    calc _ ≤ ∑ _x ∈ univ.filter (fun x : Cube d => x i = false), (1 : ℝ) :=
          sum_le_sum fun x _ => ind_le_one _ _
      _ = _ := by simp
  have h2 := card_half_d hd i
  have hV : (0 : ℝ) < 2 ^ d := by positivity
  have h3 : ((univ.filter fun x : Cube d => x i = false).card : ℝ) = 2 ^ d / 2 := by
    have : ((2 * (univ.filter fun x : Cube d => x i = false).card : ℕ) : ℝ) = (2 ^ d : ℕ) := by
      rw [h2]
    push_cast at this; linarith
  rw [h3] at h1
  calc 2 / 2 ^ d * ∑ x ∈ univ.filter (fun x : Cube d => x i = false), ind (presCol P x i) w
      ≤ 2 / 2 ^ d * (2 ^ d / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := by field_simp

/-- At a row, a label lies on at most one prescribed incident rung. -/
lemma sum_ind_presCol_le (P : SimpleGraph (Cube d × Cube m)) (hP : IsMatchingGraph P)
    (x : Cube d) (w : Cube m) : ∑ i, ind (presCol P x i) w ≤ 1 := by
  classical
  have : (univ.filter fun i : Fin d => w ∈ presCol P x i).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    have h1 := (mem_filter.mp (mem_filter.mp hi).2).2
    have h2 := (mem_filter.mp (mem_filter.mp hj).2).2
    have := hP _ _ _ h1 h2
    exact flip_eq_flip_iff.mp (Prod.mk.inj this).1
  unfold ind
  rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  exact_mod_cast this

/-- The prescribed outer rungs, at their end with `i`-th bit `false`. -/
noncomputable def presRungs (P : SimpleGraph (Cube d × Cube m)) : Finset (Fin d × Cube d × Cube m) := by
  classical exact univ.filter fun t => t.2.1 t.1 = false ∧ P.Adj (t.2.1, t.2.2) (flip t.1 t.2.1, t.2.2)

lemma mem_presRungs {P : SimpleGraph (Cube d × Cube m)} {i : Fin d} {x : Cube d} {w : Cube m} :
    (i, x, w) ∈ presRungs P ↔ x i = false ∧ P.Adj (x, w) (flip i x, w) := by
  classical simp [presRungs]

/-- **At most half the labels start a prescribed outer rung.** -/
lemma card_presRungs_le (P : SimpleGraph (Cube d × Cube m)) (hP : IsMatchingGraph P) :
    2 * (presRungs P).card ≤ 2 ^ d * 2 ^ m := by
  classical
  set T := (presRungs P).image fun t => (t.2.1, t.2.2)
  set M := (presRungs P).image fun t => (flip t.1 t.2.1, t.2.2)
  have hinjT : Set.InjOn (fun t : Fin d × Cube d × Cube m => (t.2.1, t.2.2)) (presRungs P) := by
    rintro ⟨i, x, w⟩ h ⟨i', x', w'⟩ h' he
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    have e1 := (mem_presRungs.mp (mem_coe.mp h)).2
    have e2 := (mem_presRungs.mp (mem_coe.mp h')).2
    have := hP _ _ _ e1 e2
    rw [flip_eq_flip_iff.mp (Prod.mk.inj this).1]
  have hinjM : Set.InjOn (fun t : Fin d × Cube d × Cube m => (flip t.1 t.2.1, t.2.2))
      (presRungs P) := by
    rintro ⟨i, x, w⟩ h ⟨i', x', w'⟩ h' he
    simp only [Prod.mk.injEq] at he; obtain ⟨he1, rfl⟩ := he
    have e1 := (mem_presRungs.mp (mem_coe.mp h)).2
    have e2 := (mem_presRungs.mp (mem_coe.mp h')).2
    rw [he1] at e1
    have := hP _ _ _ e1.symm e2.symm
    have hx : x = x' := (Prod.mk.inj this).1
    subst hx
    rw [flip_eq_flip_iff.mp he1]
  have hTM : Disjoint T M := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨⟨i, x, w⟩, h, rfl⟩ := mem_image.mp hp
    obtain ⟨⟨i', x', w'⟩, h', he⟩ := mem_image.mp hp'
    simp only [Prod.mk.injEq] at he; obtain ⟨he1, rfl⟩ := he
    obtain ⟨h1, e1⟩ := mem_presRungs.mp h
    obtain ⟨h2, e2⟩ := mem_presRungs.mp h'
    rw [he1] at e2
    -- the mate of `(x, w)` is both `(x^i, w)` and `(x', w)`
    have hx' : flip i x = x' := (Prod.mk.inj (hP _ _ _ e1 e2.symm)).1
    have hii : i = i' := by
      by_contra hne
      have : flip i' (flip i x) = x := by rw [hx', he1]
      have h3 := congrFun this i
      rw [flip_apply_ne hne, flip_apply_self] at h3
      revert h3; cases x i <;> decide
    subst hii
    rw [← hx', flip_apply_self, h1] at h2
    simp at h2
  have := card_le_card (subset_univ (T ∪ M))
  rw [card_union_of_disjoint hTM, card_image_of_injOn hinjT, card_image_of_injOn hinjM,
    card_univ, Fintype.card_prod] at this
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  omega

/-- **The densities sum to at most one** (l. 163–164). -/
theorem sum_dens_le_one (P : SimpleGraph (Cube d × Cube m)) (hP : IsMatchingGraph P) :
    ∑ i, expect (dirDens P i) ≤ 1 := by
  classical
  have hrewrite : ∀ i, expect (dirDens P i) =
      2 / (2 ^ d * 2 ^ m) * ((presRungs P).filter fun t => t.1 = i).card := by
    intro i
    unfold expect dirDens ind
    have hc : ((presRungs P).filter fun t => t.1 = i).card =
        ∑ w : Cube m, ∑ x ∈ univ.filter (fun x : Cube d => x i = false),
          (if w ∈ presCol P x i then (1 : ℕ) else 0) := by
      rw [sum_comm]
      simp_rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
      rw [← card_sigma]
      apply card_nbij' (fun t => ⟨t.2.1, t.2.2⟩) (fun p => (i, p.1, p.2))
      · intro t ht
        obtain ⟨ht1, ht2⟩ := mem_filter.mp (mem_coe.mp ht)
        obtain ⟨i', x, w⟩ := t
        simp only at ht2; subst ht2
        obtain ⟨h1, h2⟩ := mem_presRungs.mp ht1
        simp [presCol, h1, h2]
      · rintro ⟨x, w⟩ hp
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and,
          presCol] at hp
        simp only [coe_filter, Set.mem_setOf_eq, mem_coe]
        exact ⟨mem_presRungs.mpr hp, trivial⟩
      · intro t ht
        obtain ⟨ht1, ht2⟩ := mem_filter.mp (mem_coe.mp ht)
        obtain ⟨i', x, w⟩ := t
        simp only at ht2; subst ht2; rfl
      · intro p _; rfl
    rw [hc]; push_cast
    rw [mul_sum, sum_div]
    apply sum_congr rfl; intro w _
    field_simp
  simp_rw [hrewrite]
  rw [← mul_sum]
  have hsum : ∑ i, (((presRungs P).filter fun t => t.1 = i).card : ℝ) = (presRungs P).card := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun t _ => mem_univ t.1)]
  rw [hsum]
  have := card_presRungs_le P hP
  have hpos : (0 : ℝ) < 2 ^ d * 2 ^ m := by positivity
  rw [div_mul_eq_mul_div, div_le_one hpos]
  exact_mod_cast this

/-- **Choosing the common tag** (l. 148–176): if every outer axis is light,
some tag blocks at most `4/α` interfaces per row and at most `βV/2` per
direction. -/
theorem tag_selection (hBB : BonamiBeckner) (hd : 1 ≤ d) (P : SimpleGraph (Cube d × Cube m))
    (hP : IsMatchingGraph P) {η α β : ℝ} (hη0 : 0 ≤ η) (hlight : ∀ i, expect (dirDens P i) ≤ η)
    (hα : 0 < α) (hβ : 0 < β) (hkey : 16 * η ^ ((8 : ℝ) / 17) < (α * β) ^ 2) :
    ∃ z, (∀ x, ((univ.filter fun i => α ≤ blockVal P x i z).card : ℝ) * α ≤ 4) ∧
      ∀ i, ((univ.filter fun x : Cube d => x i = false ∧ α ≤ blockVal P x i z).card : ℝ) ≤
        β * 2 ^ d / 2 := by
  classical
  obtain ⟨z, hz⟩ := exists_common_tag hBB univ (fun i => dirDens P i)
    (fun i w => dirDens_nonneg P i w) (fun i w => dirDens_le_one hd P i w)
    (sum_dens_le_one P hP) hη0 (fun i _ => hlight i) (mul_pos hα hβ) hkey
  refine ⟨z, fun x => ?_, fun i => ?_⟩
  · have hload := sum_noiseSum_le_four univ (fun i => ind (presCol P x i))
      (fun i y => ind_nonneg _ _) (sum_ind_presCol_le P hP x) z
    exact card_blocked_le univ (fun i => blockVal P x i z)
      (fun i => noiseSum_nonneg (fun y => ind_nonneg _ _) z) hload hα
  · have h1 := card_blocked_dir (univ.filter fun x : Cube d => x i = false)
      (fun x => presCol P x i) hα z
    have heq : (fun y => ∑ x ∈ univ.filter (fun x : Cube d => x i = false), ind (presCol P x i) y) =
        fun y => (2 ^ d / 2) * dirDens P i y := by
      funext y; unfold dirDens; field_simp
    rw [heq, noiseSum_smul] at h1
    rw [filter_filter] at h1
    have h2 := hz i (mem_univ _)
    have hV : (0 : ℝ) < 2 ^ d / 2 := by positivity
    have h3 : ((univ.filter fun x : Cube d => x i = false ∧ α ≤ blockVal P x i z).card : ℝ) * α ≤
        2 ^ d / 2 * (α * β) := h1.trans (mul_le_mul_of_nonneg_left h2 hV.le)
    have : ((univ.filter fun x : Cube d => x i = false ∧ α ≤ blockVal P x i z).card : ℝ) ≤
        2 ^ d / 2 * β := by
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_right hc hα
      linarith
    linarith

end X1362
