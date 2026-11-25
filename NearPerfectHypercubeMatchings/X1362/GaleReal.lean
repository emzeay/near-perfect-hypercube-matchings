import X1362.GaleFlow

/-!
# Gale's feasibility theorem with real capacities

`X1362-proof.md` l. 116–131 ("Flow cuts and integer constraints"). In a
finite network with nonnegative real capacities and real demands `b` of total
zero, a flow `0 ≤ f ≤ cap` with divergence `b` exists when every vertex set
`X` has `b(X) ≤ cap(X → Xᶜ)`. The feasible flows form a compact set, so the
total deficit `Σ (b - div f)₊` has a minimizer. At a minimizer with positive
deficit, either a residual path from a deficit vertex reaches an excess
vertex (and a small push lowers the deficit), or the reachable set violates
the cut condition.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real divergence. -/
def rdiv (f : V → V → ℝ) (x : V) : ℝ := ∑ y, f x y - ∑ y, f y x

lemma sum_rdiv (f : V → V → ℝ) : ∑ x, rdiv f x = 0 := by
  unfold rdiv; rw [sum_sub_distrib, sum_comm]; ring

lemma sum_rdiv_set (f : V → V → ℝ) (X : Finset V) :
    ∑ x ∈ X, rdiv f x = ∑ u ∈ X, ∑ v ∈ Xᶜ, f u v - ∑ u ∈ X, ∑ v ∈ Xᶜ, f v u := by
  unfold rdiv
  rw [sum_sub_distrib]
  have h1 : ∀ u, ∑ v, f u v = ∑ v ∈ X, f u v + ∑ v ∈ Xᶜ, f u v := fun u => (sum_add_sum_compl X _).symm
  have h2 : ∀ u, ∑ v, f v u = ∑ v ∈ X, f v u + ∑ v ∈ Xᶜ, f v u := fun u => (sum_add_sum_compl X _).symm
  simp_rw [h1, h2, sum_add_distrib]
  have : ∑ u ∈ X, ∑ v ∈ X, f u v = ∑ u ∈ X, ∑ v ∈ X, f v u := sum_comm
  rw [this]; ring

/-- Real residual arcs. -/
def rresArc (cap f : V → V → ℝ) (u v : V) : Prop := f u v < cap u v ∨ 0 < f v u

/-- A push of `ε` along a list. -/
noncomputable def rpush (cap f : V → V → ℝ) (ε : ℝ) (l : List V) (u v : V) : ℝ := by
  classical
  exact f u v + ε * (if f u v < cap u v then (arcsOf l u v : ℝ) else 0) -
    ε * (if f v u < cap v u then 0 else (arcsOf l v u : ℝ))

lemma rpush_div (cap f : V → V → ℝ) (ε : ℝ) (l : List V) (hne : l ≠ []) (x : V) :
    rdiv (rpush cap f ε l) x = rdiv f x + ε * ((if l.head hne = x then 1 else 0) -
      (if l.getLast hne = x then 1 else 0)) := by
  classical
  have hp := path_div l hne x
  have hp' : (∑ b, (arcsOf l x b : ℝ)) - ∑ a, (arcsOf l a x : ℝ) =
      (if l.head hne = x then 1 else 0) - (if l.getLast hne = x then 1 else 0) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hp
    push_cast at this
    convert this using 2 <;> split_ifs <;> simp
  unfold rdiv rpush
  have e : ∀ u v : V, (if f u v < cap u v then (arcsOf l u v : ℝ) else 0) +
      (if f u v < cap u v then 0 else (arcsOf l u v : ℝ)) = arcsOf l u v := by
    intro u v; split_ifs <;> simp
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [← hp']
  have h1 : ∑ y, (arcsOf l x y : ℝ) = ∑ y, (if f x y < cap x y then (arcsOf l x y : ℝ) else 0) +
      ∑ y, (if f x y < cap x y then 0 else (arcsOf l x y : ℝ)) := by
    rw [← sum_add_distrib]; simp_rw [e]
  have h2 : ∑ y, (arcsOf l y x : ℝ) = ∑ y, (if f y x < cap y x then (arcsOf l y x : ℝ) else 0) +
      ∑ y, (if f y x < cap y x then 0 else (arcsOf l y x : ℝ)) := by
    rw [← sum_add_distrib]; simp_rw [e]
  rw [h1, h2]; ring

lemma rpush_bounds {cap f : V → V → ℝ} (hf0 : ∀ u v, 0 ≤ f u v) (hfc : ∀ u v, f u v ≤ cap u v)
    {ε : ℝ} (hε0 : 0 ≤ ε) {l : List V} (hl : l.IsChain (rresArc cap f)) (hnd : l.Nodup)
    (hεr : ∀ u v, 0 < arcsOf l u v → (f u v < cap u v → ε ≤ cap u v - f u v) ∧
      (¬ f u v < cap u v → ε ≤ f v u)) (u v : V) :
    0 ≤ rpush cap f ε l u v ∧ rpush cap f ε l u v ≤ cap u v := by
  classical
  have h1 := arcsOf_le_one hnd u v
  have h2 := arcsOf_le_one hnd v u
  unfold rpush
  -- the arcs `u → v` and `v → u` are not both on a simple path with the same use
  constructor
  · by_cases hvu : f v u < cap v u
    · rw [if_pos hvu, mul_zero, sub_zero]
      have : 0 ≤ ε * (if f u v < cap u v then (arcsOf l u v : ℝ) else 0) := by
        apply mul_nonneg hε0; split_ifs <;> positivity
      linarith [hf0 u v]
    · rw [if_neg hvu]
      rcases Nat.eq_zero_or_pos (arcsOf l v u) with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, mul_zero, sub_zero]
        have : 0 ≤ ε * (if f u v < cap u v then (arcsOf l u v : ℝ) else 0) := by
          apply mul_nonneg hε0; split_ifs <;> positivity
        linarith [hf0 u v]
      · have hb := (hεr v u hpos).2 hvu
        have : (arcsOf l v u : ℝ) ≤ 1 := by exact_mod_cast h2
        have : ε * (arcsOf l v u : ℝ) ≤ ε := by nlinarith
        have : 0 ≤ ε * (if f u v < cap u v then (arcsOf l u v : ℝ) else 0) := by
          apply mul_nonneg hε0; split_ifs <;> positivity
        linarith
  · by_cases huv : f u v < cap u v
    · rw [if_pos huv]
      rcases Nat.eq_zero_or_pos (arcsOf l u v) with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, mul_zero, add_zero]
        have : 0 ≤ ε * (if f v u < cap v u then 0 else (arcsOf l v u : ℝ)) := by
          apply mul_nonneg hε0; split_ifs <;> positivity
        linarith [hfc u v]
      · have hb := (hεr u v hpos).1 huv
        have : (arcsOf l u v : ℝ) ≤ 1 := by exact_mod_cast h1
        have : ε * (arcsOf l u v : ℝ) ≤ ε := by nlinarith
        have : 0 ≤ ε * (if f v u < cap v u then 0 else (arcsOf l v u : ℝ)) := by
          apply mul_nonneg hε0; split_ifs <;> positivity
        linarith
    · rw [if_neg huv, mul_zero, add_zero]
      have : 0 ≤ ε * (if f v u < cap v u then 0 else (arcsOf l v u : ℝ)) := by
        apply mul_nonneg hε0; split_ifs <;> positivity
      linarith [hfc u v]

/-- The total deficit. -/
noncomputable def tdef (b : V → ℝ) (f : V → V → ℝ) : ℝ := ∑ x, max (b x - rdiv f x) 0

/-- **Gale's feasibility theorem, real form.** -/
theorem gale_real (cap : V → V → ℝ) (hcap : ∀ u v, 0 ≤ cap u v) (b : V → ℝ) (hb : ∑ x, b x = 0)
    (hcut : ∀ X : Finset V, ∑ x ∈ X, b x ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, cap u v) :
    ∃ f : V → V → ℝ, (∀ u v, 0 ≤ f u v) ∧ (∀ u v, f u v ≤ cap u v) ∧ ∀ x, rdiv f x = b x := by
  classical
  -- a minimizer of the total deficit over the compact box of flows
  set K : Set (V → V → ℝ) := Set.pi Set.univ fun u => Set.pi Set.univ fun v => Set.Icc 0 (cap u v)
  have hK : IsCompact K := isCompact_univ_pi fun u => isCompact_univ_pi fun v => isCompact_Icc
  have hKne : K.Nonempty := ⟨fun _ _ => 0, fun u _ v _ => ⟨le_rfl, hcap u v⟩⟩
  have hcont : Continuous (tdef b) := by
    unfold tdef rdiv
    fun_prop
  obtain ⟨f, hfK, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  have hf0 : ∀ u v, 0 ≤ f u v := fun u v => (hfK u (Set.mem_univ _) v (Set.mem_univ _)).1
  have hfc : ∀ u v, f u v ≤ cap u v := fun u v => (hfK u (Set.mem_univ _) v (Set.mem_univ _)).2
  refine ⟨f, hf0, hfc, ?_⟩
  by_contra hne
  push Not at hne
  -- there is a deficit vertex
  have hdef : ∃ x, rdiv f x < b x := by
    by_contra h; push Not at h
    obtain ⟨x, hx⟩ := hne
    have hsum : ∑ x, (rdiv f x - b x) = 0 := by rw [sum_sub_distrib, sum_rdiv, hb]; ring
    have := (sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (h x))).mp hsum x (mem_univ x)
    exact hx (by linarith)
  obtain ⟨x, hx⟩ := hdef
  set R := univ.filter fun y => Relation.ReflTransGen (rresArc cap f) x y
  have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  by_cases hex : ∃ y ∈ R, b y < rdiv f y
  · obtain ⟨y, hyR, hy⟩ := hex
    obtain ⟨l, hl, hhead, hlast, hnd⟩ := exists_nodup_chain (mem_filter.mp hyR).2
    have hlne : l ≠ [] := by rintro rfl; simp at hhead
    have hh : l.head hlne = x := by
      have := List.head?_eq_some_head hlne; rw [hhead] at this; exact (Option.some.inj this).symm
    have hll : l.getLast hlne = y := by
      have := List.getLast?_eq_some_getLast hlne; rw [hlast] at this; exact (Option.some.inj this).symm
    have hxy : x ≠ y := by rintro rfl; linarith
    -- the step size
    set res : V × V → ℝ := fun p => if 0 < arcsOf l p.1 p.2 then
      (if f p.1 p.2 < cap p.1 p.2 then cap p.1 p.2 - f p.1 p.2 else f p.2 p.1) else 1
    have hres : ∀ p, 0 < res p := by
      intro p; simp only [res]
      split_ifs with h1 h2
      · linarith
      · rcases pos_of_arcsOf hl h1 with h | h
        · exact absurd h h2
        · exact h
      · norm_num
    set ε := min (min (b x - rdiv f x) (rdiv f y - b y))
      ((univ : Finset (V × V)).inf' ⟨(x, x), mem_univ _⟩ res)
    have hε : 0 < ε := by
      apply lt_min (lt_min (by linarith) (by linarith))
      exact (Finset.lt_inf'_iff _).mpr fun p _ => hres p
    have hεr : ∀ u v, 0 < arcsOf l u v → (f u v < cap u v → ε ≤ cap u v - f u v) ∧
        (¬ f u v < cap u v → ε ≤ f v u) := by
      intro u v hpos
      have hle : ε ≤ res (u, v) := (min_le_right _ _).trans (Finset.inf'_le _ (mem_univ _))
      simp only [res, if_pos hpos] at hle
      constructor
      · intro h; rw [if_pos h] at hle; exact hle
      · intro h; rw [if_neg h] at hle; exact hle
    set f' := rpush cap f ε l
    have hb' := rpush_bounds hf0 hfc hε.le hl hnd hεr
    have hf'K : f' ∈ K := fun u _ v _ => ⟨(hb' u v).1, (hb' u v).2⟩
    have hdiv' : ∀ z, rdiv f' z = rdiv f z + ε * ((if x = z then 1 else 0) - (if y = z then 1 else 0)) := by
      intro z; rw [rpush_div cap f ε l hlne, hh, hll]
    have hεx : ε ≤ b x - rdiv f x := (min_le_left _ _).trans (min_le_left _ _)
    have hεy : ε ≤ rdiv f y - b y := (min_le_left _ _).trans (min_le_right _ _)
    have hlt : tdef b f' < tdef b f := by
      unfold tdef
      apply sum_lt_sum
      · intro z _
        rw [hdiv' z]
        by_cases h1 : x = z <;> by_cases h2 : y = z
        · exact absurd (h1.trans h2.symm) hxy
        · subst h1; simp only [if_true, if_neg h2, sub_zero, mul_one]
          exact max_le_max (by linarith) le_rfl
        · subst h2; simp only [if_neg h1, if_true, zero_sub, mul_neg, mul_one]
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        · simp only [if_neg h1, if_neg h2, sub_zero, mul_zero, add_zero]; exact le_rfl
      · refine ⟨x, mem_univ _, ?_⟩
        rw [hdiv' x]; simp only [if_true, if_neg (Ne.symm hxy), sub_zero, mul_one]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        linarith
    exact absurd (hmin hf'K) (not_le.mpr hlt)
  · push Not at hex
    have hcl : ∀ u ∈ R, ∀ v, v ∉ R → f u v = cap u v ∧ f v u = 0 := by
      intro u hu v hv
      have hu' := (mem_filter.mp hu).2
      constructor
      · by_contra h
        exact hv (mem_filter.mpr ⟨mem_univ _, hu'.tail (Or.inl (lt_of_le_of_ne (hfc u v) h))⟩)
      · by_contra h
        exact hv (mem_filter.mpr ⟨mem_univ _, hu'.tail (Or.inr (lt_of_le_of_ne (hf0 v u) (Ne.symm h)))⟩)
    have h1 := sum_rdiv_set f R
    have h2 : ∑ u ∈ R, ∑ v ∈ Rᶜ, f u v = ∑ u ∈ R, ∑ v ∈ Rᶜ, cap u v := by
      apply sum_congr rfl; intro u hu; apply sum_congr rfl; intro v hv
      rw [(hcl u hu v (mem_compl.mp hv)).1]
    have h3 : ∑ u ∈ R, ∑ v ∈ Rᶜ, f v u = 0 := by
      apply sum_eq_zero; intro u hu; apply sum_eq_zero; intro v hv
      rw [(hcl u hu v (mem_compl.mp hv)).2]
    have h4 : ∑ y ∈ R, rdiv f y < ∑ y ∈ R, b y :=
      sum_lt_sum (fun y hy => hex y hy) ⟨x, hxR, hx⟩
    have := hcut R
    linarith

end X1362
