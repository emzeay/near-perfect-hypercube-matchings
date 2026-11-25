import X1362.HighAssembly

/-!
# Integral flows from the cut condition

`finite-tools.md` l. 1–25 ("Flow cuts and integer constraints"). In a finite
network with natural capacities and integer demands `b` of total zero, an
integral flow `0 ≤ f ≤ cap` with divergence `b` exists exactly when every
vertex set `X` has `b(X) ≤ cap(out X)` (Gale's theorem). The proof augments
along simple residual paths from a vertex with too little outflow. If no
such path reaches a vertex with excess outflow, the reachable set violates
the cut condition.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Residual arcs. -/
def resArc (cap f : V → V → ℕ) (u v : V) : Prop := f u v < cap u v ∨ 0 < f v u

/-- Augmentation along a list: forward steps on unsaturated arcs, otherwise
cancellation of the reverse flow. -/
def augFlow (cap f : V → V → ℕ) (l : List V) (u v : V) : ℕ :=
  f u v + (if f u v < cap u v then arcsOf l u v else 0) - (if f v u < cap v u then 0 else arcsOf l v u)

lemma augFlow_cast {cap f : V → V → ℕ} {l : List V} (hl : l.IsChain (resArc cap f)) (hnd : l.Nodup)
    (u v : V) : (augFlow cap f l u v : ℤ) = f u v + (if f u v < cap u v then (arcsOf l u v : ℤ) else 0) -
      (if f v u < cap v u then 0 else (arcsOf l v u : ℤ)) := by
  unfold augFlow
  have hle : (if f v u < cap v u then 0 else arcsOf l v u) ≤ f u v + (if f u v < cap u v then arcsOf l u v else 0) := by
    split_ifs with h1 h2
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · rcases Nat.eq_zero_or_pos (arcsOf l v u) with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      · have := pos_of_arcsOf hl hpos
        rcases this with h | h
        · exact absurd h h1
        · have := arcsOf_le_one hnd v u; omega
    · rcases Nat.eq_zero_or_pos (arcsOf l v u) with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      · have := pos_of_arcsOf hl hpos
        rcases this with h | h
        · exact absurd h h1
        · have := arcsOf_le_one hnd v u; omega
  rw [Nat.cast_sub hle]; push_cast; split_ifs <;> simp

lemma augFlow_le {cap f : V → V → ℕ} (hf : ∀ u v, f u v ≤ cap u v) {l : List V} (hnd : l.Nodup) (u v : V) :
    augFlow cap f l u v ≤ cap u v := by
  unfold augFlow
  have := arcsOf_le_one hnd u v
  have := hf u v
  split_ifs with h1 h2 <;> omega

lemma augFlow_div {cap f : V → V → ℕ} {l : List V} (hl : l.IsChain (resArc cap f)) (hnd : l.Nodup)
    (hne : l ≠ []) (x : V) :
    fdiv (augFlow cap f l) x = fdiv f x + ((if l.head hne = x then 1 else 0) - (if l.getLast hne = x then 1 else 0)) := by
  classical
  unfold fdiv
  simp_rw [augFlow_cast hl hnd]
  rw [← path_div l hne x]
  have e : ∀ u v : V, (if f u v < cap u v then (arcsOf l u v : ℤ) else 0) +
      (if f u v < cap u v then 0 else (arcsOf l u v : ℤ)) = arcsOf l u v := by
    intro u v; split_ifs <;> simp
  simp only [sum_sub_distrib, sum_add_distrib]
  have h1 : ∑ y, (arcsOf l x y : ℤ) = ∑ y, ((if f x y < cap x y then (arcsOf l x y : ℤ) else 0) +
      (if f x y < cap x y then 0 else (arcsOf l x y : ℤ))) := by simp_rw [e]
  have h2 : ∑ y, (arcsOf l y x : ℤ) = ∑ y, ((if f y x < cap y x then (arcsOf l y x : ℤ) else 0) +
      (if f y x < cap y x then 0 else (arcsOf l y x : ℤ))) := by simp_rw [e]
  rw [h1, h2, sum_add_distrib, sum_add_distrib]
  ring

/-- The flow through the boundary of a set. -/
lemma sum_fdiv_set (f : V → V → ℕ) (X : Finset V) :
    ∑ x ∈ X, fdiv f x = ∑ u ∈ X, ∑ v ∈ Xᶜ, (f u v : ℤ) - ∑ u ∈ X, ∑ v ∈ Xᶜ, (f v u : ℤ) := by
  classical
  unfold fdiv
  rw [sum_sub_distrib]
  have h1 : ∀ u, ∑ v, (f u v : ℤ) = ∑ v ∈ X, (f u v : ℤ) + ∑ v ∈ Xᶜ, (f u v : ℤ) :=
    fun u => (sum_add_sum_compl X _).symm
  have h2 : ∀ u, ∑ v, (f v u : ℤ) = ∑ v ∈ X, (f v u : ℤ) + ∑ v ∈ Xᶜ, (f v u : ℤ) :=
    fun u => (sum_add_sum_compl X _).symm
  simp_rw [h1, h2, sum_add_distrib]
  have : ∑ u ∈ X, ∑ v ∈ X, (f u v : ℤ) = ∑ u ∈ X, ∑ v ∈ X, (f v u : ℤ) := sum_comm
  rw [this]; ring

/-- **Gale's feasibility theorem, integral form.** -/
theorem gale_flow (cap : V → V → ℕ) (b : V → ℤ) (hb : ∑ x, b x = 0)
    (hcut : ∀ X : Finset V, ∑ x ∈ X, b x ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, (cap u v : ℤ)) :
    ∃ f : V → V → ℕ, (∀ u v, f u v ≤ cap u v) ∧ ∀ x, fdiv f x = b x := by
  classical
  set Φ : (V → V → ℕ) → ℕ := fun f => ∑ x, (b x - fdiv f x).toNat
  suffices H : ∀ N, ∀ f : V → V → ℕ, (∀ u v, f u v ≤ cap u v) → Φ f = N →
      ∃ g : V → V → ℕ, (∀ u v, g u v ≤ cap u v) ∧ ∀ x, fdiv g x = b x from
    H _ (fun _ _ => 0) (fun _ _ => Nat.zero_le _) rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f hf hN
  by_cases hdef : ∃ x, fdiv f x < b x
  swap
  · -- no deficit: the divergence is exactly `b`
    push Not at hdef
    refine ⟨f, hf, fun x => ?_⟩
    have hsum : ∑ x, (fdiv f x - b x) = 0 := by rw [sum_sub_distrib, sum_fdiv, hb]; ring
    have := (sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (hdef x))).mp hsum x (mem_univ x)
    linarith
  obtain ⟨x, hx⟩ := hdef
  set R := univ.filter fun y => Relation.ReflTransGen (resArc cap f) x y
  have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  by_cases hex : ∃ y ∈ R, b y < fdiv f y
  · -- augment along a simple residual path
    obtain ⟨y, hyR, hy⟩ := hex
    obtain ⟨l, hl, hhead, hlast, hnd⟩ := exists_nodup_chain (mem_filter.mp hyR).2
    have hne : l ≠ [] := by rintro rfl; simp at hhead
    have hh : l.head hne = x := by
      have := List.head?_eq_some_head hne; rw [hhead] at this; exact (Option.some.inj this).symm
    have hll : l.getLast hne = y := by
      have := List.getLast?_eq_some_getLast hne; rw [hlast] at this; exact (Option.some.inj this).symm
    have hxy : x ≠ y := by rintro rfl; linarith
    set f' := augFlow cap f l
    have hdiv' : ∀ z, fdiv f' z = fdiv f z + ((if x = z then 1 else 0) - (if y = z then 1 else 0)) := by
      intro z; rw [augFlow_div hl hnd hne, hh, hll]
    have hlt : Φ f' < N := by
      rw [← hN]
      apply sum_lt_sum
      · intro z _
        rw [hdiv' z]
        by_cases h1 : x = z <;> by_cases h2 : y = z
        · exact absurd (h1.trans h2.symm) hxy
        · subst h1; simp only [if_true, if_neg h2]; omega
        · subst h2; simp only [if_neg h1, if_true]; omega
        · simp only [if_neg h1, if_neg h2]; omega
      · refine ⟨x, mem_univ _, ?_⟩
        rw [hdiv' x]; simp only [if_true, if_neg (Ne.symm hxy)]; omega
    exact ih _ hlt f' (fun u v => augFlow_le hf hnd u v) rfl
  · -- the reachable set violates the cut condition
    push Not at hex
    exfalso
    have hcl : ∀ u ∈ R, ∀ v, v ∉ R → f u v = cap u v ∧ f v u = 0 := by
      intro u hu v hv
      have hu' := (mem_filter.mp hu).2
      constructor
      · by_contra h
        exact hv (mem_filter.mpr ⟨mem_univ _, hu'.tail (Or.inl (lt_of_le_of_ne (hf u v) h))⟩)
      · by_contra h
        exact hv (mem_filter.mpr ⟨mem_univ _, hu'.tail (Or.inr (Nat.pos_of_ne_zero h))⟩)
    have h1 := sum_fdiv_set f R
    have h2 : ∑ u ∈ R, ∑ v ∈ Rᶜ, (f u v : ℤ) = ∑ u ∈ R, ∑ v ∈ Rᶜ, (cap u v : ℤ) := by
      apply sum_congr rfl; intro u hu; apply sum_congr rfl; intro v hv
      rw [(hcl u hu v (mem_compl.mp hv)).1]
    have h3 : ∑ u ∈ R, ∑ v ∈ Rᶜ, (f v u : ℤ) = 0 := by
      apply sum_eq_zero; intro u hu; apply sum_eq_zero; intro v hv
      rw [(hcl u hu v (mem_compl.mp hv)).2]; simp
    have h4 : ∑ y ∈ R, fdiv f y < ∑ y ∈ R, b y :=
      sum_lt_sum (fun y hy => hex y hy) ⟨x, hxR, hx⟩
    have := hcut R
    linarith

/-- **Fractional to integral.** A real flow within natural capacities and
with integer divergence can be replaced by an integral one. -/
theorem gale_of_real (cap : V → V → ℕ) (b : V → ℤ) (g : V → V → ℝ) (hg0 : ∀ u v, 0 ≤ g u v)
    (hgc : ∀ u v, g u v ≤ cap u v) (hdiv : ∀ x, ∑ y, g x y - ∑ y, g y x = b x) :
    ∃ f : V → V → ℕ, (∀ u v, f u v ≤ cap u v) ∧ ∀ x, fdiv f x = b x := by
  classical
  apply gale_flow cap b
  · have : ∑ x, ((b x : ℤ) : ℝ) = 0 := by
      simp_rw [← hdiv]; rw [sum_sub_distrib, sum_comm]; ring
    exact_mod_cast this
  · intro X
    have h1 : ∑ x ∈ X, ((b x : ℤ) : ℝ) = ∑ u ∈ X, ∑ v ∈ Xᶜ, g u v - ∑ u ∈ X, ∑ v ∈ Xᶜ, g v u := by
      simp_rw [← hdiv]
      rw [sum_sub_distrib]
      have e1 : ∀ u, ∑ v, g u v = ∑ v ∈ X, g u v + ∑ v ∈ Xᶜ, g u v := fun u => (sum_add_sum_compl X _).symm
      have e2 : ∀ u, ∑ v, g v u = ∑ v ∈ X, g v u + ∑ v ∈ Xᶜ, g v u := fun u => (sum_add_sum_compl X _).symm
      simp_rw [e1, e2, sum_add_distrib]
      have : ∑ u ∈ X, ∑ v ∈ X, g u v = ∑ u ∈ X, ∑ v ∈ X, g v u := sum_comm
      rw [this]; ring
    have h2 : ∑ u ∈ X, ∑ v ∈ Xᶜ, g u v ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, (cap u v : ℝ) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => hgc u v
    have h3 : 0 ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, g v u := sum_nonneg fun u _ => sum_nonneg fun v _ => hg0 v u
    have : ∑ x ∈ X, ((b x : ℤ) : ℝ) ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, ((cap u v : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this

end X1362
