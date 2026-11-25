import X1362.ST4
import X1362.FG6

/-!
# The mean of the signed slab exposure

`X1362-proof.md` l. 3104–3106 ("The scalar weak signed imbalance has mean
`O(1/q)`"). In the sampler forest of a rounded witness, the parity-signed
sum over one slab `s` of the exposure probabilities of the active covered
labels, plus the signed number of active holes there, is within `2/q` of
zero (**`phase_mean`**). The diffuse layer is balanced in the slab (its arcs
stay in the slab and join opposite parities), and the rounding preserves
each slab's row and column sums of the concentrated layer to within `1/q`.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

/-- The parity-oriented degree of a label: row sum at an even label, column sum at an odd one. -/
noncomputable def odeg (g : Lab d → Lab d → ℝ) (v : Lab d) : ℝ :=
  if lpar v = 0 then ∑ y, g v y else ∑ x, g x v

lemma sg_odeg {g : Lab d → Lab d → ℝ} (hg : ∀ x y, g x y ≠ 0 → lpar x = 0 ∧ lpar y = 1) (v : Lab d) :
    (sg v : ℝ) * odeg g v = ∑ y, g v y - ∑ x, g x v := by
  unfold sg odeg
  by_cases h : lpar v = 0
  · have : ∑ x, g x v = 0 := sum_eq_zero fun x _ => by
      by_contra hne; have := (hg x v hne).2; rw [h] at this; exact absurd this (by decide)
    simp only [h, ↓reduceIte]; push_cast; rw [this]; ring
  · have : ∑ y, g v y = 0 := sum_eq_zero fun y _ => by
      by_contra hne; exact h (hg v y hne).1
    simp only [h, ↓reduceIte]; push_cast; rw [this]; ring

lemma sum_slab_sg_odeg {g : Lab d → Lab d → ℝ} (hg : ∀ x y, g x y ≠ 0 → lpar x = 0 ∧ lpar y = 1) (s : Bool) :
    ∑ v ∈ univ.filter (fun v : Lab d => v.1 = s), (sg v : ℝ) * odeg g v =
      ∑ x ∈ univ.filter (fun v : Lab d => v.1 = s), ∑ y, g x y -
        ∑ y ∈ univ.filter (fun v : Lab d => v.1 = s), ∑ x, g x y := by
  rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => sg_odeg hg v

lemma lpar_one_of_ne' {v : Lab d} (h : ¬ lpar v = 0) : lpar v = 1 := by
  rcases lpar_cases v with h' | h'
  · exact absurd h' h
  · exact h'

variable (W : C.PWit β pp)

lemma f_par (x y : Lab d) (h : W.f x y ≠ 0) : lpar x = 0 ∧ lpar y = 1 := by
  obtain ⟨-, -, h0, i, rfl⟩ := W.f_supp x y h
  exact ⟨h0, by rw [lpar_flipL, h0]; rfl⟩

lemma p_par (x y : Lab d) (h : W.p x y ≠ 0) : lpar x = 0 ∧ lpar y = 1 := by
  obtain ⟨-, -, h0, hadj, -⟩ := W.p_supp x y h
  exact ⟨h0, lpar_one_of_adj' h0 hadj⟩

/-- The diffuse layer is balanced in each slab. -/
lemma f_slab_bal (s : Bool) :
    ∑ v ∈ univ.filter (fun v : Lab d => v.1 = s), (sg v : ℝ) * odeg W.f v = 0 := by
  rw [sum_slab_sg_odeg (f_par W) s]
  have : ∀ x y, W.f x y ≠ 0 → x.1 = y.1 := by
    intro x y h
    obtain ⟨-, -, -, i, rfl⟩ := W.f_supp x y h
    rfl
  rw [sub_eq_zero]
  set S := univ.filter fun v : Lab d => v.1 = s
  have e1 : ∀ x ∈ S, ∑ y, W.f x y = ∑ y ∈ S, W.f x y := by
    intro x hx; symm; apply sum_subset (subset_univ _)
    intro y _ hy; by_contra hne
    exact hy (Finset.mem_filter.mpr ⟨mem_univ _, (this x y hne).symm.trans (Finset.mem_filter.mp hx).2⟩)
  have e2 : ∀ y ∈ S, ∑ x, W.f x y = ∑ x ∈ S, W.f x y := by
    intro y hy; symm; apply sum_subset (subset_univ _)
    intro x _ hx; by_contra hne
    exact hx (Finset.mem_filter.mpr ⟨mem_univ _, (this x y hne).trans (Finset.mem_filter.mp hy).2⟩)
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_comm]


variable {q : ℕ} (hq : 0 < q) (w' : Lab d → Lab d → ℝ) (hw0 : ∀ a b, 0 ≤ w' a b)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hroot : ∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
  (H : Finset (Lab d ⊕ Lab d)) {x : Lab d ⊕ Lab d → ℝ} {c : ℝ} (hx : (rfOf par dep hdep H).Params x c) (L : ℕ)
  (hm : ∀ v, ((rfOf par dep hdep H).par v).isSome →
    pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).sel L ω v = true) = X1362.ewt w' par v)

include hw0 hpp hroot hx hm in
lemma pr_expo_cp (v : Lab d) :
    pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω (cp v)) = 1 - odeg w' v := by
  have hpar : ∀ v u, par v = some u → dep u < dep v ∧ GR.SuppAdj w' u v :=
    fun v u h => ⟨hdep v u h, suppAdj_of_pair (hpp v u h)⟩
  unfold cp odeg
  by_cases h : lpar v = 0
  · simp only [h, ↓reduceIte]
    rw [(rfOf par dep hdep H).pr_expo hx L hm (Sum.inl v), deg_inl w' hw0 par dep hpar hroot H v]
  · simp only [h, ↓reduceIte]
    rw [(rfOf par dep hdep H).pr_expo hx L hm (Sum.inr v), deg_inr w' hw0 par dep hpar hroot H v]

open Classical in
include hq hw0 hpp hroot hx hm in
/-- **The signed slab exposure has mean within `2/q` of minus the active hole imbalance.** -/
theorem phase_mean (hws : ∀ a b, 0 < w' a b → 0 < W.p a b)
    (hrow : ∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊)
    (hcol : ∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊)
    (s : Bool)
    (hgA : (⌊(q : ℝ) * ∑ a ∈ univ.filter (fun a : Lab d => a.1 = s), ∑ b, W.p a b⌋₊ : ℝ) ≤
        q * ∑ a ∈ univ.filter (fun a : Lab d => a.1 = s), ∑ b, w' a b ∧
      (q : ℝ) * ∑ a ∈ univ.filter (fun a : Lab d => a.1 = s), ∑ b, w' a b ≤
        ⌈(q : ℝ) * ∑ a ∈ univ.filter (fun a : Lab d => a.1 = s), ∑ b, W.p a b⌉₊)
    (hgB : (⌊(q : ℝ) * ∑ b ∈ univ.filter (fun b : Lab d => b.1 = s), ∑ a, W.p a b⌋₊ : ℝ) ≤
        q * ∑ b ∈ univ.filter (fun b : Lab d => b.1 = s), ∑ a, w' a b ∧
      (q : ℝ) * ∑ b ∈ univ.filter (fun b : Lab d => b.1 = s), ∑ a, w' a b ≤
        ⌈(q : ℝ) * ∑ b ∈ univ.filter (fun b : Lab d => b.1 = s), ∑ a, W.p a b⌉₊) :
    |∑ v ∈ univ.filter (fun v : Lab d => v.1 = s),
        ((if C.Act v ∧ C.Cov v then (sg v : ℝ) *
          pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω (cp v)) else 0) +
        (if C.Hole v then (sg v : ℝ) else 0))| ≤ 2 / q := by
  classical
  set S := univ.filter fun v : Lab d => v.1 = s
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hwp : ∀ a b, w' a b ≠ 0 → W.p a b ≠ 0 := fun a b h =>
    (hws a b (lt_of_le_of_ne (hw0 a b) (Ne.symm h))).ne'
  have hwpar : ∀ a b, w' a b ≠ 0 → lpar a = 0 ∧ lpar b = 1 := fun a b h => p_par W a b (hwp a b h)
  -- vanishing at inactive labels
  have hpA : ∀ a b, W.p a b ≠ 0 → C.Act a ∧ C.Act b := fun a b h =>
    ⟨(W.p_supp a b h).1, (W.p_supp a b h).2.1⟩
  have hfA : ∀ a b, W.f a b ≠ 0 → C.Act a ∧ C.Act b := fun a b h =>
    ⟨(W.f_supp a b h).1, (W.f_supp a b h).2.1⟩
  have zero_of : ∀ (g : Lab d → Lab d → ℝ), (∀ a b, g a b ≠ 0 → C.Act a ∧ C.Act b) →
      ∀ v, ¬ C.Act v → odeg g v = 0 := by
    intro g hg v hv
    unfold odeg; split_ifs
    · exact sum_eq_zero fun y _ => by by_contra h; exact hv (hg v y h).1
    · exact sum_eq_zero fun y _ => by by_contra h; exact hv (hg y v h).2
  have hwA : ∀ a b, w' a b ≠ 0 → C.Act a ∧ C.Act b := fun a b h => hpA a b (hwp a b h)
  -- degree facts
  have hcov : ∀ v, C.Act v → C.Cov v → odeg W.f v + odeg W.p v = 1 := by
    intro v ha hc
    unfold odeg
    by_cases h : lpar v = 0
    · simp only [h, ↓reduceIte]
      have := W.deg0 v ha h; rwa [if_neg (fun hh => hh.2 hc), add_zero] at this
    · have h1 : lpar v = 1 := lpar_one_of_ne' h
      simp only [h, ↓reduceIte]
      have := W.deg1 v ha h1; rwa [if_neg (fun hh => hh.2 hc), add_zero] at this
  have hhole : ∀ v, C.Hole v → odeg W.p v = 1 ∧ odeg W.f v = 1 ∧ odeg w' v = 1 := by
    intro v hv
    have hp1 : odeg W.p v = 1 := by
      unfold odeg
      by_cases h : lpar v = 0
      · simp only [h, ↓reduceIte]; exact W.phole0 v hv h
      · have h1 : lpar v = 1 := lpar_one_of_ne' h
        simp only [h, ↓reduceIte]; exact W.phole1 v hv h1
    refine ⟨hp1, ?_, ?_⟩
    · unfold odeg at hp1 ⊢
      by_cases h : lpar v = 0
      · simp only [h, ↓reduceIte] at hp1 ⊢
        have := W.deg0 v hv.1 h; rw [if_pos hv] at this; linarith
      · have h1 : lpar v = 1 := lpar_one_of_ne' h
        simp only [h, ↓reduceIte] at hp1 ⊢
        have := W.deg1 v hv.1 h1; rw [if_pos hv] at this; linarith
    · unfold odeg at hp1 ⊢
      have key : ∀ t : ℝ, (⌊(q : ℝ) * 1⌋₊ : ℝ) ≤ q * t → (q : ℝ) * t ≤ ⌈(q : ℝ) * 1⌉₊ → t = 1 := by
        intro t h1 h2
        rw [mul_one, Nat.floor_natCast] at h1; rw [mul_one, Nat.ceil_natCast] at h2
        have : (q : ℝ) * t = q * 1 := by linarith
        exact mul_left_cancel₀ hqr.ne' this
      by_cases h : lpar v = 0
      · simp only [h, ↓reduceIte] at hp1 ⊢
        have := hrow v; rw [hp1] at this; exact key _ this.1 this.2
      · simp only [h, ↓reduceIte] at hp1 ⊢
        have := hcol v; rw [hp1] at this; exact key _ this.1 this.2
  -- pointwise identity
  have hpt : ∀ v, ((if C.Act v ∧ C.Cov v then (sg v : ℝ) *
        pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω (cp v)) else 0) +
        (if C.Hole v then (sg v : ℝ) else 0)) =
      (sg v : ℝ) * odeg W.p v - (sg v : ℝ) * odeg w' v + (sg v : ℝ) * odeg W.f v := by
    intro v
    rw [pr_expo_cp w' hw0 par dep hdep hpp hroot H hx L hm v]
    by_cases ha : C.Act v
    · by_cases hc : C.Cov v
      · have := hcov v ha hc
        rw [if_pos ⟨ha, hc⟩, if_neg (fun hh => hh.2 hc)]
        have e : odeg W.p v = 1 - odeg W.f v := by linarith
        rw [e]; ring
      · obtain ⟨h1, h2, h3⟩ := hhole v ⟨ha, hc⟩
        rw [if_neg (fun hh => hc hh.2), if_pos ⟨ha, hc⟩, h1, h2, h3]; ring
    · rw [if_neg (fun hh => ha hh.1), if_neg (fun hh => ha hh.1), zero_of _ hpA v ha,
        zero_of _ hwA v ha, zero_of _ hfA v ha]
      ring
  rw [sum_congr rfl fun v _ => hpt v, sum_add_distrib, sum_sub_distrib]
  have e0 := f_slab_bal W s
  have e1 := sum_slab_sg_odeg (p_par W) s
  have e2 := sum_slab_sg_odeg hwpar s
  rw [e0, e1, e2, add_zero]
  -- rounding of the two group sums
  have rA := round_close hq (sum_nonneg fun a _ => sum_nonneg fun b _ => W.p_nonneg a b) hgA.1 hgA.2
  have rB := round_close hq (sum_nonneg fun b _ => sum_nonneg fun a _ => W.p_nonneg a b) hgB.1 hgB.2
  have eB : ∑ y ∈ S, ∑ x, W.p x y = ∑ b ∈ S, ∑ a, W.p a b := rfl
  rw [abs_le] at rA rB ⊢
  constructor <;> linarith [rA.1, rA.2, rB.1, rB.2, show (2 : ℝ) / q = 1 / q + 1 / q by ring]

end ErasedChart

end X1362
