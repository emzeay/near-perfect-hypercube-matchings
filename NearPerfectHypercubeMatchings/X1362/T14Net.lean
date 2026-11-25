import X1362.Reflect3
import X1362.GaleReal

/-!
# The split-port network (Theorem 14, step 1)

`X1362-proof.md` l. 1606–1660. Nodes are `(v, false)` (diffuse) and
`(v, true)` (preparatory) for labels `v`. After placing the floor `β/d` on
every diffuse arc, the residual network has

* diffuse arcs `x_D → y_D` along active transverse edges, `x` even, cap `4/d`;
* links `x_D → x_P` at even covered and `y_P → y_D` at odd covered labels,
  cap `1 - β`;
* preparatory arcs `x_P → y_P` along active physical edges outside `M`,
  `x` even, with a given capacity `pc x y`;

and divergences `σ(v)(1 - β + β ρ(v)/d)` at diffuse nodes and `σ(v)` at
preparatory nodes of holes (zero at covered labels). Even means `lpar = 0`.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

/-- The sign of a label: `+1` even, `-1` odd. -/
noncomputable def sig (v : Lab d) : ℝ := if lpar v = 0 then 1 else -1

open Classical in
/-- Residual capacities of the split-port network. -/
noncomputable def ncap (β : ℝ) (pc : Lab d → Lab d → ℝ) (u w : Lab d × Bool) : ℝ :=
  match u.2, w.2 with
  | false, false => if C.Act u.1 ∧ C.Act w.1 ∧ lpar u.1 = 0 ∧ ∃ i, w.1 = flipL (some i) u.1 then 4 / d else 0
  | false, true => if w.1 = u.1 ∧ C.Act u.1 ∧ C.Cov u.1 ∧ lpar u.1 = 0 then 1 - β else 0
  | true, false => if w.1 = u.1 ∧ C.Act u.1 ∧ C.Cov u.1 ∧ lpar u.1 = 1 then 1 - β else 0
  | true, true => if C.Act u.1 ∧ C.Act w.1 ∧ lpar u.1 = 0 ∧ (labG d).Adj u.1 w.1 ∧ ¬ C.M.Adj u.1 w.1
      then pc u.1 w.1 else 0

open Classical in
/-- Residual divergences. -/
noncomputable def ndem (β : ℝ) (u : Lab d × Bool) : ℝ :=
  match u.2 with
  | false => if C.Act u.1 then sig u.1 * (1 - β + β * C.rho u.1 / d) else 0
  | true => if C.Hole u.1 then sig u.1 else 0

lemma ncap_nonneg {β : ℝ} (hβ : β ≤ 1) {pc : Lab d → Lab d → ℝ} (hpc : ∀ x y, 0 ≤ pc x y)
    (u w : Lab d × Bool) : 0 ≤ C.ncap β pc u w := by
  obtain ⟨u, a⟩ := u; obtain ⟨w, b⟩ := w
  cases a <;> cases b <;> simp only [ncap] <;> split_ifs <;> first | positivity | linarith | exact hpc _ _ | rfl

/-- Sums over the transverse neighbours. -/
lemma sum_tnbr (v : Lab d) (g : Lab d → ℝ) :
    (∑ w : Lab d, if ∃ i, w = flipL (some i) v then g w else 0) = ∑ i : Fin d, g (flipL (some i) v) := by
  classical
  rw [← sum_filter]
  have : (univ.filter fun w : Lab d => ∃ i, w = flipL (some i) v) = univ.image fun i => flipL (some i) v := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨i, h⟩; exact ⟨i, h.symm⟩
    · rintro ⟨i, h⟩; exact ⟨i, h.symm⟩
  rw [this, sum_image]
  intro i _ j _ h
  have := flipL_inj_dir (v := v) h
  simpa using this

lemma sum_node (f : Lab d × Bool → ℝ) : ∑ n, f n = ∑ v, f (v, false) + ∑ v, f (v, true) := by
  rw [Fintype.sum_prod_type]; simp [Fintype.sum_bool, sum_add_distrib, add_comm]

open Classical in
/-- **The cut capacity**, block by block. -/
theorem cut_cap (β : ℝ) (pc : Lab d → Lab d → ℝ) (Q : Finset (Lab d × Bool)) :
    ∑ u ∈ Q, ∑ w ∈ Qᶜ, C.ncap β pc u w =
      4 / d * ((univ ×ˢ (univ : Finset (Fin d))).filter fun p : Lab d × Fin d =>
          C.Act p.1 ∧ lpar p.1 = 0 ∧ (p.1, false) ∈ Q ∧ C.Act (tgt p) ∧ (tgt p, false) ∉ Q).card +
      (1 - β) * (univ.filter fun x : Lab d =>
          C.Act x ∧ C.Cov x ∧ lpar x = 0 ∧ (x, false) ∈ Q ∧ (x, true) ∉ Q).card +
      (1 - β) * (univ.filter fun y : Lab d =>
          C.Act y ∧ C.Cov y ∧ lpar y = 1 ∧ (y, true) ∈ Q ∧ (y, false) ∉ Q).card +
      ∑ x : Lab d, ∑ y : Lab d, if C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ (labG d).Adj x y ∧ ¬ C.M.Adj x y ∧
          (x, true) ∈ Q ∧ (y, true) ∉ Q then pc x y else 0 := by
  have h0 : ∑ u ∈ Q, ∑ w ∈ Qᶜ, C.ncap β pc u w =
      ∑ u, ∑ w, if u ∈ Q ∧ w ∉ Q then C.ncap β pc u w else 0 := by
    have e1 : ∀ u, (∑ w ∈ Qᶜ, C.ncap β pc u w) = ∑ w, if w ∉ Q then C.ncap β pc u w else 0 := by
      intro u; rw [← sum_filter]; congr 1; ext w; simp
    have e2 : ∑ u ∈ Q, ∑ w ∈ Qᶜ, C.ncap β pc u w =
        ∑ u, if u ∈ Q then ∑ w ∈ Qᶜ, C.ncap β pc u w else 0 := by
      rw [← sum_filter]; congr 1; ext u; simp
    rw [e2]
    apply sum_congr rfl; intro u _
    rw [e1]
    split_ifs with h
    · apply sum_congr rfl; intro w _; simp [h]
    · simp [h]
  rw [h0, sum_node]
  simp only [sum_node]
  -- the four blocks
  have bDD : ∑ v : Lab d, ∑ w : Lab d, (if (v, false) ∈ Q ∧ (w, false) ∉ Q then C.ncap β pc (v, false) (w, false)
      else 0) = 4 / d * ((univ ×ˢ (univ : Finset (Fin d))).filter fun p : Lab d × Fin d =>
          C.Act p.1 ∧ lpar p.1 = 0 ∧ (p.1, false) ∈ Q ∧ C.Act (tgt p) ∧ (tgt p, false) ∉ Q).card := by
    rw [card_filter, sum_product, Nat.cast_sum, mul_sum]
    apply sum_congr rfl; intro v _
    simp only [ncap]
    have : ∀ w : Lab d, (if (v, false) ∈ Q ∧ (w, false) ∉ Q then
        (if C.Act v ∧ C.Act w ∧ lpar v = 0 ∧ ∃ i, w = flipL (some i) v then (4 : ℝ) / d else 0) else 0) =
        if ∃ i, w = flipL (some i) v then
          (if C.Act v ∧ lpar v = 0 ∧ (v, false) ∈ Q ∧ C.Act w ∧ (w, false) ∉ Q then (4 : ℝ) / d else 0) else 0 := by
      intro w
      by_cases h1 : ∃ i, w = flipL (some i) v <;> by_cases h2 : C.Act v <;> by_cases h3 : C.Act w <;>
        by_cases h4 : lpar v = 0 <;> by_cases h5 : (v, false) ∈ Q <;> by_cases h6 : (w, false) ∈ Q <;>
        simp [h1, h2, h3, h4, h5, h6]
    rw [sum_congr rfl fun w _ => this w, sum_tnbr, Nat.cast_sum, mul_sum]
    apply sum_congr rfl; intro i _
    have e : tgt (v, i) = flipL (some i) v := rfl
    rw [e]; split_ifs <;> simp
  have bDP : ∑ v : Lab d, ∑ w : Lab d, (if (v, false) ∈ Q ∧ (w, true) ∉ Q then C.ncap β pc (v, false) (w, true)
      else 0) = (1 - β) * (univ.filter fun x : Lab d =>
          C.Act x ∧ C.Cov x ∧ lpar x = 0 ∧ (x, false) ∈ Q ∧ (x, true) ∉ Q).card := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
    apply sum_congr rfl; intro v _
    simp only [ncap]
    rw [Finset.sum_eq_single v]
    · by_cases h1 : C.Act v <;> by_cases h2 : C.Cov v <;> by_cases h4 : lpar v = 0 <;>
        by_cases h5 : (v, false) ∈ Q <;> by_cases h6 : (v, true) ∈ Q <;> simp [h1, h2, h4, h5, h6]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (mem_univ v) h
  have bPD : ∑ v : Lab d, ∑ w : Lab d, (if (v, true) ∈ Q ∧ (w, false) ∉ Q then C.ncap β pc (v, true) (w, false)
      else 0) = (1 - β) * (univ.filter fun y : Lab d =>
          C.Act y ∧ C.Cov y ∧ lpar y = 1 ∧ (y, true) ∈ Q ∧ (y, false) ∉ Q).card := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum]
    apply sum_congr rfl; intro v _
    simp only [ncap]
    rw [Finset.sum_eq_single v]
    · by_cases h1 : C.Act v <;> by_cases h2 : C.Cov v <;> by_cases h4 : lpar v = 1 <;>
        by_cases h5 : (v, true) ∈ Q <;> by_cases h6 : (v, false) ∈ Q <;> simp [h1, h2, h4, h5, h6]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (mem_univ v) h
  have bPP : ∑ v : Lab d, ∑ w : Lab d, (if (v, true) ∈ Q ∧ (w, true) ∉ Q then C.ncap β pc (v, true) (w, true)
      else 0) = ∑ x : Lab d, ∑ y : Lab d, if C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ (labG d).Adj x y ∧
          ¬ C.M.Adj x y ∧ (x, true) ∈ Q ∧ (y, true) ∉ Q then pc x y else 0 := by
    apply sum_congr rfl; intro v _; apply sum_congr rfl; intro w _
    simp only [ncap]
    by_cases h1 : (v, true) ∈ Q <;> by_cases h2 : (w, true) ∈ Q <;>
      by_cases h3 : C.Act v ∧ C.Act w ∧ lpar v = 0 ∧ (labG d).Adj v w ∧ ¬ C.M.Adj v w <;> simp_all
  rw [sum_add_distrib, sum_add_distrib, bDD, bDP, bPD, bPP]
  ring

lemma lpar_cases (v : Lab d) : lpar v = 0 ∨ lpar v = 1 := by
  generalize lpar v = z; fin_cases z
  · left; rfl
  · right; rfl

open Classical in
/-- **The cut demand.** -/
theorem cut_dem (β : ℝ) (Q : Finset (Lab d × Bool)) :
    ∑ n ∈ Q, C.ndem β n =
      ∑ x ∈ univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ (v, false) ∈ Q), (1 - β + β * C.rho x / d) -
      ∑ y ∈ univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ (v, false) ∈ Q), (1 - β + β * C.rho y / d) +
      ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0 ∧ (v, true) ∈ Q).card : ℝ) -
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1 ∧ (v, true) ∈ Q).card := by
  have h0 : ∑ n ∈ Q, C.ndem β n = ∑ n, if n ∈ Q then C.ndem β n else 0 := by
    rw [← sum_filter]; congr 1; ext; simp
  rw [h0, sum_node]
  simp only [sum_filter, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← sum_sub_distrib, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  · apply sum_congr rfl; intro v _
    simp only [ndem, sig]
    rcases lpar_cases v with h | h <;> by_cases ha : C.Act v <;> by_cases hq : (v, false) ∈ Q <;>
      simp [h, ha, hq]
  · apply sum_congr rfl; intro v _
    simp only [ndem, sig]
    rcases lpar_cases v with h | h <;> by_cases ha : C.Hole v <;> by_cases hq : (v, true) ∈ Q <;>
      simp [h, ha, hq]

end ErasedChart

end X1362
