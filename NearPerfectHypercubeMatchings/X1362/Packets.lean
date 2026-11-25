import X1362.TreeSplice4

/-!
# Packet moments

`packet-transport.md` l. 82–126. For a buffer label `w` at row `x`, put
`σ_x(w) = (-1)^{|x|+|w|}` and `χ_i(w) = (-1)^{w_i}`. A rung at `w`
contributes `μ_x(w) = σ_x(w)(1, χ_1(w), …, χ_m(w))` at `x`. With four
disjoint supports of odd size, the three labels `z+a, z+b, z+a+b` (when
`σ_x(z) = -1`), or nine labels (when `σ_x(z) = 1`), have moment sum
`(1, χ(z))`.
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- The sign `(-1)^b` in `ℤ`. -/
def zsgn (b : Bool) : ℤ := if b then -1 else 1

@[simp] lemma zsgn_mul_self (b : Bool) : zsgn b * zsgn b = 1 := by cases b <;> simp [zsgn]

lemma zsgn_xor (b c : Bool) : zsgn (xor b c) = zsgn b * zsgn c := by
  cases b <;> cases c <;> simp [zsgn]

/-- The parity sign `(-1)^{|w|}`. -/
def psgn {k : ℕ} (w : Cube k) : ℤ := ∏ i, zsgn (w i)

/-- The moment vector `μ_x(w)`; index `none` is the parity entry. -/
def moment (x : Cube d) (w : Cube m) : Option (Fin m) → ℤ
  | none => psgn x * psgn w
  | some i => psgn x * psgn w * zsgn (w i)

/-- Translation by a support (XOR). -/
def xorS (w : Cube m) (s : Finset (Fin m)) : Cube m := fun i => xor (w i) (decide (i ∈ s))

/-- The unit moment at tag `z`: `(1, χ(z))`. -/
def unitMom (z : Cube m) : Option (Fin m) → ℤ
  | none => 1
  | some i => zsgn (z i)

lemma psgn_xorS (w : Cube m) (s : Finset (Fin m)) :
    psgn (xorS w s) = psgn w * (-1) ^ s.card := by
  classical
  unfold psgn xorS
  simp_rw [zsgn_xor]
  rw [prod_mul_distrib]
  congr 1
  rw [← prod_filter_mul_prod_filter_not univ (fun i => i ∈ s)]
  have h1 : ∏ i ∈ univ.filter (fun i => i ∈ s), zsgn (decide (i ∈ s)) = (-1) ^ s.card := by
    rw [prod_congr rfl (fun i hi => by rw [decide_eq_true (mem_filter.mp hi).2])]
    simp [zsgn]
  have h2 : ∏ i ∈ univ.filter (fun i => i ∉ s), zsgn (decide (i ∈ s)) = 1 := by
    apply prod_eq_one; intro i hi; rw [decide_eq_false (mem_filter.mp hi).2]; rfl
  rw [h1, h2, mul_one]

lemma xorS_apply (w : Cube m) (s : Finset (Fin m)) (i : Fin m) :
    zsgn (xorS w s i) = zsgn (w i) * (if i ∈ s then -1 else 1) := by
  unfold xorS; rw [zsgn_xor]; by_cases h : i ∈ s <;> simp [h, zsgn]

lemma xorS_xorS (w : Cube m) (s t : Finset (Fin m)) (hst : Disjoint s t) :
    xorS (xorS w s) t = xorS w (s ∪ t) := by
  funext i; unfold xorS
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t
  · exact absurd ht (Finset.disjoint_left.mp hst hs)
  all_goals simp [hs, ht]

lemma odd_pow {s : Finset (Fin m)} (h : Odd s.card) : ((-1 : ℤ)) ^ s.card = -1 := h.neg_one_pow

/-- The moment of the three labels `z+a, z+b, z+a+b` for disjoint odd `a, b`:
`-σ_x(z) (1, χ(z))`. -/
theorem three_label_sum (x : Cube d) (z : Cube m)
    {a b : Finset (Fin m)} (hab : Disjoint a b) (ha : Odd a.card) (hb : Odd b.card) :
    ∀ k, moment x (xorS z a) k + moment x (xorS z b) k + moment x (xorS z (a ∪ b)) k =
      -(psgn x * psgn z) * unitMom z k := by
  have hab' : (-1 : ℤ) ^ (a ∪ b).card = 1 := by
    rw [card_union_of_disjoint hab, pow_add, odd_pow ha, odd_pow hb]; norm_num
  intro k
  cases k with
  | none =>
    simp only [moment, unitMom, psgn_xorS, odd_pow ha, odd_pow hb, hab']; ring
  | some i =>
    simp only [moment, unitMom, psgn_xorS, odd_pow ha, odd_pow hb, hab', xorS_apply]
    by_cases hia : i ∈ a <;> by_cases hib : i ∈ b
    · exact absurd hib (Finset.disjoint_left.mp hab hia)
    all_goals simp only [hia, hib, mem_union, or_self, or_true, true_or, ite_true, ite_false]
    all_goals ring

/-- **The three-label packet** (l. 118–120): if `σ_x(z) = -1`, the labels
`z+a, z+b, z+a+b` have moment sum `(1, χ(z))`. -/
theorem three_label (x : Cube d) (z : Cube m) (hz : psgn x * psgn z = -1)
    {a b : Finset (Fin m)} (hab : Disjoint a b) (ha : Odd a.card) (hb : Odd b.card) (k) :
    moment x (xorS z a) k + moment x (xorS z b) k + moment x (xorS z (a ∪ b)) k =
      unitMom z k := by
  rw [three_label_sum x z hab ha hb k, hz]; ring

/-- **A zero square** (l. 116–117): with disjoint odd supports `c, e`, the
four labels `v, v+c, v+e, v+c+e` have moment sum zero. -/
theorem square_zero (x : Cube d) (v : Cube m) {c e : Finset (Fin m)} (hce : Disjoint c e)
    (hc : Odd c.card) (he : Odd e.card) :
    ∀ k, moment x v k + moment x (xorS v c) k + moment x (xorS v e) k +
      moment x (xorS v (c ∪ e)) k = 0 := by
  have hce' : (-1 : ℤ) ^ (c ∪ e).card = 1 := by
    rw [card_union_of_disjoint hce, pow_add, odd_pow hc, odd_pow he]; norm_num
  intro k
  cases k with
  | none =>
    simp only [moment, psgn_xorS, odd_pow hc, odd_pow he, hce']; ring
  | some i =>
    simp only [moment, psgn_xorS, odd_pow hc, odd_pow he, hce', xorS_apply]
    by_cases hic : i ∈ c <;> by_cases hie : i ∈ e
    · exact absurd hie (Finset.disjoint_left.mp hce hic)
    all_goals simp only [hic, hie, mem_union, or_self, or_true, true_or, ite_true, ite_false]
    all_goals ring

/-- The three other labels of the square through `v`. -/
lemma square_rest (x : Cube d) (v : Cube m) {c e : Finset (Fin m)} (hce : Disjoint c e)
    (hc : Odd c.card) (he : Odd e.card) (k) :
    moment x (xorS v c) k + moment x (xorS v e) k + moment x (xorS v (c ∪ e)) k =
      - moment x v k := by
  have := square_zero x v hce hc he k; linarith

/-- **The nine-label packet** (l. 120–123): if `σ_x(z) = 1` and the four
supports are pairwise disjoint of odd size, the nine labels
`v + t` for `v ∈ {z+a, z+b, z+a+b}`, `t ∈ {c, e, c+e}` have moment sum
`(1, χ(z))`. -/
theorem nine_label (x : Cube d) (z : Cube m) (hz : psgn x * psgn z = 1)
    {a b c e : Finset (Fin m)} (hab : Disjoint a b) (hce : Disjoint c e)
    (ha : Odd a.card) (hb : Odd b.card) (hc : Odd c.card) (he : Odd e.card) (k) :
    (moment x (xorS (xorS z a) c) k + moment x (xorS (xorS z a) e) k +
        moment x (xorS (xorS z a) (c ∪ e)) k) +
      (moment x (xorS (xorS z b) c) k + moment x (xorS (xorS z b) e) k +
        moment x (xorS (xorS z b) (c ∪ e)) k) +
      (moment x (xorS (xorS z (a ∪ b)) c) k + moment x (xorS (xorS z (a ∪ b)) e) k +
        moment x (xorS (xorS z (a ∪ b)) (c ∪ e)) k) = unitMom z k := by
  rw [square_rest x _ hce hc he, square_rest x _ hce hc he, square_rest x _ hce hc he]
  have := three_label_sum x z hab ha hb k
  rw [hz] at this
  linarith

lemma psgn_flip {k : ℕ} (i : Fin k) (x : Cube k) : psgn (flip i x) = - psgn x := by
  classical
  unfold psgn
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), flip_apply_self]
  rw [prod_congr rfl (fun j hj => by rw [flip_apply_ne (ne_of_mem_erase hj)])]
  cases x i <;> simp [zsgn]

/-- **A rung contributes opposite moments** (l. 86–90): across a cube edge of
rows, `μ_y(w) = -μ_x(w)`. -/
theorem moment_adj {x y : Cube d} (h : (cubeGraph d).Adj x y) (w : Cube m) (k) :
    moment y w k = - moment x w k := by
  obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h
  cases k <;> simp only [moment, psgn_flip] <;> ring

lemma xorS_injective (z : Cube m) : Function.Injective (xorS z) := by
  intro s t h
  ext i
  have := congrFun h i
  unfold xorS at this
  cases z i <;> simpa using this

end X1362
