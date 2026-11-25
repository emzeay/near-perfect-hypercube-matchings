import X1362.T11Finish

/-!
# Packet requests as counts and their moments

`guarded-pure-deletions.md` l. 30–96. A family of packet requests is
recorded by counts `c x y t`: the number of packets on the arc `x → y` with
tag `t`. Its moment effect at a row `x` is
`Σ_{y,t} (c x y t - c y x t) · unitMom t`
(`packet3_moment`, `packet9_moment`, `packet_moment_target`). Its load at `x`
is the number of requests meeting `x`.

* `flowCnt g t₀`: one packet per unit of an arc function at a common tag. Its
  effect is `(out - in) · unitMom t₀`.
* `pathCnt p t₁ t₂`: a unit path with forward tag `t₁` and backward tag `t₂`.
  Its effect is `([head] - [last]) · (unitMom t₁ - unitMom t₂)`.
* `unitMom_sub_flip`: `unitMom z - unitMom z^j = 2χ_j(z) e_j`.
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- Packet request counts: `c x y t` packets on the arc `x → y` at tag `t`. -/
abbrev ReqCnt (d m : ℕ) := Cube d → Cube d → Cube m → ℕ

/-- The moment effect of requests at a row. -/
def netMom (c : ReqCnt d m) (x : Cube d) (k : Option (Fin m)) : ℤ :=
  ∑ y, ∑ t, ((c x y t : ℤ) - c y x t) * unitMom t k

/-- The number of requests meeting a row. -/
def load (c : ReqCnt d m) (x : Cube d) : ℕ := ∑ y, ∑ t, (c x y t + c y x t)

lemma netMom_add (c c' : ReqCnt d m) (x : Cube d) (k : Option (Fin m)) :
    netMom (c + c') x k = netMom c x k + netMom c' x k := by
  unfold netMom
  rw [← sum_add_distrib]; apply sum_congr rfl; intro y _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro t _
  simp only [Pi.add_apply]; push_cast; ring

lemma netMom_zero (x : Cube d) (k : Option (Fin m)) : netMom (0 : ReqCnt d m) x k = 0 := by
  simp [netMom]

lemma load_add (c c' : ReqCnt d m) (x : Cube d) : load (c + c') x = load c x + load c' x := by
  unfold load
  rw [← sum_add_distrib]; apply sum_congr rfl; intro y _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro t _
  simp only [Pi.add_apply]; ring

lemma load_zero (x : Cube d) : load (0 : ReqCnt d m) x = 0 := by simp [load]

lemma netMom_list_sum (L : List (ReqCnt d m)) (x : Cube d) (k : Option (Fin m)) :
    netMom L.sum x k = (L.map fun c => netMom c x k).sum := by
  induction L with
  | nil => simp [netMom_zero]
  | cons c L ih => rw [List.sum_cons, netMom_add, ih, List.map_cons, List.sum_cons]

lemma load_list_sum (L : List (ReqCnt d m)) (x : Cube d) :
    load L.sum x = (L.map fun c => load c x).sum := by
  induction L with
  | nil => simp [load_zero]
  | cons c L ih => rw [List.sum_cons, load_add, ih, List.map_cons, List.sum_cons]

/-! ## A flow at a common tag -/

/-- One packet per unit of `g`, all at tag `t₀`. -/
def flowCnt (g : Cube d → Cube d → ℕ) (t₀ : Cube m) : ReqCnt d m :=
  fun x y t => if t = t₀ then g x y else 0

lemma netMom_flowCnt (g : Cube d → Cube d → ℕ) (t₀ : Cube m) (x : Cube d) (k : Option (Fin m)) :
    netMom (flowCnt g t₀) x k = (((∑ y, g x y : ℕ) : ℤ) - (∑ y, g y x : ℕ)) * unitMom t₀ k := by
  unfold netMom flowCnt
  have : ∀ y, ∑ t : Cube m, (((if t = t₀ then g x y else 0 : ℕ) : ℤ) - (if t = t₀ then g y x else 0 : ℕ)) *
      unitMom t k = ((g x y : ℤ) - g y x) * unitMom t₀ k := by
    intro y
    have e : ∀ t : Cube m, (((if t = t₀ then g x y else 0 : ℕ) : ℤ) - (if t = t₀ then g y x else 0 : ℕ)) *
        unitMom t k = if t = t₀ then ((g x y : ℤ) - g y x) * unitMom t k else 0 := by
      intro t; split_ifs <;> simp
    simp_rw [e]; rw [sum_ite_eq']; simp
  simp_rw [this]
  rw [← sum_mul, sum_sub_distrib]; push_cast; rfl

lemma load_flowCnt (g : Cube d → Cube d → ℕ) (t₀ : Cube m) (x : Cube d) :
    load (flowCnt g t₀) x = ∑ y, g x y + ∑ y, g y x := by
  unfold load flowCnt
  rw [← sum_add_distrib]; apply sum_congr rfl; intro y _
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp

/-! ## A unit path with two tags -/

/-- A unit path with forward tag `t₁` and backward tag `t₂`. -/
def pathCnt (p : List (Cube d)) (t₁ t₂ : Cube m) : ReqCnt d m :=
  fun x y t => (if t = t₁ then arcsOf p x y else 0) + (if t = t₂ then arcsOf p y x else 0)

lemma netMom_pathCnt (p : List (Cube d)) (hp : p ≠ []) (t₁ t₂ : Cube m) (x : Cube d)
    (k : Option (Fin m)) :
    netMom (pathCnt p t₁ t₂) x k =
      ((if p.head hp = x then 1 else 0) - (if p.getLast hp = x then 1 else 0)) *
        (unitMom t₁ k - unitMom t₂ k) := by
  unfold netMom pathCnt
  have hy : ∀ y, ∑ t : Cube m, ((((if t = t₁ then arcsOf p x y else 0) +
      (if t = t₂ then arcsOf p y x else 0) : ℕ) : ℤ) -
      ((if t = t₁ then arcsOf p y x else 0) + (if t = t₂ then arcsOf p x y else 0) : ℕ)) * unitMom t k =
      ((arcsOf p x y : ℤ) - arcsOf p y x) * (unitMom t₁ k - unitMom t₂ k) := by
    intro y
    have e : ∀ t : Cube m, ((((if t = t₁ then arcsOf p x y else 0) +
        (if t = t₂ then arcsOf p y x else 0) : ℕ) : ℤ) -
        ((if t = t₁ then arcsOf p y x else 0) + (if t = t₂ then arcsOf p x y else 0) : ℕ)) * unitMom t k =
        (if t = t₁ then ((arcsOf p x y : ℤ) - arcsOf p y x) * unitMom t k else 0) -
        (if t = t₂ then ((arcsOf p x y : ℤ) - arcsOf p y x) * unitMom t k else 0) := by
      intro t; split_ifs <;> push_cast <;> ring
    simp_rw [e]
    rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, if_true]; ring
  simp_rw [hy]
  rw [← sum_mul, sum_sub_distrib, path_div p hp x]

lemma load_pathCnt (p : List (Cube d)) (t₁ t₂ : Cube m) (x : Cube d) :
    load (pathCnt p t₁ t₂) x = 2 * (∑ y, arcsOf p x y + ∑ y, arcsOf p y x) := by
  unfold load pathCnt
  rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro y _
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]; ring

/-! ## Moments of a one-bit flip of the tag -/

lemma unitMom_sub_flip (z : Cube m) (j : Fin m) (k : Option (Fin m)) :
    unitMom z k - unitMom (flip j z) k = if k = some j then 2 * zsgn (z j) else 0 := by
  cases k with
  | none => simp [unitMom]
  | some i =>
    simp only [unitMom, Option.some.injEq]
    by_cases h : i = j
    · subst h; rw [flip_apply_self, if_pos rfl]; cases z i <;> simp [zsgn] <;> norm_num
    · rw [flip_apply_ne h, if_neg h]; ring

end X1362
