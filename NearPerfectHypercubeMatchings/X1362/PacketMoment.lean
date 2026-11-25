import X1362.PacketSuppress

/-!
# The moment of a placed packet

`packet-transport.md` l. 82–126. Choose the sign case of a packet on
`x → y` with tag `z` by `σ_x(z)`: three labels when `σ_x(z) = -1`, nine
otherwise. Under good supports its labels then have moment sum `(1, χ(z))`
at `x` and `-(1, χ(z))` at `y`.
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- The support of a symbol. -/
noncomputable def supp (f : Fin m → Fin 5) (c : Fin 5) : Finset (Fin m) := by
  classical exact univ.filter fun i => f i = c

lemma labelOf_eq_xorS (z : Cube m) (J : Finset (Fin 5)) (f : Fin m → Fin 5) :
    labelOf z J f = xorS z (by classical exact univ.filter fun i => f i ∈ J) := by
  classical
  funext i; simp [labelOf, xorS]

lemma filter_mem_insert (f : Fin m → Fin 5) (c : Fin 5) (J : Finset (Fin 5)) [DecidableEq (Fin 5)] :
    (univ.filter fun i => f i ∈ insert c J) = supp f c ∪ (univ.filter fun i => f i ∈ J) := by
  classical
  ext i; simp [supp]

lemma supp_disjoint (f : Fin m → Fin 5) {c c' : Fin 5} (h : c ≠ c') :
    Disjoint (supp f c) (supp f c') := by
  classical
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [supp, mem_filter] at h1 h2; exact h (h1.2.symm.trans h2.2)

lemma odd_supp {f : Fin m → Fin 5}
    (hgood : ∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s) {c : Fin 5} (hc : c ≠ 0) :
    Odd (supp f c).card := by
  classical
  have := (hgood c (by simp [suppSyms, hc])).1
  simpa [supp, suppSize] using this

lemma xorS_filter_eq (z : Cube m) (f : Fin m → Fin 5) (J : Finset (Fin 5))
    (S : Finset (Fin m)) (h : ∀ i, f i ∈ J ↔ i ∈ S) : labelOf z J f = xorS z S := by
  classical
  rw [labelOf_eq_xorS]; congr 1; ext i; simp [h i]

/-- **The three-label packet placed** (σ_x(z) = -1). -/
theorem packet3_moment (x : Cube d) (z : Cube m) (hz : psgn x * psgn z = -1) {f : Fin m → Fin 5}
    (hgood : ∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s) (k : Option (Fin m)) :
    ∑ J ∈ pos3, moment x (labelOf z J f) k = unitMom z k := by
  classical
  have e1 : labelOf z {1} f = xorS z (supp f 1) := xorS_filter_eq z f _ _ (by intro i; simp [supp])
  have e2 : labelOf z {2} f = xorS z (supp f 2) := xorS_filter_eq z f _ _ (by intro i; simp [supp])
  have e3 : labelOf z {1, 2} f = xorS z (supp f 1 ∪ supp f 2) :=
    xorS_filter_eq z f _ _ (by intro i; simp [supp])
  have hsum : ∑ J ∈ pos3, moment x (labelOf z J f) k = moment x (labelOf z {1} f) k +
      moment x (labelOf z {2} f) k + moment x (labelOf z {1, 2} f) k := by
    unfold pos3
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  rw [hsum, e1, e2, e3]
  exact three_label x z hz (supp_disjoint f (by decide)) (odd_supp hgood (by decide))
    (odd_supp hgood (by decide)) k

/-- **The nine-label packet placed** (σ_x(z) = 1). -/
theorem packet9_moment (x : Cube d) (z : Cube m) (hz : psgn x * psgn z = 1) {f : Fin m → Fin 5}
    (hgood : ∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s) (k : Option (Fin m)) :
    ∑ J ∈ pos9, moment x (labelOf z J f) k = unitMom z k := by
  classical
  set a := supp f 1; set b := supp f 2; set c := supp f 3; set e := supp f 4
  have hab : Disjoint a b := supp_disjoint f (by decide)
  have hce : Disjoint c e := supp_disjoint f (by decide)
  have hac : Disjoint a (c ∪ e) := disjoint_union_right.mpr
    ⟨supp_disjoint f (by decide), supp_disjoint f (by decide)⟩
  have hbc : Disjoint b (c ∪ e) := disjoint_union_right.mpr
    ⟨supp_disjoint f (by decide), supp_disjoint f (by decide)⟩
  have habc : Disjoint (a ∪ b) (c ∪ e) := disjoint_union_left.mpr ⟨hac, hbc⟩
  have hl : ∀ (v t : Finset (Fin m)) (J : Finset (Fin 5)), Disjoint v t →
      (∀ i, f i ∈ J ↔ i ∈ v ∪ t) → labelOf z J f = xorS (xorS z v) t := by
    intro v t J hvt h
    rw [xorS_xorS z v t hvt]; exact xorS_filter_eq z f J _ h
  have mem : ∀ i (c' : Fin 5), i ∈ supp f c' ↔ f i = c' := by intro i c'; simp [supp]
  have l1 := hl a c {1, 3} (hac.mono_right subset_union_left)
    (by intro i; simp only [mem_union, mem, mem_insert, mem_singleton, a, c])
  have l2 := hl a e {1, 4} (hac.mono_right subset_union_right)
    (by intro i; simp only [mem_union, mem, mem_insert, mem_singleton, a, e])
  have l3 := hl a (c ∪ e) {1, 3, 4} hac
    (by intro i; simp only [mem_union, mem, mem_insert, mem_singleton, a, c, e])
  have l4 := hl b c {2, 3} (hbc.mono_right subset_union_left)
    (by intro i; simp only [mem_union, mem, mem_insert, mem_singleton, b, c])
  have l5 := hl b e {2, 4} (hbc.mono_right subset_union_right)
    (by intro i; simp only [mem_union, mem, mem_insert, mem_singleton, b, e])
  have l6 := hl b (c ∪ e) {2, 3, 4} hbc
    (by intro i; simp only [mem_union, mem, mem_insert, mem_singleton, b, c, e])
  have l7 := hl (a ∪ b) c {1, 2, 3} (habc.mono_right subset_union_left)
    (by intro i; simp only [mem_union, mem, mem_insert, mem_singleton, a, b, c]; tauto)
  have l8 := hl (a ∪ b) e {1, 2, 4} (habc.mono_right subset_union_right)
    (by intro i; simp only [mem_union, mem, mem_insert, mem_singleton, a, b, e]; tauto)
  have l9 := hl (a ∪ b) (c ∪ e) {1, 2, 3, 4} habc
    (by intro i; simp only [mem_union, mem, mem_insert, mem_singleton, a, b, c, e]; tauto)
  have hsum : ∑ J ∈ pos9, moment x (labelOf z J f) k =
      (moment x (labelOf z {1, 3} f) k + moment x (labelOf z {1, 4} f) k +
        moment x (labelOf z {1, 3, 4} f) k) +
      (moment x (labelOf z {2, 3} f) k + moment x (labelOf z {2, 4} f) k +
        moment x (labelOf z {2, 3, 4} f) k) +
      (moment x (labelOf z {1, 2, 3} f) k + moment x (labelOf z {1, 2, 4} f) k +
        moment x (labelOf z {1, 2, 3, 4} f) k) := by
    unfold pos9
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  rw [hsum, l1, l2, l3, l4, l5, l6, l7, l8, l9]
  exact nine_label x z hz hab hce (odd_supp hgood (by decide)) (odd_supp hgood (by decide))
    (odd_supp hgood (by decide)) (odd_supp hgood (by decide)) k

/-- At the target row the packet contributes the opposite moment. -/
theorem packet_moment_target {x y : Cube d} (hxy : (cubeGraph d).Adj x y) (L : Finset (Cube m))
    (k : Option (Fin m)) : ∑ w ∈ L, moment y w k = - ∑ w ∈ L, moment x w k := by
  rw [← sum_neg_distrib]; exact sum_congr rfl fun w _ => moment_adj hxy w k

end X1362
