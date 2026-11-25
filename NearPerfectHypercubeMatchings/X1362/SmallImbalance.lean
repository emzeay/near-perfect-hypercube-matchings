import X1362.CutRigidity

/-!
# Lemma 2 (small-imbalance classification)

`signed-cell-preliminaries.md` l. 35–98.  If the positive edges form a
matching and `0 ≤ h ≤ d - 3`, then `A` is (1) a set of `h` odd vertices,
(2) the whole cube minus `h` even vertices, or (3) a coordinate half altered
by `h` changes, each removing an inside even vertex or adding an outside odd
vertex.

The proof follows the manuscript: induction on `h`, split along coordinate
`0`, Lemma 1 in each child, and the three zero-imbalance subcases. The case
where both child imbalances are positive and one child has form 3 uses a
shorter count than l. 85–97 (see `forced_count_contra`): the positive
reference edges of the form-3 child force at least `2^{d-3} - h_b` vertices
in the other child, and each of these is a change of the other child's form.
That needs at least `2^{d-3}` changes in all, while `h ≤ d - 3`.
-/

namespace X1362

open SimpleGraph Finset

variable {d : ℕ}

/-! ## The three forms -/

/-- Form 1: a set of `h` odd vertices. -/
def Form1 (c : Cube d → Bool) (A : Finset (Cube d)) (h : ℕ) : Prop :=
  (∀ x ∈ A, c x = true) ∧ A.card = h

/-- Form 2: the whole cube minus `h` even vertices. -/
def Form2 (c : Cube d → Bool) (A : Finset (Cube d)) (h : ℕ) : Prop :=
  (∀ x, x ∉ A → c x = false) ∧ (univ \ A).card = h

/-- Changes of form 3 that remove an inside even vertex. -/
def changesIn (c : Cube d → Bool) (A : Finset (Cube d)) (j : Fin d) (β : Bool) :
    Finset (Cube d) := univ.filter fun x => c x = false ∧ x j = β ∧ x ∉ A

/-- Changes of form 3 that add an outside odd vertex. -/
def changesOut (c : Cube d → Bool) (A : Finset (Cube d)) (j : Fin d) (β : Bool) :
    Finset (Cube d) := univ.filter fun x => c x = true ∧ x j ≠ β ∧ x ∈ A

/-- Form 3 for the half `x j = β`: every odd vertex inside is in `A`, no even
vertex outside is in `A`, and there are `h` changes in all. -/
def Form3 (c : Cube d → Bool) (A : Finset (Cube d)) (h : ℕ) (j : Fin d) (β : Bool) : Prop :=
  (∀ x, c x = true → x j = β → x ∈ A) ∧ (∀ x, c x = false → x j ≠ β → x ∉ A) ∧
    (changesIn c A j β).card + (changesOut c A j β).card = h

/-- Form 3 is literally "a coordinate half altered by `h` changes, each of
which removes an inside even vertex or adds an outside odd vertex". -/
lemma Form3.eq {c : Cube d → Bool} {A : Finset (Cube d)} {h : ℕ} {j : Fin d} {β : Bool}
    (hF : Form3 c A h j β) :
    A = (half j β \ changesIn c A j β) ∪ changesOut c A j β ∧
    (∀ x ∈ changesIn c A j β, c x = false ∧ x j = β) ∧
    (∀ x ∈ changesOut c A j β, c x = true ∧ x j ≠ β) ∧
    (changesIn c A j β).card + (changesOut c A j β).card = h := by
  refine ⟨?_, fun x hx => by simp [changesIn] at hx; exact ⟨hx.1, hx.2.1⟩,
    fun x hx => by simp [changesOut] at hx; exact ⟨hx.1, hx.2.1⟩, hF.2.2⟩
  ext x
  simp only [half, changesIn, changesOut, mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
  constructor
  · intro hx
    by_cases hj : x j = β
    · left; exact ⟨hj, fun h => h.2.2 hx⟩
    · right
      refine ⟨?_, hj, hx⟩
      by_contra hc; exact hF.2.1 x (by simpa using hc) hj hx
  · rintro (⟨hj, hn⟩ | ⟨-, -, hx⟩)
    · by_contra hx
      cases hcx : c x
      · exact hn ⟨hcx, hj, hx⟩
      · exact hx (hF.1 x hcx hj)
    · exact hx

/-- Form 3 conditions without the count. -/
def P3 (c : Cube d → Bool) (A : Finset (Cube d)) (j : Fin d) (β : Bool) : Prop :=
  (∀ x, c x = true → x j = β → x ∈ A) ∧ (∀ x, c x = false → x j ≠ β → x ∉ A)

section Cards

variable {c : Cube d → Bool} {A : Finset (Cube d)} {h : ℕ}

lemma form1_of (hP : ∀ x ∈ A, c x = true) (hh : (oddPart c A).card = (evenPart c A).card + h) :
    Form1 c A h := by
  refine ⟨hP, ?_⟩
  have hS : evenPart c A = ∅ := by
    ext x; simp only [evenPart, mem_filter, notMem_empty, iff_false, not_and]
    intro hx h'; rw [hP x hx] at h'; exact Bool.noConfusion h'
  have hT : oddPart c A = A := by
    ext x; simp only [oddPart, mem_filter, and_iff_left_iff_imp]; exact hP x
  rw [hS, hT, card_empty] at hh; omega

lemma form2_of (hc : IsProper c) (hd : 1 ≤ d) (hP : ∀ x, x ∉ A → c x = false)
    (hh : (oddPart c A).card = (evenPart c A).card + h) : Form2 c A h := by
  refine ⟨hP, ?_⟩
  have hT : oddPart c A = univ.filter fun x => c x = true := by
    ext x; simp only [oddPart, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hx; by_contra hA; rw [hP x hA] at hx; exact Bool.noConfusion hx
  have hcomp : univ \ A = (univ.filter fun x => c x = false) \ evenPart c A := by
    ext x; simp only [evenPart, mem_sdiff, mem_univ, true_and, mem_filter, not_and]
    constructor
    · intro hx; exact ⟨hP x hx, fun h => absurd h hx⟩
    · intro ⟨h1, h2⟩ hx; exact h2 hx h1
  have hsub : evenPart c A ⊆ univ.filter fun x => c x = false := by
    intro x hx; simp only [evenPart, mem_filter] at hx; simp [hx.2]
  rw [hcomp, card_sdiff_of_subset hsub]
  have := card_colour_eq hc hd false
  simp only [Bool.not_false] at this
  rw [hT] at hh
  omega

lemma form3_of (hc : IsProper c) (hd : 2 ≤ d) {j : Fin d} {β : Bool} (hP : P3 c A j β)
    (hh : (oddPart c A).card = (evenPart c A).card + h) : Form3 c A h j β := by
  refine ⟨hP.1, hP.2, ?_⟩
  set Bo := univ.filter fun x : Cube d => x j = β ∧ c x = true
  set Be := univ.filter fun x : Cube d => x j = β ∧ c x = false
  have hT : oddPart c A = Bo ∪ changesOut c A j β := by
    ext x
    simp only [oddPart, Bo, changesOut, mem_filter, mem_union, mem_univ, true_and]
    constructor
    · rintro ⟨hx, hcx⟩
      by_cases hj : x j = β
      · exact Or.inl ⟨hj, hcx⟩
      · exact Or.inr ⟨hcx, hj, hx⟩
    · rintro (⟨hj, hcx⟩ | ⟨hcx, -, hx⟩)
      · exact ⟨hP.1 x hcx hj, hcx⟩
      · exact ⟨hx, hcx⟩
  have hTd : Disjoint Bo (changesOut c A j β) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Bo, changesOut, mem_filter, mem_univ, true_and] at h1 h2
    exact h2.2.1 h1.1
  have hE : Be = evenPart c A ∪ changesIn c A j β := by
    ext x
    simp only [evenPart, Be, changesIn, mem_filter, mem_union, mem_univ, true_and]
    constructor
    · rintro ⟨hj, hcx⟩
      by_cases hx : x ∈ A
      · exact Or.inl ⟨hx, hcx⟩
      · exact Or.inr ⟨hcx, hj, hx⟩
    · rintro (⟨hx, hcx⟩ | ⟨hcx, hj, -⟩)
      · refine ⟨?_, hcx⟩
        by_contra hj; exact hP.2 x hcx hj hx
      · exact ⟨hj, hcx⟩
  have hEd : Disjoint (evenPart c A) (changesIn c A j β) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [evenPart, changesIn, mem_filter, mem_univ, true_and] at h1 h2
    exact h2.2.2 h1.1
  have h1 := card_union_of_disjoint hTd
  have h2 := card_union_of_disjoint hEd
  rw [← hT] at h1; rw [← hE] at h2
  have h3 := card_half_colour_eq hc j β false hd
  simp only [Bool.not_false] at h3
  change Be.card = Bo.card at h3
  omega

end Cards

/-! ## Transfer to the facets of a split -/

section Split

variable {d : ℕ} {c : Cube (d + 1) → Bool} {A : Finset (Cube (d + 1))}

lemma mem_iff_tail {x : Cube (d + 1)} : x ∈ A ↔ Fin.tail x ∈ child A (x 0) := by
  rw [mem_child, cons_tail_eq]

lemma col_eq_tail (c : Cube (d + 1) → Bool) (x : Cube (d + 1)) :
    c x = childCol c (x 0) (Fin.tail x) := by
  simp [childCol]

lemma PosMatching.toChild (hA : PosMatching c A) (b : Bool) :
    PosMatching (childCol c b) (child A b) := by
  have lift : ∀ y y', PosEdge (childCol c b) (child A b) y y' →
      PosEdge c A (Fin.cons b y) (Fin.cons b y') := by
    rintro y y' ⟨hadj, h1, h2, h3, h4⟩
    obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp hadj
    refine ⟨?_, h1, mem_child.mp h2, h3, fun h => h4 (mem_child.mpr h)⟩
    rw [← flip_succ_cons]; exact adj_flip _ _
  constructor
  · intro y y' y'' h1 h2
    have := hA.1 _ _ _ (lift _ _ h1) (lift _ _ h2)
    exact (cons_inj.mp this).2
  · intro y y' y'' h1 h2
    have := hA.2 _ _ _ (lift _ _ h1) (lift _ _ h2)
    exact (cons_inj.mp this).2

lemma evenPart_split : (evenPart c A).card =
    (evenPart (childCol c false) (child A false)).card +
      (evenPart (childCol c true) (child A true)).card := by
  rw [card_split]; simp only [evenPart, child_filter]

lemma oddPart_split : (oddPart c A).card =
    (oddPart (childCol c false) (child A false)).card +
      (oddPart (childCol c true) (child A true)).card := by
  rw [card_split]; simp only [oddPart, child_filter]

end Split

/-! ## The zero-imbalance child -/

section Zero

variable {d : ℕ} {c : Cube (d + 1) → Bool} {A : Finset (Cube (d + 1))}

lemma cons_eq_flip_zero {b : Bool} {x : Cube (d + 1)} (hb : x 0 = !b) :
    (Fin.cons b (Fin.tail x) : Cube (d + 1)) = flip 0 x := by
  conv_rhs => rw [← cons_tail_eq x, hb, flip_zero_cons, Bool.not_not]

/-- Zero child that is a half of its own cube (l. 49–55). -/
lemma zero_half (hc : IsProper c) (hA : PosMatching c A) (b : Bool) (j : Fin d) (β : Bool)
    (hz : child A b = half j β) : P3 c A j.succ β := by
  have hmem : ∀ y, (Fin.cons b y : Cube (d + 1)) ∈ A ↔ y j = β := by
    intro y; rw [← mem_child, hz]; simp [half]
  constructor
  · intro x hx hxj
    have hxj' : Fin.tail x j = β := hxj
    by_cases hb : x 0 = b
    · rw [mem_iff_tail, hb, mem_child, hmem]; exact hxj'
    · have hb' : x 0 = !b := by cases hx0 : x 0 <;> cases b <;> simp_all
      set x' : Cube (d + 1) := Fin.cons b (Fin.tail x)
      have hx'f : x' = flip 0 x := cons_eq_flip_zero hb'
      have hx'A : x' ∈ A := (hmem _).mpr hxj'
      have hcx' : c x' = false := by rw [hx'f, hc, hx]; rfl
      have hx'j : flip j.succ x' ∉ A := by
        rw [flip_succ_cons, hmem]; simp [hxj']
      by_contra hxA
      have : flip 0 x' ∉ A := by rw [hx'f, flip_flip]; exact hxA
      exact Fin.succ_ne_zero j (hA.even_unique hc hcx' hx'A hx'j this)
  · intro x hx hxj hxA
    have hxj' : Fin.tail x j ≠ β := hxj
    by_cases hb : x 0 = b
    · rw [mem_iff_tail, hb, mem_child, hmem] at hxA; exact hxj' hxA
    · have hb' : x 0 = !b := by cases hx0 : x 0 <;> cases b <;> simp_all
      set x' : Cube (d + 1) := Fin.cons b (Fin.tail x)
      have hx'f : x' = flip 0 x := cons_eq_flip_zero hb'
      have hx'A : x' ∉ A := fun h => hxj' ((hmem _).mp h)
      have hcx' : c x' = true := by rw [hx'f, hc, hx]; rfl
      have hx'j : flip j.succ x' ∈ A := by
        rw [flip_succ_cons, hmem]; simp; cases h : Fin.tail x j <;> cases β <;> simp_all
      have : flip 0 x' ∈ A := by rw [hx'f, flip_flip]; exact hxA
      exact Fin.succ_ne_zero j (hA.odd_unique hc hcx' hx'A hx'j this)

lemma tail_flip_zero (x : Cube (d + 1)) : Fin.tail (flip 0 x) = Fin.tail x := by
  have := flip_zero_cons (x 0) (Fin.tail x)
  rw [cons_tail_eq] at this
  rw [this, Fin.tail_cons]

lemma tail_flip_succ (i : Fin d) (x : Cube (d + 1)) :
    Fin.tail (flip i.succ x) = flip i (Fin.tail x) := by
  have := flip_succ_cons i (x 0) (Fin.tail x)
  rw [cons_tail_eq] at this
  rw [this, Fin.tail_cons]

lemma tail_injOn_colour (hc : IsProper c) {x x' : Cube (d + 1)} (hcol : c x = c x')
    (ht : Fin.tail x = Fin.tail x') : x = x' := by
  by_cases h0 : x 0 = x' 0
  · rw [← cons_tail_eq x, ← cons_tail_eq x', h0, ht]
  · have hx0 : x' 0 = !x 0 := by
      cases hx : x 0 <;> cases hx' : x' 0 <;> simp_all
    have : x' = flip 0 x := by
      calc x' = Fin.cons (x' 0) (Fin.tail x') := (cons_tail_eq x').symm
        _ = Fin.cons (!x 0) (Fin.tail x) := by rw [hx0, ht]
        _ = flip 0 (Fin.cons (x 0) (Fin.tail x)) := (flip_zero_cons _ _).symm
        _ = flip 0 x := by rw [cons_tail_eq]
    rw [this, hc] at hcol
    cases h : c x <;> simp_all

/-- Closed-neighbourhood step of l. 60–71: if every neighbour of a nonempty
set `X` of even vertices of `Q_{m+1}` lies in a set `Y` of odd vertices with
`|Y| ≤ |X| + (m - 1)`, then `Y` is the whole odd class.  The proof flips
coordinate `0` to identify the two classes with `Q_m`, and uses
`cube_separation`. -/
lemma closed_nbhd_full {m : ℕ} (hm : 1 ≤ m) {c : Cube (m + 1) → Bool} (hc : IsProper c)
    {X Y : Finset (Cube (m + 1))} (hX : ∀ x ∈ X, c x = false) (hY : ∀ y ∈ Y, c y = true)
    (hXne : X.Nonempty) (hN : ∀ x ∈ X, ∀ i, flip i x ∈ Y) (hcard : Y.card ≤ X.card + (m - 1)) :
    ∀ y, c y = true → y ∈ Y := by
  classical
  set X' := X.image Fin.tail
  set Y' := Y.image Fin.tail
  have hX'c : X'.card = X.card := card_image_of_injOn fun x hx x' hx' h =>
    tail_injOn_colour hc ((hX x hx).trans (hX x' hx').symm) h
  have hY'c : Y'.card = Y.card := card_image_of_injOn fun x hx x' hx' h =>
    tail_injOn_colour hc ((hY x hx).trans (hY x' hx').symm) h
  have hXY : X' ⊆ Y' := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨flip 0 x, hN x hx 0, tail_flip_zero x⟩
  intro y hy
  by_contra hyY
  have hyY' : Fin.tail y ∉ Y' := by
    intro h
    obtain ⟨y', hy', heq⟩ := mem_image.mp h
    exact hyY (tail_injOn_colour hc ((hY y' hy').trans hy.symm) heq ▸ hy')
  have hsep := cube_separation m X' (univ \ Y') (hXne.image _) ⟨_, by simpa using hyY'⟩
    (by rw [Finset.disjoint_left]; intro t ht ht'; exact (mem_sdiff.mp ht').2 (hXY ht))
    (by
      intro t ht i hti
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      rw [← tail_flip_succ] at hti
      exact (mem_sdiff.mp hti).2 (mem_image.mpr ⟨_, hN x hx i.succ, rfl⟩))
  have hsub : univ \ (X' ∪ (univ \ Y')) ⊆ Y' \ X' := by
    intro t ht; simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or, not_not] at ht
    exact mem_sdiff.mpr ⟨ht.2, ht.1⟩
  have := (card_le_card hsub).trans_eq (card_sdiff_of_subset hXY)
  omega

/-- Zero child that is empty (l. 57–71). -/
lemma zero_empty (hd : 2 ≤ d) (hc : IsProper c) (hA : PosMatching c A) (b : Bool) {h : ℕ}
    (hz : child A b = ∅) (hh : (oddPart c A).card = (evenPart c A).card + h)
    (hhd : h + 2 ≤ d) : (∀ x ∈ A, c x = true) ∨ P3 c A 0 (!b) := by
  classical
  have fact1 : ∀ x ∈ A, x 0 = !b := by
    intro x hx
    by_contra hne
    have : x 0 = b := by cases hx0 : x 0 <;> cases b <;> simp_all
    have := mem_iff_tail.mp hx
    rw [‹x 0 = b›, hz] at this; simp at this
  have hcount : (oddPart (childCol c (!b)) (child A (!b))).card =
      (evenPart (childCol c (!b)) (child A (!b))).card + h := by
    have hS := evenPart_split (c := c) (A := A)
    have hT := oddPart_split (c := c) (A := A)
    have e1 : (evenPart (childCol c b) (child A b)).card = 0 := by simp [evenPart, hz]
    have e2 : (oddPart (childCol c b) (child A b)).card = 0 := by simp [oddPart, hz]
    cases b
    · simp only [Bool.not_false] at *; omega
    · simp only [Bool.not_true] at *; omega
  have fact2 : ∀ y ∈ child A (!b), childCol c (!b) y = false → ∀ i, flip i y ∈ child A (!b) := by
    intro y hy hcy i
    by_contra hi
    have hxA : (Fin.cons (!b) y : Cube (d + 1)) ∈ A := mem_child.mp hy
    have h0 : flip 0 (Fin.cons (!b) y : Cube (d + 1)) ∉ A := by
      rw [flip_zero_cons, Bool.not_not, ← mem_child, hz]; simp
    have hi' : flip i.succ (Fin.cons (!b) y : Cube (d + 1)) ∉ A := by
      rw [flip_succ_cons, ← mem_child]; exact hi
    exact Fin.succ_ne_zero i (hA.even_unique hc hcy hxA hi' h0)
  by_cases hX : ∃ y ∈ child A (!b), childCol c (!b) y = false
  · right
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hc' : IsProper (childCol c (!b)) := hc.child _
    have hfull := closed_nbhd_full (m := d') (by omega) hc'
      (X := evenPart (childCol c (!b)) (child A (!b)))
      (Y := oddPart (childCol c (!b)) (child A (!b)))
      (fun x hx => (mem_filter.mp hx).2) (fun x hx => (mem_filter.mp hx).2)
      (by obtain ⟨y, hy, hcy⟩ := hX; exact ⟨y, mem_filter.mpr ⟨hy, hcy⟩⟩)
      (by
        intro x hx i
        have hx' := mem_filter.mp hx
        exact mem_filter.mpr ⟨fact2 x hx'.1 hx'.2 i, by rw [hc', hx'.2]; rfl⟩)
      (by omega)
    constructor
    · intro x hcx hx0
      rw [mem_iff_tail, hx0]
      have := hfull (Fin.tail x) (by rw [← hx0]; exact (col_eq_tail c x).symm.trans hcx)
      exact (mem_filter.mp this).1
    · intro x _ hx0 hxA; exact hx0 (fact1 x hxA)
  · left
    push Not at hX
    intro x hx
    have h0 := fact1 x hx
    have hy : Fin.tail x ∈ child A (!b) := by rw [← h0]; exact mem_iff_tail.mp hx
    have := hX _ hy
    rw [col_eq_tail c x, h0]
    cases h : childCol c (!b) (Fin.tail x) <;> simp_all

/-- The complement with interchanged parity names (l. 72–73). -/
lemma posMatching_compl {d : ℕ} {c : Cube d → Bool} {A : Finset (Cube d)} (hA : PosMatching c A) :
    PosMatching (fun x => !c x) (univ \ A) := by
  have key : ∀ x y, PosEdge (fun x => !c x) (univ \ A) x y ↔ PosEdge c A y x := by
    intro x y
    simp only [PosEdge, mem_sdiff, mem_univ, true_and, not_not, Bool.not_eq_eq_eq_not,
      Bool.not_false, Bool.not_true]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1.symm, h4, h5, h2, h3⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1.symm, h4, h5, h2, h3⟩
  constructor
  · intro x y y' h1 h2; exact hA.2 y y' x ((key _ _).mp h1) ((key _ _).mp h2)
  · intro x x' y h1 h2; exact hA.1 y x x' ((key _ _).mp h1) ((key _ _).mp h2)

lemma imbalance_compl {d : ℕ} {c : Cube d → Bool} (hc : IsProper c) (hd : 1 ≤ d)
    {A : Finset (Cube d)} {h : ℕ} (hh : (oddPart c A).card = (evenPart c A).card + h) :
    (oddPart (fun x => !c x) (univ \ A)).card =
      (evenPart (fun x => !c x) (univ \ A)).card + h := by
  have e1 : oddPart (fun x => !c x) (univ \ A) = (univ.filter fun x => c x = false) \ evenPart c A := by
    ext x; cases hcx : c x <;> simp [oddPart, evenPart, hcx]
  have e2 : evenPart (fun x => !c x) (univ \ A) = (univ.filter fun x => c x = true) \ oddPart c A := by
    ext x; cases hcx : c x <;> simp [oddPart, evenPart, hcx]
  rw [e1, e2, card_sdiff_of_subset (by intro x hx; simp [evenPart] at hx ⊢; exact hx.2),
    card_sdiff_of_subset (by intro x hx; simp [oddPart] at hx ⊢; exact hx.2)]
  have := card_colour_eq hc hd false
  simp only [Bool.not_false] at this
  have h1 := card_le_card (show oddPart c A ⊆ univ.filter fun x => c x = true by
    intro x hx; simp [oddPart] at hx ⊢; exact hx.2)
  have h2 := card_le_card (show evenPart c A ⊆ univ.filter fun x => c x = false by
    intro x hx; simp [evenPart] at hx ⊢; exact hx.2)
  omega

/-- Zero child that is the whole facet (l. 72–73), by complementation. -/
lemma zero_full (hd : 2 ≤ d) (hc : IsProper c) (hA : PosMatching c A) (b : Bool) {h : ℕ}
    (hz : child A b = univ) (hh : (oddPart c A).card = (evenPart c A).card + h)
    (hhd : h + 2 ≤ d) : (∀ x, x ∉ A → c x = false) ∨ P3 c A 0 b := by
  have hz' : child (univ \ A) b = ∅ := by
    ext y; simp only [mem_child, mem_sdiff, mem_univ, true_and, notMem_empty, iff_false,
      not_not]
    rw [← mem_child, hz]; exact mem_univ _
  rcases zero_empty hd hc.not (posMatching_compl hA) b hz' (imbalance_compl hc (by omega) hh)
    hhd with h1 | h3
  · left; intro x hx
    have := h1 x (by simpa using hx)
    simpa using this
  · right
    constructor
    · intro x hcx hx0
      by_contra hxA
      have := h3.2 x (by simpa using hcx) (by rw [hx0]; cases b <;> simp)
      exact this (by simpa using hxA)
    · intro x hcx hx0 hxA
      have hx0' : x 0 = !b := by cases hx : x 0 <;> cases b <;> simp_all
      have := h3.1 x (by simpa using hcx) hx0'
      simp at this; exact this hxA

/-- All zero-imbalance children (l. 49–73). -/
lemma zero_child (hd : 2 ≤ d) (hc : IsProper c) (hA : PosMatching c A) (b : Bool) {h : ℕ}
    (hh : (oddPart c A).card = (evenPart c A).card + h) (hhd : h + 2 ≤ d)
    (hz : (evenPart (childCol c b) (child A b)).card = (oddPart (childCol c b) (child A b)).card) :
    (∀ x ∈ A, c x = true) ∨ (∀ x, x ∉ A → c x = false) ∨ ∃ j β, P3 c A j β := by
  rcases lemma1_rigid hd (hc.child b) (hA.toChild b) hz with h0 | h0 | ⟨j, β, h0⟩
  · rcases zero_empty hd hc hA b h0 hh hhd with h1 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨0, _, h3⟩)
  · rcases zero_full hd hc hA b h0 hh hhd with h2 | h3
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨0, _, h3⟩)
  · exact Or.inr (Or.inr ⟨j.succ, β, zero_half hc hA b j β h0⟩)

end Zero

/-! ## Both child imbalances positive -/

section Both

variable {d : ℕ} {c : Cube (d + 1) → Bool} {A : Finset (Cube (d + 1))}

lemma lift_P1 (h0 : ∀ y ∈ child A false, childCol c false y = true)
    (h1 : ∀ y ∈ child A true, childCol c true y = true) : ∀ x ∈ A, c x = true := by
  intro x hx
  rw [col_eq_tail c]
  have := mem_iff_tail.mp hx
  cases hx0 : x 0 <;> rw [hx0] at this
  · exact h0 _ this
  · exact h1 _ this

lemma lift_P2 (h0 : ∀ y, y ∉ child A false → childCol c false y = false)
    (h1 : ∀ y, y ∉ child A true → childCol c true y = false) : ∀ x, x ∉ A → c x = false := by
  intro x hx
  rw [col_eq_tail c]
  have : Fin.tail x ∉ child A (x 0) := fun h => hx (mem_iff_tail.mpr h)
  cases hx0 : x 0 <;> rw [hx0] at this
  · exact h0 _ this
  · exact h1 _ this

lemma mix12 (b : Bool) (h1 : ∀ y ∈ child A b, childCol c b y = true)
    (h2 : ∀ y, y ∉ child A (!b) → childCol c (!b) y = false) : P3 c A 0 (!b) := by
  constructor
  · intro x hcx hx0
    by_contra hxA
    have : Fin.tail x ∉ child A (!b) := by rw [← hx0]; exact fun h => hxA (mem_iff_tail.mpr h)
    have := h2 _ this
    rw [← hx0, ← col_eq_tail c] at this
    rw [hcx] at this; exact Bool.noConfusion this
  · intro x hcx hx0 hxA
    have hb : x 0 = b := by cases hx : x 0 <;> cases b <;> simp_all
    have := h1 _ (by rw [← hb]; exact mem_iff_tail.mp hxA)
    rw [← hb, ← col_eq_tail c, hcx] at this; exact Bool.noConfusion this

lemma lift_P3 {j : Fin d} {β : Bool} (h0 : P3 (childCol c false) (child A false) j β)
    (h1 : P3 (childCol c true) (child A true) j β) : P3 c A j.succ β := by
  have get : ∀ x : Cube (d + 1), P3 (childCol c (x 0)) (child A (x 0)) j β := by
    intro x; cases x 0
    · exact h0
    · exact h1
  constructor
  · intro x hcx hxj
    rw [mem_iff_tail]
    exact (get x).1 _ (by rw [← col_eq_tail c]; exact hcx) hxj
  · intro x hcx hxj hxA
    exact (get x).2 _ (by rw [← col_eq_tail c]; exact hcx) hxj (mem_iff_tail.mp hxA)

/-- Unspoiled reference edges of a form-3 child. -/
def refR (c : Cube (d + 1) → Bool) (A : Finset (Cube (d + 1))) (b : Bool) (j : Fin d) (β : Bool) :
    Finset (Cube d) :=
  univ.filter fun y => childCol c b y = false ∧ y j = β ∧ y ∈ child A b ∧ flip j y ∉ child A b

/-- Forced vertices across the split (l. 50–53, 79–82). -/
lemma refR_forced (hc : IsProper c) (hA : PosMatching c A) (b : Bool) (j : Fin d) (β : Bool)
    {y : Cube d} (hy : y ∈ refR c A b j β) :
    y ∈ child A (!b) ∧ flip j y ∉ child A (!b) := by
  simp only [refR, mem_filter, mem_univ, true_and, mem_child] at hy
  obtain ⟨hcy, -, hyA, hfy⟩ := hy
  set x : Cube (d + 1) := Fin.cons b y
  have hcx : c x = false := hcy
  have hxj : flip j.succ x ∉ A := by rw [flip_succ_cons]; exact hfy
  constructor
  · rw [mem_child]
    by_contra h0
    have : flip 0 x ∉ A := by rw [flip_zero_cons]; exact h0
    exact Fin.succ_ne_zero j (hA.even_unique hc hcx hyA hxj this)
  · rw [mem_child]
    intro h0
    set z : Cube (d + 1) := Fin.cons b (flip j y)
    have hcz : c z = true := by
      have : z = flip j.succ x := by rw [flip_succ_cons]
      rw [this, hc, hcx]; rfl
    have hzj : flip j.succ z ∈ A := by rw [flip_succ_cons, flip_flip]; exact hyA
    have hz0 : flip 0 z ∈ A := by rw [flip_zero_cons]; exact h0
    exact Fin.succ_ne_zero j (hA.odd_unique hc hcz hfy hzj hz0)

lemma refR_lower (hc : IsProper c) (hd : 2 ≤ d) (b : Bool) {j : Fin d} {β : Bool} {hb : ℕ}
    (h3 : Form3 (childCol c b) (child A b) hb j β) :
    2 ^ d ≤ 4 * ((refR c A b j β).card + hb) := by
  classical
  have hcount := card_half_colour (hc.child b) j β false hd
  set Ev := univ.filter fun y : Cube d => y j = β ∧ childCol c b y = false
  have hsub : Ev ⊆ refR c A b j β ∪ (changesIn (childCol c b) (child A b) j β ∪
      (changesOut (childCol c b) (child A b) j β).image (flip j)) := by
    intro y hy
    simp only [Ev, mem_filter, mem_univ, true_and] at hy
    by_cases hyA : y ∈ child A b
    · by_cases hfy : flip j y ∈ child A b
      · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨flip j y, ?_, flip_flip j y⟩))
        simp only [changesOut, mem_filter, mem_univ, true_and]
        refine ⟨by rw [hc.child b, hy.2]; rfl, by rw [flip_apply_self, hy.1]; cases β <;> simp, hfy⟩
      · exact mem_union_left _ (by
          simp only [refR, mem_filter, mem_univ, true_and]; exact ⟨hy.2, hy.1, hyA, hfy⟩)
    · exact mem_union_right _ (mem_union_left _ (by
        simp only [changesIn, mem_filter, mem_univ, true_and]; exact ⟨hy.2, hy.1, hyA⟩))
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
  have h3c := h3.2.2
  omega

/-- The other child's form spends at least `|R|` of its changes (l. 79–83, and the
replacement for the rung count of l. 85–97). -/
lemma refR_upper (hc : IsProper c) (hA : PosMatching c A) (b : Bool) {j : Fin d} {β : Bool}
    {h' : ℕ}
    (hother : Form1 (childCol c (!b)) (child A (!b)) h' ∨ Form2 (childCol c (!b)) (child A (!b)) h' ∨
      ∃ j' β', (j', β') ≠ (j, β) ∧ Form3 (childCol c (!b)) (child A (!b)) h' j' β') :
    (refR c A b j β).card ≤ h' := by
  classical
  have hcol : ∀ y, childCol c (!b) y = !childCol c b y := childCol_not hc b
  have hR : ∀ y ∈ refR c A b j β, childCol c b y = false ∧ y j = β :=
    fun y hy => by simp only [refR, mem_filter, mem_univ, true_and] at hy; exact ⟨hy.1, hy.2.1⟩
  rcases hother with ⟨-, hcard⟩ | ⟨-, hcard⟩ | ⟨j', β', hne, h3⟩
  · rw [← hcard]; exact card_le_card fun y hy => (refR_forced hc hA b j β hy).1
  · rw [← hcard, ← card_image_of_injective _ (flip_injective j)]
    apply card_le_card
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    simpa using (refR_forced hc hA b j β hy).2
  · rw [← h3.2.2]
    have hsub : refR c A b j β ⊆ changesOut (childCol c (!b)) (child A (!b)) j' β' ∪
        (changesIn (childCol c (!b)) (child A (!b)) j' β').image (flip j) := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := refR_forced hc hA b j β hy
      obtain ⟨hcy, hyj⟩ := hR y hy
      by_cases hj' : y j' = β'
      · have hjj : j' ≠ j := by
          rintro rfl; exact hne (by rw [← hj', hyj])
        refine mem_union_right _ (mem_image.mpr ⟨flip j y, ?_, flip_flip j y⟩)
        simp only [changesIn, mem_filter, mem_univ, true_and]
        refine ⟨by rw [hcol, hc.child b, hcy]; rfl, by rw [flip_apply_ne hjj]; exact hj', hy2⟩
      · refine mem_union_left _ ?_
        simp only [changesOut, mem_filter, mem_univ, true_and]
        exact ⟨by rw [hcol, hcy]; rfl, hj', hy1⟩
    calc (refR c A b j β).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left card_image_le _
      _ = _ := Nat.add_comm _ _

lemma four_mul_lt_two_pow {m : ℕ} (hm : 2 ≤ m) : 4 * (m - 2) < 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have := @Nat.lt_two_pow_self k
  rw [pow_add]; simp; omega

/-- The counting contradiction when one child has form 3 and the other has a
different form (l. 78–98). -/
lemma forced_count_contra (hc : IsProper c) (hA : PosMatching c A) (hd : 2 ≤ d) (b : Bool)
    {j : Fin d} {β : Bool} {hb h' : ℕ} (h3 : Form3 (childCol c b) (child A b) hb j β)
    (hother : Form1 (childCol c (!b)) (child A (!b)) h' ∨ Form2 (childCol c (!b)) (child A (!b)) h' ∨
      ∃ j' β', (j', β') ≠ (j, β) ∧ Form3 (childCol c (!b)) (child A (!b)) h' j' β')
    (hsum : hb + h' + 2 ≤ d) : False := by
  have h1 := refR_lower hc hd b h3
  have h2 := refR_upper hc hA b hother
  have h4 := four_mul_lt_two_pow hd
  omega

end Both

/-! ## Lemma 2 -/

/-- **Lemma 2 (small-imbalance classification)**, `signed-cell-preliminaries.md`
l. 35–42: if the positive edges form a matching and `0 ≤ h ≤ d - 3`
(`h = |T| - |S|`), then `A` has form 1, 2 or 3. -/
theorem lemma2 : ∀ (h d : ℕ) (c : Cube d → Bool) (A : Finset (Cube d)), IsProper c →
    PosMatching c A → (oddPart c A).card = (evenPart c A).card + h → h + 3 ≤ d →
    Form1 c A h ∨ Form2 c A h ∨ ∃ j β, Form3 c A h j β := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro d c A hc hA hh hhd
  have finish : ((∀ x ∈ A, c x = true) ∨ (∀ x, x ∉ A → c x = false) ∨ ∃ j β, P3 c A j β) →
      Form1 c A h ∨ Form2 c A h ∨ ∃ j β, Form3 c A h j β := by
    rintro (h1 | h2 | ⟨j, β, h3⟩)
    · exact Or.inl (form1_of h1 hh)
    · exact Or.inr (Or.inl (form2_of hc (by omega) h2 hh))
    · exact Or.inr (Or.inr ⟨j, β, form3_of hc (by omega) h3 hh⟩)
  apply finish
  by_cases h0 : h = 0
  · subst h0
    rcases lemma1_rigid (by omega) hc hA (by omega) with hA0 | hA0 | ⟨j, β, hA0⟩
    · left; intro x hx; rw [hA0] at hx; simp at hx
    · right; left; intro x hx; rw [hA0] at hx; simp at hx
    · right; right; refine ⟨j, β, ?_, ?_⟩
      · intro x _ hx; rw [hA0]; simp [half, hx]
      · intro x _ hx hxA; rw [hA0] at hxA; simp [half] at hxA; exact hx hxA
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hd' : 2 ≤ d' := by omega
  -- child imbalances
  have hS := evenPart_split (c := c) (A := A)
  have hT := oddPart_split (c := c) (A := A)
  have hle : ∀ b, (evenPart (childCol c b) (child A b)).card ≤
      (oddPart (childCol c b) (child A b)).card :=
    fun b => lemma1_card_le hd' (hc.child b) (hA.toChild b)
  obtain ⟨h0', hh0⟩ := Nat.exists_eq_add_of_le (hle false)
  obtain ⟨h1', hh1⟩ := Nat.exists_eq_add_of_le (hle true)
  have hsum : h0' + h1' = h := by omega
  by_cases hz0 : h0' = 0
  · exact zero_child hd' hc hA false hh (by omega) (by omega)
  by_cases hz1 : h1' = 0
  · exact zero_child hd' hc hA true hh (by omega) (by omega)
  -- both positive: induction on the children
  have F0 := ih h0' (by omega) d' _ _ (hc.child false) (hA.toChild false) hh0 (by omega)
  have F1 := ih h1' (by omega) d' _ _ (hc.child true) (hA.toChild true) hh1 (by omega)
  rcases F0 with F0 | F0 | ⟨j0, β0, F0⟩ <;> rcases F1 with F1 | F1 | ⟨j1, β1, F1⟩
  · exact Or.inl (lift_P1 F0.1 F1.1)
  · exact Or.inr (Or.inr ⟨0, true, mix12 false F0.1 F1.1⟩)
  · exact (forced_count_contra hc hA hd' true F1 (Or.inl F0) (by omega)).elim
  · exact Or.inr (Or.inr ⟨0, false, mix12 true F1.1 F0.1⟩)
  · exact Or.inr (Or.inl (lift_P2 F0.1 F1.1))
  · exact (forced_count_contra hc hA hd' true F1 (Or.inr (Or.inl F0)) (by omega)).elim
  · exact (forced_count_contra hc hA hd' false F0 (Or.inl F1) (by omega)).elim
  · exact (forced_count_contra hc hA hd' false F0 (Or.inr (Or.inl F1)) (by omega)).elim
  · by_cases hsame : (j1, β1) = (j0, β0)
    · simp only [Prod.mk.injEq] at hsame
      obtain ⟨rfl, rfl⟩ := hsame
      exact Or.inr (Or.inr ⟨j1.succ, β1, lift_P3 ⟨F0.1, F0.2.1⟩ ⟨F1.1, F1.2.1⟩⟩)
    · exact (forced_count_contra hc hA hd' false F0
        (Or.inr (Or.inr ⟨j1, β1, hsame, F1⟩)) (by omega)).elim

end X1362
