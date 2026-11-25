import X1362.Cube

/-!
# Cube tools for the signed-cell preliminaries

Flips, proper 2-colourings (parity names), splitting `Q_{d+1}` into two
facets along coordinate `0`, counting by flip involutions, and the vertex
separation bound for cubes (`signed-cell-preliminaries.md` l. 64–70: deleting
fewer than `m` vertices leaves `Q_m` connected).
-/

namespace X1362

open SimpleGraph Finset

variable {d : ℕ}

/-! ## Flips -/

@[simp] lemma flip_apply_self (i : Fin d) (x : Cube d) : flip i x i = !x i := by simp [flip]

@[simp] lemma flip_apply_ne {i j : Fin d} (h : j ≠ i) (x : Cube d) : flip i x j = x j := by
  simp [flip, h]

lemma flip_ne_self (i : Fin d) (x : Cube d) : flip i x ≠ x := by
  intro h; have := congrFun h i; simp at this

lemma flip_comm (i j : Fin d) (x : Cube d) : flip i (flip j x) = flip j (flip i x) := by
  funext k; simp only [flip]; split_ifs <;> simp_all

lemma flip_injective (i : Fin d) : Function.Injective (flip i) := fun x y h => by
  rw [← flip_flip i x, h, flip_flip]

lemma flip_eq_flip_iff {i j : Fin d} {x : Cube d} : flip i x = flip j x ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    have := congrFun h i
    rw [flip_apply_self, flip_apply_ne hij] at this
    cases hx : x i <;> simp [hx] at this
  · rintro rfl; rfl

lemma flip_apply_ne_iff {i j : Fin d} {x : Cube d} : flip i x j ≠ x j ↔ j = i := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma adj_flip (i : Fin d) (x : Cube d) : (cubeGraph d).Adj x (flip i x) :=
  cubeGraph_adj_iff_exists.mpr ⟨i, by simp, fun j hj => (flip_apply_ne hj x).symm⟩

lemma cubeGraph_adj_iff_flip {x y : Cube d} : (cubeGraph d).Adj x y ↔ ∃ i, y = flip i x := by
  constructor
  · intro h
    obtain ⟨i, hi, hj⟩ := cubeGraph_adj_iff_exists.mp h
    refine ⟨i, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; cases hx : x k <;> cases hy : y k <;> simp_all
    · rw [flip_apply_ne hk, hj k hk]
  · rintro ⟨i, rfl⟩; exact adj_flip i x

/-- Hamming distance drops by one when flipping a coordinate where `x` and `w` differ. -/
lemma hammingDist_flip_of_ne {w x : Cube d} {i : Fin d} (h : w i ≠ x i) :
    hammingDist w (flip i x) + 1 = hammingDist w x := by
  unfold hammingDist
  have : (univ.filter fun k => w k ≠ flip i x k) = (univ.filter fun k => w k ≠ x k).erase i := by
    ext k
    by_cases hk : k = i
    · subst hk; cases hw : w k <;> cases hx : x k <;> simp_all
    · simp [hk]
  rw [this, card_erase_add_one]
  simpa using h

/-- Propagation along flips: a property closed under flips in allowed
directions spreads from `x` to every `w` that differs from `x` only in allowed
directions. -/
lemma propagate (R : Cube d → Prop) (Pd : Fin d → Prop)
    (hR : ∀ x i, Pd i → R x → R (flip i x)) :
    ∀ x, R x → ∀ w, (∀ i, w i ≠ x i → Pd i) → R w := by
  intro x hx w hw
  generalize hn : hammingDist w x = n
  induction n generalizing x with
  | zero => rw [hammingDist_eq_zero] at hn; subst hn; exact hx
  | succ n ih =>
    have : w ≠ x := by rintro rfl; simp at hn
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ x i := by
      by_contra h; push Not at h; exact this (funext h)
    have h1 := hammingDist_flip_of_ne hi
    refine ih (flip i x) (hR x i (hw i hi) hx) (fun k hk => ?_) (by omega)
    by_cases hki : k = i
    · subst hki; cases hw' : w k <;> cases hx' : x k <;> simp_all
    · exact hw k (by rwa [flip_apply_ne hki] at hk)

/-! ## Proper colourings (parity names) -/

/-- A proper 2-colouring of `Q_d`; `c x = false` means "even", `true` "odd".
Children of a split keep the original parity names, which in the child
cube is either its own parity or the swapped one, so the lemmas are stated
for an arbitrary proper colouring. -/
def IsProper (c : Cube d → Bool) : Prop := ∀ i x, c (flip i x) = !c x

/-- The physical parity colouring: `true` exactly on odd labels. -/
def oddCol (x : Cube d) : Bool := decide (¬ IsEven x)

lemma isProper_oddCol : IsProper (oddCol (d := d)) := by
  intro i x
  have := isEven_flip i x
  unfold oddCol
  by_cases h : IsEven x <;> simp_all

@[simp] lemma oddCol_eq_false {x : Cube d} : oddCol x = false ↔ IsEven x := by simp [oddCol]
@[simp] lemma oddCol_eq_true {x : Cube d} : oddCol x = true ↔ ¬ IsEven x := by simp [oddCol]

lemma IsProper.not {c : Cube d → Bool} (hc : IsProper c) : IsProper (fun x => !c x) := by
  intro i x; simp [hc i x]

lemma IsProper.adj {c : Cube d → Bool} (hc : IsProper c) {x y : Cube d}
    (h : (cubeGraph d).Adj x y) : c y = !c x := by
  obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h; exact hc i x

/-! ## Counting by flips -/

lemma card_eq_of_flip (i : Fin d) {s t : Finset (Cube d)}
    (hst : ∀ x ∈ s, flip i x ∈ t) (hts : ∀ x ∈ t, flip i x ∈ s) : s.card = t.card :=
  Finset.card_nbij' (flip i) (flip i) (fun x hx => hst x hx) (fun x hx => hts x hx)
    (fun x _ => flip_flip i x) (fun x _ => flip_flip i x)

lemma card_cube (d : ℕ) : (univ : Finset (Cube d)).card = 2 ^ d := by
  simp [Finset.card_univ, Fintype.card_bool]

/-- For a proper colouring of `Q_d`, `d ≥ 1`, the two colour classes are equal. -/
lemma card_colour_eq {c : Cube d → Bool} (hc : IsProper c) (hd : 1 ≤ d) (γ : Bool) :
    (univ.filter fun x => c x = γ).card = (univ.filter fun x => c x = !γ).card :=
  card_eq_of_flip ⟨0, hd⟩ (fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [hc, hx]) (fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢; rw [hc, hx, Bool.not_not])

lemma card_colour {c : Cube d → Bool} (hc : IsProper c) (hd : 1 ≤ d) (γ : Bool) :
    2 * (univ.filter fun x => c x = γ).card = 2 ^ d := by
  have h1 := card_colour_eq hc hd γ
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Cube d)))
    (fun x => c x = γ)
  have : (univ.filter fun x => ¬ c x = γ) = univ.filter fun x => c x = !γ := by
    ext x; cases c x <;> cases γ <;> simp
  rw [this, card_cube] at h2
  omega

lemma card_half_colour_eq {c : Cube d → Bool} (hc : IsProper c) (j : Fin d) (β γ : Bool)
    (hd : 2 ≤ d) :
    (univ.filter fun x => x j = β ∧ c x = γ).card =
      (univ.filter fun x => x j = β ∧ c x = !γ).card := by
  obtain ⟨i, hij⟩ : ∃ i : Fin d, i ≠ j := by
    by_cases hj : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
  apply card_eq_of_flip i
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [flip_apply_ne (Ne.symm hij), hc, hx.2]; exact ⟨hx.1, rfl⟩
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [flip_apply_ne (Ne.symm hij), hc, hx.2, Bool.not_not]; exact ⟨hx.1, rfl⟩

/-- Each colour class of a coordinate half of `Q_d`, `d ≥ 2`, has `2^{d-2}` labels. -/
lemma card_half_colour {c : Cube d → Bool} (hc : IsProper c) (j : Fin d) (β γ : Bool)
    (hd : 2 ≤ d) : 4 * (univ.filter fun x => x j = β ∧ c x = γ).card = 2 ^ d := by
  have hhalf : (univ.filter fun x : Cube d => x j = β).card =
      (univ.filter fun x : Cube d => x j = !β).card :=
    card_eq_of_flip j (fun x hx => by simp_all) (fun x hx => by simp_all)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Cube d)))
    (fun x => x j = β)
  have : (univ.filter fun x : Cube d => ¬ x j = β) = univ.filter fun x => x j = !β := by
    ext x; cases x j <;> cases β <;> simp
  rw [this, card_cube] at hsplit
  have hcol := card_half_colour_eq hc j β γ hd
  have hsplit2 := card_filter_add_card_filter_not
    (s := (univ.filter fun x : Cube d => x j = β)) (fun x => c x = γ)
  simp only [filter_filter] at hsplit2
  have : (univ.filter fun x : Cube d => x j = β ∧ ¬ c x = γ) =
      univ.filter fun x => x j = β ∧ c x = !γ := by
    ext x; cases c x <;> cases γ <;> simp
  rw [this] at hsplit2
  omega

lemma lt_two_pow_sub {m : ℕ} : m < 2 ^ m := Nat.lt_two_pow_self

/-- Quarter counts: for `i ≠ j` and `d ≥ 3`, each colour class of a coordinate
quarter of `Q_d` has `2^{d-3}` labels. -/
lemma card_quarter_colour {c : Cube d → Bool} (hc : IsProper c) {i j : Fin d} (hij : i ≠ j)
    (β γ δ : Bool) (hd : 3 ≤ d) :
    8 * (univ.filter fun x => x i = β ∧ x j = γ ∧ c x = δ).card = 2 ^ d := by
  -- a third coordinate
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
    by_contra h
    push Not at h
    have hsub : (univ : Finset (Fin d)) ⊆ {i, j} := by
      intro k _; by_cases hk : k = i
      · simp [hk]
      · simp [h k hk]
    have := card_le_card hsub
    rw [card_univ, Fintype.card_fin] at this
    have := card_le_two (a := i) (b := j)
    omega
  -- the two colour classes of the quarter are swapped by flipping `k`
  have hcol : (univ.filter fun x => x i = β ∧ x j = γ ∧ c x = δ).card =
      (univ.filter fun x => x i = β ∧ x j = γ ∧ c x = !δ).card := by
    apply card_eq_of_flip k
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [flip_apply_ne (Ne.symm hki), flip_apply_ne (Ne.symm hkj), hc, hx.2.2]
      exact ⟨hx.1, hx.2.1, rfl⟩
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [flip_apply_ne (Ne.symm hki), flip_apply_ne (Ne.symm hkj), hc, hx.2.2, Bool.not_not]
      exact ⟨hx.1, hx.2.1, rfl⟩
  -- the quarter is half of a half
  have hq : (univ.filter fun x : Cube d => x i = β ∧ x j = γ).card =
      (univ.filter fun x : Cube d => x i = β ∧ x j = !γ).card := by
    apply card_eq_of_flip j
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [flip_apply_ne hij, flip_apply_self, hx.2]; exact ⟨hx.1, rfl⟩
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [flip_apply_ne hij, flip_apply_self, hx.2, Bool.not_not]; exact ⟨hx.1, rfl⟩
  have hhalf : (univ.filter fun x : Cube d => x i = β).card * 2 = 2 ^ d := by
    have hh : (univ.filter fun x : Cube d => x i = β).card =
        (univ.filter fun x : Cube d => x i = !β).card :=
      card_eq_of_flip i (fun x hx => by simp_all) (fun x hx => by simp_all)
    have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Cube d))) (fun x => x i = β)
    have : (univ.filter fun x : Cube d => ¬ x i = β) = univ.filter fun x => x i = !β := by
      ext x; cases x i <;> cases β <;> simp
    rw [this, card_cube] at hsplit
    omega
  have hsplit1 := card_filter_add_card_filter_not (s := univ.filter fun x : Cube d => x i = β)
    (fun x => x j = γ)
  simp only [filter_filter] at hsplit1
  have e1 : (univ.filter fun x : Cube d => x i = β ∧ ¬ x j = γ) =
      univ.filter fun x => x i = β ∧ x j = !γ := by
    ext x; cases x j <;> cases γ <;> simp
  rw [e1] at hsplit1
  have hsplit2 := card_filter_add_card_filter_not
    (s := univ.filter fun x : Cube d => x i = β ∧ x j = γ) (fun x => c x = δ)
  simp only [filter_filter, and_assoc] at hsplit2
  have e2 : (univ.filter fun x : Cube d => x i = β ∧ x j = γ ∧ ¬ c x = δ) =
      univ.filter fun x => x i = β ∧ x j = γ ∧ c x = !δ := by
    ext x; cases c x <;> cases δ <;> simp
  rw [e2] at hsplit2
  omega

/-! ## Splitting along coordinate `0` -/

/-- The facet `x 0 = b` of `Q_{d+1}`, as a copy of `Q_d`. -/
def child (A : Finset (Cube (d + 1))) (b : Bool) : Finset (Cube d) :=
  univ.filter fun y => (Fin.cons b y : Cube (d + 1)) ∈ A

@[simp] lemma mem_child {A : Finset (Cube (d + 1))} {b : Bool} {y : Cube d} :
    y ∈ child A b ↔ (Fin.cons b y : Cube (d + 1)) ∈ A := by simp [child]

lemma flip_succ_cons (i : Fin d) (b : Bool) (y : Cube d) :
    flip i.succ (Fin.cons b y : Cube (d + 1)) = Fin.cons b (flip i y) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [flip, (Fin.succ_ne_zero i).symm]
  · by_cases hk : k = i
    · subst hk; simp [flip]
    · simp [flip, hk, Fin.succ_inj]

lemma flip_zero_cons (b : Bool) (y : Cube d) :
    flip 0 (Fin.cons b y : Cube (d + 1)) = Fin.cons (!b) y := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [flip]
  · simp [flip, Fin.succ_ne_zero]

lemma cons_tail_eq (x : Cube (d + 1)) : (Fin.cons (x 0) (Fin.tail x) : Cube (d + 1)) = x :=
  Fin.cons_self_tail x

lemma cons_inj {b b' : Bool} {y y' : Cube d} :
    (Fin.cons b y : Cube (d + 1)) = Fin.cons b' y' ↔ b = b' ∧ y = y' :=
  Fin.cons_inj

lemma card_split (s : Finset (Cube (d + 1))) :
    s.card = (child s false).card + (child s true).card := by
  have key : ∀ b : Bool, (s.filter fun x => x 0 = b).card = (child s b).card := by
    intro b
    apply Finset.card_nbij' Fin.tail (Fin.cons b)
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      simp only [child, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [← hx.2, cons_tail_eq]; exact hx.1
    · intro y hy
      simp only [child, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy
      simp only [coe_filter, Set.mem_ofPred_eq]
      exact ⟨hy, rfl⟩
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      rw [← hx.2, cons_tail_eq]
    · intro y _; simp
  have h := card_filter_add_card_filter_not (s := s) (fun x => x 0 = false)
  have : (s.filter fun x => ¬ x 0 = false) = s.filter fun x => x 0 = true := by
    ext x; simp
  rw [this, key, key] at h
  omega

/-- The colouring of a facet, keeping the original parity names. -/
def childCol (c : Cube (d + 1) → Bool) (b : Bool) (y : Cube d) : Bool := c (Fin.cons b y)

lemma IsProper.child {c : Cube (d + 1) → Bool} (hc : IsProper c) (b : Bool) :
    IsProper (childCol c b) := by
  intro i y; simp only [childCol]; rw [← flip_succ_cons, hc]

lemma childCol_not {c : Cube (d + 1) → Bool} (hc : IsProper c) (b : Bool) (y : Cube d) :
    childCol c (!b) y = !childCol c b y := by
  simp only [childCol]; rw [← flip_zero_cons, hc]

lemma child_filter (A : Finset (Cube (d + 1))) (c : Cube (d + 1) → Bool) (b γ : Bool) :
    child (A.filter fun x => c x = γ) b = (child A b).filter fun y => childCol c b y = γ := by
  ext y; rw [mem_child, mem_filter, mem_filter, mem_child]; rfl

/-! ## Vertex separation in the cube -/

/-- **Cube separation** (`signed-cell-preliminaries.md` l. 64–70).  If the
vertices of `Q_m` are split into nonempty `X`, `W` and a deleted set, with
no edge between `X` and `W`, then at least `m` vertices are deleted.
Equivalently, deleting fewer than `m` vertices leaves `Q_m` connected. -/
theorem cube_separation : ∀ (m : ℕ) (X W : Finset (Cube m)), X.Nonempty → W.Nonempty →
    Disjoint X W → (∀ x ∈ X, ∀ i, flip i x ∉ W) → m ≤ (univ \ (X ∪ W)).card := by
  intro m
  induction m with
  | zero =>
    intro X W ⟨x, hx⟩ ⟨w, hw⟩ hXW _
    have : x = w := Subsingleton.elim _ _
    subst this
    exact absurd hw (Finset.disjoint_left.mp hXW hx)
  | succ m ih =>
    intro X W hX hW hXW hedge
    by_contra hlt
    push Not at hlt
    set D := univ \ (X ∪ W) with hD
    have hDsplit := card_split D
    have hchildD : ∀ b, child D b = univ \ (child X b ∪ child W b) := by
      intro b; ext y; simp [hD]
    have hchild_disj : ∀ b, Disjoint (child X b) (child W b) := by
      intro b
      rw [Finset.disjoint_left]
      intro y hx hw
      exact Finset.disjoint_left.mp hXW (mem_child.mp hx) (mem_child.mp hw)
    have hchild_edge : ∀ b, ∀ y ∈ child X b, ∀ i, flip i y ∉ child W b := by
      intro b y hy i hw
      rw [mem_child, ← flip_succ_cons] at hw
      exact hedge _ (mem_child.mp hy) _ hw
    -- rung edges
    have hrung : ∀ b y, y ∈ child X b → y ∉ child W (!b) := by
      intro b y hy hw
      rw [mem_child, ← flip_zero_cons] at hw
      exact hedge _ (mem_child.mp hy) 0 hw
    have hrung' : ∀ b y, y ∈ child W b → y ∉ child X (!b) := by
      intro b y hy hx
      have := hrung (!b) y hx
      rw [Bool.not_not] at this
      exact this hy
    -- a facet cannot contain both sides unless it has `≥ m` deletions
    have hfacet : ∀ b, (child X b).Nonempty → (child W b).Nonempty → m ≤ (child D b).card := by
      intro b h1 h2
      rw [hchildD]
      exact ih _ _ h1 h2 (hchild_disj b) (hchild_edge b)
    have hcard_cube : (univ : Finset (Cube m)).card = 2 ^ m := card_cube m
    have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
    -- membership trichotomy in a facet
    have htri : ∀ b y, y ∈ child X b ∨ y ∈ child W b ∨ y ∈ child D b := by
      intro b y
      by_cases h1 : y ∈ child X b
      · exact Or.inl h1
      by_cases h2 : y ∈ child W b
      · exact Or.inr (Or.inl h2)
      · right; right; rw [hchildD]; simp_all
    obtain ⟨x, hx⟩ := hX
    obtain ⟨w, hw⟩ := hW
    have hxb : Fin.tail x ∈ child X (x 0) := by rw [mem_child, cons_tail_eq]; exact hx
    have hwb : Fin.tail w ∈ child W (w 0) := by rw [mem_child, cons_tail_eq]; exact hw
    by_cases hbig : ∃ b, m ≤ (child D b).card
    · -- one facet has at least `m` deletions; the other has none
      obtain ⟨b, hb⟩ := hbig
      have hother : (child D (!b)).card = 0 := by
        cases b <;> simp only [Bool.not_false, Bool.not_true] at hb ⊢ <;> omega
      rw [Finset.card_eq_zero] at hother
      have hfull : ∀ y, y ∈ child X (!b) ∨ y ∈ child W (!b) := by
        intro y
        rcases htri (!b) y with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [hother] at h; simp at h
      -- the full facet is all `X` or all `W`
      have hnot_both : ¬ ((child X (!b)).Nonempty ∧ (child W (!b)).Nonempty) := by
        rintro ⟨h1, h2⟩
        have := hfacet (!b) h1 h2
        rw [hother, Finset.card_empty] at this
        have hm0 : m = 0 := by omega
        subst hm0
        obtain ⟨y1, hy1⟩ := h1
        obtain ⟨y2, hy2⟩ := h2
        have : y1 = y2 := Subsingleton.elim _ _
        subst this
        exact Finset.disjoint_left.mp (hchild_disj _) hy1 hy2
      have hy0 := hfull (Fin.tail x)
      have hy1 := hfull (Fin.tail w)
      -- `X` meets the full facet or `W` does; derive an edge
      rcases hy0 with h0 | h0
      · -- `X` is the whole full facet
        have hWe : ∀ y, y ∉ child W (!b) := by
          intro y hy; exact hnot_both ⟨⟨_, h0⟩, ⟨y, hy⟩⟩
        rcases hy1 with h1 | h1
        · -- `w` lies in facet `b` (as `W` misses facet `!b`)
          have hwb' : w 0 = b := by
            by_contra hne
            have : w 0 = !b := by cases hw0 : w 0 <;> cases b <;> simp_all
            rw [this] at hwb; exact hWe _ hwb
          rw [hwb'] at hwb
          exact hrung' b _ hwb h1
        · exact hWe _ h1
      · have hXe : ∀ y, y ∉ child X (!b) := by
          intro y hy; exact hnot_both ⟨⟨y, hy⟩, ⟨_, h0⟩⟩
        have hxb' : x 0 = b := by
          by_contra hne
          have : x 0 = !b := by cases hx0 : x 0 <;> cases b <;> simp_all
          rw [this] at hxb; exact hXe _ hxb
        rw [hxb'] at hxb
        exact hrung b _ hxb h0
    · -- both facets have fewer than `m` deletions
      push Not at hbig
      have hsep : ∀ b, ¬ ((child X b).Nonempty ∧ (child W b).Nonempty) := by
        rintro b ⟨h1, h2⟩; exact absurd (hfacet b h1 h2) (by have := hbig b; omega)
      -- `X` lives in facet `x 0`, `W` in facet `w 0`, and they differ
      have hne : w 0 = !(x 0) := by
        by_contra hne
        have : w 0 = x 0 := by cases hx0 : x 0 <;> cases hw0 : w 0 <;> simp_all
        rw [this] at hwb
        exact hsep (x 0) ⟨⟨_, hxb⟩, ⟨_, hwb⟩⟩
      rw [hne] at hwb
      -- a surviving rung
      obtain ⟨y, hy⟩ : ∃ y, y ∉ child D (x 0) ∧ y ∉ child D (!(x 0)) := by
        by_contra hall
        push Not at hall
        have hsub : (univ : Finset (Cube m)) ⊆ child D (x 0) ∪ child D (!(x 0)) := by
          intro y _
          by_cases h : y ∈ child D (x 0)
          · exact mem_union_left _ h
          · exact mem_union_right _ (hall y h)
        have := (card_le_card hsub).trans (card_union_le _ _)
        have hsum : (child D (x 0)).card + (child D (!(x 0))).card = D.card := by
          cases x 0 <;> simp [hDsplit]; omega
        omega
      -- in facet `x 0` the survivor is in `X`; in facet `!(x 0)` it is in `W`
      have hyX : y ∈ child X (x 0) := by
        rcases htri (x 0) y with h | h | h
        · exact h
        · exact absurd ⟨⟨_, hxb⟩, ⟨_, h⟩⟩ (hsep (x 0))
        · exact absurd h hy.1
      have hyW : y ∈ child W (!(x 0)) := by
        rcases htri (!(x 0)) y with h | h | h
        · exact absurd ⟨⟨_, h⟩, ⟨_, hwb⟩⟩ (hsep (!(x 0)))
        · exact h
        · exact absurd h hy.2
      exact hrung _ _ hyX hyW

end X1362
