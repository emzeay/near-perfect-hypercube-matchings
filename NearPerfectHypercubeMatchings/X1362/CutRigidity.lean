import X1362.CubeTools

/-!
# Lemma 1 (one-sided cut rigidity)

`signed-cell-preliminaries.md` l. 8–33.  Write `E, O` for the even and odd
vertices of `Q_d` (here: the classes `c = false`, `c = true` of a proper
colouring).  For `A = S ∪ T`, `S ⊆ E`, `T ⊆ O`, positive edges go from `S`
to `O \ T`, negative edges from `E \ S` to `T`.
-/

namespace X1362

open SimpleGraph Finset

variable {d : ℕ}

/-- `S = A ∩ E`. -/
def evenPart (c : Cube d → Bool) (A : Finset (Cube d)) : Finset (Cube d) :=
  A.filter fun x => c x = false

/-- `T = A ∩ O`. -/
def oddPart (c : Cube d → Bool) (A : Finset (Cube d)) : Finset (Cube d) :=
  A.filter fun x => c x = true

/-- A positive edge `xy`: `x ∈ S` and `y ∈ O \ T`, adjacent in `Q_d`. -/
def PosEdge (c : Cube d → Bool) (A : Finset (Cube d)) (x y : Cube d) : Prop :=
  (cubeGraph d).Adj x y ∧ c x = false ∧ x ∈ A ∧ c y = true ∧ y ∉ A

/-- The positive edges form a matching: no vertex meets two of them.  Every
positive edge has its even end first, so this is the matching condition. -/
def PosMatching (c : Cube d → Bool) (A : Finset (Cube d)) : Prop :=
  (∀ x y y', PosEdge c A x y → PosEdge c A x y' → y = y') ∧
  (∀ x x' y, PosEdge c A x y → PosEdge c A x' y → x = x')

/-- A coordinate half `{x | x j = β}`. -/
def half (j : Fin d) (β : Bool) : Finset (Cube d) := univ.filter fun x => x j = β

section

variable {c : Cube d → Bool} {A : Finset (Cube d)}

lemma posEdge_flip (hc : IsProper c) {x : Cube d} {i : Fin d} :
    PosEdge c A x (flip i x) ↔ c x = false ∧ x ∈ A ∧ flip i x ∉ A := by
  constructor
  · rintro ⟨-, h1, h2, -, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩; exact ⟨adj_flip i x, h1, h2, by rw [hc, h1]; rfl, h4⟩

lemma posEdge_flip' (hc : IsProper c) {y : Cube d} {i : Fin d} :
    PosEdge c A (flip i y) y ↔ c y = true ∧ y ∉ A ∧ flip i y ∈ A := by
  constructor
  · rintro ⟨-, h1, h2, h3, h4⟩; exact ⟨h3, h4, h2⟩
  · rintro ⟨h3, h4, h2⟩
    refine ⟨?_, by rw [hc, h3]; rfl, h2, h3, h4⟩
    have := adj_flip i (flip i y); rwa [flip_flip] at this

lemma PosMatching.even_unique (hc : IsProper c) (hA : PosMatching c A) {x : Cube d} {i j : Fin d}
    (hx : c x = false) (hxA : x ∈ A) (hi : flip i x ∉ A) (hj : flip j x ∉ A) : i = j :=
  flip_eq_flip_iff.mp (hA.1 x _ _ ((posEdge_flip hc).mpr ⟨hx, hxA, hi⟩)
    ((posEdge_flip hc).mpr ⟨hx, hxA, hj⟩))

lemma PosMatching.odd_unique (hc : IsProper c) (hA : PosMatching c A) {y : Cube d} {i j : Fin d}
    (hy : c y = true) (hyA : y ∉ A) (hi : flip i y ∈ A) (hj : flip j y ∈ A) : i = j :=
  flip_eq_flip_iff.mp (hA.2 _ _ y ((posEdge_flip' hc).mpr ⟨hy, hyA, hi⟩)
    ((posEdge_flip' hc).mpr ⟨hy, hyA, hj⟩))

/-- Positive edges, as (even end, direction). -/
def posPairs (c : Cube d → Bool) (A : Finset (Cube d)) : Finset (Cube d × Fin d) :=
  univ.filter fun p => c p.1 = false ∧ p.1 ∈ A ∧ flip p.2 p.1 ∉ A

/-- Negative edges, as (odd end, direction). -/
def negPairs (c : Cube d → Bool) (A : Finset (Cube d)) : Finset (Cube d × Fin d) :=
  univ.filter fun p => c p.1 = true ∧ p.1 ∈ A ∧ flip p.2 p.1 ∉ A

/-- The degree count `d(|S| - |T|) = |P| - |N|`. -/
lemma degree_count (hc : IsProper c) :
    (evenPart c A).card * d + (negPairs c A).card =
      (oddPart c A).card * d + (posPairs c A).card := by
  have hS := card_filter_add_card_filter_not (s := evenPart c A ×ˢ (univ : Finset (Fin d)))
    (fun p => flip p.2 p.1 ∉ A)
  have hT := card_filter_add_card_filter_not (s := oddPart c A ×ˢ (univ : Finset (Fin d)))
    (fun p => flip p.2 p.1 ∉ A)
  rw [card_product, card_univ, Fintype.card_fin] at hS hT
  have hP : (evenPart c A ×ˢ (univ : Finset (Fin d))).filter (fun p => flip p.2 p.1 ∉ A) =
      posPairs c A := by
    ext p; simp [evenPart, posPairs, and_comm, and_assoc]
  have hN : (oddPart c A ×ˢ (univ : Finset (Fin d))).filter (fun p => flip p.2 p.1 ∉ A) =
      negPairs c A := by
    ext p; simp [oddPart, negPairs, and_comm, and_assoc]
  have hI : ((evenPart c A ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ flip p.2 p.1 ∉ A).card =
      ((oddPart c A ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ flip p.2 p.1 ∉ A).card := by
    apply Finset.card_nbij' (fun p => (flip p.2 p.1, p.2)) (fun p => (flip p.2 p.1, p.2))
    · intro p hp
      simp only [coe_filter, mem_product, evenPart, oddPart, mem_filter, mem_univ, and_true,
        not_not, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨⟨hp.2, ?_⟩, by rw [flip_flip]; exact hp.1.1⟩
      rw [hc, hp.1.2]; rfl
    · intro p hp
      simp only [coe_filter, mem_product, evenPart, oddPart, mem_filter, mem_univ, and_true,
        not_not, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨⟨hp.2, ?_⟩, by rw [flip_flip]; exact hp.1.1⟩
      rw [hc, hp.1.2]; rfl
    · intro p _; simp [flip_flip]
    · intro p _; simp [flip_flip]
  rw [hP] at hS; rw [hN] at hT
  omega

/-- Translate of a positive edge in another direction (manuscript l. 18–21). -/
lemma pos_translate (hc : IsProper c) (hA : PosMatching c A) {x : Cube d} {i j : Fin d}
    (hp : (x, j) ∈ posPairs c A) (hij : i ≠ j) :
    flip i x ∈ A ∧ flip j (flip i x) ∉ A := by
  simp only [posPairs, mem_filter, mem_univ, true_and] at hp
  obtain ⟨hx, hxA, hxj⟩ := hp
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hij (hA.even_unique hc hx hxA h hxj)
  · intro h
    rw [flip_comm] at h
    -- `y = flip j x` is odd, not in `A`, with two even neighbours in `A`
    have hy : c (flip j x) = true := by rw [hc, hx]; rfl
    have h2 : flip j (flip j x) ∈ A := by rw [flip_flip]; exact hxA
    exact hij (hA.odd_unique hc hy hxj h h2)

/-- The map `P → N`, `(x, j) ↦ (x^{g j}, j)`. -/
def posMap (g : Fin d → Fin d) (p : Cube d × Fin d) : Cube d × Fin d := (flip (g p.2) p.1, p.2)

lemma posMap_mapsTo (hc : IsProper c) (hA : PosMatching c A) {g : Fin d → Fin d}
    (hg : ∀ j, g j ≠ j) {p : Cube d × Fin d} (hp : p ∈ posPairs c A) :
    posMap g p ∈ negPairs c A := by
  obtain ⟨x, j⟩ := p
  have h := pos_translate hc hA hp (hg j)
  simp only [posPairs, mem_filter, mem_univ, true_and] at hp
  simp only [posMap, negPairs, mem_filter, mem_univ, true_and]
  exact ⟨by rw [hc, hp.1]; rfl, h.1, h.2⟩

lemma posMap_injective (g : Fin d → Fin d) : Function.Injective (posMap g) := by
  rintro ⟨x, j⟩ ⟨x', j'⟩ h
  simp only [posMap, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  rw [flip_injective _ h1]

/-- A direction different from `j`, for `d ≥ 2`. -/
def otherDir (hd : 2 ≤ d) (j : Fin d) : Fin d :=
  if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

lemma otherDir_ne (hd : 2 ≤ d) (j : Fin d) : otherDir hd j ≠ j := by
  unfold otherDir
  split_ifs with h
  · intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega
  · intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega

lemma card_pos_le_neg (hd : 2 ≤ d) (hc : IsProper c) (hA : PosMatching c A) :
    (posPairs c A).card ≤ (negPairs c A).card :=
  Finset.card_le_card_of_injOn (posMap (otherDir hd))
    (fun _ hp => posMap_mapsTo hc hA (otherDir_ne hd) hp)
    (posMap_injective _).injOn

/-- **Lemma 1, first part:** `h = |T| - |S| ≥ 0`. -/
theorem lemma1_card_le (hd : 2 ≤ d) (hc : IsProper c) (hA : PosMatching c A) :
    (evenPart c A).card ≤ (oddPart c A).card := by
  have h1 := degree_count (A := A) hc
  have h2 := card_pos_le_neg hd hc hA
  by_contra h
  push Not at h
  have : (oddPart c A).card * d < (evenPart c A).card * d :=
    Nat.mul_lt_mul_of_pos_right h (by omega)
  omega

/-- At equality, every translate of a negative edge is positive (l. 26–27). -/
lemma neg_translate (hd : 2 ≤ d) (hc : IsProper c) (hA : PosMatching c A)
    (heq : (evenPart c A).card = (oddPart c A).card) {y : Cube d} {i j : Fin d}
    (hy : (y, j) ∈ negPairs c A) (hij : i ≠ j) : (flip i y, j) ∈ posPairs c A := by
  classical
  have hPN : (posPairs c A).card = (negPairs c A).card := by
    have := degree_count (A := A) hc; rw [heq] at this; omega
  let g : Fin d → Fin d := fun j' => if j' = j then i else otherDir hd j'
  have hg : ∀ j', g j' ≠ j' := by
    intro j'; simp only [g]; split_ifs with h
    · subst h; exact hij
    · exact otherDir_ne hd j'
  have hsub : (posPairs c A).image (posMap g) ⊆ negPairs c A := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact posMap_mapsTo hc hA hg hp
  have heqs : (posPairs c A).image (posMap g) = negPairs c A := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injective _ (posMap_injective g), hPN]
  rw [← heqs] at hy
  obtain ⟨⟨x, j'⟩, hp, hxy⟩ := mem_image.mp hy
  simp only [posMap, Prod.mk.injEq] at hxy
  obtain ⟨h1, rfl⟩ := hxy
  have : g j' = i := by simp [g]
  rw [this] at h1
  rw [← h1, flip_flip]
  exact hp

/-- Boundary rigidity at equality: across a boundary edge of direction `j`,
flipping any other coordinate preserves membership of both ends (l. 27–31). -/
lemma boundary_rigid (hd : 2 ≤ d) (hc : IsProper c) (hA : PosMatching c A)
    (heq : (evenPart c A).card = (oddPart c A).card) {x : Cube d} {i j : Fin d}
    (hx : x ∈ A) (hxj : flip j x ∉ A) (hij : i ≠ j) :
    flip i x ∈ A ∧ flip j (flip i x) ∉ A := by
  cases hcx : c x
  · exact pos_translate hc hA (by simp [posPairs, hcx, hx, hxj]) hij
  · have := neg_translate hd hc hA heq (y := x) (by simp [negPairs, hcx, hx, hxj]) hij
    simp only [posPairs, mem_filter, mem_univ, true_and] at this
    exact ⟨this.2.1, this.2.2⟩

/-- **Lemma 1, second part:** if `h = 0`, then `A` is empty, the whole cube,
or a coordinate half. -/
theorem lemma1_rigid (hd : 2 ≤ d) (hc : IsProper c) (hA : PosMatching c A)
    (heq : (evenPart c A).card = (oddPart c A).card) :
    A = ∅ ∨ A = univ ∨ ∃ j β, A = half j β := by
  by_cases hb : ∃ x j, x ∈ A ∧ flip j x ∉ A
  · obtain ⟨x, j, hx, hxj⟩ := hb
    right; right
    refine ⟨j, x j, ?_⟩
    have hprop := propagate (fun w => w ∈ A ∧ flip j w ∉ A) (fun i => i ≠ j)
      (fun w i hij hw => boundary_rigid hd hc hA heq hw.1 hw.2 hij) x ⟨hx, hxj⟩
    ext w
    simp only [half, mem_filter, mem_univ, true_and]
    constructor
    · intro hw
      by_contra hwj
      have hfj : (flip j w) j = x j := by
        rw [flip_apply_self]; cases hw' : w j <;> cases hx' : x j <;> simp_all
      have := (hprop (flip j w) (fun i hi => by
        rintro rfl; exact hi hfj)).2
      rw [flip_flip] at this
      exact this hw
    · intro hwj
      exact (hprop w (fun i hi => by rintro rfl; exact hi hwj)).1
  · push Not at hb
    by_cases hne : A.Nonempty
    · right; left
      obtain ⟨x, hx⟩ := hne
      have := propagate (fun w => w ∈ A) (fun _ => True) (fun w i _ hw => hb w i hw) x hx
      exact eq_univ_of_forall fun w => this w (fun _ _ => trivial)
    · left; exact not_nonempty_iff_eq_empty.mp hne

/-- **Lemma 1 (one-sided cut rigidity)**, `signed-cell-preliminaries.md`
l. 14–16, for any proper colouring of `Q_d` (in particular the physical
parity `oddCol`). -/
theorem lemma1 (hd : 2 ≤ d) (hc : IsProper c) (hA : PosMatching c A) :
    (evenPart c A).card ≤ (oddPart c A).card ∧
    ((evenPart c A).card = (oddPart c A).card → A = ∅ ∨ A = univ ∨ ∃ j β, A = half j β) :=
  ⟨lemma1_card_le hd hc hA, lemma1_rigid hd hc hA⟩

end

end X1362
