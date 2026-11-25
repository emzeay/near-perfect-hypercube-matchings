import X1362.RepairCut

/-!
# The baseline of the diffuse repair

`repair-and-row-closure.md` l. 133–140 (`X1362-proof.md` l. 3310–3314).
Pair the thickening coordinates `(a k, b k)`. In every square spanned by a
pair, use either both edges in direction `a k` or both in direction `b k`,
whichever avoids the pairing `P` (a matching cannot use edges from both
options). Every label gets one baseline edge per pair.
-/

namespace X1362

open Finset SimpleGraph

variable {N h : ℕ}

/-- The square representative: both bits of the pair cleared. -/
def sqRep (a b : Fin N) (x : Cube N) : Cube N := fun i => if i = a ∨ i = b then false else x i

lemma sqRep_flip_a {a b : Fin N} (x : Cube N) : sqRep a b (flip a x) = sqRep a b x := by
  funext i; unfold sqRep; split_ifs with h
  · rfl
  · rw [flip_apply_ne (fun e => h (Or.inl e))]

lemma sqRep_flip_b {a b : Fin N} (x : Cube N) : sqRep a b (flip b x) = sqRep a b x := by
  funext i; unfold sqRep; split_ifs with h
  · rfl
  · rw [flip_apply_ne (fun e => h (Or.inr e))]

/-- A matching cannot use edges of both parallel classes of a square. -/
lemma square_option {P : SimpleGraph (Cube N)} (hP : IsMatchingGraph P) {a b : Fin N} (hab : a ≠ b)
    (r : Cube N) :
    (∀ x, sqRep a b x = r → ¬ P.Adj x (flip a x)) ∨ (∀ x, sqRep a b x = r → ¬ P.Adj x (flip b x)) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨x, hx, hxa⟩, ⟨y, hy, hyb⟩⟩ := hc
  -- `x, flip a x, y, flip b y` lie in one square; a matching edge in direction `a` and one in
  -- direction `b` share a vertex
  have hsq : ∀ z, sqRep a b z = r → z = r ∨ z = flip a r ∨ z = flip b r ∨ z = flip a (flip b r) := by
    intro z hz
    have hza : ∀ i, i ≠ a → i ≠ b → z i = r i := by
      intro i h1 h2; rw [← hz]; unfold sqRep; rw [if_neg (by tauto)]
    have hra : r a = false := by rw [← hz]; simp [sqRep]
    have hrb : r b = false := by rw [← hz]; simp [sqRep]
    cases hzA : z a <;> cases hzB : z b
    · left; funext i
      by_cases h1 : i = a
      · subst h1; rw [hzA, hra]
      · by_cases h2 : i = b
        · subst h2; rw [hzB, hrb]
        · exact hza i h1 h2
    · right; right; left; funext i
      by_cases h1 : i = a
      · subst h1; rw [hzA, flip_apply_ne hab, hra]
      · by_cases h2 : i = b
        · subst h2; rw [hzB, flip_apply_self, hrb]; rfl
        · rw [flip_apply_ne h2]; exact hza i h1 h2
    · right; left; funext i
      by_cases h1 : i = a
      · subst h1; rw [hzA, flip_apply_self, hra]; rfl
      · by_cases h2 : i = b
        · subst h2; rw [hzB, flip_apply_ne (Ne.symm hab), hrb]
        · rw [flip_apply_ne h1]; exact hza i h1 h2
    · right; right; right; funext i
      by_cases h1 : i = a
      · subst h1; rw [hzA, flip_apply_self, flip_apply_ne hab, hra]; rfl
      · by_cases h2 : i = b
        · subst h2; rw [hzB, flip_apply_ne (Ne.symm hab), flip_apply_self, hrb]; rfl
        · rw [flip_apply_ne h1, flip_apply_ne h2]; exact hza i h1 h2
  have hfa : ∀ z, flip a (flip a z) = z := flip_flip a
  have hfb : ∀ z, flip b (flip b z) = z := flip_flip b
  have hcomm : flip a (flip b r) = flip b (flip a r) := by
    funext i; by_cases h1 : i = a
    · subst h1; rw [flip_apply_self, flip_apply_ne hab, flip_apply_ne hab, flip_apply_self]
    · by_cases h2 : i = b
      · subst h2; rw [flip_apply_ne (Ne.symm hab), flip_apply_self, flip_apply_self,
          flip_apply_ne (Ne.symm hab)]
      · rw [flip_apply_ne h1, flip_apply_ne h2, flip_apply_ne h2, flip_apply_ne h1]
  have hva : ∀ v, (v = x ∨ v = flip a x) → P.Adj v (flip a v) := by
    rintro v (rfl | rfl)
    · exact hxa
    · rw [hfa]; exact hxa.symm
  have hvb : ∀ v, (v = y ∨ v = flip b y) → P.Adj v (flip b v) := by
    rintro v (rfl | rfl)
    · exact hyb
    · rw [hfb]; exact hyb.symm
  have hfin : ∀ v, (v = x ∨ v = flip a x) → (v = y ∨ v = flip b y) → False := by
    intro v h1 h2
    have := hP _ _ _ (hva v h1) (hvb v h2)
    exact hab (flip_inj_index this)
  have hcomm' : flip b (flip a r) = flip a (flip b r) := hcomm.symm
  rcases hsq x hx with h1 | h1 | h1 | h1 <;> rcases hsq y hy with h2 | h2 | h2 | h2 <;>
    rw [h1] at hfin <;> rw [h2] at hfin
  · exact hfin r (Or.inl rfl) (Or.inl rfl)
  · exact hfin (flip a r) (Or.inr rfl) (Or.inl rfl)
  · exact hfin r (Or.inl rfl) (Or.inr (hfb r).symm)
  · exact hfin (flip a r) (Or.inr rfl) (Or.inr (by rw [hcomm, hfb]))
  · exact hfin r (Or.inr (hfa r).symm) (Or.inl rfl)
  · exact hfin (flip a r) (Or.inl rfl) (Or.inl rfl)
  · exact hfin r (Or.inr (hfa r).symm) (Or.inr (hfb r).symm)
  · exact hfin (flip a r) (Or.inl rfl) (Or.inr (by rw [hcomm, hfb]))
  · exact hfin (flip b r) (Or.inl rfl) (Or.inr rfl)
  · exact hfin (flip a (flip b r)) (Or.inr rfl) (Or.inr hcomm)
  · exact hfin (flip b r) (Or.inl rfl) (Or.inl rfl)
  · exact hfin (flip a (flip b r)) (Or.inr rfl) (Or.inl rfl)
  · exact hfin (flip b r) (Or.inr (hfa _).symm) (Or.inr rfl)
  · exact hfin (flip a (flip b r)) (Or.inl rfl) (Or.inr hcomm)
  · exact hfin (flip b r) (Or.inr (hfa _).symm) (Or.inl rfl)
  · exact hfin (flip a (flip b r)) (Or.inl rfl) (Or.inl rfl)

lemma sqRep_flip_of {a b d : Fin N} (hd : d = a ∨ d = b) (x : Cube N) :
    sqRep a b (flip d x) = sqRep a b x := by
  rcases hd with rfl | rfl
  · exact sqRep_flip_a x
  · exact sqRep_flip_b x

/-- Thickening pairs: `2h` distinct coordinates. -/
structure ThickPairs (N h : ℕ) where
  a : Fin h → Fin N
  b : Fin h → Fin N
  hab : ∀ k, a k ≠ b k
  ha : Function.Injective a
  hb : Function.Injective b
  hdisj : ∀ k l, a k ≠ b l

open Classical in
/-- The chosen direction in each square. -/
noncomputable def sqDir (tp : ThickPairs N h) (P : SimpleGraph (Cube N)) (k : Fin h) (r : Cube N) :
    Fin N :=
  if ∀ x, sqRep (tp.a k) (tp.b k) x = r → ¬ P.Adj x (flip (tp.a k) x) then tp.a k else tp.b k

lemma sqDir_mem (tp : ThickPairs N h) (P : SimpleGraph (Cube N)) (k : Fin h) (r : Cube N) :
    sqDir tp P k r = tp.a k ∨ sqDir tp P k r = tp.b k := by
  unfold sqDir; split_ifs <;> simp

lemma sqDir_free (tp : ThickPairs N h) {P : SimpleGraph (Cube N)} (hP : IsMatchingGraph P) (k : Fin h)
    (x : Cube N) : ¬ P.Adj x (flip (sqDir tp P k (sqRep (tp.a k) (tp.b k) x)) x) := by
  unfold sqDir
  split_ifs with h1
  · exact h1 x rfl
  · rcases square_option hP (tp.hab k) (sqRep (tp.a k) (tp.b k) x) with h2 | h2
    · exact absurd h2 h1
    · exact h2 x rfl

/-- The direction used at `x` for the pair `k`. -/
noncomputable def bdir (tp : ThickPairs N h) (P : SimpleGraph (Cube N)) (k : Fin h) (x : Cube N) : Fin N :=
  sqDir tp P k (sqRep (tp.a k) (tp.b k) x)

lemma bdir_flip (tp : ThickPairs N h) (P : SimpleGraph (Cube N)) (k : Fin h) (x : Cube N) :
    bdir tp P k (flip (bdir tp P k x) x) = bdir tp P k x := by
  unfold bdir; rw [sqRep_flip_of (sqDir_mem tp P k _)]

lemma bdir_inj (tp : ThickPairs N h) (P : SimpleGraph (Cube N)) (x : Cube N) :
    Function.Injective fun k => bdir tp P k x := by
  intro k l hkl
  simp only at hkl
  rcases sqDir_mem tp P k (sqRep (tp.a k) (tp.b k) x) with h1 | h1 <;>
    rcases sqDir_mem tp P l (sqRep (tp.a l) (tp.b l) x) with h2 | h2 <;>
    simp only [bdir] at hkl <;> rw [h1, h2] at hkl
  · exact tp.ha hkl
  · exact absurd hkl (tp.hdisj k l)
  · exact absurd hkl.symm (tp.hdisj l k)
  · exact tp.hb hkl

/-- **The baseline graph.** -/
def baseG (tp : ThickPairs N h) (P : SimpleGraph (Cube N)) : SimpleGraph (Cube N) where
  Adj x y := ∃ k, y = flip (bdir tp P k x) x
  symm := ⟨fun x y ⟨k, hk⟩ => ⟨k, by rw [hk, bdir_flip, flip_flip]⟩⟩
  loopless := ⟨fun x ⟨k, hk⟩ => flip_ne _ x hk.symm⟩

lemma baseG_le (tp : ThickPairs N h) (P : SimpleGraph (Cube N)) : baseG tp P ≤ cubeGraph N := by
  rintro x y ⟨k, rfl⟩; exact cubeGraph_adj_iff_flip.mpr ⟨_, rfl⟩

lemma baseG_free (tp : ThickPairs N h) {P : SimpleGraph (Cube N)} (hP : IsMatchingGraph P) {x y : Cube N}
    (hxy : (baseG tp P).Adj x y) : ¬ P.Adj x y := by
  obtain ⟨k, rfl⟩ := hxy; exact sqDir_free tp hP k x

lemma baseG_dir (tp : ThickPairs N h) (P : SimpleGraph (Cube N)) {x y : Cube N}
    (hxy : (baseG tp P).Adj x y) : ∃ k, y = flip (tp.a k) x ∨ y = flip (tp.b k) x := by
  obtain ⟨k, rfl⟩ := hxy
  rcases sqDir_mem tp P k (sqRep (tp.a k) (tp.b k) x) with h1 | h1
  · exact ⟨k, Or.inl (by unfold bdir; rw [h1])⟩
  · exact ⟨k, Or.inr (by unfold bdir; rw [h1])⟩

open Classical in
lemma card_baseG (tp : ThickPairs N h) (P : SimpleGraph (Cube N)) (x : Cube N) :
    (univ.filter fun y => (baseG tp P).Adj x y).card = h := by
  have : (univ.filter fun y => (baseG tp P).Adj x y) =
      (univ : Finset (Fin h)).image fun k => flip (bdir tp P k x) x := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  rw [this, card_image_of_injective]
  · simp
  · intro k l hkl
    exact bdir_inj tp P x (flip_inj_index hkl)

end X1362
