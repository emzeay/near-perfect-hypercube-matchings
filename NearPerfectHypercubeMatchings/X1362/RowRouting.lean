import X1362.RowCells
import X1362.Suppression

/-!
# Lemma 6 (realizing both base matchings by rungs): definitions and the
dangerous half-layers

`signed-row-routing.md` l. 48–79.  Hosts are `Q_d □ Q_m`; row `r` is
`{r} × Q_m`.  A label `a` of a row meets the half-layer `(j, e)` (the rungs
along `j` whose end with `j`-th bit `false` has parity `e`) when its own
`j`-rung belongs to it.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- The `j`-rung of `a` lies in the half-layer `(j, e)`. -/
def Meets (a : Cube m) (j : Fin m) (e : Bool) : Prop := (a j = false ↔ (IsEven a ↔ e = true))

instance (a : Cube m) (j : Fin m) (e : Bool) : Decidable (Meets a j e) := by
  unfold Meets; infer_instance

/-- Edges of the half-layer `(j, e)` of row `r` that are absent from `P`,
indexed by their end with `j`-th bit `false`. -/
noncomputable def missCount (P : SimpleGraph (Cube d × Cube m)) (r : Cube d) (j : Fin m)
    (e : Bool) : ℕ := by
  classical exact (univ.filter fun v : Cube m =>
    v j = false ∧ (IsEven v ↔ e = true) ∧ ¬ P.Adj (r, v) (r, flip j v)).card

/-- The half-layer `(j, e)` of row `r` survives intact in the live set `L`. -/
def RowIntact (L : Finset (Cube d × Cube m)) (r : Cube d) (j : Fin m) (e : Bool) : Prop :=
  ∀ v : Cube m, v j = false → (IsEven v ↔ e = true) → (r, v) ∈ L ∧ (r, flip j v) ∈ L

/-- A half-layer is **dangerous** (l. 61–62) if it survives intact and misses
at most `D` edges of `P`. -/
def Dangerous (L : Finset (Cube d × Cube m)) (P : SimpleGraph (Cube d × Cube m)) (D : ℕ)
    (r : Cube d) (j : Fin m) (e : Bool) : Prop :=
  RowIntact L r j e ∧ missCount P r j e ≤ D

lemma meets_flip_self {a : Cube m} {j : Fin m} {e : Bool} : Meets (flip j a) j e ↔ Meets a j e := by
  unfold Meets
  rw [flip_apply_self, isEven_flip]
  cases a j <;> cases e <;> by_cases h : IsEven a <;> simp [h]

lemma meets_flip_other {a : Cube m} {i j : Fin m} (hij : i ≠ j) {f : Bool} :
    Meets (flip i a) j f ↔ ¬ Meets a j f := by
  unfold Meets
  rw [flip_apply_ne (Ne.symm hij), isEven_flip]
  cases a j <;> cases f <;> by_cases h : IsEven a <;> simp [h]

/-- The labels of a row meeting two half-layers on distinct axes: `2^{m-2}`. -/
lemma card_meets_two (hm : 3 ≤ m) {i j : Fin m} (hij : i ≠ j) (e f : Bool) :
    4 * (univ.filter fun a : Cube m => Meets a i e ∧ Meets a j f).card = 2 ^ m := by
  classical
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun a : Cube m => Meets a i e ∧ Meets a j f) (fun a => oddCol a = false)
  simp only [filter_filter] at hsplit
  have h1 : (univ.filter fun a : Cube m => (Meets a i e ∧ Meets a j f) ∧ oddCol a = false) =
      univ.filter fun a => a i = !e ∧ a j = !f ∧ oddCol a = false := by
    ext a; simp only [mem_filter, mem_univ, true_and, oddCol_eq_false]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      unfold Meets at h1 h2
      refine ⟨?_, ?_, h3⟩
      · cases ha : a i <;> cases e <;> simp_all
      · cases ha : a j <;> cases f <;> simp_all
    · rintro ⟨h1, h2, h3⟩
      unfold Meets
      refine ⟨⟨?_, ?_⟩, h3⟩
      · rw [h1]; cases e <;> simp [h3]
      · rw [h2]; cases f <;> simp [h3]
  have h2 : (univ.filter fun a : Cube m => (Meets a i e ∧ Meets a j f) ∧ ¬ oddCol a = false) =
      univ.filter fun a => a i = e ∧ a j = f ∧ oddCol a = true := by
    ext a; simp only [mem_filter, mem_univ, true_and, oddCol_eq_false, oddCol_eq_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      unfold Meets at h1 h2
      refine ⟨?_, ?_, h3⟩
      · cases ha : a i <;> cases e <;> simp_all
      · cases ha : a j <;> cases f <;> simp_all
    · rintro ⟨h1, h2, h3⟩
      unfold Meets
      refine ⟨⟨?_, ?_⟩, h3⟩
      · rw [h1]; cases e <;> simp [h3]
      · rw [h2]; cases f <;> simp [h3]
  rw [h1, h2] at hsplit
  have q1 := card_quarter_colour (isProper_oddCol (d := m)) hij (!e) (!f) false hm
  have q2 := card_quarter_colour (isProper_oddCol (d := m)) hij e f true hm
  have : (2 : ℕ) ^ m = 8 * 2 ^ (m - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  omega

/-- A half-layer of `Q_m` has `2^{m-2}` edges. -/
lemma card_halfLayer (hm : 2 ≤ m) (j : Fin m) (e : Bool) :
    4 * (univ.filter fun v : Cube m => v j = false ∧ (IsEven v ↔ e = true)).card = 2 ^ m := by
  classical
  have := card_half_colour (isProper_oddCol (d := m)) j false (!e) hm
  convert this using 3
  ext v; simp only [mem_filter, mem_univ, true_and, oddCol]
  cases e <;> by_cases h : IsEven v <;> simp [h]

/-- **At most one dangerous axis per row** (l. 74–79): two dangerous
half-layers of a row lie on a common axis, provided `4D < 2^{m-1}`. -/
theorem dangerous_axis (hm : 3 ≤ m) {L : Finset (Cube d × Cube m)}
    {P : SimpleGraph (Cube d × Cube m)} (hP : IsMatchingGraph P) {D : ℕ}
    (hD : 4 * D < 2 ^ (m - 1)) {r : Cube d} {i j : Fin m} {e f : Bool}
    (hi : Dangerous L P D r i e) (hj : Dangerous L P D r j f) : i = j := by
  classical
  by_contra hij
  set S := univ.filter fun a : Cube m => Meets a i e ∧ Meets a j f
  have hS : 4 * S.card = 2 ^ m := card_meets_two hm hij e f
  set A := S.filter fun a => P.Adj (r, a) (r, flip i a)
  set B := S.filter fun a => P.Adj (r, a) (r, flip j a)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h1 := (mem_filter.mp ha).2; have h2 := (mem_filter.mp hb).2
    have := hP _ _ _ h1 h2
    exact hij (flip_eq_flip_iff.mp (Prod.ext_iff.mp this).2)
  have hABS : A ∪ B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  -- each dangerous half-layer contributes `2^{m-2} - D` labels to its set
  have lower : ∀ (i j : Fin m) (e f : Bool), i ≠ j → Dangerous L P D r i e →
      2 ^ m ≤ 4 * ((univ.filter fun a : Cube m => Meets a i e ∧ Meets a j f).filter
        fun a => P.Adj (r, a) (r, flip i a)).card + 4 * D := by
    intro i j e f hij hdang
    set Full := univ.filter fun v : Cube m => v j = false ∧ (IsEven v ↔ e = true)
    set H := univ.filter fun v : Cube m => v i = false ∧ (IsEven v ↔ e = true)
    set Fill := H.filter fun v => P.Adj (r, v) (r, flip i v)
    have hH : 4 * H.card = 2 ^ m := card_halfLayer (by omega : 2 ≤ m) i e
    have hmiss : H.card ≤ Fill.card + D := by
      have hsplit : Fill.card + (H.filter fun v => ¬ P.Adj (r, v) (r, flip i v)).card = H.card :=
        card_filter_add_card_filter_not _
      have : (H.filter fun v => ¬ P.Adj (r, v) (r, flip i v)).card = missCount P r i e := by
        simp only [missCount, H, filter_filter, and_assoc]
      have := hdang.2
      omega
    let g : Cube m → Cube m := fun v => if Meets v j f then v else flip i v
    have hmaps : ∀ v ∈ Fill, g v ∈ (univ.filter fun a : Cube m => Meets a i e ∧ Meets a j f).filter
        fun a => P.Adj (r, a) (r, flip i a) := by
      intro v hv
      obtain ⟨hvH, hvP⟩ := mem_filter.mp hv
      obtain ⟨hvi, hve⟩ := (mem_filter.mp hvH).2
      have hmi : Meets v i e := by unfold Meets; simp [hvi, hve]
      simp only [g]
      split_ifs with hm'
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmi, hm'⟩, hvP⟩
      · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, meets_flip_self.mpr hmi,
          (meets_flip_other hij).mpr hm'⟩, ?_⟩
        rw [flip_flip]; exact hvP.symm
    have hinj : Set.InjOn g Fill := by
      intro v hv w hw hvw
      have hvi := ((mem_filter.mp (mem_filter.mp hv).1).2).1
      have hwi := ((mem_filter.mp (mem_filter.mp hw).1).2).1
      simp only [g] at hvw
      split_ifs at hvw with h1 h2 h2
      · exact hvw
      · have := congrFun hvw i; rw [flip_apply_self, hvi, hwi] at this; simp at this
      · have := congrFun hvw i; rw [flip_apply_self, hvi, hwi] at this; simp at this
      · exact flip_injective i hvw
    have := card_le_card_of_injOn g hmaps hinj
    omega
  have h1 : 2 ^ m ≤ 4 * A.card + 4 * D := lower i j e f hij hi
  have hS' : (univ.filter fun a : Cube m => Meets a j f ∧ Meets a i e) = S := by
    ext a; simp [S, and_comm]
  have h2 : 2 ^ m ≤ 4 * B.card + 4 * D := by
    have := lower j i f e (Ne.symm hij) hj; rwa [hS'] at this
  have h3 := card_le_card hABS
  rw [card_union_of_disjoint hAB] at h3
  have : (2 : ℕ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

/-! ## Sequential selection (l. 102–108) -/

section Selection

variable {τ Λ X : Type*} [DecidableEq τ] [DecidableEq Λ] [Nonempty Λ] [Fintype X] [DecidableEq X]

/-- **Sequential selection.**  Requests `t ∈ T` choose labels from candidate sets
`Cand t`; a label `a` for `t` occupies the vertices `ends t a`, and each vertex
is occupied by at most one candidate label of each request.  If every
candidate set is larger than `|Prot| + 2(|T| - 1)`, the labels can be chosen
so that no occupied vertex is protected and no two occupied vertices of
different requests are joined by `P` (a matching). -/
lemma sequential_select (P : SimpleGraph X) (hP : ∀ x y z, P.Adj x y → P.Adj x z → y = z)
    (Prot : Finset X) (Cand : τ → Finset Λ) (ends : τ → Λ → Finset X)
    (hone : ∀ t z, ((Cand t).filter fun a => z ∈ ends t a).card ≤ 1)
    (hends : ∀ t a, (ends t a).card ≤ 2) :
    ∀ T : Finset τ, (∀ t ∈ T, Prot.card + 2 * (T.card - 1) < (Cand t).card) →
      ∃ ℓ : τ → Λ, ∀ t ∈ T, ℓ t ∈ Cand t ∧ (∀ z ∈ ends t (ℓ t), z ∉ Prot) ∧
        ∀ t' ∈ T, t' ≠ t → ∀ z ∈ ends t (ℓ t), ∀ z' ∈ ends t' (ℓ t'), ¬ P.Adj z z' := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => Classical.arbitrary Λ, by simp⟩
  | @insert t₀ T ht₀ ih =>
    intro hK
    rw [card_insert_of_notMem ht₀] at hK
    obtain ⟨ℓ, hℓ⟩ := ih (fun t ht => by have := hK t (mem_insert_of_mem ht); omega)
    -- vertices forbidden for `t₀`
    set Occ := T.biUnion fun t => ends t (ℓ t)
    set Mates := Occ.biUnion fun z => univ.filter fun w => P.Adj w z
    have hMates : Mates.card ≤ 2 * T.card := by
      refine card_biUnion_le.trans ?_
      calc ∑ z ∈ Occ, (univ.filter fun w => P.Adj w z).card ≤ ∑ _z ∈ Occ, 1 :=
            sum_le_sum fun z _ => by
              rw [card_le_one]; intro w₁ h₁ w₂ h₂
              exact hP z w₁ w₂ (mem_filter.mp h₁).2.symm (mem_filter.mp h₂).2.symm
        _ = Occ.card := by simp
        _ ≤ ∑ t ∈ T, (ends t (ℓ t)).card := card_biUnion_le
        _ ≤ ∑ _t ∈ T, 2 := sum_le_sum fun t _ => hends t _
        _ = 2 * T.card := by rw [sum_const, smul_eq_mul, mul_comm]
    set Bad := (Prot ∪ Mates).biUnion fun z => (Cand t₀).filter fun a => z ∈ ends t₀ a
    have hBad : Bad.card ≤ Prot.card + 2 * T.card := by
      refine card_biUnion_le.trans ?_
      calc ∑ z ∈ Prot ∪ Mates, ((Cand t₀).filter fun a => z ∈ ends t₀ a).card
          ≤ ∑ _z ∈ Prot ∪ Mates, 1 := sum_le_sum fun z _ => hone t₀ z
        _ = (Prot ∪ Mates).card := by simp
        _ ≤ Prot.card + Mates.card := card_union_le _ _
        _ ≤ _ := by omega
    obtain ⟨a, haC, haB⟩ : ∃ a ∈ Cand t₀, a ∉ Bad := by
      by_contra h; push Not at h
      have := card_le_card (show Cand t₀ ⊆ Bad from h)
      have := hK t₀ (mem_insert_self _ _)
      omega
    have hfree : ∀ z ∈ ends t₀ a, z ∉ Prot ∧ z ∉ Mates := by
      intro z hz
      constructor
      · intro hzP; exact haB (mem_biUnion.mpr ⟨z, mem_union_left _ hzP, mem_filter.mpr ⟨haC, hz⟩⟩)
      · intro hzM; exact haB (mem_biUnion.mpr ⟨z, mem_union_right _ hzM, mem_filter.mpr ⟨haC, hz⟩⟩)
    refine ⟨Function.update ℓ t₀ a, ?_⟩
    have hupd : ∀ t ∈ T, Function.update ℓ t₀ a t = ℓ t := fun t ht =>
      Function.update_of_ne (by rintro rfl; exact ht₀ ht) _ _
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · rw [Function.update_self]
      refine ⟨haC, fun z hz => (hfree z hz).1, ?_⟩
      intro t' ht' hne z hz z' hz' hadj
      have ht'T : t' ∈ T := (mem_insert.mp ht').resolve_left hne
      rw [hupd t' ht'T] at hz'
      exact (hfree z hz).2 (mem_biUnion.mpr ⟨z', mem_biUnion.mpr ⟨t', ht'T, hz'⟩,
        mem_filter.mpr ⟨mem_univ _, hadj⟩⟩)
    · rw [hupd t ht]
      obtain ⟨h1, h2, h3⟩ := hℓ t ht
      refine ⟨h1, h2, ?_⟩
      intro t' ht' hne z hz z' hz' hadj
      by_cases ht't₀ : t' = t₀
      · rw [ht't₀, Function.update_self] at hz'
        exact (hfree z' hz').2 (mem_biUnion.mpr ⟨z, mem_biUnion.mpr ⟨t, ht, hz⟩,
          mem_filter.mpr ⟨mem_univ _, hadj.symm⟩⟩)
      · have ht'T : t' ∈ T := (mem_insert.mp ht').resolve_left ht't₀
        rw [hupd t' ht'T] at hz'
        exact h3 t' ht'T hne z hz z' hz' hadj

end Selection

end X1362
