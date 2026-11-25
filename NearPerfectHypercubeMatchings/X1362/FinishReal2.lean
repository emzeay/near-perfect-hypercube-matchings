import X1362.FinishReal1

/-!
# Directed finish: consequences of a conflict-free choice

Given tags `f` for all requests with no conflicts:
* distinct requests have distinct, unpaired endpoints, more than `ρ` apart
  in each row (`noconf_*`);
* the labels a request contributes to a row (`tagsAt`) are disjoint across
  requests;
* the moment contributions of crossings and repairs.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ} {U : Finset (Cube d)} {c : ReqCntG (SurvRow U) m} {mk : Cube d → Option (Fin m)}
  {Rep : ℕ}

lemma noconf_ne {P : SimpleGraph (Cube d × Cube m)} {ρ : ℕ} {f : FRq U c mk Rep → Cube m}
    (hf : ∀ r r', r ≠ r' → ¬ conflict P ρ fends (r, f r) (r', f r')) {r r' : FRq U c mk Rep}
    (h : r ≠ r') {p p' : Cube d × Cube m} (hp : p ∈ fends r (f r)) (hp' : p' ∈ fends r' (f r')) :
    p ≠ p' ∧ ¬ P.Adj p p' ∧ (p.1 = p'.1 → ρ < hammingDist p.2 p'.2) := by
  refine ⟨fun e => hf r r' h ⟨p, hp, p', hp', Or.inl ⟨by rw [e], by rw [e]; simp⟩⟩,
    fun e => hf r r' h ⟨p, hp, p', hp', Or.inr e⟩, fun e => ?_⟩
  by_contra hle; push Not at hle
  exact hf r r' h ⟨p, hp, p', hp', Or.inl ⟨e, hle⟩⟩

open Classical in
/-- The labels of a request in a row. -/
noncomputable def tagsAt (f : FRq U c mk Rep → Cube m) (r : FRq U c mk Rep) (x : Cube d) :
    Finset (Cube m) :=
  univ.filter fun w => (x, w) ∈ fends r (f r)

lemma tagsAt_disj {P : SimpleGraph (Cube d × Cube m)} {ρ : ℕ} {f : FRq U c mk Rep → Cube m}
    (hf : ∀ r r', r ≠ r' → ¬ conflict P ρ fends (r, f r) (r', f r')) (x : Cube d)
    {r r' : FRq U c mk Rep} (h : r ≠ r') : Disjoint (tagsAt f r x) (tagsAt f r' x) := by
  classical
  rw [Finset.disjoint_left]
  intro w h1 h2
  unfold tagsAt at h1 h2
  exact (noconf_ne hf h (mem_filter.mp h1).2 (mem_filter.mp h2).2).1 rfl

lemma tagsAt_inl (f : FRq U c mk Rep → Cube m) (r : CrIdx U c) (x : Cube d) :
    tagsAt f (Sum.inl r) x = if r.1.1.1 = x ∨ r.1.2.1.1 = x then {f (Sum.inl r)} else ∅ := by
  classical
  unfold tagsAt fends
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
  split_ifs with h
  · simp only [mem_singleton]
    constructor
    · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> rfl
    · rintro rfl; rcases h with h | h
      · exact Or.inl ⟨h.symm, rfl⟩
      · exact Or.inr ⟨h.symm, rfl⟩
  · simp only [notMem_empty, iff_false, not_or]
    push Not at h
    exact ⟨fun h' => h.1 h'.1.symm, fun h' => h.2 h'.1.symm⟩

lemma tagsAt_inr (f : FRq U c mk Rep → Cube m) (q : RpIdx U m mk Rep) (x : Cube d) :
    tagsAt f (Sum.inr q) x = if q.1.1.1 = x then {f (Sum.inr q), flip q.1.2.1 (f (Sum.inr q))} else ∅ := by
  classical
  unfold tagsAt fends
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
  split_ifs with h
  · simp only [mem_insert, mem_singleton]
    constructor
    · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨h.symm, rfl⟩
      · exact Or.inr ⟨h.symm, rfl⟩
  · simp only [notMem_empty, iff_false, not_or]
    exact ⟨fun h' => h h'.1.symm, fun h' => h h'.1.symm⟩

/-- The moment of a repair rung. -/
lemma repair_moment (x : Cube d) {w : Cube m} {i : Fin m} (hw : w i = false) (k : Option (Fin m)) :
    moment x w k + moment x (flip i w) k = if k = some i then 2 * (psgn x * psgn w) else 0 := by
  cases k with
  | none => simp [moment, psgn_flip]
  | some j =>
    simp only [moment, psgn_flip, Option.some.injEq]
    by_cases h : j = i
    · subst h; rw [if_pos rfl, flip_apply_self, hw]; simp [zsgn]; ring
    · rw [if_neg h, flip_apply_ne h]; ring

lemma psgn_of_phase {i : Fin m} {e : Bool} {w : Cube m} (hw : w i = false) (h : inPhase i e w) :
    psgn w = if e then 1 else -1 := by
  unfold inPhase at h
  rw [outEven_of_false hw] at h
  cases e
  · have : ¬ IsEven w := by simpa using h
    rcases psgn_cases w with h' | h'
    · exact absurd ((psgn_eq_one_iff w).mp h') this
    · simpa using h'
  · have : IsEven w := by simpa using h
    simpa using (psgn_eq_one_iff w).mpr this

end X1362
