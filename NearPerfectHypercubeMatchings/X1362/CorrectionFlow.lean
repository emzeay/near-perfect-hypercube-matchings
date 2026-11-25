import X1362.RequestCount

/-!
# Correction flows

`guarded-pure-deletions.md` l. 66–85. A balanced integer demand `b` on the
rows is routed by a flow oracle (Lemma 9). The flow is split into unit simple
paths (`flow_paths`). Each path requests packets forward at the tag `T₁ s` and
backward at `T₂ s`, where `s` is its source. Its moment effect is
`δ s = unitMom (T₁ s) - unitMom (T₂ s)` at the source and `-δ s` at its end.
A row meets at most `4K` requests.
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- A flow oracle: every balanced demand bounded by `B` is routed along `G`
with out- and in-loads at most `K B`. -/
def FlowOracle (G : SimpleGraph (Cube d)) (K : ℕ → ℕ) : Prop :=
  ∀ (B : ℕ) (b : Cube d → ℤ), ∑ x, b x = 0 → (∀ x, |b x| ≤ B) →
    ∃ g : Cube d → Cube d → ℕ, (∀ x y, 0 < g x y → G.Adj x y) ∧
      (∀ x, ((∑ y, g x y : ℕ) : ℤ) - (∑ y, g y x : ℕ) = b x) ∧
      (∀ x, ∑ y, g x y ≤ K B ∧ ∑ y, g y x ≤ K B)

/-- The moment effect of one unit path from `s`. -/
def unitEff (T₁ T₂ : Cube d → Cube m) (s : Cube d) (k : Option (Fin m)) : ℤ :=
  unitMom (T₁ s) k - unitMom (T₂ s) k

section Lists

variable {α : Type*} [DecidableEq α] [Inhabited α]

lemma headI_of_head? {p : List α} {x : α} (h : p.head? = some x) : p.headI = x := by
  cases p with
  | nil => simp at h
  | cons a t => simp at h; simp [h]

lemma list_sum_ite_head (L : List (List α)) (f : α → ℤ) (x : α) :
    (L.map fun p => if p.head? = some x then f p.headI else 0).sum =
      (L.countP fun p => decide (p.head? = some x)) * f x := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : p.head? = some x
    · rw [if_pos h, headI_of_head? h]; simp [h]; ring
    · rw [if_neg h]; simp [h]

lemma list_sum_ite_zero (L : List (List α)) (P : List α → Prop) [DecidablePred P] (f : List α → ℤ)
    (h : ∀ p ∈ L, P p → f p = 0) : (L.map fun p => if P p then f p else 0).sum = 0 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    split_ifs with hp
    · rw [h p (List.mem_cons_self) hp]; simp
    · simp

lemma list_sum_ite_const (L : List (List α)) (P : List α → Prop) [DecidablePred P] (c : ℤ) :
    (L.map fun p => if P p then c else 0).sum = (L.countP fun p => decide (P p)) * c := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : P p <;> simp [h] <;> ring

end Lists

lemma list_sum_map_sub' {β : Type*} (L : List β) (f g : β → ℤ) :
    (L.map fun p => f p - g p).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma reqCnt_list_sum_apply {β : Type*} (L : List β) (F : β → ReqCnt d m) (x y : Cube d)
    (t : Cube m) : (L.map F).sum x y t = (L.map fun p => F p x y t).sum := by
  induction L with
  | nil => simp
  | cons p L ih => rw [List.map_cons, List.sum_cons, Pi.add_apply, Pi.add_apply, Pi.add_apply, ih]; simp

lemma list_sum_finset_sum {β γ : Type*} [Fintype γ] (L : List β) (f : β → γ → ℕ) :
    (L.map fun p => ∑ y, f p y).sum = ∑ y, (L.map fun p => f p y).sum := by
  induction L with
  | nil => simp
  | cons p L ih => rw [List.map_cons, List.sum_cons, ih, ← sum_add_distrib]; simp

/-- **Correction flows.** -/
theorem correction_flow {G : SimpleGraph (Cube d)} {K : ℕ → ℕ} (hO : FlowOracle G K) (B : ℕ)
    (b : Cube d → ℤ) (hb0 : ∑ x, b x = 0) (hB : ∀ x, |b x| ≤ B) (T₁ T₂ : Cube d → Cube m) :
    ∃ c : ReqCnt d m,
      (∀ x y t, 0 < c x y t → G.Adj x y ∧ ∃ s, 0 < b s ∧ (t = T₁ s ∨ t = T₂ s)) ∧
      (∀ x, load c x ≤ 4 * K B) ∧
      ∃ paths : List (List (Cube d)), (∀ p ∈ paths, ∃ s, p.head? = some s ∧ 0 < b s) ∧
        (∀ x, (paths.countP fun p => decide (p.getLast? = some x)) = (-b x).toNat) ∧
        ∀ x k, netMom c x k = ((b x).toNat : ℤ) * unitEff T₁ T₂ x k -
          (paths.map fun p => if p.getLast? = some x then unitEff T₁ T₂ p.headI k else 0).sum := by
  classical
  obtain ⟨g, hgG, hgdiv, hgK⟩ := hO B b hb0 hB
  have hfd : ∀ x, fdiv g x = b x := fun x => by unfold fdiv; push_cast at hgdiv ⊢; exact hgdiv x
  obtain ⟨paths, hP1, hP2, hP3, hP4⟩ := flow_paths g
  set c : ReqCnt d m := (paths.map fun p => pathCnt p (T₁ p.headI) (T₂ p.headI)).sum with hc
  have hpne : ∀ p ∈ paths, p ≠ [] := fun p hp h => by have := (hP1 p hp).2.2; rw [h] at this; simp at this
  -- heads are sources
  have hhead : ∀ p ∈ paths, ∃ s, p.head? = some s ∧ 0 < b s := by
    intro p hp
    refine ⟨p.head (hpne p hp), List.head?_eq_some_head _, ?_⟩
    have h1 := hP3 (p.head (hpne p hp))
    have h2 : 0 < paths.countP fun q => decide (q.head? = some (p.head (hpne p hp))) :=
      List.countP_pos_iff.mpr ⟨p, hp, by simp [List.head?_eq_some_head (hpne p hp)]⟩
    rw [h1, hfd] at h2; omega
  refine ⟨c, ?_, ?_, paths, hhead, fun x => by rw [hP4, hfd], ?_⟩
  · -- arcs and tags
    intro x y t hpos
    rw [hc, reqCnt_list_sum_apply] at hpos
    obtain ⟨p, hp, hpp⟩ : ∃ p ∈ paths, 0 < pathCnt p (T₁ p.headI) (T₂ p.headI) x y t := by
      by_contra hno
      push Not at hno
      have : (paths.map fun p => pathCnt p (T₁ p.headI) (T₂ p.headI) x y t).sum = 0 :=
        List.sum_eq_zero fun n hn => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn; exact Nat.le_zero.mp (hno p hp)
      omega
    obtain ⟨s, hs, hbs⟩ := hhead p hp
    have hsI : p.headI = s := headI_of_head? hs
    unfold pathCnt at hpp
    have hch := (hP1 p hp).1
    by_cases h1 : t = T₁ p.headI
    · by_cases h2 : t = T₂ p.headI
      · rw [if_pos h1, if_pos h2] at hpp
        rcases Nat.eq_zero_or_pos (arcsOf p x y) with h0 | h0
        · rw [h0, zero_add] at hpp
          exact ⟨(hgG _ _ (pos_of_arcsOf hch hpp)).symm, s, hbs, Or.inl (hsI ▸ h1)⟩
        · exact ⟨hgG _ _ (pos_of_arcsOf hch h0), s, hbs, Or.inl (hsI ▸ h1)⟩
      · rw [if_pos h1, if_neg h2, add_zero] at hpp
        exact ⟨hgG _ _ (pos_of_arcsOf hch hpp), s, hbs, Or.inl (hsI ▸ h1)⟩
    · rw [if_neg h1, zero_add] at hpp
      by_cases h2 : t = T₂ p.headI
      · rw [if_pos h2] at hpp
        exact ⟨(hgG _ _ (pos_of_arcsOf hch hpp)).symm, s, hbs, Or.inr (hsI ▸ h2)⟩
      · rw [if_neg h2] at hpp; omega
  · -- load
    intro x
    rw [hc, load_list_sum, List.map_map]
    simp only [Function.comp_def]
    have e : (paths.map fun p => load (pathCnt p (T₁ p.headI) (T₂ p.headI)) x) =
        paths.map fun p => 2 * (∑ y, arcsOf p x y + ∑ y, arcsOf p y x) :=
      List.map_congr_left fun p _ => load_pathCnt p _ _ x
    rw [e]
    have hle : (paths.map fun p => 2 * (∑ y, arcsOf p x y + ∑ y, arcsOf p y x)).sum =
        2 * (∑ y, (paths.map fun p => arcsOf p x y).sum + ∑ y, (paths.map fun p => arcsOf p y x).sum) := by
      rw [← list_sum_finset_sum, ← list_sum_finset_sum, ← List.sum_map_add, ← List.sum_map_mul_left]
    rw [hle]
    have h1 : ∑ y, (paths.map fun p => arcsOf p x y).sum ≤ ∑ y, g x y := sum_le_sum fun y _ => hP2 x y
    have h2 : ∑ y, (paths.map fun p => arcsOf p y x).sum ≤ ∑ y, g y x := sum_le_sum fun y _ => hP2 y x
    have := hgK x
    omega
  · -- moments
    intro x k
    rw [hc, netMom_list_sum, List.map_map]
    simp only [Function.comp_def]
    have e : (paths.map fun p => netMom (pathCnt p (T₁ p.headI) (T₂ p.headI)) x k) =
        paths.map fun p => (if p.head? = some x then unitEff T₁ T₂ p.headI k else 0) -
          (if p.getLast? = some x then unitEff T₁ T₂ p.headI k else 0) := by
      apply List.map_congr_left
      intro p hp
      rw [netMom_pathCnt p (hpne p hp)]
      have hh : p.head? = some (p.head (hpne p hp)) := List.head?_eq_some_head _
      have hl : p.getLast? = some (p.getLast (hpne p hp)) := List.getLast?_eq_some_getLast _
      unfold unitEff
      by_cases h1 : p.head (hpne p hp) = x <;> by_cases h2 : p.getLast (hpne p hp) = x <;>
        simp [h1, h2, hh, hl]
    rw [e, list_sum_map_sub']
    erw [list_sum_ite_head paths (fun s => unitEff T₁ T₂ s k) x, hP3, hfd]

/-- At a row that is not a receiver, only its own units count. -/
lemma correction_eff_of_nonneg {b : Cube d → ℤ} {T₁ T₂ : Cube d → Cube m} {paths : List (List (Cube d))}
    {x : Cube d} (hcnt : (paths.countP fun p => decide (p.getLast? = some x)) = (-b x).toNat)
    (hx : 0 ≤ b x) (k : Option (Fin m)) :
    (paths.map fun p => if p.getLast? = some x then unitEff T₁ T₂ p.headI k else 0).sum = 0 := by
  classical
  apply list_sum_ite_zero
  intro p hp hl
  exfalso
  have : 0 < paths.countP fun p => decide (p.getLast? = some x) :=
    List.countP_pos_iff.mpr ⟨p, hp, by simp [hl]⟩
  rw [hcnt] at this; omega

/-- If no source moves the component `k`, receivers see nothing in it. -/
lemma correction_eff_of_src {b : Cube d → ℤ} {T₁ T₂ : Cube d → Cube m} {paths : List (List (Cube d))}
    (hsrc : ∀ p ∈ paths, ∃ s, p.head? = some s ∧ 0 < b s) {k : Option (Fin m)}
    (hk : ∀ s, 0 < b s → unitEff T₁ T₂ s k = 0) (x : Cube d) :
    (paths.map fun p => if p.getLast? = some x then unitEff T₁ T₂ p.headI k else 0).sum = 0 := by
  classical
  apply list_sum_ite_zero
  intro p hp _
  obtain ⟨s, hs, hbs⟩ := hsrc p hp
  rw [headI_of_head? hs]; exact hk s hbs

/-- With a constant unit effect, a correction flow moves `b x` units. -/
lemma correction_eff_const {b : Cube d → ℤ} {T₁ T₂ : Cube d → Cube m} {paths : List (List (Cube d))}
    {x : Cube d} (hcnt : (paths.countP fun p => decide (p.getLast? = some x)) = (-b x).toNat)
    {k : Option (Fin m)} {e : ℤ} (hk : ∀ s, unitEff T₁ T₂ s k = e) :
    (paths.map fun p => if p.getLast? = some x then unitEff T₁ T₂ p.headI k else 0).sum =
      ((-b x).toNat : ℤ) * e := by
  classical
  simp_rw [hk]
  rw [list_sum_ite_const, hcnt]

end X1362
