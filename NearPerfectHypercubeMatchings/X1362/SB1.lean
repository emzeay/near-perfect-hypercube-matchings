import X1362.GR4
import X1362.L12Test

/-!
# From a rooted bipartite support to the sampler forest

A rooted forest on `A ⊕ B` whose edges are exactly the support of a weight
`w' : A → B → ℝ` (as produced by `grid_round`) becomes an `RForest`; the
weight of the parent edge (`ewt`) makes every vertex degree in the forest
equal to the row or column sum of `w'` (**`deg_inl`**, **`deg_inr`**).
-/

namespace X1362

open Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The weight of the edge between two vertices of `A ⊕ B`. -/
def pairW (w : A → B → ℝ) : A ⊕ B → A ⊕ B → ℝ
  | Sum.inl a, Sum.inr b => w a b
  | Sum.inr b, Sum.inl a => w a b
  | _, _ => 0

/-- The forest. -/
def rfOf (par : A ⊕ B → Option (A ⊕ B)) (dep : A ⊕ B → ℕ) (hdep : ∀ v u, par v = some u → dep u < dep v)
    (H : Finset (A ⊕ B)) : RForest (A ⊕ B) := ⟨par, dep, hdep, H⟩

/-- The parent-edge weight. -/
def ewt (w : A → B → ℝ) (par : A ⊕ B → Option (A ⊕ B)) (v : A ⊕ B) : ℝ :=
  match par v with
  | some u => pairW w v u
  | none => 0

section

variable (w : A → B → ℝ) (hw : ∀ a b, 0 ≤ w a b) (par : A ⊕ B → Option (A ⊕ B)) (dep : A ⊕ B → ℕ)
  (hpar : ∀ v u, par v = some u → dep u < dep v ∧ GR.SuppAdj w u v)
  (hroot : ∀ a b, 0 < w a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
  (H : Finset (A ⊕ B))

include hw hpar hroot in
lemma split_w (a : A) (b : B) :
    w a b = (if par (Sum.inl a) = some (Sum.inr b) then w a b else 0) +
      (if par (Sum.inr b) = some (Sum.inl a) then w a b else 0) := by
  by_cases hpos : 0 < w a b
  · rcases hroot a b hpos with h | h
    · have h' : par (Sum.inr b) ≠ some (Sum.inl a) := by
        intro h'; have := (hpar _ _ h).1; have := (hpar _ _ h').1; omega
      rw [if_pos h, if_neg h']; ring
    · have h' : par (Sum.inl a) ≠ some (Sum.inr b) := by
        intro h'; have := (hpar _ _ h).1; have := (hpar _ _ h').1; omega
      rw [if_neg h', if_pos h]; ring
  · have : w a b = 0 := le_antisymm (not_lt.mp hpos) (hw a b)
    rw [this]; simp

include hpar in
lemma par_inl {a : A} {u : A ⊕ B} (h : par (Sum.inl a) = some u) : ∃ b, u = Sum.inr b := by
  have := (hpar _ _ h).2
  rcases u with a' | b
  · exact absurd this (by simp [GR.SuppAdj])
  · exact ⟨b, rfl⟩

include hpar in
lemma par_inr {b : B} {u : A ⊕ B} (h : par (Sum.inr b) = some u) : ∃ a, u = Sum.inl a := by
  have := (hpar _ _ h).2
  rcases u with a | b'
  · exact ⟨a, rfl⟩
  · exact absurd this (by simp [GR.SuppAdj])

include hw hpar hroot in
/-- **The forest degree of `inl a` is its row sum.** -/
theorem deg_inl (a : A) :
    (rfOf par dep (fun v u h => (hpar v u h).1) H).up (ewt w par) (Sum.inl a) +
      ∑ c ∈ (rfOf par dep (fun v u h => (hpar v u h).1) H).ch (Sum.inl a), ewt w par c = ∑ b, w a b := by
  set F := rfOf par dep (fun v u h => (hpar v u h).1) H
  rw [show ∑ b, w a b = ∑ b, ((if par (Sum.inl a) = some (Sum.inr b) then w a b else 0) +
      (if par (Sum.inr b) = some (Sum.inl a) then w a b else 0)) from
    sum_congr rfl fun b _ => split_w w hw par dep hpar hroot a b, sum_add_distrib]
  congr 1
  · unfold RForest.up
    show (if (par (Sum.inl a)).isSome then ewt w par (Sum.inl a) else 0) = _
    rcases hp : par (Sum.inl a) with _ | u
    · simp
    · obtain ⟨b0, rfl⟩ := par_inl w par dep hpar hp
      simp only [Option.isSome_some, if_true, ewt, hp, pairW, Option.some.injEq, Sum.inr.injEq]
      rw [sum_ite_eq]; simp
  · unfold RForest.ch
    show ∑ c ∈ univ.filter (fun v => par v = some (Sum.inl a)), ewt w par c =
      ∑ b, (if par (Sum.inr b) = some (Sum.inl a) then w a b else 0)
    rw [sum_filter, Fintype.sum_sum_type]
    have h1 : ∑ a' : A, (if par (Sum.inl a') = some (Sum.inl a) then ewt w par (Sum.inl a') else 0) = 0 :=
      sum_eq_zero fun a' _ => by
        rw [if_neg]; intro h; obtain ⟨b, hb⟩ := par_inl w par dep hpar h; cases hb
    rw [h1, zero_add]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : par (Sum.inr b) = some (Sum.inl a)
    · rw [if_pos h, if_pos h]; simp [ewt, h, pairW]
    · rw [if_neg h, if_neg h]

include hw hpar hroot in
/-- **The forest degree of `inr b` is its column sum.** -/
theorem deg_inr (b : B) :
    (rfOf par dep (fun v u h => (hpar v u h).1) H).up (ewt w par) (Sum.inr b) +
      ∑ c ∈ (rfOf par dep (fun v u h => (hpar v u h).1) H).ch (Sum.inr b), ewt w par c = ∑ a, w a b := by
  set F := rfOf par dep (fun v u h => (hpar v u h).1) H
  rw [show ∑ a, w a b = ∑ a, ((if par (Sum.inr b) = some (Sum.inl a) then w a b else 0) +
      (if par (Sum.inl a) = some (Sum.inr b) then w a b else 0)) from
    sum_congr rfl fun a _ => by have := split_w w hw par dep hpar hroot a b; linarith, sum_add_distrib]
  congr 1
  · unfold RForest.up
    show (if (par (Sum.inr b)).isSome then ewt w par (Sum.inr b) else 0) = _
    rcases hp : par (Sum.inr b) with _ | u
    · simp
    · obtain ⟨a0, rfl⟩ := par_inr w par dep hpar hp
      simp only [Option.isSome_some, if_true, ewt, hp, pairW, Option.some.injEq, Sum.inl.injEq]
      rw [sum_ite_eq]; simp
  · unfold RForest.ch
    show ∑ c ∈ univ.filter (fun v => par v = some (Sum.inr b)), ewt w par c =
      ∑ a, (if par (Sum.inl a) = some (Sum.inr b) then w a b else 0)
    rw [sum_filter, Fintype.sum_sum_type]
    have h1 : ∑ b' : B, (if par (Sum.inr b') = some (Sum.inr b) then ewt w par (Sum.inr b') else 0) = 0 :=
      sum_eq_zero fun b' _ => by
        rw [if_neg]; intro h; obtain ⟨a, ha⟩ := par_inr w par dep hpar h; cases ha
    rw [h1, add_zero]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : par (Sum.inl a) = some (Sum.inr b)
    · rw [if_pos h, if_pos h]; simp [ewt, h, pairW]
    · rw [if_neg h, if_neg h]

include hpar in
lemma ewt_pos {v u : A ⊕ B} (h : par v = some u) : 0 < ewt w par v := by
  have hs := (hpar v u h).2
  unfold ewt; rw [h]
  rcases u with a | b <;> rcases v with a' | b' <;> simp_all [GR.SuppAdj, pairW]

end

end X1362
