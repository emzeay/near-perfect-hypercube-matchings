import X1362.GaleFlow

/-!
# Rounding a fractional assignment to an injection

`clock-opening.md` l. 70–80 ("Use integral flow with one unit from each
source, capacity one at each target, and capacity two on each exterior
target row. This gives an injection on eligible arcs."). The network is
`src → a → b → row b → snk`; `gale_of_real` rounds the fractional flow.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Fintype R] [DecidableEq R]

/-- Nodes: `none` source, `some none` sink, then sources, targets, rows. -/
abbrev Nd (V R : Type*) := Option (Option (V ⊕ (V ⊕ R)))

lemma sum_nd {M : Type*} [AddCommMonoid M] (F : Nd V R → M) :
    ∑ x, F x = F none + (F (some none) + (∑ a, F (some (some (Sum.inl a))) +
      (∑ b, F (some (some (Sum.inr (Sum.inl b)))) + ∑ y, F (some (some (Sum.inr (Sum.inr y))))))) := by
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]

section Net

variable (S : Finset V) (g : V → V → ℝ) (row : V → R) (Kcap : R → ℕ)

open Classical in
/-- Capacities. -/
noncomputable def capN : Nd V R → Nd V R → ℕ
  | none, some (some (Sum.inl a)) => if a ∈ S then 1 else 0
  | some (some (Sum.inl a)), some (some (Sum.inr (Sum.inl b))) => if 0 < g a b then 1 else 0
  | some (some (Sum.inr (Sum.inl b))), some (some (Sum.inr (Sum.inr y))) => if row b = y then 1 else 0
  | some (some (Sum.inr (Sum.inr y))), some none => Kcap y
  | _, _ => 0

open Classical in
/-- The fractional flow. -/
noncomputable def gN : Nd V R → Nd V R → ℝ
  | none, some (some (Sum.inl a)) => if a ∈ S then 1 else 0
  | some (some (Sum.inl a)), some (some (Sum.inr (Sum.inl b))) => g a b
  | some (some (Sum.inr (Sum.inl b))), some (some (Sum.inr (Sum.inr y))) =>
      if row b = y then ∑ a, g a b else 0
  | some (some (Sum.inr (Sum.inr y))), some none => ∑ b, if row b = y then ∑ a, g a b else 0
  | _, _ => 0

/-- Demands. -/
def bN : Nd V R → ℤ
  | none => S.card
  | some none => -(S.card : ℤ)
  | _ => 0

end Net

open Classical in
/-- **An injection from a fractional assignment.** -/
theorem inj_of_frac (S : Finset V) (g : V → V → ℝ) (row : V → R) (Kcap : R → ℕ)
    (hg0 : ∀ a b, 0 ≤ g a b) (hout : ∀ a ∈ S, ∑ b, g a b = 1) (hoff : ∀ a ∉ S, ∀ b, g a b = 0)
    (hin : ∀ b, ∑ a, g a b ≤ 1) (hrow : ∀ y, ∑ b, (if row b = y then ∑ a, g a b else 0) ≤ Kcap y) :
    ∃ σ : V → V, (∀ a ∈ S, 0 < g a (σ a)) ∧ Set.InjOn σ S ∧
      ∀ y, (S.filter fun a => row (σ a) = y).card ≤ Kcap y := by
  have hg1 : ∀ a b, g a b ≤ 1 := by
    intro a b
    by_cases ha : a ∈ S
    · rw [← hout a ha]; exact single_le_sum (fun b _ => hg0 a b) (mem_univ b)
    · rw [hoff a ha b]; norm_num
  have hgN0 : ∀ x y, 0 ≤ gN S g row x y := by
    intro x y
    have hin0 : ∀ b, 0 ≤ ∑ a, g a b := fun b => sum_nonneg fun a _ => hg0 a b
    rcases x with _ | _ | a | b | y' <;> rcases y with _ | _ | a' | b' | y'' <;> simp only [gN]
    all_goals try split_ifs
    all_goals first
      | (norm_num; done)
      | exact hg0 _ _
      | exact hin0 _
      | exact sum_nonneg fun b _ => by split_ifs; exact hin0 b; norm_num
  have hgc : ∀ x y, gN S g row x y ≤ capN S g row Kcap x y := by
    intro x y
    rcases x with _ | _ | a | b | y' <;> rcases y with _ | _ | a' | b' | y'' <;> simp only [gN, capN] <;>
      (try split_ifs) <;> (try (norm_num; done)) <;> push_cast
    · exact hg1 _ _
    · exact not_lt.mp ‹_›
    · exact hin _
    · exact hrow _
  have hdiv : ∀ x, ∑ y, gN S g row x y - ∑ y, gN S g row y x = bN S x := by
    intro x
    have htot : ∑ y, (∑ b, if row b = y then ∑ a, g a b else 0) = S.card := by
      have e1 : ∀ b, ∑ y, (if row b = y then ∑ a, g a b else 0) = ∑ a, g a b := fun b => by
        rw [sum_ite_eq]; simp
      calc ∑ y, (∑ b, if row b = y then ∑ a, g a b else 0)
          = ∑ b, ∑ y, (if row b = y then ∑ a, g a b else 0) := sum_comm
        _ = ∑ b, ∑ a, g a b := sum_congr rfl fun b _ => e1 b
        _ = ∑ a, ∑ b, g a b := sum_comm
        _ = ∑ a ∈ S, ∑ b, g a b :=
            (sum_subset (subset_univ S) fun a _ ha => sum_eq_zero fun b _ => hoff a ha b).symm
        _ = ∑ _a ∈ S, (1 : ℝ) := sum_congr rfl hout
        _ = S.card := by simp
    rcases x with _ | _ | a | b | y' <;> rw [sum_nd, sum_nd] <;> simp only [gN, bN] <;>
      simp only [sum_const_zero, zero_add, add_zero, sub_zero, zero_sub]
    · simp
    · rw [htot]; push_cast; ring
    · by_cases ha : a ∈ S
      · simp [ha, hout a ha]
      · simp [ha, hoff a ha]
    · rw [sum_ite_eq]; simp
    · simp
  obtain ⟨f, hfc, hfd⟩ := gale_of_real (capN S g row Kcap) (bN S) (gN S g row) hgN0 hgc hdiv
  set cap := capN S g row Kcap
  -- balance at the inner nodes
  have hbal : ∀ x, bN S x = 0 → ∑ y, f x y = ∑ y, f y x := by
    intro x hx
    have h := hfd x
    unfold fdiv at h
    rw [hx] at h
    have : ((∑ y, f x y : ℕ) : ℤ) = ((∑ y, f y x : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hpos : ∀ (F : Nd V R → ℕ), 1 ≤ ∑ y, F y → ∃ y, 1 ≤ F y := by
    intro F hF
    by_contra hc
    push Not at hc
    have : ∑ y, F y = 0 := sum_eq_zero fun y _ => by have := hc y; omega
    omega
  -- capacities
  have capL : ∀ a x, 1 ≤ cap (some (some (Sum.inl a))) x → ∃ b, x = some (some (Sum.inr (Sum.inl b))) ∧
      0 < g a b := by
    intro a x hx
    rcases x with _ | _ | a' | b' | y' <;> simp [cap, capN] at hx
    exact ⟨b', rfl, by by_contra h; simp [h] at hx⟩
  have capR : ∀ b x, 1 ≤ cap (some (some (Sum.inr (Sum.inl b)))) x →
      x = some (some (Sum.inr (Sum.inr (row b)))) := by
    intro b x hx
    rcases x with _ | _ | a' | b' | y' <;> simp [cap, capN] at hx
    split_ifs at hx with h
    · rw [h]
    · omega
  have capsrc : ∑ x, cap none x = S.card := by
    rw [sum_nd]; simp [cap, capN]
  have capRs : ∀ b, ∑ x, cap (some (some (Sum.inr (Sum.inl b)))) x = 1 := by
    intro b; rw [sum_nd]; simp [cap, capN]
  have capWs : ∀ y, ∑ x, cap (some (some (Sum.inr (Sum.inr y)))) x = Kcap y := by
    intro y; rw [sum_nd]; simp [cap, capN]
  -- the source is saturated
  have hsrc : ∀ a ∈ S, f none (some (some (Sum.inl a))) = 1 := by
    have h := hfd none
    unfold fdiv at h
    simp only [bN] at h
    have hge : S.card ≤ ∑ y, f none y := by
      have : (0 : ℤ) ≤ ∑ y, (f y none : ℤ) := sum_nonneg fun _ _ => by positivity
      have h2 : ((∑ y, f none y : ℕ) : ℤ) ≥ S.card := by push_cast; linarith
      exact_mod_cast h2
    intro a ha
    by_contra hne
    have hlt : f none (some (some (Sum.inl a))) < cap none (some (some (Sum.inl a))) := by
      have h1 := hfc none (some (some (Sum.inl a)))
      have h2 : cap none (some (some (Sum.inl a))) = 1 := by simp [cap, capN, ha]
      omega
    have := sum_lt_sum (fun x _ => hfc none x) ⟨_, mem_univ _, hlt⟩
    omega
  -- a target for each source
  have htgt : ∀ a ∈ S, ∃ b, 1 ≤ f (some (some (Sum.inl a))) (some (some (Sum.inr (Sum.inl b)))) ∧
      0 < g a b := by
    intro a ha
    have h1 := hbal (some (some (Sum.inl a))) rfl
    have h2 : 1 ≤ ∑ y, f y (some (some (Sum.inl a))) := by
      rw [← hsrc a ha]
      exact single_le_sum (f := fun y => f y (some (some (Sum.inl a)))) (fun _ _ => Nat.zero_le _) (mem_univ none)
    obtain ⟨x, hx⟩ := hpos _ (h1 ▸ h2)
    obtain ⟨b, rfl, hb⟩ := capL a x (hx.trans (hfc _ _))
    exact ⟨b, hx, hb⟩
  choose! σ hσ1 hσ2 using htgt
  -- each target receives at most one unit
  have hRin : ∀ b, ∑ y, f y (some (some (Sum.inr (Sum.inl b)))) ≤ 1 := by
    intro b
    rw [← hbal _ rfl, ← capRs b]
    exact sum_le_sum fun x _ => hfc _ _
  have hinj : Set.InjOn σ S := by
    intro a ha a' ha' he
    by_contra hne
    set b := σ a
    have hsub : ({some (some (Sum.inl a)), some (some (Sum.inl a'))} : Finset (Nd V R)) ⊆ univ :=
      subset_univ _
    have h1 := sum_le_sum_of_subset (f := fun y => f y (some (some (Sum.inr (Sum.inl b))))) hsub
    rw [sum_pair (by simpa using hne)] at h1
    have h2 : 1 ≤ f (some (some (Sum.inl a))) (some (some (Sum.inr (Sum.inl b)))) := hσ1 a ha
    have h3 : 1 ≤ f (some (some (Sum.inl a'))) (some (some (Sum.inr (Sum.inl b)))) := by
      have := hσ1 a' ha'; rw [← he] at this; exact this
    have := hRin b
    omega
  refine ⟨σ, hσ2, hinj, fun y => ?_⟩
  -- the row count
  set w : Nd V R := some (some (Sum.inr (Sum.inr y)))
  have hW : ∑ x, f x w ≤ Kcap y := by
    rw [← hbal w rfl, ← capWs y]; exact sum_le_sum fun x _ => hfc _ _
  have hRW : ∀ a ∈ S, row (σ a) = y → 1 ≤ f (some (some (Sum.inr (Sum.inl (σ a))))) w := by
    intro a ha hy
    have h1 := hbal (some (some (Sum.inr (Sum.inl (σ a))))) rfl
    have h2 : 1 ≤ ∑ x, f x (some (some (Sum.inr (Sum.inl (σ a))))) :=
      (hσ1 a ha).trans (single_le_sum (f := fun x => f x (some (some (Sum.inr (Sum.inl (σ a))))))
        (fun _ _ => Nat.zero_le _) (mem_univ _))
    obtain ⟨x, hx⟩ := hpos _ (h1 ▸ h2)
    have := capR _ x (hx.trans (hfc _ _))
    rw [this, hy] at hx; exact hx
  have hmap : ((S.filter fun a => row (σ a) = y).image fun a => (some (some (Sum.inr (Sum.inl (σ a)))) :
      Nd V R)).card = (S.filter fun a => row (σ a) = y).card := by
    apply card_image_of_injOn
    intro a ha a' ha' he
    have : σ a = σ a' := by simpa using he
    exact hinj (mem_filter.mp ha).1 (mem_filter.mp ha').1 this
  calc (S.filter fun a => row (σ a) = y).card
      = ∑ _x ∈ (S.filter fun a => row (σ a) = y).image (fun a =>
          (some (some (Sum.inr (Sum.inl (σ a)))) : Nd V R)), 1 := by rw [sum_const, smul_eq_mul, mul_one, hmap]
    _ ≤ ∑ x ∈ (S.filter fun a => row (σ a) = y).image (fun a =>
          (some (some (Sum.inr (Sum.inl (σ a)))) : Nd V R)), f x w := by
        apply sum_le_sum
        intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        exact hRW a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    _ ≤ ∑ x, f x w := sum_le_sum_of_subset (subset_univ _)
    _ ≤ Kcap y := hW

end X1362
