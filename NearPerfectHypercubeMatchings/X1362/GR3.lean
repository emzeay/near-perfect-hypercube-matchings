import X1362.GR1

/-!
# Grid rounding, part 3: the rounding circulation

Survivor-capacity section, paragraph "Round the concentrated edge weights to
the grid of denominator `q`" ("All these constraints can be imposed together
by integral circulation. On either side the paths through the network are
from the total to a group, then to a vertex, then across an edge to the other
side in reverse order. Give the corresponding arcs the integral bounds
obtained by scaling each original weight or sum by `q`. The original
fractional weights are feasible.").

Here the weights `x` are already scaled by `q`. The circulation is
`snk → src → (A-group) → (A-vertex) → (B-vertex) → (B-group) → snk`, every arc
carrying the corresponding (scaled) sum, with bounds `⌊·⌋₊` and `⌈·⌉₊`.
`bounded_of_real` gives an integral circulation in the same bounds.
-/

namespace X1362.GR

open Finset

/-- Nodes of the rounding network. -/
inductive GNd (A B GA GB : Type*)
  | src | snk | ga (g : GA) | va (a : A) | vb (b : B) | gb (h : GB)
  deriving DecidableEq

set_option linter.unusedSectionVars false

variable {A B GA GB : Type*} [Fintype A] [Fintype B] [Fintype GA] [Fintype GB]
  [DecidableEq A] [DecidableEq B] [DecidableEq GA] [DecidableEq GB]

/-- The nodes as an iterated sum. -/
def gndEquiv (A B GA GB : Type*) : Option (Option (GA ⊕ (A ⊕ (B ⊕ GB)))) ≃ GNd A B GA GB where
  toFun
    | none => .src
    | some none => .snk
    | some (some (Sum.inl g)) => .ga g
    | some (some (Sum.inr (Sum.inl a))) => .va a
    | some (some (Sum.inr (Sum.inr (Sum.inl b)))) => .vb b
    | some (some (Sum.inr (Sum.inr (Sum.inr h)))) => .gb h
  invFun
    | .src => none
    | .snk => some none
    | .ga g => some (some (Sum.inl g))
    | .va a => some (some (Sum.inr (Sum.inl a)))
    | .vb b => some (some (Sum.inr (Sum.inr (Sum.inl b))))
    | .gb h => some (some (Sum.inr (Sum.inr (Sum.inr h))))
  left_inv := by
    rintro (_ | _ | g | a | b | h) <;> rfl
  right_inv := by
    rintro (_ | _ | g | a | b | h) <;> rfl

instance : Fintype (GNd A B GA GB) := Fintype.ofEquiv _ (gndEquiv A B GA GB)

lemma sum_gnd {M : Type*} [AddCommMonoid M] (F : GNd A B GA GB → M) :
    ∑ x, F x = F .src + (F .snk + (∑ g, F (.ga g) + (∑ a, F (.va a) +
      (∑ b, F (.vb b) + ∑ h, F (.gb h))))) := by
  rw [← Fintype.sum_equiv (gndEquiv A B GA GB) (fun y => F (gndEquiv A B GA GB y)) F
    (fun _ => rfl)]
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  rfl

section Net

variable (x : A → B → ℝ) (gA : A → GA) (gB : B → GB)

/-- The rounding network, with every arc value passed through `φ`
(`φ = id`: the fractional circulation; `⌊·⌋₊`, `⌈·⌉₊`: the bounds). -/
noncomputable def net {M : Type*} [Zero M] (φ : ℝ → M) :
    GNd A B GA GB → GNd A B GA GB → M
  | .snk, .src => φ (∑ a, ∑ b, x a b)
  | .src, .ga g => φ (∑ a, if gA a = g then ∑ b, x a b else 0)
  | .ga g, .va a => if gA a = g then φ (∑ b, x a b) else 0
  | .va a, .vb b => φ (x a b)
  | .vb b, .gb h => if gB b = h then φ (∑ a, x a b) else 0
  | .gb h, .snk => φ (∑ b, if gB b = h then ∑ a, x a b else 0)
  | _, _ => 0

lemma net_circ (u : GNd A B GA GB) :
    ∑ v, net x gA gB id u v - ∑ v, net x gA gB id v u = ((0 : ℤ) : ℝ) := by
  have hXA : ∑ g, (∑ a, if gA a = g then ∑ b, x a b else 0) = ∑ a, ∑ b, x a b := by
    rw [sum_comm]; simp
  have hXB : ∑ h, (∑ b, if gB b = h then ∑ a, x a b else 0) = ∑ a, ∑ b, x a b := by
    rw [sum_comm, sum_comm (f := fun a b => x a b)]; simp
  rcases u with _ | _ | g | a | b | h <;> rw [sum_gnd, sum_gnd] <;> simp [net]
  · rw [hXA]; simp
  · rw [hXB]; simp

end Net

/-- **Integral rounding of a bipartite weight.** Given nonnegative real
weights, there are natural weights inside the rounded-up edge values whose
vertex degrees, phase-group sums on each shore and total are each the floor
or the ceiling of the original ones. -/
theorem round_net (x : A → B → ℝ) (hx : ∀ a b, 0 ≤ x a b) (gA : A → GA) (gB : B → GB) :
    ∃ n : A → B → ℕ, (∀ a b, n a b ≤ ⌈x a b⌉₊) ∧
      (∀ a, ⌊∑ b, x a b⌋₊ ≤ ∑ b, n a b ∧ ∑ b, n a b ≤ ⌈∑ b, x a b⌉₊) ∧
      (∀ b, ⌊∑ a, x a b⌋₊ ≤ ∑ a, n a b ∧ ∑ a, n a b ≤ ⌈∑ a, x a b⌉₊) ∧
      (∀ g, ⌊∑ a, (if gA a = g then ∑ b, x a b else 0)⌋₊ ≤
          ∑ a, (if gA a = g then ∑ b, n a b else 0) ∧
        ∑ a, (if gA a = g then ∑ b, n a b else 0) ≤
          ⌈∑ a, (if gA a = g then ∑ b, x a b else 0)⌉₊) ∧
      (∀ h, ⌊∑ b, (if gB b = h then ∑ a, x a b else 0)⌋₊ ≤
          ∑ b, (if gB b = h then ∑ a, n a b else 0) ∧
        ∑ b, (if gB b = h then ∑ a, n a b else 0) ≤
          ⌈∑ b, (if gB b = h then ∑ a, x a b else 0)⌉₊) ∧
      (⌊∑ a, ∑ b, x a b⌋₊ ≤ ∑ a, ∑ b, n a b ∧ ∑ a, ∑ b, n a b ≤ ⌈∑ a, ∑ b, x a b⌉₊) := by
  have hR : ∀ a, 0 ≤ ∑ b, x a b := fun a => sum_nonneg fun b _ => hx a b
  have hC : ∀ b, 0 ≤ ∑ a, x a b := fun b => sum_nonneg fun a _ => hx a b
  have hlo : ∀ u v, ((net x gA gB Nat.floor u v : ℕ) : ℝ) ≤ net x gA gB id u v := by
    intro u v
    rcases u with _ | _ | g | a | b | h <;> rcases v with _ | _ | g' | a' | b' | h' <;>
      simp only [net, id] <;> (try split_ifs) <;> (try (norm_num; done))
    all_goals
      apply Nat.floor_le
      first
        | exact hx _ _
        | exact hR _
        | exact hC _
        | exact sum_nonneg fun a _ => hR a
        | exact sum_nonneg fun a _ => by split_ifs; exact hR a; exact le_rfl
        | exact sum_nonneg fun b _ => by split_ifs; exact hC b; exact le_rfl
  have hup : ∀ u v, net x gA gB id u v ≤ ((net x gA gB Nat.ceil u v : ℕ) : ℝ) := by
    intro u v
    rcases u with _ | _ | g | a | b | h <;> rcases v with _ | _ | g' | a' | b' | h' <;>
      simp only [net, id] <;> (try split_ifs) <;> (try (norm_num; done))
    all_goals exact Nat.le_ceil _
  obtain ⟨f, hfb, hfd⟩ := bounded_of_real (net x gA gB Nat.floor) (net x gA gB Nat.ceil)
    (fun _ => 0) (net x gA gB id) hlo hup (net_circ x gA gB)
  have hz : ∀ u v, net x gA gB Nat.ceil u v = 0 → f u v = 0 := fun u v h => by
    have := (hfb u v).2; omega
  have hbal : ∀ u, ∑ v, f u v = ∑ v, f v u := by
    intro u
    have h := hfd u
    unfold fdiv at h
    have : ((∑ v, f u v : ℕ) : ℤ) = ((∑ v, f v u : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  -- the flow vanishes off the arcs of the network
  have hf_eq : ∀ u v, f u v = net x gA gB (fun _ => (1 : ℕ)) u v * f u v := by
    intro u v
    have h := hz u v
    rcases u with _ | _ | g | a | b | h <;> rcases v with _ | _ | g' | a' | b' | h' <;>
      simp only [net] at h ⊢ <;> (try split_ifs at h ⊢) <;> simp_all
  have hS : ∀ u, ∑ v, f u v = ∑ v, net x gA gB (fun _ => (1 : ℕ)) u v * f u v :=
    fun u => sum_congr rfl fun v _ => hf_eq u v
  have hS' : ∀ v, ∑ u, f u v = ∑ u, net x gA gB (fun _ => (1 : ℕ)) u v * f u v :=
    fun v => sum_congr rfl fun u _ => hf_eq u v
  have hout_va : ∀ a, ∑ v, f (.va a) v = ∑ b, f (.va a) (.vb b) := by
    intro a; rw [hS, sum_gnd]; simp [net]
  have hin_va : ∀ a, ∑ v, f v (.va a) = f (.ga (gA a)) (.va a) := by
    intro a; rw [hS', sum_gnd]; simp [net]
  have hout_ga : ∀ g, ∑ v, f (.ga g) v = ∑ a, f (.ga g) (.va a) := by
    intro g; rw [hS, sum_gnd]; simp [net]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with hg
    · rfl
    · exact (hz _ _ (by simp [net, hg])).symm
  have hin_ga : ∀ g, ∑ v, f v (.ga g) = f .src (.ga g) := by
    intro g; rw [hS', sum_gnd]; simp [net]
  have hout_src : ∑ v, f .src v = ∑ g, f .src (.ga g) := by
    rw [hS, sum_gnd]; simp [net]
  have hin_src : ∑ v, f v .src = f .snk .src := by
    rw [hS', sum_gnd]; simp [net]
  have hout_vb : ∀ b, ∑ v, f (.vb b) v = f (.vb b) (.gb (gB b)) := by
    intro b; rw [hS, sum_gnd]; simp [net]
  have hin_vb : ∀ b, ∑ v, f v (.vb b) = ∑ a, f (.va a) (.vb b) := by
    intro b; rw [hS', sum_gnd]; simp [net]
  have hout_gb : ∀ h, ∑ v, f (.gb h) v = f (.gb h) .snk := by
    intro h; rw [hS, sum_gnd]; simp [net]
  have hin_gb : ∀ h, ∑ v, f v (.gb h) = ∑ b, f (.vb b) (.gb h) := by
    intro h; rw [hS', sum_gnd]; simp [net]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with hh
    · rfl
    · exact (hz _ _ (by simp [net, hh])).symm
  set n : A → B → ℕ := fun a b => f (.va a) (.vb b)
  have hrow : ∀ a, ∑ b, n a b = f (.ga (gA a)) (.va a) := by
    intro a; rw [← hout_va, hbal, hin_va]
  have hcol : ∀ b, ∑ a, n a b = f (.vb b) (.gb (gB b)) := by
    intro b; rw [← hin_vb, ← hbal, hout_vb]
  have hgrpA : ∀ g, ∑ a, (if gA a = g then ∑ b, n a b else 0) = f .src (.ga g) := by
    intro g
    rw [← hin_ga, ← hbal, hout_ga]
    apply sum_congr rfl; intro a _
    split_ifs with hg
    · rw [hrow, hg]
    · exact (hz _ _ (by simp [net, hg])).symm
  have hgrpB : ∀ h, ∑ b, (if gB b = h then ∑ a, n a b else 0) = f (.gb h) .snk := by
    intro h
    rw [← hout_gb, hbal, hin_gb]
    apply sum_congr rfl; intro b _
    split_ifs with hh
    · rw [hcol, hh]
    · exact (hz _ _ (by simp [net, hh])).symm
  have htot : ∑ a, ∑ b, n a b = f .snk .src := by
    rw [← hin_src, ← hbal, hout_src]
    simp_rw [← hgrpA]
    conv_rhs => rw [sum_comm]
    simp
  refine ⟨n, fun a b => (hfb (.va a) (.vb b)).2, fun a => ?_, fun b => ?_, fun g => ?_,
    fun h => ?_, ?_⟩
  · rw [hrow]; have := hfb (.ga (gA a)) (.va a); simpa [net] using this
  · rw [hcol]; have := hfb (.vb b) (.gb (gB b)); simpa [net] using this
  · rw [hgrpA]; have := hfb .src (.ga g); simpa [net] using this
  · rw [hgrpB]; have := hfb (.gb h) .snk; simpa [net] using this
  · rw [htot]; have := hfb .snk .src; simpa [net] using this

end X1362.GR
