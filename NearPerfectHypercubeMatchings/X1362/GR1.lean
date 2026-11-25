import X1362.GaleFlow

/-!
# Grid rounding, part 1: integral flows with lower and upper bounds

Survivor-capacity section, paragraph "Round the concentrated edge weights to
the grid of denominator `q`" ("Integral lower and upper flow bounds have an
integral feasible solution: subtract the lower bounds, attach a source and
sink for the induced imbalances, and apply integral max-flow min-cut.").

We subtract the lower bounds and apply `gale_of_real` (integral Gale from a
fractional flow) to the residual capacities and the shifted demands.
-/

namespace X1362.GR

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Integral flow between integral lower and upper bounds.** A real flow
between natural lower and upper bounds with integral divergence can be
replaced by a natural one with the same bounds and divergence. -/
theorem bounded_of_real (lo up : V → V → ℕ) (b : V → ℤ) (g : V → V → ℝ)
    (hlo : ∀ u v, (lo u v : ℝ) ≤ g u v) (hup : ∀ u v, g u v ≤ up u v)
    (hdiv : ∀ x, ∑ y, g x y - ∑ y, g y x = b x) :
    ∃ f : V → V → ℕ, (∀ u v, lo u v ≤ f u v ∧ f u v ≤ up u v) ∧ ∀ x, fdiv f x = b x := by
  have hle : ∀ u v, lo u v ≤ up u v := fun u v => by
    have := (hlo u v).trans (hup u v); exact_mod_cast this
  obtain ⟨f, hfc, hfd⟩ := gale_of_real (fun u v => up u v - lo u v) (fun x => b x - fdiv lo x)
    (fun u v => g u v - lo u v) (fun u v => sub_nonneg.mpr (hlo u v))
    (fun u v => by rw [Nat.cast_sub (hle u v)]; linarith [hup u v])
    (fun x => by
      have h := hdiv x
      simp only [fdiv, sum_sub_distrib]
      push_cast
      linarith)
  refine ⟨fun u v => f u v + lo u v, fun u v => ⟨Nat.le_add_left _ _, ?_⟩, fun x => ?_⟩
  · have := hfc u v; have := hle u v; simp only at *; omega
  · have h := hfd x
    simp only [fdiv] at h ⊢
    push_cast at h ⊢
    simp only [sum_add_distrib]
    linarith

end X1362.GR
