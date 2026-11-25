import Mathlib

/-!
# Two finite tools for the mass bound

* **`mem_of_support`** (`X1362-proof.md` l. 2526–2530, finite-dimensional
  separation): a point that is beaten in every direction by some point of a
  closed convex set of `ι → ℝ` lies in the set.
* **`card_union_chain_le`**: the union of a chain of finsets, each of size at
  most `m`, has size at most `m` (nested threshold sets, l. 2488–2491).
-/

namespace X1362

open Finset

/-- **Finite-dimensional separation.** -/
theorem mem_of_support {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set (ι → ℝ)} (hc : Convex ℝ K)
    (hcl : IsClosed K) (B : ι → ℝ) (h : ∀ ξ : ι → ℝ, ∃ b ∈ K, ∑ i, ξ i * B i ≤ ∑ i, ξ i * b i) : B ∈ K := by
  by_contra hB
  obtain ⟨f, u, hfB, hfK⟩ := geometric_hahn_banach_point_closed hc hcl hB
  have hrep : ∀ v : ι → ℝ, f v = ∑ i, v i * f (fun j => if i = j then 1 else 0) := by
    intro v
    have := LinearMap.pi_apply_eq_sum_univ f.toLinearMap v
    simpa [smul_eq_mul] using this
  obtain ⟨b, hb, hle⟩ := h fun i => - f (fun j => if i = j then 1 else 0)
  have e1 : ∑ i, (- f (fun j => if i = j then 1 else 0)) * B i = - f B := by
    rw [hrep B, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (- f (fun j => if i = j then 1 else 0)) * b i = - f b := by
    rw [hrep b, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e1, e2] at hle
  have := hfK b hb
  linarith

/-- **The union of a chain of small finsets is small.** -/
theorem card_union_chain_le {α ι : Type*} [Fintype α] [DecidableEq α] (A : ι → Finset α) (T : Set ι)
    (hchain : ∀ s ∈ T, ∀ t ∈ T, A s ⊆ A t ∨ A t ⊆ A s) {m : ℕ} (hm : ∀ t ∈ T, (A t).card ≤ m) :
    ∃ U : Finset α, U.card ≤ m ∧ ∀ t ∈ T, A t ⊆ U := by
  classical
  set F : Finset (Finset α) := univ.filter fun S => ∃ t ∈ T, S = A t
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨∅, by simp, fun t ht => ?_⟩
    exfalso
    have : A t ∈ F := mem_filter.mpr ⟨mem_univ _, t, ht, rfl⟩
    rw [hF] at this; simp at this
  · obtain ⟨S, hS, hmax⟩ := exists_max_image F card hF
    obtain ⟨s, hs, rfl⟩ := (mem_filter.mp hS).2
    refine ⟨A s, hm s hs, fun t ht => ?_⟩
    rcases hchain t ht s hs with h | h
    · exact h
    · have hc := hmax (A t) (mem_filter.mpr ⟨mem_univ _, t, ht, rfl⟩)
      rw [eq_of_subset_of_card_le h hc]

end X1362
