import X1362.T14Brouwer

/-!
# Exact flows from approximate ones

`X1362-proof.md` l. 2405–2413, without sequences. Given finitely many fixed
networks `c_r ≥ 0`, if for every `η > 0` one of them carries a flow within
the box `0 ≤ f ≤ c_r` whose divergence is within `η` of `b`, then one of them
carries a flow with divergence exactly `b`: on each compact box the
divergence error attains its minimum (**`exact_of_approx`**).
-/

namespace X1362

open Finset Real

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The flow box of a network. -/
def fbox (c : V → V → ℝ) : Set (V → V → ℝ) := {f | ∀ u w, 0 ≤ f u w ∧ f u w ≤ c u w}

lemma isCompact_fbox (c : V → V → ℝ) : IsCompact (fbox c) := by
  have : fbox c = Set.pi Set.univ fun u => Set.pi Set.univ fun w => Set.Icc 0 (c u w) := by
    ext f
    simp only [fbox, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  rw [this]
  exact isCompact_univ_pi fun u => isCompact_univ_pi fun w => isCompact_Icc

lemma continuous_divErr (b : V → ℝ) : Continuous fun f : V → V → ℝ => ‖fun n => divg f n - b n‖ := by
  apply continuous_norm.comp
  apply continuous_pi; intro n
  unfold divg; fun_prop

/-- **Exact flows from approximate ones.** -/
theorem exact_of_approx {R : Type} (rs : Finset R) (c : R → V → V → ℝ) (hc : ∀ r u w, 0 ≤ c r u w)
    (b : V → ℝ)
    (happ : ∀ η > (0 : ℝ), ∃ r ∈ rs, ∃ f ∈ fbox (c r), ∀ n, |divg f n - b n| ≤ η) :
    ∃ r ∈ rs, ∃ f ∈ fbox (c r), ∀ n, divg f n = b n := by
  have hne : ∀ r, (fbox (c r)).Nonempty := fun r => ⟨0, fun u w => ⟨le_rfl, hc r u w⟩⟩
  have hmin : ∀ r, ∃ f ∈ fbox (c r), ∀ g ∈ fbox (c r),
      ‖fun n => divg f n - b n‖ ≤ ‖fun n => divg g n - b n‖ := fun r => by
    obtain ⟨f, hf, hmin⟩ := (isCompact_fbox (c r)).exists_isMinOn (hne r)
      (continuous_divErr b).continuousOn
    exact ⟨f, hf, fun g hg => hmin hg⟩
  choose fm hfm hfmin using hmin
  by_contra hcon
  push Not at hcon
  have hpos : ∀ r ∈ rs, 0 < ‖fun n => divg (fm r) n - b n‖ := by
    intro r hr
    obtain ⟨n, hn⟩ := hcon r hr (fm r) (hfm r)
    exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hn))
      (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (fun n => divg (fm r) n - b n) n)
  obtain ⟨r1, hr1, -⟩ := happ 1 one_pos
  have hrs : rs.Nonempty := ⟨r1, hr1⟩
  set m := rs.inf' hrs fun r => ‖fun n => divg (fm r) n - b n‖
  have hm : 0 < m := (lt_inf'_iff hrs).mpr hpos
  obtain ⟨r, hr, f, hf, hfη⟩ := happ (m / 2) (by positivity)
  have h1 : ‖fun n => divg f n - b n‖ ≤ m / 2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun n => by rw [Real.norm_eq_abs]; exact hfη n
  have h2 := hfmin r f hf
  have h3 : m ≤ ‖fun n => divg (fm r) n - b n‖ := inf'_le _ hr
  linarith

end X1362
