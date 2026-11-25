import X1362.T14Med
import X1362.T14Exact

/-!
# Selecting a single acyclic support (Theorem 14, step 8)

`X1362-proof.md` l. 2375–2413. With the median level `medv ξ`, the trimmed
capacities depend continuously on the prices (`continuous_ncapP`). The price
bound and the Brouwer step give, for every `η > 0`, prices whose regularized
flow is within `η` of the demands. That flow lies in the box of the fixed
network whose covered preparatory arcs go strictly down the potential
`π = pot ξ` (`ncap_le_fixed`), and `pp` is constant on wholly active pairs
(`pot_mate`). Since there are finitely many such networks, one of them carries
a flow with exact divergence (**`t14_network`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

lemma continuous_pr (v : Lab d) : Continuous fun ξ : Lab d × Bool → ℝ => C.pr ξ v := by
  unfold pr
  by_cases h : C.Cov v
  · by_cases h0 : lpar v = 0
    · simp only [h, h0, if_true]; fun_prop
    · simp only [h, h0, if_true, if_false]; fun_prop
  · simp only [h, if_false]; fun_prop

lemma continuous_med3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun x => med3 (f x) (g x) (h x) := by
  unfold med3; fun_prop

lemma continuous_pot (v : Lab d) : Continuous fun ξ : Lab d × Bool → ℝ => C.pot ξ (medv ξ) v := by
  unfold pot
  by_cases h : C.Cov v ∧ C.Act (C.mate v)
  · simp only [h, and_self, if_true]
    exact continuous_med3 (C.continuous_pr v) (C.continuous_pr _) continuous_medv
  · simp only [h, if_false]; exact C.continuous_pr v

lemma continuous_pcap (Cp κ : ℝ) (x y : Lab d) :
    Continuous fun ξ : Lab d × Bool → ℝ => C.pcap ξ (medv ξ) Cp κ x y := by
  unfold pcap
  by_cases h : C.Hole x ∨ C.Hole y
  · simp only [h, if_true]; exact continuous_const
  · simp only [h, if_false]
    have h1 := C.continuous_pot x
    have h2 := C.continuous_pot y
    fun_prop

lemma continuous_ncapP (β Cp κ : ℝ) (u w : Lab d × Bool) :
    Continuous fun ξ : Lab d × Bool → ℝ => C.ncap β (C.pcap ξ (medv ξ) Cp κ) u w := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, b'⟩ := w
  cases b <;> cases b' <;> simp only [ncap]
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · by_cases h : C.Act a ∧ C.Act c ∧ lpar a = 0 ∧ (labG d).Adj a c ∧ ¬ C.M.Adj a c
    · simp only [h, not_false_eq_true, and_self, if_true]; exact C.continuous_pcap Cp κ a c
    · simp only [h, if_false]; exact continuous_const

lemma pcap_le (ξ : Lab d × Bool → ℝ) {t₀ Cp κ : ℝ} (hCp : 0 ≤ Cp) (x y : Lab d) :
    C.pcap ξ t₀ Cp κ x y ≤ Cp := by
  unfold pcap; split_ifs
  · exact le_rfl
  · exact mul_le_of_le_one_right hCp (min_le_left _ _)

open Classical in
/-- The fixed preparatory capacity of a relation. -/
noncomputable def pcR (Cp : ℝ) (r : Lab d → Lab d → Bool) (x y : Lab d) : ℝ :=
  if C.Hole x ∨ C.Hole y ∨ r x y = true then Cp else 0

lemma ncap_mono {β : ℝ} {pc pc' : Lab d → Lab d → ℝ} (h : ∀ x y, pc x y ≤ pc' x y) (u w : Lab d × Bool) :
    C.ncap β pc u w ≤ C.ncap β pc' u w := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, b'⟩ := w
  cases b <;> cases b' <;> simp only [ncap] <;> split_ifs <;> first | exact le_rfl | exact h _ _

open Classical in
lemma pcap_le_pcR (ξ : Lab d × Bool → ℝ) {t₀ Cp κ : ℝ} (hCp : 0 ≤ Cp) (x y : Lab d) :
    C.pcap ξ t₀ Cp κ x y ≤ C.pcR Cp (fun a b => decide (C.pot ξ t₀ b < C.pot ξ t₀ a)) x y := by
  unfold pcR
  by_cases hh : C.Hole x ∨ C.Hole y
  · rw [if_pos (hh.elim Or.inl fun h => Or.inr (Or.inl h))]
    exact C.pcap_le ξ hCp x y
  · by_cases hlt : C.pot ξ t₀ y < C.pot ξ t₀ x
    · rw [if_pos (Or.inr (Or.inr (by simp [hlt])))]
      exact C.pcap_le ξ hCp x y
    · unfold pcap
      rw [if_neg hh, max_eq_right (by linarith [not_lt.mp hlt]), zero_div, min_eq_right zero_le_one, mul_zero]
      split_ifs <;> first | exact hCp | exact le_rfl

lemma med3_comm (a b c : ℝ) : med3 a b c = med3 b a c := by
  unfold med3; rw [min_comm, max_comm a b]

lemma pot_mate (ξ : Lab d × Bool → ℝ) (t₀ : ℝ) {v : Lab d} (hv : C.Act v) (hc : C.Cov v)
    (hm : C.Act (C.mate v)) : C.pot ξ t₀ (C.mate v) = C.pot ξ t₀ v := by
  unfold pot
  have h1 : C.Cov (C.mate v) ∧ C.Act (C.mate (C.mate v)) := ⟨C.cov_mate hc, by rw [C.mate_mate hc]; exact hv⟩
  simp only [h1, and_self, if_true, hc, hm]
  rw [C.mate_mate hc, med3_comm]

open Classical in
/-- **The network form of Theorem 14.** -/
theorem t14_network (hB : BrouwerFixedPoint) {Cp θ β D : ℝ}
    (hCp : 2 * (Fintype.card (Lab d) : ℝ) ≤ Cp)
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθl : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hRA : 2000 * d * R0 d + 200 * d ≤ D ^ 2) (hRB : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (ka : ℕ) (hka : 0 < ka)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hr : (C.Om.card : ℝ) ≤ θ * ka) (hlogK : logb 2 (64 * d * ka) ≤ d - D / 2) :
    ∃ pp : Lab d → ℝ, (∀ v, C.Act v → C.Cov v → C.Act (C.mate v) → pp (C.mate v) = pp v) ∧
      ∃ f ∈ fbox (C.ncap β (C.pcR Cp (fun a b => decide (pp b < pp a)))),
        ∀ n, divg f n = C.ndem β n := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hDd1 : D / d ≤ 1 := (div_le_one hdr).mpr hDd
  have hsq : (D / d) ^ 2 ≤ 1 := pow_le_one₀ (div_pos hD0 hdr).le hDd1
  have hβ1 : β ≤ 1 := by linarith
  have hCp0 : 0 ≤ Cp := le_trans (by positivity) hCp
  -- the realizable relations
  set rs : Finset (Lab d → Lab d → Bool) := univ.filter fun r => ∃ pp : Lab d → ℝ,
    (∀ v, C.Act v → C.Cov v → C.Act (C.mate v) → pp (C.mate v) = pp v) ∧ r = fun a b => decide (pp b < pp a)
  have hcR : ∀ (r : Lab d → Lab d → Bool) u w, 0 ≤ C.ncap β (C.pcR Cp r) u w := fun r =>
    C.ncap_nonneg hβ1 fun x y => by unfold pcR; split_ifs <;> first | exact hCp0 | exact le_rfl
  obtain ⟨r, hr, f, hf, hdiv⟩ := exact_of_approx rs (fun r => C.ncap β (C.pcR Cp r)) hcR (C.ndem β) (by
    intro η hη
    set L : ℝ := (Fintype.card (Lab d) : ℝ)
    have hL : 0 < L := by simp only [L]; exact_mod_cast Fintype.card_pos
    set Cm : ℝ := Cp + 5
    set S : ℝ := (Fintype.card (Lab d × Bool) : ℝ) ^ 2 * Cm ^ 2
    have hS : 0 < S := by
      have : (0 : ℝ) < Fintype.card (Lab d × Bool) := by exact_mod_cast Fintype.card_pos
      positivity
    set κ : ℝ := η / (4 * (2 * L * L ^ 2))
    have hκ : 0 < κ := by positivity
    set ε : ℝ := η / (4 * S)
    have hε : 0 < ε := by positivity
    have hsmall : 2 * L * (L ^ 2 * κ) + ε * S < η := by
      have e1 : 2 * L * (L ^ 2 * κ) = η / 4 := by simp only [κ]; field_simp
      have e2 : ε * S = η / 4 := by simp only [ε]; field_simp
      linarith
    have hcm : ∀ (ξ : Lab d × Bool → ℝ) u w, C.ncap β (C.pcap ξ (medv ξ) Cp κ) u w ≤ Cm := by
      intro ξ u w
      obtain ⟨a, b⟩ := u; obtain ⟨c, b'⟩ := w
      have h4 : (4 : ℝ) / d ≤ 4 := div_le_self (by norm_num) (by exact_mod_cast hd)
      cases b <;> cases b' <;> simp only [ncap] <;> split_ifs <;>
        first | linarith | (have := C.pcap_le ξ (t₀ := medv ξ) (κ := κ) hCp0 a c; linarith)
    obtain ⟨ξ, hξ⟩ := brouwer_step hB (fun ξ => C.ncap β (C.pcap ξ (medv ξ) Cp κ))
      (fun u w => C.continuous_ncapP β Cp κ u w)
      (fun ξ u w => C.ncap_nonneg hβ1 (C.pcap_nonneg ξ hCp0 hκ) u w) hcm (C.ndem β)
      (fun ξ => C.price_bound ξ hκ hCp (fun t ht => medv_above ξ ht) (fun t ht => medv_below ξ ht)
        hd hθ0 hβ0 hD0 hDd hθl hθs hβs hRA hRB ka hka hka0 hka1 hr hlogK) hε hη hsmall
    refine ⟨fun a b => decide (C.pot ξ (medv ξ) b < C.pot ξ (medv ξ) a), ?_, _, ?_, hξ⟩
    · simp only [rs, mem_filter, mem_univ, true_and]
      exact ⟨fun v => C.pot ξ (medv ξ) v, fun v hv hc hm => C.pot_mate ξ _ hv hc hm, rfl⟩
    · intro u w
      refine ⟨rflow_nonneg (fun u w => C.ncap_nonneg hβ1 (C.pcap_nonneg ξ hCp0 hκ) u w) ξ u w, ?_⟩
      exact (rflow_le _ _ ξ u w).trans (C.ncap_mono (C.pcap_le_pcR ξ hCp0) u w))
  obtain ⟨pp, hpp, rfl⟩ := (mem_filter.mp hr).2
  exact ⟨pp, hpp, f, hf, hdiv⟩

end ErasedChart

end X1362
