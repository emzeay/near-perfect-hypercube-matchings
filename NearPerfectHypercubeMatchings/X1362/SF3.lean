import X1362.SF2
import X1362.PF1

/-!
# Survivor forest, part 3: the exposure identity

`X1362-proof.md` l. 3108–3116. For the old matching `M` and a selected
matching `K` saturating the holes (= the `M`-unmatched vertices), the
exposed flag `[v ∈ exposedBy M K]` equals `1 + [v hole] − deg_K v`
(**`exI_eq`**), with `deg_K v ∈ {0,1}`. For a sign `σ` that is opposite at
the two ends of every `K` edge, the `K` edges inside a set `S` cancel in the
signed sum (**`sum_sig_kdeg`**); hence the signed exposure of `S` is the
signed count of `S`, plus its signed holes, minus the signed number of `K`
edges leaving `S` (**`sum_exI_slab`**). Over everything the signed exposure
vanishes when the signs and the holes are balanced (**`sum_exI_total`**),
so the two slabs have opposite signed exposure (**`sum_exI_compl`**).

**`sum_exI_swG`**: guard switching changes the signed exposure of `S` by
`∑_{u ∈ A} ([a u ∈ S] σ(a u) − [b u ∈ S] σ(b u))`.
-/

set_option linter.unusedSectionVars false

namespace X1362

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The selected degree (`0` or `1` for a matching). -/
noncomputable def kdeg (K : SimpleGraph V) (v : V) : ℤ := if ∃ y, K.Adj v y then 1 else 0

open Classical in
/-- The exposed flag. -/
noncomputable def exI (M K : SimpleGraph V) (v : V) : ℤ := if v ∈ exposedBy M K then 1 else 0

open Classical in
/-- **The exposure identity.** -/
theorem exI_eq (M K : SimpleGraph V) (holes : Finset V) (hH : ∀ v, v ∈ holes ↔ ∀ y, ¬ M.Adj v y)
    (hsat : ∀ h ∈ holes, ∃ u, K.Adj h u) (v : V) :
    exI M K v = 1 + (if v ∈ holes then 1 else 0) - kdeg K v := by
  unfold exI kdeg
  by_cases hv : v ∈ holes
  · have h1 : v ∈ exposedBy M K := mem_exposedBy.mpr fun ⟨⟨y, hy⟩, _⟩ => (hH v).mp hv y hy
    rw [sfP h1, sfP hv, sfP (hsat v hv)]; ring
  · have hM : ∃ y, M.Adj v y := by
      by_contra hc; push Not at hc; exact hv ((hH v).mpr hc)
    rw [sfN hv]
    by_cases hk : ∃ y, K.Adj v y
    · rw [sfN (fun h => mem_exposedBy.mp h ⟨hM, hk⟩), sfP hk]; ring
    · rw [sfP (mem_exposedBy.mpr fun h => hk h.2), sfN hk]; ring

open Classical in
/-- **The selected edges inside `S` cancel** in the signed degree sum. -/
theorem sum_sig_kdeg (K : SimpleGraph V) (hK : IsMatchingGraph K) (σ : V → ℤ)
    (hσ : ∀ x y, K.Adj x y → σ y = - σ x) (S : Finset V) :
    ∑ v ∈ S, σ v * kdeg K v = ∑ v ∈ S, σ v * (if ∃ y, K.Adj v y ∧ y ∉ S then 1 else 0) := by
  have hsplit : ∀ v, kdeg K v = (if ∃ y, K.Adj v y ∧ y ∈ S then 1 else 0) +
      (if ∃ y, K.Adj v y ∧ y ∉ S then 1 else 0) := by
    intro v
    unfold kdeg
    by_cases h : ∃ y, K.Adj v y
    · obtain ⟨y, hy⟩ := h
      rw [sfP ⟨y, hy⟩]
      have uniq : ∀ z, K.Adj v z → z = y := fun z hz => hK _ _ _ hz hy
      by_cases hyS : y ∈ S
      · rw [sfP ⟨y, hy, hyS⟩, sfN]
        · ring
        rintro ⟨z, hz, hzS⟩; exact hzS (uniq z hz ▸ hyS)
      · rw [sfN, sfP ⟨y, hy, hyS⟩]
        · ring
        rintro ⟨z, hz, hzS⟩; exact hyS (uniq z hz ▸ hzS)
    · rw [sfN h, sfN (fun ⟨y, hy, _⟩ => h ⟨y, hy⟩), sfN (fun ⟨y, hy, _⟩ => h ⟨y, hy⟩)]
      ring
  have hin : ∑ v ∈ S, σ v * (if ∃ y, K.Adj v y ∧ y ∈ S then 1 else 0) = 0 := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_involution (fun v hv => ((mem_filter.mp hv).2).choose) ?_ ?_ ?_ ?_
    · intro v hv
      have := ((mem_filter.mp hv).2).choose_spec
      rw [hσ _ _ this.1]; ring
    · intro v hv _ he
      have := ((mem_filter.mp hv).2).choose_spec
      exact this.1.ne he.symm
    · intro v hv
      have := ((mem_filter.mp hv).2).choose_spec
      exact mem_filter.mpr ⟨this.2, v, this.1.symm, (mem_filter.mp hv).1⟩
    · intro v hv
      have h1 := ((mem_filter.mp hv).2).choose_spec
      set y := ((mem_filter.mp hv).2).choose
      have hy : y ∈ S.filter (fun v => ∃ y, K.Adj v y ∧ y ∈ S) :=
        mem_filter.mpr ⟨h1.2, v, h1.1.symm, (mem_filter.mp hv).1⟩
      have h2 := ((mem_filter.mp hy).2).choose_spec
      exact hK _ _ _ h2.1 h1.1.symm
  simp only [hsplit, mul_add, sum_add_distrib, hin, zero_add]

open Classical in
/-- **The signed exposure of a set.** -/
theorem sum_exI_slab (M K : SimpleGraph V) (hK : IsMatchingGraph K) (holes : Finset V)
    (hH : ∀ v, v ∈ holes ↔ ∀ y, ¬ M.Adj v y) (hsat : ∀ h ∈ holes, ∃ u, K.Adj h u)
    (σ : V → ℤ) (hσ : ∀ x y, K.Adj x y → σ y = - σ x) (S : Finset V) :
    ∑ v ∈ S, σ v * exI M K v = ∑ v ∈ S, σ v + ∑ v ∈ S.filter (· ∈ holes), σ v -
      ∑ v ∈ S, σ v * (if ∃ y, K.Adj v y ∧ y ∉ S then 1 else 0) := by
  rw [← sum_sig_kdeg K hK σ hσ S]
  simp only [exI_eq M K holes hH hsat, mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib]
  congr 2
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_filter]

open Classical in
/-- **The total signed exposure vanishes** for balanced signs and holes. -/
theorem sum_exI_total (M K : SimpleGraph V) (hK : IsMatchingGraph K) (holes : Finset V)
    (hH : ∀ v, v ∈ holes ↔ ∀ y, ¬ M.Adj v y) (hsat : ∀ h ∈ holes, ∃ u, K.Adj h u)
    (σ : V → ℤ) (hσ : ∀ x y, K.Adj x y → σ y = - σ x)
    (hσ0 : ∑ v, σ v = 0) (hσH : ∑ v ∈ holes, σ v = 0) :
    ∑ v, σ v * exI M K v = 0 := by
  rw [sum_exI_slab M K hK holes hH hsat σ hσ univ, hσ0, filter_mem_eq_inter, univ_inter, hσH]
  simp

open Classical in
/-- **Opposite slabs**: the signed exposures of `S` and of its complement are opposite. -/
theorem sum_exI_compl (M K : SimpleGraph V) (hK : IsMatchingGraph K) (holes : Finset V)
    (hH : ∀ v, v ∈ holes ↔ ∀ y, ¬ M.Adj v y) (hsat : ∀ h ∈ holes, ∃ u, K.Adj h u)
    (σ : V → ℤ) (hσ : ∀ x y, K.Adj x y → σ y = - σ x)
    (hσ0 : ∑ v, σ v = 0) (hσH : ∑ v ∈ holes, σ v = 0) (p : V → Prop) [DecidablePred p] :
    ∑ v ∈ univ.filter (fun v => ¬ p v), σ v * exI M K v =
      - ∑ v ∈ univ.filter p, σ v * exI M K v := by
  have h := sum_exI_total M K hK holes hH hsat σ hσ hσ0 hσH
  rw [← sum_filter_add_sum_filter_not univ p] at h
  linarith

open Classical in
/-- The exposed flag only depends on the matchedness. -/
lemma exI_congr {M K K' : SimpleGraph V} {v : V} (h : (∃ y, K'.Adj v y) ↔ (∃ y, K.Adj v y)) :
    exI M K' v = exI M K v := by
  unfold exI
  have : v ∈ exposedBy M K' ↔ v ∈ exposedBy M K := by
    rw [mem_exposedBy, mem_exposedBy, h]
  by_cases hv : v ∈ exposedBy M K
  · rw [sfP hv, sfP (this.mpr hv)]
  · rw [sfN hv, sfN (fun h' => hv (this.mp h'))]

open Classical in
/-- **The effect of guard switching on the signed exposure of a set.** -/
theorem sum_exI_swG (M K : SimpleGraph V) (holes A : Finset V) (a b : V → V)
    (hH : ∀ v, v ∈ holes ↔ ∀ y, ¬ M.Adj v y)
    (hK : IsMatchingGraph K) (hAh : A ⊆ holes) (ha : ∀ u ∈ A, K.Adj u (a u))
    (hah : ∀ u ∈ A, a u ∉ holes) (hbh : ∀ u ∈ A, b u ∉ holes)
    (hbK : ∀ u ∈ A, ∀ z, ¬ K.Adj (b u) z)
    (hbinj : ∀ u ∈ A, ∀ w ∈ A, b u = b w → u = w) (σ : V → ℤ) (S : Finset V) :
    ∑ v ∈ S, σ v * exI M (swG K A a b) v = ∑ v ∈ S, σ v * exI M K v +
      ∑ u ∈ A, ((if a u ∈ S then σ (a u) else 0) - (if b u ∈ S then σ (b u) else 0)) := by
  set K' := swG K A a b
  have hcov : ∀ v, v ∉ holes → ∃ y, M.Adj v y := by
    intro v hv; by_contra hc; push Not at hc; exact hv ((hH v).mpr hc)
  have hbne : ∀ u ∈ A, u ≠ b u := fun u hu he => hbh u hu (he ▸ hAh hu)
  have hK'b : ∀ u ∈ A, K'.Adj u (b u) := fun u hu => ⟨hbne u hu, Or.inr (Or.inl ⟨hu, rfl⟩)⟩
  have hK'a : ∀ u ∈ A, ∀ z, ¬ K'.Adj (a u) z := by
    rintro u hu z ⟨-, h⟩
    rcases h with ⟨h1, -, h3⟩ | ⟨hx, -⟩ | ⟨hz, he⟩
    · have : z = u := hK _ _ _ h1 (ha u hu).symm
      subst this
      exact h3 ⟨hu, rfl⟩
    · exact hah u hu (hAh hx)
    · exact hbK z hz u (he ▸ (ha u hu).symm)
  have hainj : ∀ u ∈ A, ∀ w ∈ A, a u = a w → u = w := fun u hu w hw he =>
    hK _ _ _ (ha u hu).symm (he ▸ (ha w hw).symm)
  -- pointwise change
  have hpt : ∀ v, exI M K' v - exI M K v =
      (if v ∈ A.image a then 1 else 0) - (if v ∈ A.image b then 1 else 0) := by
    intro v
    by_cases hva : v ∈ A.image a
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hva
      have hvb : a u ∉ A.image b := by
        intro h; obtain ⟨w, hw, he⟩ := mem_image.mp h
        exact hbK w hw u (he ▸ (ha u hu).symm)
      rw [sfP hva, sfN hvb]
      unfold exI
      rw [sfP (mem_exposedBy.mpr fun h => (let ⟨z, hz⟩ := h.2; hK'a u hu z hz)),
        sfN (fun h => mem_exposedBy.mp h ⟨hcov _ (hah u hu), u, (ha u hu).symm⟩)]
    · by_cases hvb : v ∈ A.image b
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hvb
        rw [sfN hva, sfP hvb]
        unfold exI
        rw [sfN (fun h => mem_exposedBy.mp h ⟨hcov _ (hbh u hu), u, (hK'b u hu).symm⟩),
          sfP (mem_exposedBy.mpr fun h => (let ⟨z, hz⟩ := h.2; hbK u hu z hz))]
      · rw [sfN hva, sfN hvb]
        by_cases hvA : v ∈ A
        · have hv : v ∈ holes := hAh hvA
          unfold exI
          have e1 : v ∈ exposedBy M K' := mem_exposedBy.mpr fun ⟨⟨y, hy⟩, _⟩ => (hH v).mp hv y hy
          have e2 : v ∈ exposedBy M K := mem_exposedBy.mpr fun ⟨⟨y, hy⟩, _⟩ => (hH v).mp hv y hy
          rw [sfP e1, sfP e2]; ring
        · have hun : ∀ y, (K'.Adj v y ↔ K.Adj v y) := by
            intro y
            constructor
            · rintro ⟨-, h1 | ⟨hx, -⟩ | ⟨hy, he⟩⟩
              · exact h1.1
              · exact absurd hx hvA
              · exact absurd (mem_image.mpr ⟨y, hy, he.symm⟩) hvb
            · intro hy
              refine ⟨hy.ne, Or.inl ⟨hy, fun h => hvA h.1, ?_⟩⟩
              rintro ⟨hyA, he⟩
              exact hva (mem_image.mpr ⟨y, hyA, he.symm⟩)
          rw [exI_congr (exists_congr hun)]; ring
  have hsum : ∑ v ∈ S, σ v * exI M K' v - ∑ v ∈ S, σ v * exI M K v =
      ∑ v ∈ S, σ v * (if v ∈ A.image a then 1 else 0) - ∑ v ∈ S, σ v * (if v ∈ A.image b then 1 else 0) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_sub, ← mul_sub, hpt]
  have himg : ∀ f : V → V, (∀ u ∈ A, ∀ w ∈ A, f u = f w → u = w) →
      ∑ v ∈ S, σ v * (if v ∈ A.image f then 1 else 0) = ∑ u ∈ A, if f u ∈ S then σ (f u) else 0 := by
    intro f hf
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, ← sum_filter]
    have e : S.filter (· ∈ A.image f) = (A.filter fun u => f u ∈ S).image f := by
      ext v
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hvS, u, hu, rfl⟩; exact ⟨u, ⟨hu, hvS⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hvS⟩, rfl⟩; exact ⟨hvS, u, hu, rfl⟩
    rw [e, sum_image]
    intro u hu w hw he
    exact hf u (mem_filter.mp hu).1 w (mem_filter.mp hw).1 he
  rw [himg a hainj, himg b hbinj] at hsum
  rw [sum_sub_distrib]
  linarith

end X1362
