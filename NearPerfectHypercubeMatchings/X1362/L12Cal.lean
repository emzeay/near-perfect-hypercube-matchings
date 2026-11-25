import X1362.L12Prob

/-!
# Lemma 12: exact calibration of the marginals

`X1362-proof.md` l. 2618–2630. Let `p` be the target edge weights: positive
(at least `p*`) on edges, weighted degree one at the independent mandatory
set and at most `1 - b` elsewhere, with at most `q` edges at a vertex. On
the box `K` of parameters within `η = min(p*/2, b/(4q))` of `p`, with the
mandatory degree sums fixed to one, the pointer law is valid with ordinary
pointer probabilities at most `c = 1 - b/2` (`params_of_mem`). If `c^L ≤ η`,
the map `x ↦ p + x - m(x)` (`m` the marginals of the truncated sample)
sends `K` to itself, since mandatory vertices are always covered by exactly
one selected edge. Brouwer's theorem gives parameters with exact marginals
`p` (**`calibrate`**).
-/

namespace X1362

open Finset

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

/-- The target conditions. -/
structure Target (F : RForest V) (p : V → ℝ) (b ps : ℝ) (q : ℕ) : Prop where
  p0 : ∀ v, 0 ≤ p v
  pos : ∀ v, (F.par v).isSome → ps ≤ p v
  ps0 : 0 < ps
  b0 : 0 < b
  b1 : b < 1
  mand : ∀ u ∈ F.H, F.up p u + ∑ w ∈ F.ch u, p w = 1
  ord : ∀ u, u ∉ F.H → F.up p u + ∑ w ∈ F.ch u, p w ≤ 1 - b
  indep : ∀ v u, F.par v = some u → ¬ (v ∈ F.H ∧ u ∈ F.H)
  degq : ∀ u, (F.ch u).card + 1 ≤ q
  q1 : 1 ≤ q

/-- The calibration box. -/
def Kbox (p : V → ℝ) (η : ℝ) : Set (V → ℝ) :=
  {x | (∀ v, (F.par v).isSome → |x v - p v| ≤ η) ∧ (∀ v, F.par v = none → x v = p v) ∧
    ∀ u ∈ F.H, F.up x u + ∑ w ∈ F.ch u, x w = 1}

variable {F} {p : V → ℝ} {b ps : ℝ} {q : ℕ}

lemma up_eq {x : V → ℝ} {u : V} (h : (F.par u).isSome) : F.up x u = x u := by simp [up, h]

lemma up_root {x : V → ℝ} {u : V} (h : F.par u = none) : F.up x u = 0 := by simp [up, h]

lemma up_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (u : V) : 0 ≤ F.up x u := by
  unfold up; split_ifs
  · exact hx u
  · exact le_rfl

lemma up_sub_le {x : V → ℝ} {η : ℝ} (hη : 0 ≤ η) (hx : x ∈ F.Kbox p η) (u : V) :
    F.up x u ≤ F.up p u + η := by
  unfold up
  by_cases h : (F.par u).isSome
  · simp only [h, if_true]; have := (abs_le.mp (hx.1 u h)).2; linarith
  · have h' : (F.par u).isSome = false := by simpa using h
    simp only [h']; simp; exact hη

lemma deg_le {x : V → ℝ} {η : ℝ} (hT : F.Target p b ps q) (hη : 0 ≤ η) (hx : x ∈ F.Kbox p η) (u : V) :
    F.up x u + ∑ w ∈ F.ch u, x w ≤ F.up p u + ∑ w ∈ F.ch u, p w + q * η := by
  have h1 := up_sub_le hη hx u
  have h2 : ∑ w ∈ F.ch u, x w ≤ ∑ w ∈ F.ch u, (p w + η) := sum_le_sum fun w hw => by
    have hw' : (F.par w).isSome := by rw [(mem_filter.mp hw).2]; rfl
    have := (abs_le.mp (hx.1 w hw')).2; linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h2
  have h3 : ((F.ch u).card : ℝ) * η + η ≤ q * η := by
    have : ((F.ch u).card : ℝ) + 1 ≤ q := by exact_mod_cast hT.degq u
    nlinarith
  linarith

lemma p_le_par {u : V} (hT : F.Target p b ps q) (h : (F.par u).isSome) : p u ≤ 1 - b := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  have hsum : p u ≤ ∑ v ∈ F.ch w, p v :=
    single_le_sum (f := p) (fun v _ => hT.p0 v) (mem_filter.mpr ⟨mem_univ _, hw⟩)
  have hup := F.up_nonneg hT.p0 w
  by_cases hu : u ∈ F.H
  · have hw' : w ∉ F.H := fun h' => hT.indep u w hw ⟨hu, h'⟩
    linarith [hT.ord w hw']
  · have := hT.ord u hu
    have h0 : 0 ≤ ∑ v ∈ F.ch u, p v := sum_nonneg fun v _ => hT.p0 v
    rw [up_eq h] at this
    by_cases hwH : w ∈ F.H
    · linarith
    · linarith

/-- **The box parameters are valid.** -/
theorem params_of_mem {x : V → ℝ} {η : ℝ} (hT : F.Target p b ps q) (hη : 0 ≤ η) (hηp : η ≤ ps / 2)
    (hηb : η ≤ b / (4 * q)) (hx : x ∈ F.Kbox p η) : F.Params x (1 - b / 2) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hT.q1
  have hqη : q * η ≤ b / 4 := by
    rw [le_div_iff₀ (by positivity)] at hηb; nlinarith
  have hηb4 : η ≤ b / 4 := by nlinarith
  have hx0 : ∀ v, 0 ≤ x v := by
    intro v
    by_cases h : (F.par v).isSome
    · have := (abs_le.mp (hx.1 v h)).1; have := hT.pos v h; linarith [hT.ps0]
    · rw [hx.2.1 v (by simpa using h)]; exact hT.p0 v
  have hup1 : ∀ u, F.up x u < 1 := by
    intro u
    by_cases h : (F.par u).isSome
    · rw [up_eq h]
      have := (abs_le.mp (hx.1 u h)).2; have := p_le_par hT h; linarith [hT.b0]
    · rw [up_root (by simpa using h)]; norm_num
  refine ⟨hx0, hup1, ?_, fun u hu => by linarith [hx.2.2 u hu], ?_⟩
  · intro u
    by_cases hu : u ∈ F.H
    · linarith [hx.2.2 u hu]
    · have := deg_le hT hη hx u; have := hT.ord u hu; linarith [hT.b0]
  · intro u hu w hw
    have h1 := deg_le hT hη hx u
    have h2 := hT.ord u hu
    have h3 : x w ≤ ∑ v ∈ F.ch u, x v := single_le_sum (f := x) (fun v _ => hx0 v) hw
    have h4 := F.up_nonneg hx0 u
    have h5 : 0 ≤ b / 2 * F.up x u := by nlinarith [hT.b0]
    nlinarith

open Classical in
/-- A mandatory vertex is covered by exactly one selected edge. -/
lemma cover_one {L : ℕ} (ω : V → Option V) {u : V} (hu : u ∈ F.H) (hch : (F.ch u).Nonempty) :
    (if F.sel L ω u = true then (1 : ℝ) else 0) + ∑ w ∈ F.ch u, (if F.sel L ω w = true then (1 : ℝ) else 0) = 1 := by
  rcases F.mand_covered (L := L) ω hu hch with hs | ⟨w, hw, hsw⟩
  · rw [if_pos hs]
    have : ∀ w ∈ F.ch u, (if F.sel L ω w = true then (1 : ℝ) else 0) = 0 := by
      intro w hw
      have hpw := (mem_filter.mp hw).2
      rw [if_neg]; intro h; have := F.sel_not_par hpw h; rw [hs] at this; exact absurd this (by simp)
    rw [sum_eq_zero this]; ring
  · have hnu : F.sel L ω u = false := F.sel_not_par hw hsw
    rw [if_neg (by simp [hnu]), zero_add]
    rw [sum_eq_single w]
    · rw [if_pos hsw]
    · intro w' hw' hne
      rw [if_neg]; intro h; exact hne (F.sel_unique (mem_filter.mp hw').2 hw h hsw)
    · intro h; exact absurd (show w ∈ F.ch u from mem_filter.mpr ⟨mem_univ _, hw⟩) h

lemma pE_sum {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [DecidableEq ι]
    (pr : ∀ i, Ω i → ℝ) {J : Type*} (s : Finset J) (Z : J → (∀ i, Ω i) → ℝ) :
    pE pr (fun ω => ∑ j ∈ s, Z j ω) = ∑ j ∈ s, pE pr (Z j) := by
  unfold pE; rw [sum_comm]; exact sum_congr rfl fun ω _ => by rw [mul_sum]

lemma continuous_up' (u : V) : Continuous fun x : V → ℝ => F.up x u := by
  unfold up; split_ifs
  · exact continuous_apply u
  · exact continuous_const

lemma contOn_plaw (i : V) (o : Option V) :
    ContinuousOn (fun x : V → ℝ => F.plaw x i o) {x | ∀ j, F.up x j < 1} := by
  have hden : ContinuousOn (fun x : V → ℝ => 1 - F.up x i) {x | ∀ j, F.up x j < 1} :=
    (continuous_const.sub (continuous_up' i)).continuousOn
  have hne : ∀ x ∈ {x : V → ℝ | ∀ j, F.up x j < 1}, 1 - F.up x i ≠ 0 := fun x hx => by
    have := hx i; linarith
  cases o with
  | none =>
    simp only [plaw]
    exact continuousOn_const.sub (continuousOn_finsetSum _ fun w _ =>
      (continuous_apply w).continuousOn.div hden hne)
  | some w =>
    simp only [plaw]
    split_ifs
    · exact (continuous_apply w).continuousOn.div hden hne
    · exact continuousOn_const

open Classical in
lemma contOn_pPr (E : (V → Option V) → Prop) :
    ContinuousOn (fun x : V → ℝ => pPr (F.plaw x) E) {x | ∀ j, F.up x j < 1} := by
  unfold pPr pE pw
  exact continuousOn_finsetSum _ fun ω _ =>
    (continuousOn_finsetProd _ fun i _ => F.contOn_plaw i (ω i)).mul continuousOn_const

lemma isClosed_Kbox (p : V → ℝ) (η : ℝ) : IsClosed (F.Kbox p η) := by
  have e : F.Kbox p η = {x : V → ℝ | ∀ v, (F.par v).isSome → |x v - p v| ≤ η} ∩
      ({x : V → ℝ | ∀ v, F.par v = none → x v = p v} ∩
        {x : V → ℝ | ∀ u ∈ F.H, F.up x u + ∑ w ∈ F.ch u, x w = 1}) := Set.ext fun x => Iff.rfl
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply v).sub continuous_const).abs continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_eq ((F.continuous_up' u).add (continuous_finsetSum _ fun w _ => continuous_apply w)) continuous_const

lemma isCompact_Kbox (p : V → ℝ) {η : ℝ} (hη : 0 ≤ η) : IsCompact (F.Kbox p η) := by
  apply Metric.isCompact_of_isClosed_isBounded (F.isClosed_Kbox p η)
  refine (Metric.isBounded_closedBall (x := p) (r := η)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff hη]
  intro v
  rw [Real.dist_eq]
  by_cases h : (F.par v).isSome
  · exact hx.1 v h
  · rw [hx.2.1 v (by simpa using h), sub_self, abs_zero]; exact hη

lemma up_comb (x y : V → ℝ) (a b' : ℝ) (u : V) :
    F.up (a • x + b' • y) u = a * F.up x u + b' * F.up y u := by
  unfold up; split_ifs <;> simp

lemma convex_Kbox (p : V → ℝ) (η : ℝ) : Convex ℝ (F.Kbox p η) := by
  intro x hx y hy a b' ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have h1 := hx.1 v hv; have h2 := hy.1 v hv
    have e : (a • x + b' • y) v - p v = a * (x v - p v) + b' * (y v - p v) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : p v = (a + b') * p v := by rw [hab, one_mul]
      linear_combination (-1 : ℝ) * this
    rw [e]
    calc |a * (x v - p v) + b' * (y v - p v)| ≤ |a * (x v - p v)| + |b' * (y v - p v)| := abs_add_le _ _
      _ = a * |x v - p v| + b' * |y v - p v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * η + b' * η := by gcongr
      _ = η := by rw [← add_mul, hab, one_mul]
  · intro v hv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.1 v hv, hy.2.1 v hv]
    rw [← add_mul, hab, one_mul]
  · intro u hu
    rw [up_comb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    have h1 := hx.2.2 u hu; have h2 := hy.2.2 u hu
    linear_combination a * h1 + b' * h2 + hab

open Classical in
/-- The calibration map. -/
noncomputable def Phi (p : V → ℝ) (L : ℕ) (x : V → ℝ) : V → ℝ := fun v =>
  if (F.par v).isSome then p v + x v - pPr (F.plaw x) (fun ω => F.sel (L + 1) ω v = true) else p v

lemma sel_root_pr {x : V → ℝ} {L : ℕ} {v : V} (h : F.par v = none) :
    pPr (F.plaw x) (fun ω => F.sel L ω v = true) = 0 := by
  have : (fun ω => F.sel L ω v = true) = fun _ => False := by
    funext ω; rw [F.sel_root h]; simp
  rw [this]; unfold pPr pE; simp

lemma ch_nonempty (hT : F.Target p b ps q) {u : V} (hu : u ∈ F.H) : (F.ch u).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hm := hT.mand u hu
  rw [h, sum_empty, add_zero] at hm
  by_cases hs : (F.par u).isSome
  · rw [up_eq hs] at hm; have := p_le_par hT hs; linarith [hT.b0]
  · rw [up_root (by simpa using hs)] at hm; norm_num at hm

/-- **Exact calibration** (Lemma 12, marginals). -/
theorem calibrate (hB : BrouwerConvex) (hT : F.Target p b ps q) {η : ℝ} (hη : 0 ≤ η)
    (hηp : η ≤ ps / 2) (hηb : η ≤ b / (4 * q)) {L : ℕ} (hL : (1 - b / 2) ^ L ≤ η) :
    ∃ x, F.Params x (1 - b / 2) ∧
      ∀ v, (F.par v).isSome → pPr (F.plaw x) (fun ω => F.sel (L + 1) ω v = true) = p v := by
  classical
  have hc0 : 0 ≤ 1 - b / 2 := by linarith [hT.b1]
  have hsub : F.Kbox p η ⊆ {x | ∀ j, F.up x j < 1} := fun x hx => (params_of_mem hT hη hηp hηb hx).up1
  have hcont : ContinuousOn (F.Phi p L) (F.Kbox p η) := by
    apply continuousOn_pi.mpr; intro v
    unfold Phi
    by_cases h : (F.par v).isSome
    · simp only [h, if_true]
      exact (continuousOn_const.add (continuous_apply v).continuousOn).sub ((F.contOn_pPr _).mono hsub)
    · simp only [h]; exact continuousOn_const
  have hmaps : Set.MapsTo (F.Phi p L) (F.Kbox p η) (F.Kbox p η) := by
    intro x hx
    have hP := params_of_mem hT hη hηp hηb hx
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp only [Phi, hv, if_true]
      have := pr_sel_near hP hc0 L v
      rw [up_eq hv] at this
      rw [show p v + x v - pPr (F.plaw x) (fun ω => F.sel (L + 1) ω v = true) - p v =
        -(pPr (F.plaw x) (fun ω => F.sel (L + 1) ω v = true) - x v) by ring, abs_neg]
      exact this.trans hL
    · intro v hv; simp [Phi, hv]
    · intro u hu
      have hch := ch_nonempty hT hu
      have hone : pPr (F.plaw x) (fun ω => F.sel (L + 1) ω u = true) +
          ∑ w ∈ F.ch u, pPr (F.plaw x) (fun ω => F.sel (L + 1) ω w = true) = 1 := by
        unfold pPr pE
        rw [sum_comm (s := F.ch u), ← sum_add_distrib]
        refine Eq.trans ?_ (sum_pw_eq_one (p := F.plaw x) (fun i => plaw_sum i))
        refine sum_congr rfl fun ω _ => ?_
        rw [← mul_sum, ← mul_add]
        conv_rhs => rw [← mul_one (pw (F.plaw x) ω)]
        congr 1
        convert cover_one (L := L + 1) ω hu hch using 3
        rename_i w _
        simp only []
        by_cases h : F.sel (L + 1) ω w = true <;> simp [h]
      have hupΦ : F.up (F.Phi p L x) u = F.up p u + F.up x u -
          pPr (F.plaw x) (fun ω => F.sel (L + 1) ω u = true) := by
        by_cases hs : (F.par u).isSome
        · rw [up_eq hs, up_eq hs, up_eq hs]; simp [Phi, hs]
        · have hr : F.par u = none := by simpa using hs
          rw [up_root hr, up_root hr, up_root hr, sel_root_pr hr]; ring
      have hchΦ : ∑ w ∈ F.ch u, F.Phi p L x w = ∑ w ∈ F.ch u, p w + ∑ w ∈ F.ch u, x w -
          ∑ w ∈ F.ch u, pPr (F.plaw x) (fun ω => F.sel (L + 1) ω w = true) := by
        rw [← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun w hw => ?_
        have hw' : (F.par w).isSome := by rw [(mem_filter.mp hw).2]; rfl
        simp [Phi, hw']
      rw [hupΦ, hchΦ]
      have h1 := hT.mand u hu
      have h2 := hx.2.2 u hu
      linarith
  have hne : (F.Kbox p η).Nonempty := ⟨p, fun v _ => by simp; exact hη, fun v _ => rfl, hT.mand⟩
  obtain ⟨x, hx, hfix⟩ := hB V (F.Kbox p η) (F.isCompact_Kbox p hη) (F.convex_Kbox p η) hne _ hcont hmaps
  refine ⟨x, params_of_mem hT hη hηp hηb hx, fun v hv => ?_⟩
  have := congrFun hfix v
  simp only [Phi, hv, if_true] at this
  linarith

end RForest

end X1362
