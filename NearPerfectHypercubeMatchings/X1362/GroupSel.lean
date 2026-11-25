import X1362.L12Test

/-!
# Selecting groups with spread footprints

`X1362-proof.md` l. 2943–2962. Candidates `c ∈ K` have footprints `F c` of
at most `f` tags; every tag lies in at most `μ` footprints; the test at a tag
`t` counts the selected footprint tags in its neighbourhood `N t` (at most
`D` tags; every tag lies in at most `D` neighbourhoods). Select candidates
independently with probability `ρ`, then discard every selected candidate
involved in an overloaded test (gload above `Θ`). All loads of the survivors
are at most `Θ` (`load_Sfin_le`), and the expected number of survivors is at
least `ρ|K|(1 - fD·exp(-2(Θ - f - ρμD)²/(f²μD)))`, so some outcome has at
least that many (**`group_select`**).
-/

namespace X1362

open Finset Real

variable {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

/-- Bernoulli seeds. -/
noncomputable def bern (ρ : ℝ) (_ : ι) (b : Bool) : ℝ := if b then ρ else 1 - ρ

lemma bern_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (c : ι) (b : Bool) : 0 ≤ bern ρ c b := by
  unfold bern; split_ifs <;> linarith

lemma bern_sum (ρ : ℝ) (c : ι) : ∑ b, bern (ι := ι) ρ c b = 1 := by
  simp [bern, Fintype.sum_bool]

variable (K : Finset ι) (F : ι → Finset T) (N : T → Finset T)

open Classical in
/-- The gload of a set of candidates at a tag. -/
noncomputable def gload (S : Finset ι) (t : T) : ℝ := ∑ c ∈ S, ((F c ∩ N t).card : ℝ)

open Classical in
noncomputable def selS (ω : ι → Bool) : Finset ι := K.filter fun c => ω c = true

open Classical in
/-- Tests involving a candidate. -/
noncomputable def invT (c : ι) : Finset T := univ.filter fun t => (F c ∩ N t).Nonempty

open Classical in
/-- The surviving candidates. -/
noncomputable def Sfin (Θ : ℝ) (ω : ι → Bool) : Finset ι :=
  (selS K ω).filter fun c => ∀ t ∈ invT F N c, ¬ Θ < gload F N (selS K ω) t

lemma load_mono {S S' : Finset ι} (h : S ⊆ S') (t : T) : gload F N S t ≤ gload F N S' t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.cast_nonneg _

lemma load_Sfin_le {Θ : ℝ} (hΘ : 0 ≤ Θ) (ω : ι → Bool) (t : T) : gload F N (Sfin K F N Θ ω) t ≤ Θ := by
  classical
  by_cases hb : Θ < gload F N (selS K ω) t
  · have : gload F N (Sfin K F N Θ ω) t = 0 := by
      unfold gload
      refine sum_eq_zero fun c hc => ?_
      have hc' := (mem_filter.mp hc).2
      by_contra hne
      have hne' : (F c ∩ N t).Nonempty := card_pos.mp (by exact_mod_cast Nat.pos_of_ne_zero (by
        intro h0; exact hne (by rw [h0]; simp)))
      exact hc' t (mem_filter.mpr ⟨mem_univ _, hne'⟩) hb
    rw [this]; exact hΘ
  · exact (load_mono F N (filter_subset _ _) t).trans (not_lt.mp hb)

open Classical in
lemma card_Sfin_ge (Θ : ℝ) (ω : ι → Bool) :
    ((selS K ω).card : ℝ) - ∑ c ∈ K, ∑ t ∈ invT F N c,
      (if ω c = true ∧ Θ < gload F N (selS K ω) t then (1 : ℝ) else 0) ≤ (Sfin K F N Θ ω).card := by
  have hsplit := card_filter_add_card_filter_not (s := selS K ω)
    (fun c => ∀ t ∈ invT F N c, ¬ Θ < gload F N (selS K ω) t)
  have hbad : (((selS K ω).filter fun c => ¬ ∀ t ∈ invT F N c, ¬ Θ < gload F N (selS K ω) t).card : ℝ) ≤
      ∑ c ∈ K, ∑ t ∈ invT F N c, (if ω c = true ∧ Θ < gload F N (selS K ω) t then (1 : ℝ) else 0) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    calc ∑ c ∈ (selS K ω).filter (fun c => ¬ ∀ t ∈ invT F N c, ¬ Θ < gload F N (selS K ω) t), ((1 : ℕ) : ℝ)
        ≤ ∑ c ∈ (selS K ω).filter (fun c => ¬ ∀ t ∈ invT F N c, ¬ Θ < gload F N (selS K ω) t),
            ∑ t ∈ invT F N c, (if ω c = true ∧ Θ < gload F N (selS K ω) t then (1 : ℝ) else 0) := by
          refine sum_le_sum fun c hc => ?_
          obtain ⟨hcs, hcb⟩ := mem_filter.mp hc
          push Not at hcb
          obtain ⟨t, ht, htb⟩ := hcb
          have hωc : ω c = true := (mem_filter.mp hcs).2
          calc ((1 : ℕ) : ℝ) = if ω c = true ∧ Θ < gload F N (selS K ω) t then 1 else 0 := by
                rw [if_pos ⟨hωc, htb⟩]; simp
            _ ≤ _ := single_le_sum (f := fun t => if ω c = true ∧ Θ < gload F N (selS K ω) t then (1 : ℝ) else 0)
                (fun t _ => by split_ifs <;> norm_num) ht
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun c hc => (mem_filter.mp (mem_filter.mp hc).1).1)
          (fun c _ _ => sum_nonneg fun t _ => by split_ifs <;> norm_num)
  have : ((selS K ω).card : ℝ) = (Sfin K F N Θ ω).card +
      ((selS K ω).filter fun c => ¬ ∀ t ∈ invT F N c, ¬ Θ < gload F N (selS K ω) t).card := by
    unfold Sfin; exact_mod_cast hsplit.symm
  linarith

/-! ## Probability -/

lemma exists_ge_of_pE {p : ι → Bool → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    {X : (ι → Bool) → ℝ} {v : ℝ} (h : v ≤ pE p X) : ∃ ω, v ≤ X ω := by
  by_contra hno
  push Not at hno
  obtain ⟨ω, hω⟩ : ∃ ω, 0 < pw p ω := by
    by_contra h'
    push Not at h'
    have : ∑ ω, pw p ω ≤ 0 := sum_nonpos fun ω _ => h' ω
    linarith [sum_pw_eq_one hp1]
  have hlt : ∑ ω, pw p ω * X ω < ∑ ω, pw p ω * v := by
    apply sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hno ω).le (pw_nonneg hp0 ω))
    exact ⟨ω, mem_univ _, mul_lt_mul_of_pos_left (hno ω) hω⟩
  rw [← sum_mul, sum_pw_eq_one hp1, one_mul] at hlt
  unfold pE at h
  linarith

open Classical in
lemma gload_eq (S : Finset ι) (ω : ι → Bool) (t : T) :
    gload F N (selS S ω) t = ∑ c ∈ S, (if ω c = true then ((F c ∩ N t).card : ℝ) else 0) := by
  unfold gload selS; rw [sum_filter]

open Classical in
lemma pE_ind_coord {ρ : ℝ} (c : ι) :
    pE (bern (ι := ι) ρ) (fun ω => if ω c = true then (1 : ℝ) else 0) = ρ := by
  have := pE_coord (p := bern (ι := ι) ρ) (fun i => bern_sum ρ i) c (fun b => if b = true then (1 : ℝ) else 0)
  rw [this]; simp [bern, Fintype.sum_bool]

open Classical in
/-- **The tail of a load, avoiding one candidate.** -/
lemma load_tail {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (K' : Finset ι) (t : T) {f μ D s : ℝ}
    (hs : 0 < s) (hf : 0 ≤ f) (hfoot : ∀ c ∈ K', ((F c ∩ N t).card : ℝ) ≤ f)
    (hsum : ∑ c ∈ K', ((F c ∩ N t).card : ℝ) ≤ μ * D) (hfμD : 0 < f * (μ * D)) :
    pE (bern (ι := ι) ρ) (fun ω => if ρ * (μ * D) + s < gload F N (selS K' ω) t then (1 : ℝ) else 0) ≤
      exp (-2 * s ^ 2 / (f * (μ * D))) := by
  set p := bern (ι := ι) ρ
  have hp0 : ∀ i x, 0 ≤ p i x := fun i x => bern_nonneg h0 h1 i x
  have hp1 : ∀ i, ∑ x, p i x = 1 := fun i => bern_sum ρ i
  set a : ι → ℝ := fun c => ((F c ∩ N t).card : ℝ)
  set Z : (ι → Bool) → ℝ := fun ω => gload F N (selS K' ω) t
  have hZ : ∀ ω, Z ω = ∑ c ∈ K', (if ω c = true then a c else 0) := fun ω => gload_eq F N K' ω t
  set cv : ι → ℝ := fun c => if c ∈ K' then a c else 0
  have hEZ : pE p Z ≤ ρ * (μ * D) := by
    have : pE p Z = ∑ c ∈ K', ρ * a c := by
      rw [show Z = fun ω => ∑ c ∈ K', (if ω c = true then a c else 0) from funext hZ, RForest.pE_sum]
      refine sum_congr rfl fun c _ => ?_
      have := pE_ind_coord (ι := ι) (ρ := ρ) c
      rw [show (fun ω : ι → Bool => if ω c = true then a c else 0) =
        fun ω => a c * (if ω c = true then (1 : ℝ) else 0) from funext fun ω => by split_ifs <;> simp]
      rw [pE_mul_const, this]; ring
    rw [this, ← mul_sum]; exact mul_le_mul_of_nonneg_left hsum h0
  have hbd : BDiff cv Z := by
    intro ω c'' b
    rw [hZ, hZ, ← sum_sub_distrib]
    by_cases hc : c'' ∈ K'
    · rw [← add_sum_erase _ _ hc]
      have hrest : ∑ x ∈ K'.erase c'', ((if Function.update ω c'' b x = true then a x else 0) -
          (if ω x = true then a x else 0)) = 0 :=
        sum_eq_zero fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]; ring
      rw [hrest, add_zero]
      simp only [cv, if_pos hc, Function.update_self]
      have ha0 : 0 ≤ a c'' := Nat.cast_nonneg _
      split_ifs <;> simp [abs_of_nonneg ha0, ha0]
    · have : ∑ x ∈ K', ((if Function.update ω c'' b x = true then a x else 0) -
          (if ω x = true then a x else 0)) = 0 :=
        sum_eq_zero fun x hx => by rw [Function.update_of_ne (fun h => hc (by rw [← h]; exact hx))]; ring
      rw [this]; simp [cv, hc]
  have hC : ∑ c, cv c ^ 2 ≤ f * (μ * D) := by
    have : ∑ c, cv c ^ 2 = ∑ c ∈ K', a c ^ 2 := by
      simp only [cv]
      rw [← sum_filter_add_sum_filter_not univ (fun c => c ∈ K')]
      rw [sum_eq_zero (s := univ.filter fun c => ¬ c ∈ K') fun c hc => by
        rw [if_neg (mem_filter.mp hc).2]; ring, add_zero]
      exact sum_congr (by ext; simp) fun c hc => by rw [if_pos hc]
    rw [this]
    calc ∑ c ∈ K', a c ^ 2 ≤ ∑ c ∈ K', f * a c := sum_le_sum fun c hc => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (hfoot c hc) (Nat.cast_nonneg _)
      _ = f * ∑ c ∈ K', a c := by rw [mul_sum]
      _ ≤ f * (μ * D) := mul_le_mul_of_nonneg_left hsum hf
  have hle : pE p (fun ω => if ρ * (μ * D) + s < Z ω then (1 : ℝ) else 0) ≤
      pE p (fun ω => if s ≤ Z ω - pE p Z then (1 : ℝ) else 0) :=
    pE_mono hp0 fun ω => by
      by_cases h1' : ρ * (μ * D) + s < Z ω
      · rw [if_pos h1', if_pos (by linarith)]
      · rw [if_neg h1']; split_ifs <;> norm_num
  rcases (sum_nonneg fun c (_ : c ∈ univ) => sq_nonneg (cv c)).eq_or_lt with hC0 | hCpos
  · -- no candidate meets the neighbourhood: the load vanishes
    have hz : ∀ ω, Z ω = 0 := by
      intro ω; rw [hZ]
      refine sum_eq_zero fun c hc => ?_
      have : cv c = 0 := by
        have := (sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (cv c)).mp hC0.symm c (mem_univ _)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      simp only [cv, if_pos hc] at this; rw [this]; split_ifs <;> rfl
    have : (fun ω => if ρ * (μ * D) + s < gload F N (selS K' ω) t then (1 : ℝ) else 0) = fun _ => 0 := by
      funext ω; have := hz ω; simp only [Z] at this; rw [this]
      have hμD : 0 < μ * D := by
        by_contra h; push Not at h; have := mul_nonpos_of_nonneg_of_nonpos hf h; linarith
      have hpos : 0 ≤ ρ * (μ * D) := mul_nonneg h0 hμD.le
      rw [if_neg (by linarith)]
    rw [this]; unfold pE; simp; positivity
  · have hmc := mcdiarmid hp0 hp1 hbd hs hCpos
    refine hle.trans (hmc.trans ?_)
    apply exp_le_exp.mpr
    have h2s : 0 ≤ 2 * s ^ 2 := by positivity
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left h2s hCpos hC

open Classical in
lemma sum_inter_le (K' : Finset ι) (t : T) {μ D : ℕ} (hmult : ∀ t', (K'.filter fun c => t' ∈ F c).card ≤ μ)
    (hNt : (N t).card ≤ D) : ∑ c ∈ K', ((F c ∩ N t).card : ℝ) ≤ μ * D := by
  have : ∑ c ∈ K', ((F c ∩ N t).card : ℝ) = ∑ t' ∈ N t, ((K'.filter fun c => t' ∈ F c).card : ℝ) := by
    have h1 : ∀ c, ((F c ∩ N t).card : ℝ) = ∑ t' ∈ N t, (if t' ∈ F c then (1 : ℝ) else 0) := by
      intro c; rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext t'; simp [and_comm]
    simp only [h1]; rw [sum_comm]
    refine sum_congr rfl fun t' _ => ?_
    rw [← sum_filter]; simp
  rw [this]
  calc ∑ t' ∈ N t, ((K'.filter fun c => t' ∈ F c).card : ℝ) ≤ ∑ t' ∈ N t, (μ : ℝ) :=
        sum_le_sum fun t' _ => by exact_mod_cast hmult t'
    _ = (N t).card * μ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ D * μ := by gcongr
    _ = μ * D := by ring

lemma pE_sub {p : ι → Bool → ℝ} (X Y : (ι → Bool) → ℝ) :
    pE p (fun ω => X ω - Y ω) = pE p X - pE p Y := by
  unfold pE; rw [← sum_sub_distrib]; exact sum_congr rfl fun ω _ => by ring

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Group selection.** -/
theorem group_select {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (Θ : ℝ) {f μ D : ℕ}
    (hfoot : ∀ c ∈ K, (F c).card ≤ f) (hmult : ∀ t', (K.filter fun c => t' ∈ F c).card ≤ μ)
    (hNt : ∀ t, (N t).card ≤ D) (hNin : ∀ t', (univ.filter fun t => t' ∈ N t).card ≤ D)
    (hs : 0 < Θ - f - ρ * (μ * D)) (hpos : 0 < (f : ℝ) * (μ * D)) :
    ∃ ω : ι → Bool, (∀ t, gload F N (Sfin K F N Θ ω) t ≤ Θ) ∧
      ρ * K.card * (1 - f * D * exp (-2 * (Θ - f - ρ * (μ * D)) ^ 2 / (f * (μ * D)))) ≤
        (Sfin K F N Θ ω).card := by
  set p := bern (ι := ι) ρ
  have hp0 : ∀ i x, 0 ≤ p i x := fun i x => bern_nonneg h0 h1 i x
  have hp1 : ∀ i, ∑ x, p i x = 1 := fun i => bern_sum ρ i
  set sθ := Θ - f - ρ * (μ * D)
  set ex := exp (-2 * sθ ^ 2 / (f * (μ * D)))
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  have hμD : (0 : ℝ) ≤ μ * D := by positivity
  have hΘ : 0 ≤ Θ := by have := mul_nonneg h0 hμD; linarith
  -- one bad pair
  have hpair : ∀ c ∈ K, ∀ t, pE p (fun ω => if ω c = true ∧ Θ < gload F N (selS K ω) t then (1 : ℝ) else 0) ≤
      ρ * ex := by
    intro c hc t
    set A : (ι → Bool) → ℝ := fun ω => if ω c = true then 1 else 0
    set B : (ι → Bool) → ℝ := fun ω =>
      if ρ * (μ * D) + sθ < gload F N (selS (K.erase c) ω) t then 1 else 0
    have hfc : ((F c ∩ N t).card : ℝ) ≤ f := by
      exact_mod_cast (card_le_card inter_subset_left).trans (hfoot c hc)
    have hpt : ∀ ω, (if ω c = true ∧ Θ < gload F N (selS K ω) t then (1 : ℝ) else 0) ≤ A ω * B ω := by
      intro ω
      by_cases hb : ω c = true ∧ Θ < gload F N (selS K ω) t
      · rw [if_pos hb]
        have hsplit : gload F N (selS K ω) t ≤ gload F N (selS (K.erase c) ω) t + ((F c ∩ N t).card : ℝ) := by
          rw [gload_eq, gload_eq, ← add_sum_erase _ _ hc]
          have : (if ω c = true then ((F c ∩ N t).card : ℝ) else 0) ≤ ((F c ∩ N t).card : ℝ) := by
            split_ifs <;> simp
          linarith
        simp only [A, B, if_pos hb.1, one_mul]
        rw [if_pos (by linarith [hb.2])]
      · rw [if_neg hb]; simp only [A, B]; split_ifs <;> norm_num
    have hA : DependsOn {c} A := by
      intro ω a b ha
      simp only [A, Function.update_of_ne (fun h : c = a => ha (by rw [h]; exact mem_singleton_self a))]
    have hB : DependsOn (K.erase c) B := by
      intro ω a b ha
      simp only [B, gload_eq]
      congr 2
      exact sum_congr rfl fun x hx => by rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hx))]
    have hind := pE_mul_indep hp1 hA (K.erase c) B (by rw [disjoint_singleton_right]; exact notMem_erase c K) hB
    have hEA : pE p A = ρ := pE_ind_coord c
    have hEB : pE p B ≤ ex := load_tail F N h0 h1 (K.erase c) t hs hf0
      (fun c' hc' => by exact_mod_cast (card_le_card inter_subset_left).trans (hfoot c' (mem_of_mem_erase hc')))
      (sum_inter_le F N (K.erase c) t (fun t' => (card_le_card (filter_subset_filter _ (erase_subset c K))).trans
        (hmult t')) (hNt t)) hpos
    calc _ ≤ pE p (fun ω => A ω * B ω) := pE_mono hp0 hpt
      _ = pE p A * pE p B := hind
      _ ≤ ρ * ex := by rw [hEA]; exact mul_le_mul_of_nonneg_left hEB h0
  -- the number of tests involving a candidate
  have hinv : ∀ c ∈ K, ((invT F N c).card : ℝ) ≤ f * D := by
    intro c hc
    have hsub : invT F N c ⊆ (F c).biUnion fun t' => univ.filter fun t => t' ∈ N t := by
      intro t ht
      obtain ⟨t', ht'⟩ := (mem_filter.mp ht).2
      exact mem_biUnion.mpr ⟨t', (mem_inter.mp ht').1, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp ht').2⟩⟩
    have := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ t' ∈ F c, (univ.filter fun t => t' ∈ N t).card ≤ (F c).card * D := by
      calc _ ≤ ∑ t' ∈ F c, D := sum_le_sum fun t' _ => hNin t'
        _ = (F c).card * D := by rw [sum_const, smul_eq_mul]
    have h3 : (invT F N c).card ≤ f * D := le_trans this (le_trans h2 (Nat.mul_le_mul_right D (hfoot c hc)))
    exact_mod_cast h3
  -- the expectation
  have hEsel : pE p (fun ω => ((selS K ω).card : ℝ)) = ρ * K.card := by
    have : (fun ω => ((selS K ω).card : ℝ)) = fun ω => ∑ c ∈ K, (if ω c = true then (1 : ℝ) else 0) := by
      funext ω; unfold selS; rw [card_filter]; push_cast; rfl
    rw [this, RForest.pE_sum]
    rw [sum_congr rfl fun c _ => pE_ind_coord c, sum_const, nsmul_eq_mul]; ring
  have hEbad : pE p (fun ω => ∑ c ∈ K, ∑ t ∈ invT F N c,
      (if ω c = true ∧ Θ < gload F N (selS K ω) t then (1 : ℝ) else 0)) ≤ K.card * (f * D * (ρ * ex)) := by
    rw [RForest.pE_sum]
    calc ∑ c ∈ K, pE p (fun ω => ∑ t ∈ invT F N c,
          (if ω c = true ∧ Θ < gload F N (selS K ω) t then (1 : ℝ) else 0))
        ≤ ∑ c ∈ K, (f * D * (ρ * ex)) := by
          refine sum_le_sum fun c hc => ?_
          rw [RForest.pE_sum]
          calc ∑ t ∈ invT F N c, pE p (fun ω =>
                (if ω c = true ∧ Θ < gload F N (selS K ω) t then (1 : ℝ) else 0))
              ≤ ∑ t ∈ invT F N c, ρ * ex := sum_le_sum fun t _ => hpair c hc t
            _ = (invT F N c).card * (ρ * ex) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ f * D * (ρ * ex) := mul_le_mul_of_nonneg_right (hinv c hc) (by positivity)
      _ = K.card * (f * D * (ρ * ex)) := by rw [sum_const, nsmul_eq_mul]
  have hE : ρ * K.card * (1 - f * D * ex) ≤ pE p (fun ω => ((Sfin K F N Θ ω).card : ℝ)) := by
    have hmono := pE_mono hp0 (fun ω => card_Sfin_ge K F N Θ ω)
    rw [pE_sub, hEsel] at hmono
    nlinarith
  obtain ⟨ω, hω⟩ := exists_ge_of_pE hp0 hp1 hE
  exact ⟨ω, fun t => load_Sfin_le K F N hΘ ω t, hω⟩

end X1362
