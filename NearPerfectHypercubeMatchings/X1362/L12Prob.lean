import X1362.L12Def

/-!
# Lemma 12: marginals of the pointer sampler

`X1362-proof.md` l. 2568–2601. Under the pointer law with parameters `x`:

* the untruncated sample has exact marginals, `P(sel0 v) = x_v`
  (**`pr_sel0`**), by independence of the parent's pointer from the
  strict-ancestor event `sel0 (par v)`;
* the truncated sample differs from it only when the pointed ancestry contains
  at least `L` ordinary vertices (`sel_ne_sel0`), which has probability at
  most `c^L` when ordinary pointers have probability at most `c`
  (**`pr_oc_le`**); hence `|P(sel v) - x_v| ≤ c^(L-1)` (**`pr_sel_near`**).
-/

namespace X1362

open Finset

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

/-- Strict ancestors. -/
noncomputable def anc (v : V) : Finset V :=
  match h : F.par v with
  | none => ∅
  | some u => insert u (anc u)
termination_by F.dep v
decreasing_by exact F.hdep v u h

lemma anc_root {v : V} (h : F.par v = none) : F.anc v = ∅ := by
  rw [anc]; split
  · rfl
  · rename_i u hu; rw [h] at hu; exact absurd hu (by simp)

lemma anc_par {v u : V} (h : F.par v = some u) : F.anc v = insert u (F.anc u) := by
  rw [anc]; split
  · rename_i hu; rw [h] at hu; exact absurd hu (by simp)
  · rename_i u' hu; rw [h] at hu; cases hu; rfl

lemma dep_lt_of_mem_anc : ∀ (n : ℕ) (v : V), F.dep v = n → ∀ w ∈ F.anc v, F.dep w < F.dep v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn w hw
    rcases hp : F.par v with _ | u
    · rw [F.anc_root hp] at hw; simp at hw
    · rw [F.anc_par hp] at hw
      have hu := F.hdep v u hp
      rcases mem_insert.mp hw with rfl | hw
      · exact hu
      · exact lt_trans (ih (F.dep u) (hn ▸ hu) u rfl w hw) hu

lemma not_mem_anc_self (v : V) : v ∉ F.anc v := fun h => lt_irrefl _ (F.dep_lt_of_mem_anc _ v rfl v h)

lemma ptr_update {ω : V → Option V} {a u : V} (o : Option V) (h : a ≠ u) :
    F.ptr (Function.update ω a o) u = F.ptr ω u := by
  unfold ptr; rw [Function.update_of_ne h.symm]

lemma sel0_update {ω : V → Option V} {a : V} (o : Option V) :
    ∀ (n : ℕ) (v : V), F.dep v = n → a ∉ F.anc v → F.sel0 (Function.update ω a o) v = F.sel0 ω v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn ha
    rcases hp : F.par v with _ | u
    · rw [F.sel0_root hp, F.sel0_root hp]
    · rw [F.anc_par hp, mem_insert, not_or] at ha
      have h1 := F.ptr_update (ω := ω) o (Ne.symm (Ne.symm ha.1))
      have h2 := ih (F.dep u) (hn ▸ F.hdep v u hp) u rfl ha.2
      apply Bool.eq_iff_iff.mpr
      rw [F.sel0_par hp, F.sel0_par hp, h1, h2]

lemma oc_update {ω : V → Option V} {a : V} (o : Option V) :
    ∀ (n : ℕ) (v : V), F.dep v = n → a ∉ F.anc v → F.oc (Function.update ω a o) v = F.oc ω v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn ha
    rcases hp : F.par v with _ | u
    · rw [F.oc_root hp, F.oc_root hp]
    · rw [F.anc_par hp, mem_insert, not_or] at ha
      have h1 := F.ptr_update (ω := ω) o (Ne.symm (Ne.symm ha.1))
      have h2 := ih (F.dep u) (hn ▸ F.hdep v u hp) u rfl ha.2
      rw [F.oc_par hp, F.oc_par hp, h1, h2]

/-! ## The pointer law -/

section law

variable {x : V → ℝ} {c : ℝ}

/-- The parameter conditions. -/
structure Params (F : RForest V) (x : V → ℝ) (c : ℝ) : Prop where
  x0 : ∀ v, 0 ≤ x v
  up1 : ∀ u, F.up x u < 1
  sum_le : ∀ u, ∑ w ∈ F.ch u, x w ≤ 1 - F.up x u
  mand : ∀ u ∈ F.H, ∑ w ∈ F.ch u, x w = 1 - F.up x u
  ord : ∀ u, u ∉ F.H → ∀ w ∈ F.ch u, x w ≤ c * (1 - F.up x u)

variable {F}

lemma plaw_nonneg (hx : F.Params x c) (u : V) (o : Option V) : 0 ≤ F.plaw x u o := by
  have hpos : 0 < 1 - F.up x u := by linarith [hx.up1 u]
  cases o with
  | none =>
    simp only [plaw]
    rw [← sum_div, sub_nonneg, div_le_one hpos]; exact hx.sum_le u
  | some w =>
    simp only [plaw]; split_ifs
    · exact div_nonneg (hx.x0 w) hpos.le
    · exact le_rfl

lemma plaw_sum (u : V) : ∑ o, F.plaw x u o = 1 := by
  rw [Fintype.sum_option]
  simp only [plaw]
  have : ∑ w : V, (if F.par w = some u then x w / (1 - F.up x u) else 0) = ∑ w ∈ F.ch u, x w / (1 - F.up x u) := by
    rw [← sum_filter]; rfl
  rw [this]; ring

open Classical in
lemma pr_ptr (hx : F.Params x c) {u v : V} (hv : F.par v = some u) :
    pPr (F.plaw x) (fun ω => F.ptr ω u = some v) = x v / (1 - F.up x u) := by
  have hupd : ∀ ω : V → Option V, F.ptr (Function.update (fun _ => none) u (ω u)) u = F.ptr ω u := by
    intro ω; unfold ptr; rw [Function.update_self]
  have h := pE_coord (p := F.plaw x) (fun u => plaw_sum u) u
    (fun o => if F.ptr (Function.update (fun _ => none) u o) u = some v then (1 : ℝ) else 0)
  have e : pPr (F.plaw x) (fun ω => F.ptr ω u = some v) = pE (F.plaw x)
      (fun ω => (fun o => if F.ptr (Function.update (fun _ => none) u o) u = some v then (1 : ℝ) else 0) (ω u)) := by
    unfold pPr; congr 1; funext ω
    simp only [hupd]
    by_cases hc : F.ptr ω u = some v <;> simp [hc]
  rw [e, h, Fintype.sum_option]
  have hnone : F.plaw x u none * (if F.ptr (Function.update (fun _ => none) u none) u = some v then (1 : ℝ) else 0) = 0 := by
    by_cases hu : u ∈ F.H
    · have : F.plaw x u none = 0 := by
        simp only [plaw]; rw [← sum_div, hx.mand u hu, div_self (by linarith [hx.up1 u])]; ring
      rw [this, zero_mul]
    · have : F.ptr (Function.update (fun _ => none) u none) u = none := by
        unfold ptr; rw [Function.update_self]; simp [hu]
      rw [this]; simp
  rw [hnone, zero_add]
  rw [sum_eq_single v]
  · have : F.ptr (Function.update (fun _ => none) u (some v)) u = some v := by
      unfold ptr; rw [Function.update_self]; simp [hv]
    rw [this]; simp only [plaw, hv, if_true]; ring
  · intro w _ hw
    by_cases h1 : F.par w = some u
    · have : F.ptr (Function.update (fun _ => none) u (some w)) u = some w := by
        unfold ptr; rw [Function.update_self]; simp [h1]
      rw [this]; simp [hw]
    · simp [plaw, h1]
  · simp

lemma pr_ptr_le (hx : F.Params x c) {u v : V} (hv : F.par v = some u) (hu : u ∉ F.H) :
    pPr (F.plaw x) (fun ω => F.ptr ω u = some v) ≤ c := by
  rw [pr_ptr hx hv]
  have hpos : 0 < 1 - F.up x u := by linarith [hx.up1 u]
  rw [div_le_iff₀ hpos]
  exact hx.ord u hu v (mem_filter.mpr ⟨mem_univ _, hv⟩)

lemma ptr_detBy (u : V) (P : Option V → Prop) : DetBy {u} (fun ω : V → Option V => P (F.ptr ω u)) := by
  intro ω a o ha
  show P (F.ptr (Function.update ω a o) u) ↔ P (F.ptr ω u)
  rw [F.ptr_update o (fun h => ha (by simp [h]))]

lemma sel0_detBy (v : V) (b : Bool) : DetBy (F.anc v) (fun ω : V → Option V => F.sel0 ω v = b) := by
  intro ω a o ha
  show F.sel0 (Function.update ω a o) v = b ↔ F.sel0 ω v = b
  rw [F.sel0_update o _ v rfl ha]

lemma oc_detBy (v : V) (P : ℕ → Prop) : DetBy (F.anc v) (fun ω : V → Option V => P (F.oc ω v)) := by
  intro ω a o ha
  show P (F.oc (Function.update ω a o) v) ↔ P (F.oc ω v)
  rw [F.oc_update o _ v rfl ha]

lemma pPr_not' {E : (V → Option V) → Prop} (hp1 : ∀ i, ∑ o, F.plaw x i o = 1) :
    pPr (F.plaw x) (fun ω => ¬ E ω) = 1 - pPr (F.plaw x) E := by
  have h := pPr_split (p := F.plaw x) (fun _ => True) E
  rw [pPr_true hp1] at h
  have e1 : (fun ω : V → Option V => True ∧ E ω) = E := by funext ω; simp
  have e2 : (fun ω : V → Option V => True ∧ ¬ E ω) = fun ω => ¬ E ω := by funext ω; simp
  rw [e1, e2] at h; linarith

/-- **The untruncated sample has exact marginals.** -/
theorem pr_sel0 (hx : F.Params x c) :
    ∀ (n : ℕ) (v : V), F.dep v = n → pPr (F.plaw x) (fun ω => F.sel0 ω v = true) = F.up x v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn
    rcases hp : F.par v with _ | u
    · have : (fun ω => F.sel0 ω v = true) = fun _ => False := by
        funext ω; rw [F.sel0_root hp]; simp
      rw [this]
      unfold pPr pE; simp [up, hp]
    · have he : (fun ω => F.sel0 ω v = true) = fun ω => F.ptr ω u = some v ∧ F.sel0 ω u = false := by
        funext ω; exact propext (F.sel0_par hp)
      rw [he, pPr_and_indep (fun i => plaw_sum i) (T := {u}) (T' := F.anc u)
        (by rw [disjoint_singleton_left]; exact F.not_mem_anc_self u)
        (F.ptr_detBy u (· = some v)) (F.sel0_detBy u false)]
      have h2 : pPr (F.plaw x) (fun ω => F.sel0 ω u = false) = 1 - F.up x u := by
        have : (fun ω => F.sel0 ω u = false) = fun ω => ¬ (F.sel0 ω u = true) := by
          funext ω; simp
        rw [this, pPr_not' (fun i => plaw_sum i), ih (F.dep u) (hn ▸ F.hdep v u hp) u rfl]
      rw [pr_ptr hx hp, h2, div_mul_cancel₀ _ (by linarith [hx.up1 u])]
      simp [up, hp]

/-- The truncated and untruncated samples differ only on long pointed ancestries. -/
theorem sel_ne_sel0 (L : ℕ) (ω : V → Option V) :
    ∀ (n : ℕ) (v : V), F.dep v = n → F.sel L ω v ≠ F.sel0 ω v → L ≤ F.oc ω v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn hne
    rcases hp : F.par v with _ | u
    · rw [F.sel_root hp, F.sel0_root hp] at hne; exact absurd rfl hne
    · rw [F.oc_par hp]
      by_cases hptr : F.ptr ω u = some v
      · rw [if_pos hptr]
        by_cases hc : F.clip L ω u
        · exact le_add_left hc.2
        · have : F.sel L ω u ≠ F.sel0 ω u := by
            intro heq
            apply hne
            apply Bool.eq_iff_iff.mpr
            rw [F.sel_par hp, F.sel0_par hp, heq]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hc⟩, h.2⟩⟩
          exact le_add_left (ih (F.dep u) (hn ▸ F.hdep v u hp) u rfl this)
      · exfalso
        apply hne
        apply Bool.eq_iff_iff.mpr
        rw [F.sel_par hp, F.sel0_par hp]
        exact ⟨fun h => absurd h.1.1 hptr, fun h => absurd h.1 hptr⟩

/-- **Long pointed ancestries are rare.** -/
theorem pr_oc_le (hx : F.Params x c) (hc0 : 0 ≤ c) :
    ∀ (n : ℕ) (v : V), F.dep v = n → ∀ L : ℕ,
      pPr (F.plaw x) (fun ω => L + (if v ∈ F.H then 0 else 1) ≤ F.oc ω v) ≤ c ^ L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn L
    have hp0 : ∀ i o, 0 ≤ F.plaw x i o := fun i o => plaw_nonneg hx i o
    rcases L with _ | L
    · rw [pow_zero]
      calc _ ≤ pPr (F.plaw x) (fun _ => True) := pPr_mono hp0 (fun _ _ => trivial)
        _ = 1 := pPr_true (fun i => plaw_sum i)
    rcases hp : F.par v with _ | u
    · have : (fun ω => (L + 1) + (if v ∈ F.H then 0 else 1) ≤ F.oc ω v) = fun _ => False := by
        funext ω; rw [F.oc_root hp]; simp only [eq_iff_iff, iff_false, not_le]; split_ifs <;> omega
      rw [this]
      have : pPr (F.plaw x) (fun _ => False) = 0 := by unfold pPr pE; simp
      rw [this]; positivity
    · have hsub : ∀ ω, (L + 1) + (if v ∈ F.H then 0 else 1) ≤ F.oc ω v →
          F.ptr ω u = some v ∧ L + 1 ≤ F.oc ω u := by
        intro ω h
        rw [F.oc_par hp] at h
        split_ifs at h with h1 h2 h2 <;> first | omega | exact ⟨h2, by omega⟩
      have hle := pPr_mono hp0 hsub
      rw [pPr_and_indep (fun i => plaw_sum i) (T := {u}) (T' := F.anc u)
        (by rw [disjoint_singleton_left]; exact F.not_mem_anc_self u)
        (F.ptr_detBy u (· = some v)) (F.oc_detBy u (fun k => L + 1 ≤ k))] at hle
      have hpu : 0 ≤ pPr (F.plaw x) (fun ω => F.ptr ω u = some v) := pPr_nonneg hp0 _
      have hdu := F.hdep v u hp
      by_cases hu : u ∈ F.H
      · have h1 := ih (F.dep u) (hn ▸ hdu) u rfl (L + 1)
        simp only [hu, if_true, add_zero] at h1
        have h2 : pPr (F.plaw x) (fun ω => F.ptr ω u = some v) ≤ 1 := by
          calc _ ≤ pPr (F.plaw x) (fun _ => True) := pPr_mono hp0 (fun _ _ => trivial)
            _ = 1 := pPr_true (fun i => plaw_sum i)
        have h3 : 0 ≤ pPr (F.plaw x) (fun ω => L + 1 ≤ F.oc ω u) := pPr_nonneg hp0 _
        calc _ ≤ _ := hle
          _ ≤ 1 * c ^ (L + 1) := mul_le_mul h2 h1 h3 zero_le_one
          _ = _ := one_mul _
      · have h1 := ih (F.dep u) (hn ▸ hdu) u rfl L
        simp only [hu, if_false] at h1
        have h2 := pr_ptr_le hx hp hu
        have h3 : 0 ≤ pPr (F.plaw x) (fun ω => L + 1 ≤ F.oc ω u) := pPr_nonneg hp0 _
        calc _ ≤ _ := hle
          _ ≤ c * c ^ L := mul_le_mul h2 h1 h3 hc0
          _ = c ^ (L + 1) := by ring

/-- **The truncated marginals are close to the parameters.** -/
theorem pr_sel_near (hx : F.Params x c) (hc0 : 0 ≤ c) (L : ℕ) (v : V) :
    |pPr (F.plaw x) (fun ω => F.sel (L + 1) ω v = true) - F.up x v| ≤ c ^ L := by
  classical
  have hp0 : ∀ i o, 0 ≤ F.plaw x i o := fun i o => plaw_nonneg hx i o
  have hp1 : ∀ i, ∑ o, F.plaw x i o = 1 := fun i => plaw_sum i
  rw [← pr_sel0 hx _ v rfl]
  have hbad : pPr (F.plaw x) (fun ω => F.sel (L + 1) ω v ≠ F.sel0 ω v) ≤ c ^ L := by
    refine le_trans (pPr_mono hp0 fun ω h => ?_) (pr_oc_le hx hc0 _ v rfl L)
    have := F.sel_ne_sel0 (L + 1) ω _ v rfl h
    split_ifs <;> omega
  have key : ∀ (A B : (V → Option V) → Prop), pPr (F.plaw x) A ≤ pPr (F.plaw x) B +
      pPr (F.plaw x) (fun ω => (A ω ↔ ¬ B ω)) := by
    intro A B
    unfold pPr pE
    rw [← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have := pw_nonneg hp0 ω
    by_cases h1 : A ω <;> by_cases h2 : B ω <;> simp [h1, h2] <;> linarith
  have k1 := key (fun ω => F.sel (L + 1) ω v = true) (fun ω => F.sel0 ω v = true)
  have k2 := key (fun ω => F.sel0 ω v = true) (fun ω => F.sel (L + 1) ω v = true)
  have m1 : pPr (F.plaw x) (fun ω => (F.sel (L + 1) ω v = true ↔ ¬ F.sel0 ω v = true)) ≤ c ^ L :=
    le_trans (pPr_mono hp0 fun ω h => by
      intro heq; rw [heq] at h; exact (iff_not_self h).elim) hbad
  have m2 : pPr (F.plaw x) (fun ω => (F.sel0 ω v = true ↔ ¬ F.sel (L + 1) ω v = true)) ≤ c ^ L :=
    le_trans (pPr_mono hp0 fun ω h => by
      intro heq; rw [heq] at h; exact (iff_not_self h).elim) hbad
  rw [abs_le]; constructor <;> linarith

end law

end RForest

end X1362
