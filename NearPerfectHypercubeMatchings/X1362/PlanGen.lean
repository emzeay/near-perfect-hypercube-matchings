import X1362.RouteCut

/-!
# Request planning over an arbitrary row type

A copy of `RequestCount`, `CorrectionFlow`, `PlanTools` and `RequestPlan1–3`,
with rows indexed by any finite type `ι` instead of `Q_d`. Every
declaration has the suffix `G`. The directed finish uses it with `ι` the
surviving rows (`directed-finish.md` l. 52–96).
-/

namespace X1362

open Finset

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Inhabited ι]


/-!
# Packet requests as counts and their moments

`guarded-pure-deletions.md` l. 30–96. A family of packet requests is
recorded by counts `c x y t`: the number of packets on the arc `x → y` with
tag `t`. Its moment effect at a row `x` is
`Σ_{y,t} (c x y t - c y x t) · unitMom t`
(`packet3_moment`, `packet9_moment`, `packet_moment_target`). Its loadG at `x`
is the number of requests meeting `x`.

* `flowCntG g t₀`: one packet per unit of an arc function at a common tag. Its
  effect is `(out - in) · unitMom t₀`.
* `pathCntG p t₁ t₂`: a unit path with forward tag `t₁` and backward tag `t₂`.
  Its effect is `([head] - [last]) · (unitMom t₁ - unitMom t₂)`.
* `unitMom_sub_flipG`: `unitMom z - unitMom z^j = 2χ_j(z) e_j`.
-/




/-- Packet request counts: `c x y t` packets on the arc `x → y` at tag `t`. -/
abbrev ReqCntG (ι : Type*) (m : ℕ) := ι → ι → Cube m → ℕ

/-- The moment effect of requests at a row. -/
def netMomG (c : ReqCntG ι m) (x : ι) (k : Option (Fin m)) : ℤ :=
  ∑ y, ∑ t, ((c x y t : ℤ) - c y x t) * unitMom t k

/-- The number of requests meeting a row. -/
def loadG (c : ReqCntG ι m) (x : ι) : ℕ := ∑ y, ∑ t, (c x y t + c y x t)

lemma netMom_addG (c c' : ReqCntG ι m) (x : ι) (k : Option (Fin m)) :
    netMomG (c + c') x k = netMomG c x k + netMomG c' x k := by
  unfold netMomG
  rw [← sum_add_distrib]; apply sum_congr rfl; intro y _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro t _
  simp only [Pi.add_apply]; push_cast; ring

lemma netMom_zeroG (x : ι) (k : Option (Fin m)) : netMomG (0 : ReqCntG ι m) x k = 0 := by
  simp [netMomG]

lemma load_addG (c c' : ReqCntG ι m) (x : ι) : loadG (c + c') x = loadG c x + loadG c' x := by
  unfold loadG
  rw [← sum_add_distrib]; apply sum_congr rfl; intro y _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro t _
  simp only [Pi.add_apply]; ring

lemma load_zeroG (x : ι) : loadG (0 : ReqCntG ι m) x = 0 := by simp [loadG]

lemma netMom_list_sumG (L : List (ReqCntG ι m)) (x : ι) (k : Option (Fin m)) :
    netMomG L.sum x k = (L.map fun c => netMomG c x k).sum := by
  induction L with
  | nil => simp [netMom_zeroG]
  | cons c L ih => rw [List.sum_cons, netMom_addG, ih, List.map_cons, List.sum_cons]

lemma load_list_sumG (L : List (ReqCntG ι m)) (x : ι) :
    loadG L.sum x = (L.map fun c => loadG c x).sum := by
  induction L with
  | nil => simp [load_zeroG]
  | cons c L ih => rw [List.sum_cons, load_addG, ih, List.map_cons, List.sum_cons]

/-! ## A flow at a common tag -/

/-- One packet per unit of `g`, all at tag `t₀`. -/
def flowCntG (g : ι → ι → ℕ) (t₀ : Cube m) : ReqCntG ι m :=
  fun x y t => if t = t₀ then g x y else 0

lemma netMom_flowCntG (g : ι → ι → ℕ) (t₀ : Cube m) (x : ι) (k : Option (Fin m)) :
    netMomG (flowCntG g t₀) x k = (((∑ y, g x y : ℕ) : ℤ) - (∑ y, g y x : ℕ)) * unitMom t₀ k := by
  unfold netMomG flowCntG
  have : ∀ y, ∑ t : Cube m, (((if t = t₀ then g x y else 0 : ℕ) : ℤ) - (if t = t₀ then g y x else 0 : ℕ)) *
      unitMom t k = ((g x y : ℤ) - g y x) * unitMom t₀ k := by
    intro y
    have e : ∀ t : Cube m, (((if t = t₀ then g x y else 0 : ℕ) : ℤ) - (if t = t₀ then g y x else 0 : ℕ)) *
        unitMom t k = if t = t₀ then ((g x y : ℤ) - g y x) * unitMom t k else 0 := by
      intro t; split_ifs <;> simp
    simp_rw [e]; rw [sum_ite_eq']; simp
  simp_rw [this]
  rw [← sum_mul, sum_sub_distrib]; push_cast; rfl

lemma load_flowCntG (g : ι → ι → ℕ) (t₀ : Cube m) (x : ι) :
    loadG (flowCntG g t₀) x = ∑ y, g x y + ∑ y, g y x := by
  unfold loadG flowCntG
  rw [← sum_add_distrib]; apply sum_congr rfl; intro y _
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp

/-! ## A unit path with two tags -/

/-- A unit path with forward tag `t₁` and backward tag `t₂`. -/
def pathCntG (p : List (ι)) (t₁ t₂ : Cube m) : ReqCntG ι m :=
  fun x y t => (if t = t₁ then arcsOf p x y else 0) + (if t = t₂ then arcsOf p y x else 0)

lemma netMom_pathCntG (p : List (ι)) (hp : p ≠ []) (t₁ t₂ : Cube m) (x : ι)
    (k : Option (Fin m)) :
    netMomG (pathCntG p t₁ t₂) x k =
      ((if p.head hp = x then 1 else 0) - (if p.getLast hp = x then 1 else 0)) *
        (unitMom t₁ k - unitMom t₂ k) := by
  unfold netMomG pathCntG
  have hy : ∀ y, ∑ t : Cube m, ((((if t = t₁ then arcsOf p x y else 0) +
      (if t = t₂ then arcsOf p y x else 0) : ℕ) : ℤ) -
      ((if t = t₁ then arcsOf p y x else 0) + (if t = t₂ then arcsOf p x y else 0) : ℕ)) * unitMom t k =
      ((arcsOf p x y : ℤ) - arcsOf p y x) * (unitMom t₁ k - unitMom t₂ k) := by
    intro y
    have e : ∀ t : Cube m, ((((if t = t₁ then arcsOf p x y else 0) +
        (if t = t₂ then arcsOf p y x else 0) : ℕ) : ℤ) -
        ((if t = t₁ then arcsOf p y x else 0) + (if t = t₂ then arcsOf p x y else 0) : ℕ)) * unitMom t k =
        (if t = t₁ then ((arcsOf p x y : ℤ) - arcsOf p y x) * unitMom t k else 0) -
        (if t = t₂ then ((arcsOf p x y : ℤ) - arcsOf p y x) * unitMom t k else 0) := by
      intro t; split_ifs <;> push_cast <;> ring
    simp_rw [e]
    rw [sum_sub_distrib, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, if_true]; ring
  simp_rw [hy]
  rw [← sum_mul, sum_sub_distrib, path_div p hp x]

lemma load_pathCntG (p : List (ι)) (t₁ t₂ : Cube m) (x : ι) :
    loadG (pathCntG p t₁ t₂) x = 2 * (∑ y, arcsOf p x y + ∑ y, arcsOf p y x) := by
  unfold loadG pathCntG
  rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro y _
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]; ring

/-! ## Moments of a one-bit flip of the tag -/

lemma unitMom_sub_flipG (z : Cube m) (j : Fin m) (k : Option (Fin m)) :
    unitMom z k - unitMom (flip j z) k = if k = some j then 2 * zsgn (z j) else 0 := by
  cases k with
  | none => simp [unitMom]
  | some i =>
    simp only [unitMom, Option.some.injEq]
    by_cases h : i = j
    · subst h; rw [flip_apply_self, if_pos rfl]; cases z i <;> simp [zsgn] <;> norm_num
    · rw [flip_apply_ne h, if_neg h]; ring



/-!
# Correction flows

`guarded-pure-deletions.md` l. 66–85. A balanced integer demand `b` on the
rows is routed by a flow oracle (Lemma 9). The flow is split into unit simple
paths (`flow_paths`). Each path requests packets forward at the tag `T₁ s` and
backward at `T₂ s`, where `s` is its source. Its moment effect is
`δ s = unitMom (T₁ s) - unitMom (T₂ s)` at the source and `-δ s` at its end.
A row meets at most `4K` requests.
-/




/-- A flow oracle: every balanced demand bounded by `B` is routed along `G`
with out- and in-loads at most `K B`. -/
def FlowOracleG (G : SimpleGraph ι) (K : ℕ → ℕ) (Atot : ℕ) : Prop :=
  ∀ (B : ℕ) (b : ι → ℤ), ∑ x, b x = 0 → (∀ x, |b x| ≤ B) → ∑ x, |b x| ≤ Atot →
    ∃ g : ι → ι → ℕ, (∀ x y, 0 < g x y → G.Adj x y) ∧
      (∀ x, ((∑ y, g x y : ℕ) : ℤ) - (∑ y, g y x : ℕ) = b x) ∧
      (∀ x, ∑ y, g x y ≤ K B ∧ ∑ y, g y x ≤ K B)

/-- The moment effect of one unit path from `s`. -/
def unitEffG (T₁ T₂ : ι → Cube m) (s : ι) (k : Option (Fin m)) : ℤ :=
  unitMom (T₁ s) k - unitMom (T₂ s) k

section Lists

variable {α : Type*} [DecidableEq α] [Inhabited α]

lemma headI_of_headG? {p : List α} {x : α} (h : p.head? = some x) : p.headI = x := by
  cases p with
  | nil => simp at h
  | cons a t => simp at h; simp [h]

lemma list_sum_ite_headG (L : List (List α)) (f : α → ℤ) (x : α) :
    (L.map fun p => if p.head? = some x then f p.headI else 0).sum =
      (L.countP fun p => decide (p.head? = some x)) * f x := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : p.head? = some x
    · rw [if_pos h, headI_of_headG? h]; simp [h]; ring
    · rw [if_neg h]; simp [h]

lemma list_sum_ite_zeroG (L : List (List α)) (P : List α → Prop) [DecidablePred P] (f : List α → ℤ)
    (h : ∀ p ∈ L, P p → f p = 0) : (L.map fun p => if P p then f p else 0).sum = 0 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    split_ifs with hp
    · rw [h p (List.mem_cons_self) hp]; simp
    · simp

lemma list_sum_ite_constG (L : List (List α)) (P : List α → Prop) [DecidablePred P] (c : ℤ) :
    (L.map fun p => if P p then c else 0).sum = (L.countP fun p => decide (P p)) * c := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : P p <;> simp [h] <;> ring

end Lists

lemma list_sum_map_subG' {β : Type*} (L : List β) (f g : β → ℤ) :
    (L.map fun p => f p - g p).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma reqCnt_list_sum_applyG {β : Type*} (L : List β) (F : β → ReqCntG ι m) (x y : ι)
    (t : Cube m) : (L.map F).sum x y t = (L.map fun p => F p x y t).sum := by
  induction L with
  | nil => simp
  | cons p L ih => rw [List.map_cons, List.sum_cons, Pi.add_apply, Pi.add_apply, Pi.add_apply, ih]; simp

lemma list_sum_finset_sumG {β γ : Type*} [Fintype γ] (L : List β) (f : β → γ → ℕ) :
    (L.map fun p => ∑ y, f p y).sum = ∑ y, (L.map fun p => f p y).sum := by
  induction L with
  | nil => simp
  | cons p L ih => rw [List.map_cons, List.sum_cons, ih, ← sum_add_distrib]; simp

/-- **Correction flows.** -/
theorem correction_flowG {G : SimpleGraph ι} {K : ℕ → ℕ} {Atot : ℕ} (hO : FlowOracleG G K Atot) (B : ℕ)
    (b : ι → ℤ) (hb0 : ∑ x, b x = 0) (hB : ∀ x, |b x| ≤ B) (htot : ∑ x, |b x| ≤ Atot)
    (T₁ T₂ : ι → Cube m) :
    ∃ c : ReqCntG ι m,
      (∀ x y t, 0 < c x y t → G.Adj x y ∧ ∃ s, 0 < b s ∧ (t = T₁ s ∨ t = T₂ s)) ∧
      (∀ x, loadG c x ≤ 4 * K B) ∧
      ∃ paths : List (List (ι)), (∀ p ∈ paths, ∃ s, p.head? = some s ∧ 0 < b s) ∧
        (∀ x, (paths.countP fun p => decide (p.getLast? = some x)) = (-b x).toNat) ∧
        ∀ x k, netMomG c x k = ((b x).toNat : ℤ) * unitEffG T₁ T₂ x k -
          (paths.map fun p => if p.getLast? = some x then unitEffG T₁ T₂ p.headI k else 0).sum := by
  classical
  obtain ⟨g, hgG, hgdiv, hgK⟩ := hO B b hb0 hB htot
  have hfd : ∀ x, fdiv g x = b x := fun x => by unfold fdiv; push_cast at hgdiv ⊢; exact hgdiv x
  obtain ⟨paths, hP1, hP2, hP3, hP4⟩ := flow_paths g
  set c : ReqCntG ι m := (paths.map fun p => pathCntG p (T₁ p.headI) (T₂ p.headI)).sum with hc
  have hpne : ∀ p ∈ paths, p ≠ [] := fun p hp h => by have := (hP1 p hp).2.2; rw [h] at this; simp at this
  -- heads are sources
  have hhead : ∀ p ∈ paths, ∃ s, p.head? = some s ∧ 0 < b s := by
    intro p hp
    refine ⟨p.head (hpne p hp), List.head?_eq_some_head _, ?_⟩
    have h1 := hP3 (p.head (hpne p hp))
    have h2 : 0 < paths.countP fun q => decide (q.head? = some (p.head (hpne p hp))) :=
      List.countP_pos_iff.mpr ⟨p, hp, by simp [List.head?_eq_some_head (hpne p hp)]⟩
    rw [h1, hfd] at h2; omega
  refine ⟨c, ?_, ?_, paths, hhead, fun x => by rw [hP4, hfd], ?_⟩
  · -- arcs and tags
    intro x y t hpos
    rw [hc, reqCnt_list_sum_applyG] at hpos
    obtain ⟨p, hp, hpp⟩ : ∃ p ∈ paths, 0 < pathCntG p (T₁ p.headI) (T₂ p.headI) x y t := by
      by_contra hno
      push Not at hno
      have : (paths.map fun p => pathCntG p (T₁ p.headI) (T₂ p.headI) x y t).sum = 0 :=
        List.sum_eq_zero fun n hn => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn; exact Nat.le_zero.mp (hno p hp)
      omega
    obtain ⟨s, hs, hbs⟩ := hhead p hp
    have hsI : p.headI = s := headI_of_headG? hs
    unfold pathCntG at hpp
    have hch := (hP1 p hp).1
    by_cases h1 : t = T₁ p.headI
    · by_cases h2 : t = T₂ p.headI
      · rw [if_pos h1, if_pos h2] at hpp
        rcases Nat.eq_zero_or_pos (arcsOf p x y) with h0 | h0
        · rw [h0, zero_add] at hpp
          exact ⟨(hgG _ _ (pos_of_arcsOf hch hpp)).symm, s, hbs, Or.inl (hsI ▸ h1)⟩
        · exact ⟨hgG _ _ (pos_of_arcsOf hch h0), s, hbs, Or.inl (hsI ▸ h1)⟩
      · rw [if_pos h1, if_neg h2, add_zero] at hpp
        exact ⟨hgG _ _ (pos_of_arcsOf hch hpp), s, hbs, Or.inl (hsI ▸ h1)⟩
    · rw [if_neg h1, zero_add] at hpp
      by_cases h2 : t = T₂ p.headI
      · rw [if_pos h2] at hpp
        exact ⟨(hgG _ _ (pos_of_arcsOf hch hpp)).symm, s, hbs, Or.inr (hsI ▸ h2)⟩
      · rw [if_neg h2] at hpp; omega
  · -- loadG
    intro x
    rw [hc, load_list_sumG, List.map_map]
    simp only [Function.comp_def]
    have e : (paths.map fun p => loadG (pathCntG p (T₁ p.headI) (T₂ p.headI)) x) =
        paths.map fun p => 2 * (∑ y, arcsOf p x y + ∑ y, arcsOf p y x) :=
      List.map_congr_left fun p _ => load_pathCntG p _ _ x
    rw [e]
    have hle : (paths.map fun p => 2 * (∑ y, arcsOf p x y + ∑ y, arcsOf p y x)).sum =
        2 * (∑ y, (paths.map fun p => arcsOf p x y).sum + ∑ y, (paths.map fun p => arcsOf p y x).sum) := by
      rw [← list_sum_finset_sumG, ← list_sum_finset_sumG, ← List.sum_map_add, ← List.sum_map_mul_left]
    rw [hle]
    have h1 : ∑ y, (paths.map fun p => arcsOf p x y).sum ≤ ∑ y, g x y := sum_le_sum fun y _ => hP2 x y
    have h2 : ∑ y, (paths.map fun p => arcsOf p y x).sum ≤ ∑ y, g y x := sum_le_sum fun y _ => hP2 y x
    have := hgK x
    omega
  · -- moments
    intro x k
    rw [hc, netMom_list_sumG, List.map_map]
    simp only [Function.comp_def]
    have e : (paths.map fun p => netMomG (pathCntG p (T₁ p.headI) (T₂ p.headI)) x k) =
        paths.map fun p => (if p.head? = some x then unitEffG T₁ T₂ p.headI k else 0) -
          (if p.getLast? = some x then unitEffG T₁ T₂ p.headI k else 0) := by
      apply List.map_congr_left
      intro p hp
      rw [netMom_pathCntG p (hpne p hp)]
      have hh : p.head? = some (p.head (hpne p hp)) := List.head?_eq_some_head _
      have hl : p.getLast? = some (p.getLast (hpne p hp)) := List.getLast?_eq_some_getLast _
      unfold unitEffG
      by_cases h1 : p.head (hpne p hp) = x <;> by_cases h2 : p.getLast (hpne p hp) = x <;>
        simp [h1, h2, hh, hl]
    rw [e, list_sum_map_subG']
    erw [list_sum_ite_headG paths (fun s => unitEffG T₁ T₂ s k) x, hP3, hfd]

/-- At a row that is not a receiver, only its own units count. -/
lemma correction_eff_of_nonnegG {b : ι → ℤ} {T₁ T₂ : ι → Cube m} {paths : List (List (ι))}
    {x : ι} (hcnt : (paths.countP fun p => decide (p.getLast? = some x)) = (-b x).toNat)
    (hx : 0 ≤ b x) (k : Option (Fin m)) :
    (paths.map fun p => if p.getLast? = some x then unitEffG T₁ T₂ p.headI k else 0).sum = 0 := by
  classical
  apply list_sum_ite_zeroG
  intro p hp hl
  exfalso
  have : 0 < paths.countP fun p => decide (p.getLast? = some x) :=
    List.countP_pos_iff.mpr ⟨p, hp, by simp [hl]⟩
  rw [hcnt] at this; omega

/-- If no source moves the component `k`, receivers see nothing in it. -/
lemma correction_eff_of_srcG {b : ι → ℤ} {T₁ T₂ : ι → Cube m} {paths : List (List (ι))}
    (hsrc : ∀ p ∈ paths, ∃ s, p.head? = some s ∧ 0 < b s) {k : Option (Fin m)}
    (hk : ∀ s, 0 < b s → unitEffG T₁ T₂ s k = 0) (x : ι) :
    (paths.map fun p => if p.getLast? = some x then unitEffG T₁ T₂ p.headI k else 0).sum = 0 := by
  classical
  apply list_sum_ite_zeroG
  intro p hp _
  obtain ⟨s, hs, hbs⟩ := hsrc p hp
  rw [headI_of_headG? hs]; exact hk s hbs

/-- With a constant unit effect, a correction flow moves `b x` units. -/
lemma correction_eff_constG {b : ι → ℤ} {T₁ T₂ : ι → Cube m} {paths : List (List (ι))}
    {x : ι} (hcnt : (paths.countP fun p => decide (p.getLast? = some x)) = (-b x).toNat)
    {k : Option (Fin m)} {e : ℤ} (hk : ∀ s, unitEffG T₁ T₂ s k = e) :
    (paths.map fun p => if p.getLast? = some x then unitEffG T₁ T₂ p.headI k else 0).sum =
      ((-b x).toNat : ℤ) * e := by
  classical
  simp_rw [hk]
  rw [list_sum_ite_constG, hcnt]



/-!
# Tools for planning the requests

`guarded-pure-deletions.md` l. 30–96.
* `exists_distG`: a total `S ≤ C·|R|` is spread over receivers `R` with at
  most `C` each.
* `selTagsG`: the tags of a correction unit from a source with marked axis
  `j` and deficitG `δ`. Its effect is `-2·sign δ` on axis `j` and zero
  elsewhere (`unitEff_sel_*`).
* `residG`: the residual moments after the base flow, `μ_i - μ_∅ χ_i(z)`.
  They are even, bounded by `2n`, and sum to zero.
-/




/-- **Spreading a total over receivers.** -/
theorem exists_distG {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) (C : ℕ) :
    ∀ S, S ≤ C * R.card → ∃ f : V → ℕ, (∀ x ∉ R, f x = 0) ∧ (∀ x, f x ≤ C) ∧ ∑ x, f x = S := by
  induction R using Finset.induction_on with
  | empty =>
    intro S hS
    simp at hS; subst hS
    exact ⟨0, fun _ _ => rfl, fun _ => Nat.zero_le _, by simp⟩
  | insert a R ha ih =>
    intro S hS
    rw [card_insert_of_notMem ha] at hS
    obtain ⟨f, hf0, hfC, hfS⟩ := ih (S - min C S) (by rw [mul_add, mul_one] at hS; omega)
    refine ⟨Function.update f a (min C S), ?_, ?_, ?_⟩
    · intro x hx
      rw [mem_insert, not_or] at hx
      rw [Function.update_of_ne hx.1]; exact hf0 x hx.2
    · intro x
      by_cases h : x = a
      · subst h; rw [Function.update_self]; exact min_le_left _ _
      · rw [Function.update_of_ne h]; exact hfC x
    · rw [sum_update_of_mem (mem_univ a), sdiff_singleton_eq_erase]
      have e := add_sum_erase univ f (mem_univ a)
      rw [hf0 a ha, zero_add] at e
      rw [e, hfS]; have := min_le_right C S; omega

/-- The support of a spread is at most its total. -/
lemma card_pos_le_sumG {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℕ) :
    (univ.filter fun x => f x ≠ 0).card ≤ ∑ x, f x := by
  calc (univ.filter fun x => f x ≠ 0).card = ∑ x ∈ univ.filter (fun x => f x ≠ 0), 1 := by simp
    _ ≤ ∑ x ∈ univ.filter (fun x => f x ≠ 0), f x :=
        sum_le_sum fun x hx => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2
    _ ≤ ∑ x, f x := sum_le_sum_of_subset (filter_subset _ _)

/-! ## Tags of correction units -/

/-- The forward and backward tags of a unit on axis `j`; `σ` says which
order. -/
def pairTagsG (z : Cube m) (j : Fin m) (σ : Bool) : Cube m × Cube m :=
  if σ then (z, flip j z) else (flip j z, z)

lemma pairTags_effG (z : Cube m) (j : Fin m) (σ : Bool) (k : Option (Fin m)) :
    unitMom (pairTagsG z j σ).1 k - unitMom (pairTagsG z j σ).2 k =
      if k = some j then (if σ then 2 * zsgn (z j) else -(2 * zsgn (z j))) else 0 := by
  unfold pairTagsG
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    have := unitMom_sub_flipG z j k
    split_ifs at this ⊢ <;> linarith
  · simp only [if_true]; exact unitMom_sub_flipG z j k

lemma pairTags_memG (z : Cube m) (j : Fin m) (σ : Bool) :
    ((pairTagsG z j σ).1 = z ∨ ∃ i, (pairTagsG z j σ).1 = flip i z) ∧
      ((pairTagsG z j σ).2 = z ∨ ∃ i, (pairTagsG z j σ).2 = flip i z) := by
  unfold pairTagsG
  cases σ
  · exact ⟨Or.inr ⟨j, rfl⟩, Or.inl rfl⟩
  · exact ⟨Or.inl rfl, Or.inr ⟨j, rfl⟩⟩

/-- The tags of a correction unit from a source with marked axis `mk s` and
deficitG `δ s`. -/
def selTagsG (z : Cube m) (mk : ι → Option (Fin m)) (δ : ι → ℤ) (s : ι) :
    Cube m × Cube m :=
  match mk s with
  | none => (z, z)
  | some j => pairTagsG z j (decide (0 < δ s ↔ z j = true))

lemma selTags_memG (z : Cube m) (mk : ι → Option (Fin m)) (δ : ι → ℤ) (s : ι) :
    ((selTagsG z mk δ s).1 = z ∨ ∃ i, (selTagsG z mk δ s).1 = flip i z) ∧
      ((selTagsG z mk δ s).2 = z ∨ ∃ i, (selTagsG z mk δ s).2 = flip i z) := by
  unfold selTagsG
  cases mk s with
  | none => exact ⟨Or.inl rfl, Or.inl rfl⟩
  | some j => exact pairTags_memG z j _

/-- The unit effect of the selected tags. -/
abbrev selEffG (z : Cube m) (mk : ι → Option (Fin m)) (δ : ι → ℤ) :=
  unitEffG (fun s => (selTagsG z mk δ s).1) (fun s => (selTagsG z mk δ s).2)

lemma selEff_eqG (z : Cube m) (mk : ι → Option (Fin m)) (δ : ι → ℤ) (s : ι)
    (k : Option (Fin m)) :
    selEffG z mk δ s k = match mk s with
      | none => 0
      | some j => if k = some j then
          (if decide (0 < δ s ↔ z j = true) then 2 * zsgn (z j) else -(2 * zsgn (z j))) else 0 := by
  unfold selEffG unitEffG selTagsG
  rcases h : mk s with _ | j
  · simp only [h, sub_self]
  · simp only [h]; exact pairTags_effG z j _ k

lemma selEff_noneG (z : Cube m) (mk : ι → Option (Fin m)) (δ : ι → ℤ) (s : ι) :
    selEffG z mk δ s none = 0 := by
  rw [selEff_eqG]; cases mk s <;> simp

lemma selEff_otherG (z : Cube m) (mk : ι → Option (Fin m)) (δ : ι → ℤ) (s : ι)
    {j : Fin m} (h : mk s ≠ some j) : selEffG z mk δ s (some j) = 0 := by
  rw [selEff_eqG]
  cases hs : mk s with
  | none => rfl
  | some j' =>
    rw [hs] at h
    have : (some j : Option (Fin m)) ≠ some j' := fun e => h (e ▸ rfl)
    simp only [this, if_false]

lemma selEff_axisG (z : Cube m) (mk : ι → Option (Fin m)) (δ : ι → ℤ) (s : ι)
    {j : Fin m} (h : mk s = some j) :
    ((δ s).natAbs : ℤ) * selEffG z mk δ s (some j) = -2 * δ s := by
  rw [selEff_eqG, h]
  simp only [if_true]
  rcases lt_trichotomy (δ s) 0 with hn | h0 | hp
  · have : ((δ s).natAbs : ℤ) = - δ s := by omega
    have hp : ¬ 0 < δ s := by omega
    rw [this]
    cases hz : z j <;> simp [hz, zsgn, hp] <;> ring
  · rw [h0]; simp
  · have : ((δ s).natAbs : ℤ) = δ s := by omega
    rw [this]
    cases hz : z j <;> simp [hz, zsgn, hp] <;> ring

/-! ## Residual moments after the base flow -/

/-- The residual moments after the base flow at tag `z`. -/
def residG (mo : ι → Option (Fin m) → ℤ) (z : Cube m) (x : ι) (i : Fin m) : ℤ :=
  mo x (some i) - mo x none * zsgn (z i)

lemma resid_evenG {mo : ι → Option (Fin m) → ℤ} {n : ι → ℕ}
    (hev : ∀ x k, Even (mo x k + n x)) (z : Cube m) (x : ι) (i : Fin m) :
    Even (residG mo z x i) := by
  unfold residG
  obtain ⟨a, ha⟩ := hev x (some i)
  obtain ⟨b, hb⟩ := hev x none
  cases hz : z i
  · simp only [zsgn, Bool.false_eq_true, if_false, mul_one]; exact ⟨a - b, by linarith⟩
  · simp only [zsgn, if_true, mul_neg, mul_one, sub_neg_eq_add]
    exact ⟨a + b - n x, by linarith⟩

lemma resid_absG {mo : ι → Option (Fin m) → ℤ} {n : ι → ℕ}
    (hmo : ∀ x k, |mo x k| ≤ n x) (z : Cube m) (x : ι) (i : Fin m) :
    |residG mo z x i| ≤ 2 * n x := by
  unfold residG
  have h1 := hmo x (some i); have h2 := hmo x none
  have hz : |zsgn (z i)| = 1 := by cases z i <;> simp [zsgn]
  calc |mo x (some i) - mo x none * zsgn (z i)| ≤ |mo x (some i)| + |mo x none * zsgn (z i)| :=
        abs_sub _ _
    _ = |mo x (some i)| + |mo x none| := by rw [abs_mul, hz, mul_one]
    _ ≤ 2 * n x := by linarith

lemma resid_sumG {mo : ι → Option (Fin m) → ℤ} (hsum : ∀ k, ∑ x, mo x k = 0) (z : Cube m)
    (i : Fin m) : ∑ x, residG mo z x i = 0 := by
  unfold residG; rw [sum_sub_distrib, ← sum_mul, hsum, hsum]; ring

lemma resid_zeroG {mo : ι → Option (Fin m) → ℤ} {n : ι → ℕ}
    (hmo : ∀ x k, |mo x k| ≤ n x) {x : ι} (hx : n x = 0) (z : Cube m) (i : Fin m) :
    residG mo z x i = 0 := by
  have := resid_absG hmo z x i; rw [hx] at this; simpa using this

/-- The marked deficitG of a row: half its residual on the marked axis. -/
def deficitG (mo : ι → Option (Fin m) → ℤ) (z : Cube m) (mk : ι → Option (Fin m))
    (x : ι) : ℤ :=
  match mk x with
  | none => 0
  | some j => residG mo z x j / 2

lemma deficit_twoG {mo : ι → Option (Fin m) → ℤ} {n : ι → ℕ}
    (hev : ∀ x k, Even (mo x k + n x)) (z : Cube m) (mk : ι → Option (Fin m)) {x : ι}
    {j : Fin m} (h : mk x = some j) : 2 * deficitG mo z mk x = residG mo z x j := by
  unfold deficitG; simp only [h]
  obtain ⟨a, ha⟩ := resid_evenG hev z x j
  rw [ha]; omega

lemma deficit_absG {mo : ι → Option (Fin m) → ℤ} {n : ι → ℕ}
    (hmo : ∀ x k, |mo x k| ≤ n x) (z : Cube m) (mk : ι → Option (Fin m)) (x : ι) :
    |deficitG mo z mk x| ≤ n x := by
  unfold deficitG
  rcases h : mk x with _ | j
  · simp only [h]; simp
  · simp only [h]
    have := resid_absG hmo z x j
    rw [abs_le] at this ⊢; constructor <;> omega



/-!
# Planning the requests: the base flow and the case without a majority axis

`guarded-pure-deletions.md` l. 30–96.
-/




/-- The requirements on a request plan. -/
def PlanOKG (G : SimpleGraph ι) (mo : ι → Option (Fin m) → ℤ) (n : ι → ℕ)
    (mk : ι → Option (Fin m)) (z : Cube m) (L : ℕ) (c : ReqCntG ι m) (X : Finset (ι)) :
    Prop :=
  (∀ x y t, 0 < c x y t → G.Adj x y ∧ (t = z ∨ ∃ i, t = flip i z)) ∧
  (∀ x, mo x none + netMomG c x none = 0) ∧
  (∀ x j, mk x = some j → mo x (some j) + netMomG c x (some j) = 0) ∧
  (∀ x, x ∉ X → ∀ k, mo x k + netMomG c x k = 0) ∧
  X.card ≤ 2 * ∑ x, n x ∧
  (∀ x, loadG c x ≤ L)

/-- **The base flow** (l. 37–44): demands `b_x = -μ_x(∅)` at tag `z`. -/
theorem base_planG {G : SimpleGraph ι} {K : ℕ → ℕ} {Atot : ℕ} (hO : FlowOracleG G K Atot) {r : ℕ}
    (mo : ι → Option (Fin m) → ℤ) (n : ι → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (hAt : 2 * ∑ x, n x ≤ Atot) (hsum : ∀ k, ∑ x, mo x k = 0) (z : Cube m) :
    ∃ c₀ : ReqCntG ι m, (∀ x y t, 0 < c₀ x y t → G.Adj x y ∧ t = z) ∧
      (∀ x k, netMomG c₀ x k = - mo x none * unitMom z k) ∧ (∀ x, loadG c₀ x ≤ 2 * K (2 * r)) := by
  obtain ⟨g, hgG, hgd, hgK⟩ := hO (2 * r) (fun x => - mo x none)
    (by rw [sum_neg_distrib, hsum, neg_zero])
    (fun x => by rw [abs_neg]; have := hmo x none; have := hn x; push_cast; omega)
    (by
      simp_rw [abs_neg]
      have : ∑ x, |mo x none| ≤ ∑ x, (n x : ℤ) := sum_le_sum fun x _ => hmo x none
      have h2 : (2 * ∑ x, n x : ℕ) ≤ (Atot : ℤ) := by exact_mod_cast hAt
      push_cast at h2
      have : (0 : ℤ) ≤ ∑ x, (n x : ℤ) := sum_nonneg fun x _ => by positivity
      linarith)
  refine ⟨flowCntG g z, ?_, ?_, ?_⟩
  · intro x y t h
    unfold flowCntG at h
    split_ifs at h with ht
    · exact ⟨hgG x y h, ht⟩
    · exact absurd h (lt_irrefl 0)
  · intro x k; rw [netMom_flowCntG, hgd x]
  · intro x; rw [load_flowCntG]; have := hgK x; omega

lemma unitMom_noneG (t : Cube m) : unitMom t none = 1 := rfl
lemma unitMom_someG (t : Cube m) (i : Fin m) : unitMom t (some i) = zsgn (t i) := rfl

/-- The moments after the base flow. -/
lemma base_momentsG {mo : ι → Option (Fin m) → ℤ} {z : Cube m} {c₀ : ReqCntG ι m}
    (hc : ∀ x k, netMomG c₀ x k = - mo x none * unitMom z k) (x : ι) :
    mo x none + netMomG c₀ x none = 0 ∧ ∀ i, mo x (some i) + netMomG c₀ x (some i) = residG mo z x i := by
  refine ⟨by rw [hc, unitMom_noneG]; ring, fun i => ?_⟩
  rw [hc, unitMom_someG]; unfold residG; ring

lemma mo_zeroG {mo : ι → Option (Fin m) → ℤ} {n : ι → ℕ} (hmo : ∀ x k, |mo x k| ≤ n x)
    {x : ι} (hx : n x = 0) (k : Option (Fin m)) : mo x k = 0 := by
  have := hmo x k; rw [hx] at this; simpa using this

lemma sum_natAbs_deficit_leG {mo : ι → Option (Fin m) → ℤ} {n : ι → ℕ}
    (hmo : ∀ x k, |mo x k| ≤ n x) (z : Cube m) (mk : ι → Option (Fin m)) (S : Finset (ι)) :
    ∑ x ∈ S, (deficitG mo z mk x).natAbs ≤ ∑ x ∈ S, n x :=
  sum_le_sum fun x _ => by
    have h1 := deficit_absG hmo z mk x
    have h2 : ((deficitG mo z mk x).natAbs : ℤ) = |deficitG mo z mk x| := Int.natCast_natAbs _
    omega

/-- A one-sided correction flow: sources `src` with their deficits, receivers
`¬ src` with capacity `8r`. -/
theorem side_flowG {G : SimpleGraph ι} {K : ℕ → ℕ} {Atot : ℕ} (hO : FlowOracleG G K Atot) {r : ℕ}
    (mo : ι → Option (Fin m) → ℤ) (n : ι → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (hAt : 2 * ∑ x, n x ≤ Atot) (z : Cube m) (mk : ι → Option (Fin m))
    (src : ι → Prop) [DecidablePred src]
    (hroom : ∑ x ∈ univ.filter src, (deficitG mo z mk x).natAbs ≤
      8 * r * (univ.filter fun x => ¬ src x).card) :
    ∃ (c : ReqCntG ι m) (dist : ι → ℕ),
      (∀ x y t, 0 < c x y t → G.Adj x y ∧ (t = z ∨ ∃ i, t = flip i z)) ∧
      (∀ x, loadG c x ≤ 4 * K (8 * r)) ∧
      (∀ x, src x → dist x = 0) ∧
      ∑ x, dist x = ∑ x ∈ univ.filter src, (deficitG mo z mk x).natAbs ∧
      (∀ x k, src x → netMomG c x k = ((deficitG mo z mk x).natAbs : ℤ) * selEffG z mk (deficitG mo z mk) x k) ∧
      (∀ x k, ¬ src x → (∀ s, src s → deficitG mo z mk s ≠ 0 → selEffG z mk (deficitG mo z mk) s k = 0) →
        netMomG c x k = 0) ∧
      (∀ x k, ¬ src x → dist x = 0 → netMomG c x k = 0) := by
  classical
  set δ := deficitG mo z mk
  obtain ⟨dist, hd0, hdC, hdS⟩ := exists_distG (univ.filter fun x => ¬ src x) (8 * r) _ hroom
  set b : ι → ℤ := fun x => if src x then ((δ x).natAbs : ℤ) else - (dist x : ℤ) with hb
  have hbx : ∀ x, b x = (if src x then ((δ x).natAbs : ℤ) else 0) - dist x := by
    intro x
    by_cases h : src x
    · simp only [hb, if_pos h, hd0 x (by simp [h]), Nat.cast_zero, sub_zero]
    · simp only [hb, if_neg h, zero_sub]
  have hb0 : ∑ x, b x = 0 := by
    simp_rw [hbx]
    rw [sum_sub_distrib, ← sum_filter]
    have e : (∑ x, (dist x : ℤ)) = ((∑ x ∈ univ.filter src, (δ x).natAbs : ℕ) : ℤ) := by
      rw [← hdS]; push_cast; rfl
    rw [e]; push_cast; ring
  have hB : ∀ x, |b x| ≤ (8 * r : ℕ) := by
    intro x
    by_cases h : src x
    · simp only [hb, if_pos h]
      have h1 : |δ x| ≤ n x := deficit_absG hmo z mk x
      have := hn x
      have h2 : ((δ x).natAbs : ℤ) = |δ x| := Int.natCast_natAbs _
      rw [abs_of_nonneg (by positivity)]; push_cast; omega
    · simp only [hb, if_neg h, abs_neg, Nat.abs_cast]; exact_mod_cast hdC x
  have htot : ∑ x, |b x| ≤ Atot := by
    have e : ∀ x, |b x| = ((δ x).natAbs : ℤ) * (if src x then 1 else 0) + (dist x : ℤ) := by
      intro x
      by_cases h : src x
      · simp only [hb, if_pos h, hd0 x (by simp [h])]; simp
      · simp only [hb, if_neg h, abs_neg, Nat.abs_cast]; simp
    simp_rw [e]
    rw [sum_add_distrib]
    have h1 : ∑ x, ((δ x).natAbs : ℤ) * (if src x then 1 else 0) =
        ((∑ x ∈ univ.filter src, (δ x).natAbs : ℕ) : ℤ) := by
      rw [sum_filter]; push_cast; apply sum_congr rfl; intro x _; split_ifs <;> simp
    have h2 : (∑ x, (dist x : ℤ)) = ((∑ x ∈ univ.filter src, (δ x).natAbs : ℕ) : ℤ) := by
      rw [← hdS]; push_cast; rfl
    rw [h1, h2]
    have h3 : ∑ x ∈ univ.filter src, (δ x).natAbs ≤ ∑ x, n x :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_natAbs_deficit_leG hmo z mk univ)
    have : (2 * ∑ x ∈ univ.filter src, (δ x).natAbs : ℕ) ≤ Atot := by omega
    exact_mod_cast (by push_cast at this ⊢; linarith)
  obtain ⟨c, hcG, hcL, paths, hsrc, hlast, hmom⟩ := correction_flowG hO (8 * r) b hb0 hB htot
    (fun s => (selTagsG z mk δ s).1) (fun s => (selTagsG z mk δ s).2)
  refine ⟨c, dist, ?_, hcL, fun x hx => hd0 x (by simp [hx]), hdS, ?_, ?_, ?_⟩
  · intro x y t h
    obtain ⟨hG, s, -, ht⟩ := hcG x y t h
    refine ⟨hG, ?_⟩
    obtain ⟨h1, h2⟩ := selTags_memG z mk δ s
    rcases ht with rfl | rfl
    · exact h1
    · exact h2
  · intro x k hx
    rw [hmom, correction_eff_of_nonnegG (hlast x) (by simp only [hb, if_pos hx]; positivity)]
    simp only [hb, if_pos hx, Int.toNat_natCast, sub_zero]
  · intro x k hx hk
    rw [hmom, correction_eff_of_srcG hsrc ?_ x]
    · have : (b x).toNat = 0 := by simp only [hb, if_neg hx]; omega
      rw [this]; simp
    · intro s hs
      by_cases h : src s
      · apply hk s h
        intro h0
        simp only [hb, if_pos h, h0] at hs; simp at hs
      · simp only [hb, if_neg h] at hs; omega
  · intro x k hx h0
    rw [hmom, correction_eff_of_nonnegG (hlast x) (by simp only [hb, if_neg hx, h0]; simp)]
    simp only [hb, if_neg hx, h0]; simp



/-!
# Planning the requests without a majority axis

`guarded-pure-deletions.md` l. 66–72 and `packet-transport.md` l. 94–101.
Group the rows by marked axis, with unmarked rows as singletons. Split the
groups into two sides, each with at least a quarter of the rows
(`quarter_split`). Each side sends its marked deficits to receivers on the
other side, so every receiver has a different marked axis.
-/




/-- The group key of a row: its marked axis, or the row itself. -/
def groupKeyG (mk : ι → Option (Fin m)) (x : ι) : Fin m ⊕ ι :=
  match mk x with
  | some j => Sum.inl j
  | none => Sum.inr x

lemma groupKey_eq_inlG {mk : ι → Option (Fin m)} {x : ι} {j : Fin m} :
    groupKeyG mk x = Sum.inl j ↔ mk x = some j := by
  unfold groupKeyG
  rcases h : mk x with _ | j' <;> simp

lemma sum_moment_residG {mo : ι → Option (Fin m) → ℤ} {z : Cube m} {c₀ : ReqCntG ι m}
    (hc : ∀ x k, netMomG c₀ x k = - mo x none * unitMom z k) (c₁ c₂ : ReqCntG ι m) (x : ι)
    (k : Option (Fin m)) :
    mo x k + netMomG (c₀ + c₁ + c₂) x k = (mo x k + netMomG c₀ x k) + netMomG c₁ x k + netMomG c₂ x k := by
  rw [netMom_addG, netMom_addG]; ring

/-- **The plan without a majority axis.** -/
theorem plan_noMajorityG {G : SimpleGraph ι} {K : ℕ → ℕ} {Atot : ℕ} (hO : FlowOracleG G K Atot) (hd : 2 ≤ Fintype.card ι)
    {r : ℕ} (mo : ι → Option (Fin m) → ℤ) (n : ι → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (hAt : 2 * ∑ x, n x ≤ Atot) (hev : ∀ x k, Even (mo x k + n x))
    (hsum : ∀ k, ∑ x, mo x k = 0) (mk : ι → Option (Fin m)) (z : Cube m)
    (hnomaj : ∀ j, 2 * (univ.filter fun x => mk x = some j).card ≤ Fintype.card ι) :
    ∃ c X, PlanOKG G mo n mk z (2 * K (2 * r) + 8 * K (8 * r)) c X := by
  classical
  obtain ⟨c₀, hc₀G, hc₀M, hc₀L⟩ := base_planG hO mo n hn hmo hAt hsum z
  -- the two sides
  set sz : Fin m ⊕ ι → ℕ := fun k => (univ.filter fun x => groupKeyG mk x = k).card
  have hsz : ∑ k, sz k = Fintype.card ι := by
    rw [← Finset.card_univ]
    exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ (groupKeyG mk x))).symm
  have hhalf : ∀ k ∈ (univ : Finset (Fin m ⊕ ι)), 2 * sz k ≤ ∑ j ∈ univ, sz j := by
    intro k _
    rw [hsz]
    rcases k with j | x
    · have : sz (Sum.inl j) = (univ.filter fun x => mk x = some j).card := by
        simp only [sz, groupKey_eq_inlG]
      rw [this]; exact hnomaj j
    · have : sz (Sum.inr x) ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        simp only [mem_filter, mem_univ, true_and] at ha hb
        unfold groupKeyG at ha hb
        rcases h1 : mk a with _ | j <;> rcases h2 : mk b with _ | j' <;> simp_all
      have : 2 ≤ Fintype.card ι := hd
      omega
  obtain ⟨T, -, hT1, hT2⟩ := quarter_split univ sz hhalf
  rw [hsz] at hT1 hT2
  set side : ι → Prop := fun x => groupKeyG mk x ∈ T with hside
  have hcardT : (univ.filter side).card = ∑ k ∈ T, sz k := by
    exact card_eq_sum_card_fiberwise (fun x hx => (mem_filter.mp hx).2) |>.trans
      (sum_congr rfl fun k hk => by
        congr 1; ext x; simp only [mem_filter, mem_univ, true_and, side]
        constructor
        · rintro ⟨-, h⟩; exact h
        · intro h; exact ⟨h ▸ hk, h⟩)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (ι))) side
  rw [card_univ] at hsplit
  have hA : ∑ x, (deficitG mo z mk x).natAbs ≤ 2 * r * Fintype.card ι := by
    calc ∑ x, (deficitG mo z mk x).natAbs ≤ ∑ x, n x := sum_natAbs_deficit_leG hmo z mk univ
      _ ≤ ∑ _x : ι, 2 * r := sum_le_sum fun x _ => hn x
      _ = 2 * r * Fintype.card ι := by rw [sum_const, card_univ]; ring
  have hsub1 : ∑ x ∈ univ.filter side, (deficitG mo z mk x).natAbs ≤ ∑ x, (deficitG mo z mk x).natAbs :=
    sum_le_sum_of_subset (filter_subset _ _)
  have hsub2 : ∑ x ∈ univ.filter (fun x => ¬ side x), (deficitG mo z mk x).natAbs ≤ ∑ x, (deficitG mo z mk x).natAbs :=
    sum_le_sum_of_subset (filter_subset _ _)
  -- flow from side to the other side
  obtain ⟨c₁, dist₁, hc₁G, hc₁L, hd₁0, hd₁S, hc₁src, hc₁rcv, hc₁zero⟩ :=
    side_flowG hO mo n hn hmo hAt z mk side (by
      have : 4 * (univ.filter fun x => ¬ side x).card ≥ Fintype.card ι := by omega
      have : 2 * r * Fintype.card ι ≤ 8 * r * (univ.filter fun x => ¬ side x).card := by nlinarith
      omega)
  obtain ⟨c₂, dist₂, hc₂G, hc₂L, hd₂0, hd₂S, hc₂src, hc₂rcv, hc₂zero⟩ :=
    side_flowG hO mo n hn hmo hAt z mk (fun x => ¬ side x) (by
      have e : (univ.filter fun x => ¬ ¬ side x) = univ.filter side := by
        ext x; simp
      rw [e]
      have : 4 * (univ.filter side).card ≥ Fintype.card ι := by omega
      have : 2 * r * Fintype.card ι ≤ 8 * r * (univ.filter side).card := by nlinarith
      omega)
  set X := univ.filter fun x => n x ≠ 0 ∨ dist₁ x ≠ 0 ∨ dist₂ x ≠ 0
  refine ⟨c₀ + c₁ + c₂, X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y t h
    simp only [Pi.add_apply] at h
    rcases Nat.eq_zero_or_pos (c₀ x y t) with h0 | h0
    · rcases Nat.eq_zero_or_pos (c₁ x y t) with h1 | h1
      · exact hc₂G x y t (by omega)
      · exact hc₁G x y t h1
    · obtain ⟨hG, ht⟩ := hc₀G x y t h0; exact ⟨hG, Or.inl ht⟩
  · intro x
    rw [sum_moment_residG hc₀M, (base_momentsG hc₀M x).1]
    have h1 : netMomG c₁ x none = 0 := by
      by_cases hs : side x
      · rw [hc₁src x none hs, selEff_noneG]; ring
      · exact hc₁rcv x none hs fun s _ _ => selEff_noneG z mk (deficitG mo z mk) s
    have h2 : netMomG c₂ x none = 0 := by
      by_cases hs : ¬ side x
      · rw [hc₂src x none hs, selEff_noneG]; ring
      · exact hc₂rcv x none hs fun s _ _ => selEff_noneG z mk (deficitG mo z mk) s
    rw [h1, h2]; ring
  · intro x j hj
    rw [sum_moment_residG hc₀M, (base_momentsG hc₀M x).2 j, ← deficit_twoG hev z mk hj]
    have hax := selEff_axisG z mk (deficitG mo z mk) x hj
    by_cases hs : side x
    · rw [hc₁src x _ hs, hax]
      have : netMomG c₂ x (some j) = 0 := by
        apply hc₂rcv x _ (by simpa using hs)
        intro s hs' _
        apply selEff_otherG
        intro hsj
        apply hs'
        simp only [side] at hs ⊢
        rw [groupKey_eq_inlG.mpr hsj]; rw [groupKey_eq_inlG.mpr hj] at hs; exact hs
      rw [this]; ring
    · rw [hc₂src x _ hs, hax]
      have : netMomG c₁ x (some j) = 0 := by
        apply hc₁rcv x _ hs
        intro s hs' _
        apply selEff_otherG
        intro hsj
        apply hs
        simp only [side] at hs' ⊢
        rw [groupKey_eq_inlG.mpr hj]; rw [groupKey_eq_inlG.mpr hsj] at hs'; exact hs'
      rw [this]; ring
  · intro x hx k
    simp only [X, mem_filter, mem_univ, true_and, not_or, not_not] at hx
    obtain ⟨hn0, h1, h2⟩ := hx
    have hδ0 : deficitG mo z mk x = 0 := by
      have := deficit_absG hmo z mk x; rw [hn0] at this; simpa using this
    rw [sum_moment_residG hc₀M, hc₀M, mo_zeroG hmo hn0, mo_zeroG hmo hn0]
    have e1 : netMomG c₁ x k = 0 := by
      by_cases hs : side x
      · rw [hc₁src x k hs, hδ0]; simp
      · exact hc₁zero x k hs h1
    have e2 : netMomG c₂ x k = 0 := by
      by_cases hs : ¬ side x
      · rw [hc₂src x k hs, hδ0]; simp
      · exact hc₂zero x k hs h2
    rw [e1, e2]; ring
  · -- the exceptional rows
    have hX : X ⊆ (univ.filter fun x => n x ≠ 0) ∪ (univ.filter fun x => dist₁ x ≠ 0) ∪
        (univ.filter fun x => dist₂ x ≠ 0) := by
      intro x hx
      simp only [X, mem_filter, mem_univ, true_and] at hx
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have u1 := card_le_card hX
    have u2 := card_union_le ((univ.filter fun x => n x ≠ 0) ∪ (univ.filter fun x => dist₁ x ≠ 0))
      (univ.filter fun x => dist₂ x ≠ 0)
    have u3 := card_union_le (univ.filter fun x => n x ≠ 0) (univ.filter fun x => dist₁ x ≠ 0)
    have c1 := card_pos_le_sumG n
    have c2 := card_pos_le_sumG dist₁
    have c3 := card_pos_le_sumG dist₂
    have hs := sum_filter_add_sum_filter_not (s := (univ : Finset (ι))) side
      fun x => (deficitG mo z mk x).natAbs
    have ht := sum_natAbs_deficit_leG hmo z mk univ
    have e1 : ∑ x, dist₁ x = ∑ x ∈ univ.filter (fun x => side x), (deficitG mo z mk x).natAbs := hd₁S
    have e2 : ∑ x, dist₂ x = ∑ x ∈ univ.filter (fun x => ¬ side x), (deficitG mo z mk x).natAbs := hd₂S
    omega
  · intro x
    rw [load_addG, load_addG]
    have := hc₀L x; have := hc₁L x; have := hc₂L x
    omega



/-!
# Planning the requests with a majority axis, and the full plan

`guarded-pure-deletions.md` l. 73–78. If the axis `j₀` marks a majority of
the rows, first send the deficits of the other marked axes to rows marked
`j₀`. Then balance the `j₀` residual over all rows with one flow at fixed
tags. Each unit of this flow moves `-2` on axis `j₀`.
-/




/-- **The plan with a majority axis.** -/
theorem plan_majorityG {G : SimpleGraph ι} {K : ℕ → ℕ} {Atot : ℕ} (hO : FlowOracleG G K Atot)
    {r : ℕ} (mo : ι → Option (Fin m) → ℤ) (n : ι → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (hAt : 2 * ∑ x, n x ≤ Atot) (hev : ∀ x k, Even (mo x k + n x))
    (hsum : ∀ k, ∑ x, mo x k = 0) (mk : ι → Option (Fin m)) (z : Cube m) (j₀ : Fin m)
    (hmaj : Fintype.card ι < 2 * (univ.filter fun x => mk x = some j₀).card) :
    ∃ c X, PlanOKG G mo n mk z (2 * K (2 * r) + 8 * K (8 * r)) c X := by
  classical
  obtain ⟨c₀, hc₀G, hc₀M, hc₀L⟩ := base_planG hO mo n hn hmo hAt hsum z
  have hA : ∑ x, (deficitG mo z mk x).natAbs ≤ 2 * r * Fintype.card ι := by
    calc ∑ x, (deficitG mo z mk x).natAbs ≤ ∑ x, n x := sum_natAbs_deficit_leG hmo z mk univ
      _ ≤ ∑ _x : ι, 2 * r := sum_le_sum fun x _ => hn x
      _ = 2 * r * Fintype.card ι := by rw [sum_const, card_univ]; ring
  -- flow 1: other axes to the majority
  obtain ⟨c₁, dist₁, hc₁G, hc₁L, hd₁0, hd₁S, hc₁src, hc₁rcv, hc₁zero⟩ :=
    side_flowG hO mo n hn hmo hAt z mk (fun x => mk x ≠ some j₀) (by
      have e : (univ.filter fun x => ¬ mk x ≠ some j₀) = univ.filter fun x => mk x = some j₀ := by
        ext x; simp
      rw [e]
      have h1 : ∑ x ∈ univ.filter (fun x => mk x ≠ some j₀), (deficitG mo z mk x).natAbs ≤
          ∑ x, (deficitG mo z mk x).natAbs := sum_le_sum_of_subset (filter_subset _ _)
      have : 2 * r * Fintype.card ι ≤ 8 * r * (univ.filter fun x => mk x = some j₀).card := by nlinarith
      omega)
  -- flow 2: balance the axis `j₀`
  set T : Cube m × Cube m := pairTagsG z j₀ (z j₀)
  have hT : ∀ k, unitMom T.1 k - unitMom T.2 k = if k = some j₀ then -2 else 0 := by
    intro k
    rw [pairTags_effG]
    by_cases hk : k = some j₀
    · rw [if_pos hk, if_pos hk]; cases hz : z j₀ <;> simp [zsgn]
    · rw [if_neg hk, if_neg hk]
  set b₂ : ι → ℤ := fun x => residG mo z x j₀ / 2
  have hb₂ : ∀ x, 2 * b₂ x = residG mo z x j₀ := by
    intro x; obtain ⟨a, ha⟩ := resid_evenG hev z x j₀; simp only [b₂]; rw [ha]; omega
  have hb₂0 : ∑ x, b₂ x = 0 := by
    have : ∑ x, 2 * b₂ x = 0 := by simp_rw [hb₂]; exact resid_sumG hsum z j₀
    rw [← mul_sum] at this; omega
  have hb₂B : ∀ x, |b₂ x| ≤ (8 * r : ℕ) := by
    intro x
    have h1 := resid_absG hmo z x j₀; have := hn x
    have h2 := hb₂ x
    rw [abs_le] at h1 ⊢; push_cast; constructor <;> omega
  obtain ⟨c₂, hc₂G, hc₂L, paths, hsrc, hlast, hmom⟩ :=
    correction_flowG hO (8 * r) b₂ hb₂0 hb₂B (by
      have h1 : ∀ x, |b₂ x| ≤ n x := by
        intro x
        have h1 := resid_absG hmo z x j₀
        have h2 := hb₂ x
        rw [abs_le] at h1 ⊢; constructor <;> omega
      have := sum_le_sum fun x (_ : x ∈ univ) => h1 x
      have h2 : (2 * ∑ x, n x : ℕ) ≤ (Atot : ℤ) := by exact_mod_cast hAt
      push_cast at h2 this
      have : (0 : ℤ) ≤ ∑ x, (n x : ℤ) := sum_nonneg fun x _ => by positivity
      linarith) (fun _ => T.1) (fun _ => T.2)
  have hc₂M : ∀ x k, netMomG c₂ x k = b₂ x * (if k = some j₀ then -2 else 0) := by
    intro x k
    rw [hmom, correction_eff_constG (hlast x) (e := if k = some j₀ then -2 else 0)
      (fun s => by unfold unitEffG; exact hT k)]
    unfold unitEffG; rw [hT k]
    have := Int.toNat_sub_toNat_neg (b₂ x)
    rw [← sub_mul]; push_cast [this]; rfl
  set X := univ.filter fun x => n x ≠ 0 ∨ dist₁ x ≠ 0
  refine ⟨c₀ + c₁ + c₂, X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y t h
    simp only [Pi.add_apply] at h
    rcases Nat.eq_zero_or_pos (c₀ x y t) with h0 | h0
    · rcases Nat.eq_zero_or_pos (c₁ x y t) with h1 | h1
      · obtain ⟨hG, s, -, ht⟩ := hc₂G x y t (by omega)
        refine ⟨hG, ?_⟩
        obtain ⟨m1, m2⟩ := pairTags_memG z j₀ (z j₀)
        rcases ht with rfl | rfl
        · exact m1
        · exact m2
      · exact hc₁G x y t h1
    · obtain ⟨hG, ht⟩ := hc₀G x y t h0; exact ⟨hG, Or.inl ht⟩
  · intro x
    rw [sum_moment_residG hc₀M, (base_momentsG hc₀M x).1, hc₂M]
    have h1 : netMomG c₁ x none = 0 := by
      by_cases hs : mk x ≠ some j₀
      · rw [hc₁src x none hs, selEff_noneG]; ring
      · exact hc₁rcv x none hs fun s _ _ => selEff_noneG z mk (deficitG mo z mk) s
    rw [h1]; simp
  · intro x j hj
    rw [sum_moment_residG hc₀M, (base_momentsG hc₀M x).2 j, hc₂M]
    by_cases hjj : j = j₀
    · subst hjj
      have h1 : netMomG c₁ x (some j) = 0 := by
        apply hc₁rcv x _ (by simpa using hj)
        intro s hs _; exact selEff_otherG z mk _ s hs
      rw [h1, if_pos rfl, ← hb₂ x]; ring
    · have hs : mk x ≠ some j₀ := by rw [hj]; exact fun h => hjj (Option.some.inj h)
      rw [hc₁src x _ hs, selEff_axisG z mk _ x hj, ← deficit_twoG hev z mk hj,
        if_neg (fun h => hjj (Option.some.inj h))]
      ring
  · intro x hx k
    simp only [X, mem_filter, mem_univ, true_and, not_or, not_not] at hx
    obtain ⟨hn0, h1⟩ := hx
    have hδ0 : deficitG mo z mk x = 0 := by
      have := deficit_absG hmo z mk x; rw [hn0] at this; simpa using this
    have hb0 : b₂ x = 0 := by
      have := hb₂ x; rw [resid_zeroG hmo hn0] at this; omega
    rw [sum_moment_residG hc₀M, hc₀M, mo_zeroG hmo hn0, mo_zeroG hmo hn0, hc₂M, hb0]
    have e1 : netMomG c₁ x k = 0 := by
      by_cases hs : mk x ≠ some j₀
      · rw [hc₁src x k hs, hδ0]; simp
      · exact hc₁zero x k hs h1
    rw [e1]; ring
  · have hX : X ⊆ (univ.filter fun x => n x ≠ 0) ∪ (univ.filter fun x => dist₁ x ≠ 0) := by
      intro x hx
      simp only [X, mem_filter, mem_univ, true_and] at hx
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have u1 := card_le_card hX
    have u2 := card_union_le (univ.filter fun x => n x ≠ 0) (univ.filter fun x => dist₁ x ≠ 0)
    have c1 := card_pos_le_sumG n
    have c2 := card_pos_le_sumG dist₁
    have e1 : ∑ x, dist₁ x = ∑ x ∈ univ.filter (fun x => mk x ≠ some j₀),
        (deficitG mo z mk x).natAbs := hd₁S
    have h1 : ∑ x ∈ univ.filter (fun x => mk x ≠ some j₀), (deficitG mo z mk x).natAbs ≤
        ∑ x, (deficitG mo z mk x).natAbs := sum_le_sum_of_subset (filter_subset _ _)
    have ht := sum_natAbs_deficit_leG hmo z mk univ
    omega
  · intro x
    rw [load_addG, load_addG]
    have := hc₀L x; have := hc₁L x; have := hc₂L x
    omega

/-- **The request plan** (l. 30–96). -/
theorem request_planG {G : SimpleGraph ι} {K : ℕ → ℕ} {Atot : ℕ} (hO : FlowOracleG G K Atot) (hd : 2 ≤ Fintype.card ι)
    {r : ℕ} (mo : ι → Option (Fin m) → ℤ) (n : ι → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (hAt : 2 * ∑ x, n x ≤ Atot) (hev : ∀ x k, Even (mo x k + n x))
    (hsum : ∀ k, ∑ x, mo x k = 0) (mk : ι → Option (Fin m)) (z : Cube m) :
    ∃ c X, PlanOKG G mo n mk z (2 * K (2 * r) + 8 * K (8 * r)) c X := by
  classical
  by_cases h : ∃ j₀, Fintype.card ι < 2 * (univ.filter fun x => mk x = some j₀).card
  · obtain ⟨j₀, hj⟩ := h
    exact plan_majorityG hO mo n hn hmo hAt hev hsum mk z j₀ hj
  · push Not at h
    exact plan_noMajorityG hO hd mo n hn hmo hAt hev hsum mk z h


end X1362
