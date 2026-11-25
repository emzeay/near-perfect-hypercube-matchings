import X1362.SJ2
import X1362.ClockFilter1
import X1362.ProbCond
import X1362.GluingPairs

/-!
# Survivor forest, part 1: rearming, in the erased-chart world

`X1362-proof.md` l. 2832–2870. `X1362.FR2` (imported by `FR6`/`FR7`) and
`X1362.ErasedChart` both declare `X1362.flipL_flipL`, so `FR7` cannot be
imported together with the erased chart (`SJ2`, `FG*`, `Switch`). This file
re-proves, verbatim, the combinatorial part of `FR6` and `FR7`
(`isAcyclic_sup_leaf`, `keepG`, `retarg`, `newG`, `rearmG`, `rearm_props`,
`disjoint_lists`, `choose_receivers`, **`rearm_reserve`**) in the namespace
`X1362.SFR`, on top of the probability library only (`ProbLLL`, `ClockFilter1`,
`ProbCond`), so that it can be combined with the erased chart. The statements
are identical to those of `FR6`/`FR7`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace X1362

namespace SFR

open Finset SimpleGraph



variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding edges each of which has a leaf end keeps a graph acyclic. -/
lemma isAcyclic_sup_leaf {G R : SimpleGraph V} (hG : G.IsAcyclic)
    (hR : ∀ a b, R.Adj a b → (∀ z, (G ⊔ R).Adj a z → z = b) ∨ (∀ z, (G ⊔ R).Adj b z → z = a)) :
    (G ⊔ R).IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v cyc hc
  have key : ∀ a b, (∀ z, (G ⊔ R).Adj b z → z = a) → b ∈ cyc.support → False := by
    intro a b hb hbs
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hbs
    have hsub : cyc.toSubgraph.neighborSet b ⊆ {a} := by
      intro z hz
      exact hb z (cyc.toSubgraph.adj_sub hz)
    have := Set.ncard_le_ncard hsub (Set.finite_singleton a)
    rw [Set.ncard_singleton] at this
    omega
  have hall : ∀ e ∈ cyc.edges, e ∈ G.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
    have hab : (G ⊔ R).Adj a b := cyc.adj_of_mem_edges he
    rcases hab with hab | hab
    · exact hab
    exfalso
    rcases hR a b hab with h | h
    · exact key b a h (cyc.fst_mem_support_of_mem_edges he)
    · exact key a b h (cyc.snd_mem_support_of_mem_edges he)
  exact hG _ (hc.transfer hall)

/-- The retained part of `J`: edges not meeting the reserve. -/
def keepG (J : SimpleGraph V) (Rs : Finset V) : SimpleGraph V where
  Adj x y := J.Adj x y ∧ x ∉ Rs ∧ y ∉ Rs
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

open Classical in
/-- The retargeted holes: holes whose `J` arm meets the reserve. -/
noncomputable def retarg (J : SimpleGraph V) (holes Rs : Finset V) : Finset V :=
  holes.filter fun h => h ∈ Rs ∨ ∃ u ∈ Rs, J.Adj h u

/-- The new arms. -/
def newG (Rt : Finset V) (r : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ Rt ∧ y = r x

/-- The rearmed selected matching. -/
noncomputable def rearmG (J : SimpleGraph V) (holes Rs : Finset V) (r : V → V) : SimpleGraph V :=
  keepG J Rs ⊔ newG (retarg J holes Rs) r

lemma mem_retarg {J : SimpleGraph V} {holes Rs : Finset V} {h : V} :
    h ∈ retarg J holes Rs ↔ h ∈ holes ∧ (h ∈ Rs ∨ ∃ u ∈ Rs, J.Adj h u) := by
  unfold retarg; simp

/-- **The rearmed matching.** -/
theorem rearm_props (G M J : SimpleGraph V) (holes Rs : Finset V) (r : V → V)
    (hJ : IsMatchingGraph J) (hJG : J ≤ G) (hMJ : ∀ x y, J.Adj x y → ¬ M.Adj x y)
    (hacyc : (M ⊔ J).IsAcyclic) (hHM : ∀ h ∈ holes, ∀ u, ¬ M.Adj h u)
    (hsat : ∀ h ∈ holes, ∃ u, J.Adj h u)
    (hrinj : ∀ h ∈ retarg J holes Rs, ∀ h' ∈ retarg J holes Rs, r h = r h' → h = h')
    (hrG : ∀ h ∈ retarg J holes Rs, G.Adj h (r h))
    (hrhole : ∀ h ∈ retarg J holes Rs, r h ∉ holes)
    (hrexp : ∀ h ∈ retarg J holes Rs, ∀ u, ¬ J.Adj (r h) u)
    (hrout : ∀ h ∈ retarg J holes Rs, r h ∉ Rs) :
    let J' := rearmG J holes Rs r
    IsMatchingGraph J' ∧ J' ≤ G ∧ (∀ h ∈ holes, ∃ u, J'.Adj h u) ∧
      (∀ x y, J'.Adj x y → ¬ M.Adj x y) ∧ (M ⊔ J').IsAcyclic ∧
      (∀ v ∈ Rs, v ∉ holes → ∀ u, ¬ J'.Adj v u) ∧
      (∀ h ∈ holes, h ∈ Rs → J'.Adj h (r h) ∧ r h ∉ Rs) ∧
      (∀ v, v ∉ holes → v ∉ Rs → (∀ u, J.Adj v u → u ∉ Rs) →
        (∀ h ∈ retarg J holes Rs, r h ≠ v) → ∀ u, (J'.Adj v u ↔ J.Adj v u)) := by
  intro J'
  set Rt := retarg J holes Rs
  have hRt : ∀ h ∈ Rt, h ∈ holes := fun h hh => (mem_retarg.mp hh).1
  -- no retained edge at a retargeted hole or a receiver
  have hk1 : ∀ h ∈ Rt, ∀ y, ¬ (keepG J Rs).Adj h y := by
    intro h hh y ⟨hJy, hhR, hyR⟩
    rcases (mem_retarg.mp hh).2 with h1 | ⟨u, hu, hJu⟩
    · exact hhR h1
    · exact hyR (hJ h y u hJy hJu ▸ hu)
  have hk2 : ∀ h ∈ Rt, ∀ y, ¬ (keepG J Rs).Adj (r h) y := fun h hh y hk => hrexp h hh y hk.1
  have hne : ∀ h ∈ Rt, h ≠ r h := fun h hh he => hrhole h hh (he ▸ hRt h hh)
  have hadj : ∀ x y, J'.Adj x y ↔ (keepG J Rs).Adj x y ∨ (x ∈ Rt ∧ y = r x) ∨ (y ∈ Rt ∧ x = r y) := by
    intro x y
    simp only [J', rearmG, newG, sup_adj, fromRel_adj]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · right; refine ⟨?_, h⟩
        rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact hne x hx
        · exact (hne y hy).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- matching
    intro x y z hxy hxz
    rw [hadj] at hxy hxz
    rcases hxy with k1 | ⟨hx, rfl⟩ | ⟨hy, rfl⟩ <;> rcases hxz with k2 | ⟨hx', rfl⟩ | ⟨hz, he⟩
    · exact hJ x y z k1.1 k2.1
    · exact absurd k1 (hk1 x hx' y)
    · exact absurd (he ▸ k1) (hk2 z hz y)
    · exact absurd k2 (hk1 x hx z)
    · rfl
    · exact absurd (he ▸ hRt x hx) (hrhole z hz)
    · exact absurd k2 (hk2 y hy z)
    · exact absurd (hRt _ hx') (hrhole y hy)
    · exact hrinj y hy z hz he
  · -- inside the host
    intro x y hxy
    rw [hadj] at hxy
    rcases hxy with k | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hJG k.1
    · exact hrG x hx
    · exact (hrG y hy).symm
  · -- saturation
    intro h hh
    by_cases hR : h ∈ Rt
    · exact ⟨r h, (hadj _ _).mpr (Or.inr (Or.inl ⟨hR, rfl⟩))⟩
    · obtain ⟨u, hu⟩ := hsat h hh
      have hhR : h ∉ Rs := fun h1 => hR (mem_retarg.mpr ⟨hh, Or.inl h1⟩)
      have huR : u ∉ Rs := fun h1 => hR (mem_retarg.mpr ⟨hh, Or.inr ⟨u, h1, hu⟩⟩)
      exact ⟨u, (hadj _ _).mpr (Or.inl ⟨hu, hhR, huR⟩)⟩
  · -- disjoint from `M`
    intro x y hxy
    rw [hadj] at hxy
    rcases hxy with k | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hMJ x y k.1
    · exact hHM x (hRt x hx) _
    · exact fun hM => hHM y (hRt y hy) _ hM.symm
  · -- acyclic
    have e : M ⊔ J' = (M ⊔ keepG J Rs) ⊔ newG Rt r := by
      simp only [J', rearmG, sup_assoc]; rfl
    rw [e]
    have hle : M ⊔ keepG J Rs ≤ M ⊔ J := sup_le_sup_left (fun x y h => h.1) M
    apply isAcyclic_sup_leaf (hacyc.anti hle)
    intro a b hab
    simp only [newG, fromRel_adj] at hab
    have hfull : ∀ x z, ((M ⊔ keepG J Rs) ⊔ newG Rt r).Adj x z ↔ M.Adj x z ∨ J'.Adj x z := by
      intro x z
      simp only [sup_adj, J', rearmG]
      tauto
    rcases hab.2 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · left
      intro z hz
      rw [hfull, hadj] at hz
      rcases hz with hM | k | ⟨-, rfl⟩ | ⟨hz, he⟩
      · exact absurd hM (hHM a (hRt a ha) z)
      · exact absurd k (hk1 a ha z)
      · rfl
      · exact absurd (he ▸ hRt a ha) (hrhole z hz)
    · right
      intro z hz
      rw [hfull, hadj] at hz
      rcases hz with hM | k | ⟨-, rfl⟩ | ⟨hz, he⟩
      · exact absurd hM (hHM b (hRt b hb) z)
      · exact absurd k (hk1 b hb z)
      · rfl
      · exact absurd (he ▸ hRt b hb) (hrhole z hz)
  · -- covered reserve labels are unused
    intro v hv hvh u hvu
    rw [hadj] at hvu
    rcases hvu with k | ⟨hx, -⟩ | ⟨hu, rfl⟩
    · exact k.2.1 hv
    · exact hvh (hRt v hx)
    · exact hrout u hu hv
  · -- reserve holes are armed outside the reserve
    intro h hh hR
    have hRt' : h ∈ Rt := mem_retarg.mpr ⟨hh, Or.inl hR⟩
    exact ⟨(hadj _ _).mpr (Or.inr (Or.inl ⟨hRt', rfl⟩)), hrout h hRt'⟩
  · -- unchanged labels
    intro v hvh hvR hJR hnr u
    rw [hadj]
    constructor
    · rintro (k | ⟨hx, -⟩ | ⟨hu, rfl⟩)
      · exact k.1
      · exact absurd (hRt v hx) hvh
      · exact absurd rfl (hnr u hu)
    · intro hJu
      exact Or.inl ⟨hJu, hvR, hJR u hJu⟩


end SFR

namespace SFR

open Finset SimpleGraph



/-- **Disjoint candidate lists.** -/
theorem disjoint_lists {X Y : Type*} [DecidableEq X] [DecidableEq Y] (holes : Finset X)
    (C : X → Finset Y) (ℓ d : ℕ) (hd0 : 0 < d) (hC : ∀ x ∈ holes, ℓ * d ≤ (C x).card)
    (hdeg : ∀ y, (holes.filter fun x => y ∈ C x).card ≤ d) :
    ∃ f : {x // x ∈ holes} × Fin ℓ → Y, Function.Injective f ∧ ∀ p, f p ∈ C p.1 := by
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun p : {x // x ∈ holes} × Fin ℓ => C p.1)).mp ?_
  intro s
  set P := s.image fun p => (p.1 : X)
  have hPh : P ⊆ holes := by
    intro x hx; obtain ⟨p, -, rfl⟩ := mem_image.mp hx; exact p.1.2
  have hs : s.card ≤ ℓ * P.card := by
    apply card_le_mul_card_image
    intro x _
    calc (s.filter fun p => (p.1 : X) = x).card ≤ (univ : Finset (Fin ℓ)).card :=
          card_le_card_of_injOn (fun p => p.2) (fun _ _ => mem_univ _) (by
            intro p hp q hq hpq
            have h1 := (mem_filter.mp hp).2
            have h2 := (mem_filter.mp hq).2
            exact Prod.ext (Subtype.ext (h1.trans h2.symm)) hpq)
      _ = ℓ := by simp
  set N := P.biUnion C
  have hN : N ⊆ s.biUnion fun p => C p.1 := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_biUnion.mp hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨p, hp, hyx⟩
  have hsum : ∑ x ∈ P, (C x).card ≤ d * N.card := by
    have e : ∑ x ∈ P, (C x).card = ∑ y ∈ N, (P.filter fun x => y ∈ C x).card := by
      have : ∀ x ∈ P, (C x).card = ∑ y ∈ N, if y ∈ C x then 1 else 0 := by
        intro x hx
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr]
        intro y hy; exact mem_biUnion.mpr ⟨x, hx, hy⟩
      rw [sum_congr rfl this, sum_comm]
      apply sum_congr rfl; intro y _; rw [card_filter]
    rw [e]
    calc ∑ y ∈ N, (P.filter fun x => y ∈ C x).card ≤ ∑ _y ∈ N, d :=
          sum_le_sum fun y _ => (card_le_card (filter_subset_filter _ hPh)).trans (hdeg y)
      _ = d * N.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hlow : ℓ * d * P.card ≤ ∑ x ∈ P, (C x).card := by
    calc ℓ * d * P.card = ∑ _x ∈ P, ℓ * d := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ P, (C x).card := sum_le_sum fun x hx => hC x (hPh hx)
  have h1 : d * (ℓ * P.card) ≤ d * N.card := by nlinarith
  have h2 : ℓ * P.card ≤ N.card := Nat.le_of_mul_le_mul_left h1 hd0
  exact hs.trans (h2.trans (card_le_card hN))

section Recv

variable {X Y Y' : Type*} [DecidableEq X] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- The uniform weight on `Fin ℓ`. -/
noncomputable def unifL {ι : Type*} (ℓ : ℕ) : ι → Fin ℓ → ℝ := fun _ _ => 1 / ℓ

lemma depNbr_card_le' {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (vbl : I → Finset ι) {V Γ : ℕ} (hV : ∀ k, (vbl k).card ≤ V)
    (hΓ : ∀ z, (univ.filter fun k => z ∈ vbl k).card ≤ Γ) (k : I) :
    (depNbr vbl k).card ≤ V * Γ := by
  classical
  have hsub : depNbr vbl k ⊆ (vbl k).biUnion fun z => univ.filter fun k' => z ∈ vbl k' := by
    intro j hj
    unfold depNbr at hj
    obtain ⟨-, -, hd⟩ := mem_filter.mp hj
    obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨z, hz2, mem_filter.mpr ⟨mem_univ _, hz1⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ z ∈ vbl k, (univ.filter fun k' => z ∈ vbl k').card ≤ ∑ _z ∈ vbl k, Γ :=
        sum_le_sum fun z _ => hΓ z
    _ = (vbl k).card * Γ := by rw [sum_const, smul_eq_mul]
    _ ≤ V * Γ := Nat.mul_le_mul_right _ (hV k)

/-- **Choosing the receivers.** -/
theorem choose_receivers (holes : Finset X) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (f : {x // x ∈ holes} × Fin ℓ → Y) (hf : Function.Injective f) (Tn : Y' → Finset Y)
    (n1 : ℕ) (hn1 : 0 < n1) (hTn : ∀ y, (Tn y).card ≤ n1) (Γr : ℕ)
    (hΓr : ∀ x : {x // x ∈ holes}, (univ.filter fun y => ∃ k, f (x, k) ∈ Tn y).card ≤ Γr)
    {ξ t : ℝ} (ht : 0 < t) (hξ : (n1 : ℝ) / ℓ + t ≤ ξ * n1)
    (hL : Real.exp 1 * Real.exp (-2 * t ^ 2 / n1) * ((n1 * Γr : ℕ) + 2) ≤ 1) :
    ∃ ω : {x // x ∈ holes} → Fin ℓ, ∀ y,
      ((univ.filter fun x => f (x, ω x) ∈ Tn y).card : ℝ) < ξ * n1 := by
  classical
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hp0 : ∀ (i : {x // x ∈ holes}) (k : Fin ℓ), 0 ≤ unifL (ι := {x // x ∈ holes}) ℓ i k := fun _ _ => by
    unfold unifL; positivity
  have hp1 : ∀ i : {x // x ∈ holes}, ∑ k, unifL (ι := {x // x ∈ holes}) ℓ i k = 1 := fun _ => by
    unfold unifL; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  set cnt : Y' → ({x // x ∈ holes} → Fin ℓ) → ℝ := fun y ω =>
    ∑ x : {x // x ∈ holes}, if f (x, ω x) ∈ Tn y then (1 : ℝ) else 0
  have hcnt : ∀ y ω, ((univ.filter fun x => f (x, ω x) ∈ Tn y).card : ℝ) = cnt y ω := fun y ω =>
    natCast_card_filter _ _
  set vbl : Y' → Finset {x // x ∈ holes} := fun y => univ.filter fun x => ∃ k, f (x, k) ∈ Tn y
  set Q : Y' → Finset ({x // x ∈ holes} × Fin ℓ) := fun y => univ.filter fun p => f p ∈ Tn y
  have hQ : ∀ y, (Q y).card ≤ n1 := fun y =>
    (card_le_card_of_injOn f (fun p hp => (mem_filter.mp hp).2) (fun p _ q _ h => hf h)).trans
      (hTn y)
  have hvbl : ∀ y, (vbl y).card ≤ n1 := by
    intro y
    have : vbl y ⊆ (Q y).image Prod.fst := by
      intro x hx
      obtain ⟨k, hk⟩ := (mem_filter.mp hx).2
      exact mem_image.mpr ⟨(x, k), mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩
    exact (card_le_card this).trans (card_image_le.trans (hQ y))
  set E : Y' → ({x // x ∈ holes} → Fin ℓ) → Prop := fun y ω => ξ * n1 ≤ cnt y ω
  have hdet : ∀ y, DetBy (vbl y) (E y) := by
    intro y ω a k ha
    have : cnt y (Function.update ω a k) = cnt y ω := by
      simp only [cnt]
      apply sum_congr rfl; intro x _
      by_cases hxa : x = a
      · subst hxa
        have h1 : ∀ k', f (x, k') ∉ Tn y := fun k' hk' => ha (mem_filter.mpr ⟨mem_univ _, k', hk'⟩)
        rw [if_neg (h1 _), if_neg (h1 _)]
      · rw [Function.update_of_ne hxa]
    simp only [E, this]
  -- expectation
  have hEc : ∀ y, pE (unifL (ι := {x // x ∈ holes}) ℓ) (cnt y) ≤ n1 / ℓ := by
    intro y
    simp only [cnt]
    rw [pE_sum]
    have : ∀ x : {x // x ∈ holes}, pE (unifL (ι := {x // x ∈ holes}) ℓ) (fun ω => if f (x, ω x) ∈ Tn y then (1 : ℝ) else 0) =
        ∑ k : Fin ℓ, 1 / ℓ * (if f (x, k) ∈ Tn y then (1 : ℝ) else 0) := by
      intro x
      exact pE_coord (Ω := fun _ => Fin ℓ) hp1 x (fun k => if f (x, k) ∈ Tn y then (1 : ℝ) else 0)
    simp_rw [this, ← mul_sum]
    rw [← Fintype.sum_prod_type' (fun x k => if f (x, k) ∈ Tn y then (1 : ℝ) else 0)]
    have e : (∑ p : {x // x ∈ holes} × Fin ℓ, if f p ∈ Tn y then (1 : ℝ) else 0) = (Q y).card := by
      simp only [Q]; rw [natCast_card_filter]
    rw [e, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hQ y) hℓr.le
  -- bounded differences
  have hbd : ∀ y, BDiff (Ω := fun _ => Fin ℓ) (fun a => if a ∈ vbl y then (1 : ℝ) else 0) (cnt y) := by
    intro y ω a k
    simp only [cnt]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |(if f (x, Function.update ω a k x) ∈ Tn y then (1 : ℝ) else 0) -
          if f (x, ω x) ∈ Tn y then (1 : ℝ) else 0|
        ≤ ∑ x : {x // x ∈ holes}, if x = a then (if a ∈ vbl y then (1 : ℝ) else 0) else 0 := by
          apply sum_le_sum; intro x _
          by_cases hxa : x = a
          · subst hxa
            rw [if_pos rfl]
            by_cases hv : x ∈ vbl y
            · rw [if_pos hv]; split_ifs <;> norm_num
            · rw [if_neg hv]
              have h1 : ∀ k', f (x, k') ∉ Tn y := fun k' hk' =>
                hv (mem_filter.mpr ⟨mem_univ _, k', hk'⟩)
              rw [if_neg (h1 _), if_neg (h1 _)]; simp
          · rw [Function.update_of_ne hxa, if_neg hxa]; simp
      _ = if a ∈ vbl y then (1 : ℝ) else 0 := by rw [sum_ite_eq']; simp
  have hC : ∀ y, ∑ a, (if a ∈ vbl y then (1 : ℝ) else 0) ^ 2 ≤ n1 := by
    intro y
    rw [show (∑ a, (if a ∈ vbl y then (1 : ℝ) else 0) ^ 2) = ∑ a, if a ∈ vbl y then (1 : ℝ) else 0
      from sum_congr rfl fun a _ => by split_ifs <;> norm_num]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hvbl y
  have hn1r : (0 : ℝ) < n1 := by exact_mod_cast hn1
  have hq : ∀ y, pPr (unifL (ι := {x // x ∈ holes}) ℓ) (E y) ≤ Real.exp (-2 * t ^ 2 / n1) := by
    intro y
    have h := mcdiarmid_le hp0 hp1 (hbd y) ht hn1r (hC y)
    refine le_trans (pPr_mono hp0 fun ω hω => ?_) h
    simp only [E] at hω
    have := hEc y
    show t ≤ cnt y ω - pE (unifL ℓ) (cnt y)
    linarith
  have hdeg : ∀ y, (depNbr vbl y).card ≤ n1 * Γr := depNbr_card_le' vbl hvbl (fun x => by
    simpa [vbl] using hΓr x)
  have hL' : Real.exp 1 * Real.exp (-2 * t ^ 2 / n1) * (((n1 * Γr : ℕ) : ℝ) + 2) ≤ 1 := hL
  obtain ⟨ω, hω⟩ := lll_symm hp0 hp1 hdet hdeg hq hL'
  refine ⟨ω, fun y => ?_⟩
  rw [hcnt]
  have := hω y
  simp only [E, not_le] at this
  exact this

end Recv

/-- **Rearming on the chosen reserve.** -/
theorem rearm_reserve {V : Type*} [Fintype V] [DecidableEq V] (G M J : SimpleGraph V)
    (holes Rs : Finset V)
    (hJ : IsMatchingGraph J) (hJG : J ≤ G) (hMJ : ∀ x y, J.Adj x y → ¬ M.Adj x y)
    (hacyc : (M ⊔ J).IsAcyclic) (hHM : ∀ h ∈ holes, ∀ u, ¬ M.Adj h u)
    (hsat : ∀ h ∈ holes, ∃ u, J.Adj h u)
    (Cand : V → Finset V)
    (hcand : ∀ h ∈ retarg J holes Rs, ∀ c ∈ Cand h,
      G.Adj h c ∧ c ∉ holes ∧ (∀ u, ¬ J.Adj c u) ∧ c ∉ Rs)
    (ℓ d : ℕ) (hℓ : 0 < ℓ) (hd0 : 0 < d)
    (hCc : ∀ h ∈ retarg J holes Rs, ℓ * d ≤ (Cand h).card)
    (hCd : ∀ c, ((retarg J holes Rs).filter fun h => c ∈ Cand h).card ≤ d)
    (Tn : V → Finset V) (n1 : ℕ) (hn1 : 0 < n1) (hTn : ∀ y, (Tn y).card ≤ n1) (Γr : ℕ)
    (hΓr : ∀ h ∈ retarg J holes Rs, (univ.filter fun y => ∃ c ∈ Cand h, c ∈ Tn y).card ≤ Γr)
    {ξ t : ℝ} (ht : 0 < t) (hξ : (n1 : ℝ) / ℓ + t ≤ ξ * n1)
    (hL : Real.exp 1 * Real.exp (-2 * t ^ 2 / n1) * ((n1 * Γr : ℕ) + 2) ≤ 1) :
    ∃ r : V → V,
      (∀ h ∈ retarg J holes Rs, r h ∈ Cand h) ∧
      (∀ y, (((retarg J holes Rs).filter fun h => r h ∈ Tn y).card : ℝ) < ξ * n1) ∧
      let J' := rearmG J holes Rs r
      IsMatchingGraph J' ∧ J' ≤ G ∧ (∀ h ∈ holes, ∃ u, J'.Adj h u) ∧
      (∀ x y, J'.Adj x y → ¬ M.Adj x y) ∧ (M ⊔ J').IsAcyclic ∧
      (∀ v ∈ Rs, v ∉ holes → ∀ u, ¬ J'.Adj v u) ∧
      (∀ h ∈ holes, h ∈ Rs → J'.Adj h (r h) ∧ r h ∉ Rs) ∧
      (∀ v, v ∉ holes → v ∉ Rs → (∀ u, J.Adj v u → u ∉ Rs) →
        (∀ h ∈ retarg J holes Rs, r h ≠ v) → ∀ u, (J'.Adj v u ↔ J.Adj v u)) := by
  classical
  set Rt := retarg J holes Rs
  obtain ⟨f, hf, hfC⟩ := disjoint_lists Rt Cand ℓ d hd0 hCc hCd
  obtain ⟨ω, hω⟩ := choose_receivers Rt hℓ f hf Tn n1 hn1 hTn Γr (fun x => by
      refine (card_le_card ?_).trans (hΓr x.1 x.2)
      intro y hy
      obtain ⟨k, hk⟩ := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, f (x, k), hfC (x, k), hk⟩) ht hξ hL
  set r : V → V := fun v => if hv : v ∈ Rt then f (⟨v, hv⟩, ω ⟨v, hv⟩) else v
  have hr : ∀ (h : V) (hh : h ∈ Rt), r h = f (⟨h, hh⟩, ω ⟨h, hh⟩) := fun h hh => by
    simp only [r, dif_pos hh]
  have hrC : ∀ h ∈ Rt, r h ∈ Cand h := fun h hh => by rw [hr h hh]; exact hfC _
  have hrinj : ∀ h ∈ Rt, ∀ h' ∈ Rt, r h = r h' → h = h' := by
    intro h hh h' hh' he
    rw [hr h hh, hr h' hh'] at he
    have := hf he
    exact congrArg Subtype.val (Prod.ext_iff.mp this).1
  have hprops := rearm_props G M J holes Rs r hJ hJG hMJ hacyc hHM hsat hrinj
    (fun h hh => (hcand h hh _ (hrC h hh)).1) (fun h hh => (hcand h hh _ (hrC h hh)).2.1)
    (fun h hh => (hcand h hh _ (hrC h hh)).2.2.1) (fun h hh => (hcand h hh _ (hrC h hh)).2.2.2)
  refine ⟨r, hrC, fun y => ?_, hprops⟩
  have e : (Rt.filter fun h => r h ∈ Tn y).card =
      (univ.filter fun x : {x // x ∈ Rt} => f (x, ω x) ∈ Tn y).card := by
    symm
    apply card_bij (fun x _ => x.1)
    · intro x hx
      refine mem_filter.mpr ⟨x.2, ?_⟩
      rw [hr x.1 x.2]; exact (mem_filter.mp hx).2
    · intro a _ b _ h; exact Subtype.ext h
    · intro b hb
      obtain ⟨hbR, hbT⟩ := mem_filter.mp hb
      refine ⟨⟨b, hbR⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [← hr b hbR]; exact hbT
  rw [e]; exact hω y

end SFR

end X1362
