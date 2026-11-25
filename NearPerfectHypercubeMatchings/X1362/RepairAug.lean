import X1362.FKN2

/-!
# Short augmenting paths and the exact diffuse repair (abstract form)

`repair-and-row-closure.md` l. 186–205 (`X1362-proof.md` l. 3353–3372). A
bipartite graph `H` (sources `col = true`), arc capacity `K`, target degree
`L0`. An integral assignment `x` is a flow on arcs source → target. From a
deficient source, let `S_j` be the sources reached within `2j` residual
steps and `T_j` the targets within `2j + 1`. If no deficient target is
reached, then `L0 |T_j| + K e(S_j, T̄_j) ≤ L0 |S_{j+1}| - 1`, so the cut
condition with growth `γ` gives `|S_{j+1}| ≥ |S_j| + γ(|S_j|) + 1`.
-/

namespace X1362

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Shortening a chain to a duplicate-free one.** -/
theorem chain_shorten {r : α → α → Prop} :
    ∀ (l : List α) (a b : α), l.IsChain r → l.head? = some a → l.getLast? = some b →
      ∃ l' : List α, l'.IsChain r ∧ l'.head? = some a ∧ l'.getLast? = some b ∧ l'.Nodup ∧
        l'.length ≤ l.length
  | [], a, b, _, h, _ => by simp at h
  | [c], a, b, _, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h1 h2
    subst h1; subst h2
    exact ⟨[c], by simp, rfl, rfl, by simp, le_rfl⟩
  | c :: c' :: l, a, b, hl, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hl' : (c' :: l).IsChain r := hl.tail
    have hr : r c c' := (List.isChain_cons_cons.mp hl).1
    rw [List.getLast?_cons_cons] at h2
    obtain ⟨m, hm, hmh, hml, hmn, hmlen⟩ := chain_shorten (c' :: l) c' b hl' rfl h2
    by_cases hc : c ∈ m
    · refine ⟨m.drop (m.idxOf c), hm.drop _, ?_, ?_, hmn.sublist (List.drop_sublist _ _), ?_⟩
      · have hlt : m.idxOf c < m.length := List.idxOf_lt_length_iff.mpr hc
        rw [List.head?_drop, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
      · have hlt : m.idxOf c < m.length := List.idxOf_lt_length_iff.mpr hc
        rw [List.getLast?_drop, if_neg (by omega), hml]
      · simp only [List.length_drop, List.length_cons] at hmlen ⊢; omega
    · cases m with
      | nil => simp at hmh
      | cons d m' =>
        simp only [List.head?_cons, Option.some.injEq] at hmh
        subst hmh
        refine ⟨c :: d :: m', List.IsChain.cons_cons hr hm, rfl, ?_, List.nodup_cons.mpr ⟨hc, hmn⟩, ?_⟩
        · rw [List.getLast?_cons_cons]; exact hml
        · simp only [List.length_cons] at hmlen ⊢; omega

section Aug

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Arc capacities of the bipartite assignment. -/
noncomputable def capB (col : V → Bool) (H : SimpleGraph V) (K : ℕ) (u v : V) : ℕ :=
  if col u = true ∧ H.Adj u v then K else 0

/-- Degrees of an assignment. -/
def degB (col : V → Bool) (x : V → V → ℕ) (u : V) : ℕ :=
  if col u = true then ∑ v, x u v else ∑ v, x v u

open Classical in
/-- Edges from `S` to vertices outside `T`. -/
noncomputable def eB (H : SimpleGraph V) (S T : Finset V) : ℕ :=
  ∑ v ∈ S, (univ.filter fun w => H.Adj v w ∧ w ∉ T).card

open Classical in
/-- Vertices reached within `k` steps. -/
noncomputable def reachW (r : V → V → Prop) (u0 : V) (k : ℕ) : Finset V :=
  univ.filter fun y => ∃ l : List V, l.IsChain r ∧ l.head? = some u0 ∧ l.getLast? = some y ∧
    l.length ≤ k + 1

lemma mem_reachW {r : V → V → Prop} {u0 y : V} {k : ℕ} :
    y ∈ reachW r u0 k ↔ ∃ l : List V, l.IsChain r ∧ l.head? = some u0 ∧ l.getLast? = some y ∧
      l.length ≤ k + 1 := by
  classical unfold reachW; simp

lemma reachW_zero (r : V → V → Prop) (u0 : V) : u0 ∈ reachW r u0 0 :=
  mem_reachW.mpr ⟨[u0], by simp, rfl, rfl, by simp⟩

lemma reachW_mono {r : V → V → Prop} {u0 : V} {k k' : ℕ} (h : k ≤ k') :
    reachW r u0 k ⊆ reachW r u0 k' := by
  intro y hy
  obtain ⟨l, h1, h2, h3, h4⟩ := mem_reachW.mp hy
  exact mem_reachW.mpr ⟨l, h1, h2, h3, by omega⟩

lemma reachW_step {r : V → V → Prop} {u0 y z : V} {k : ℕ} (hy : y ∈ reachW r u0 k) (hr : r y z) :
    z ∈ reachW r u0 (k + 1) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := mem_reachW.mp hy
  have hne : l ≠ [] := by rintro rfl; simp at h2
  refine mem_reachW.mpr ⟨l ++ [z], h1.append (by simp) ?_, ?_, by simp, by simp; omega⟩
  · intro a ha b hb
    rw [h3] at ha; simp at ha hb; subst ha; subst hb; exact hr
  · rw [List.head?_append, h2]; rfl

open Classical in
/-- **A short augmenting path.** -/
theorem aug_short (col : V → Bool) (H : SimpleGraph V) (K L0 : ℕ)
    (hbip : ∀ u v, H.Adj u v → col u ≠ col v) (x : V → V → ℕ)
    (hx : ∀ u v, x u v ≤ capB col H K u v) (hdeg : ∀ u, degB col x u ≤ L0) (γ : ℕ → ℕ)
    (hcut : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) → S.Nonempty →
      L0 * S.card + L0 * γ S.card ≤ L0 * T.card + K * eB H S T)
    (J0 : ℕ) (hJ0 : ∀ s : ℕ → ℕ, 1 ≤ s 0 → (∀ j < J0, s j + γ (s j) + 1 ≤ s (j + 1)) →
      (univ.filter fun v => col v = true).card < s J0)
    (u0 : V) (hu0 : col u0 = true) (hdef : degB col x u0 < L0) :
    ∃ w, col w = false ∧ degB col x w < L0 ∧
      w ∈ reachW (resArc (capB col H K) x) u0 (2 * J0 + 1) := by
  by_contra hc
  push Not at hc
  set r := resArc (capB col H K) x
  set S : ℕ → Finset V := fun j => (reachW r u0 (2 * j)).filter fun v => col v = true
  set T : ℕ → Finset V := fun j => (reachW r u0 (2 * j + 1)).filter fun w => col w = false
  have hL0 : 1 ≤ L0 := by omega
  have hu0S : ∀ j, u0 ∈ S j := fun j =>
    mem_filter.mpr ⟨reachW_mono (by omega) (reachW_zero r u0), hu0⟩
  have hgrow : ∀ j < J0, (S j).card + γ (S j).card + 1 ≤ (S (j + 1)).card := by
    intro j hj
    -- the targets reached are full
    have hTfull : ∀ w ∈ T j, degB col x w = L0 := by
      intro w hw
      obtain ⟨hwR, hwc⟩ := mem_filter.mp hw
      have := hdeg w
      by_contra hne
      exact hc w hwc (by omega) (reachW_mono (by omega) hwR)
    -- arcs into a reached target come from `S (j+1)`
    have hin : ∀ w ∈ T j, ∀ v, 0 < x v w → v ∈ S (j + 1) := by
      intro w hw v hv
      obtain ⟨hwR, -⟩ := mem_filter.mp hw
      have hcap := hx v w
      have hcv : col v = true := by
        by_contra h; simp only [capB, h] at hcap; simp at hcap; omega
      refine mem_filter.mpr ⟨?_, hcv⟩
      have := reachW_step hwR (show r w v from Or.inr hv)
      exact reachW_mono (by omega) this
    -- arcs out of `S j` to unreached targets are saturated
    have hsat : ∀ v ∈ S j, ∀ w, H.Adj v w → w ∉ T j → x v w = K := by
      intro v hv w hvw hw
      obtain ⟨hvR, hvc⟩ := mem_filter.mp hv
      have hcap : capB col H K v w = K := by simp [capB, hvc, hvw]
      have := hx v w
      by_contra hne
      apply hw
      refine mem_filter.mpr ⟨reachW_step hvR (show r v w from Or.inl (by omega)), ?_⟩
      have := hbip v w hvw; rw [hvc] at this; simpa using this.symm
    have hSsub : S j ⊆ S (j + 1) := fun v hv =>
      mem_filter.mpr ⟨reachW_mono (by omega) (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
    -- the count
    have hdegS : ∀ v ∈ S (j + 1), degB col x v = ∑ w, x v w := fun v hv => by
      simp [degB, (mem_filter.mp hv).2]
    have hdegT : ∀ w ∈ T j, degB col x w = ∑ v, x v w := fun w hw => by
      simp [degB, (mem_filter.mp hw).2]
    have h1 : L0 * (T j).card = ∑ w ∈ T j, ∑ v ∈ S (j + 1), x v w := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_congr rfl; intro w hw
      rw [← hTfull w hw, hdegT w hw]
      symm; apply sum_subset (subset_univ _)
      intro v _ hv; by_contra h; exact hv (hin w hw v (Nat.pos_of_ne_zero h))
    have h2 : K * eB H (S j) (T j) ≤ ∑ v ∈ S j, ∑ w ∈ (T j)ᶜ, x v w := by
      unfold eB; rw [mul_sum]
      apply sum_le_sum; intro v hv
      calc K * (univ.filter fun w => H.Adj v w ∧ w ∉ T j).card
          = ∑ w ∈ univ.filter (fun w => H.Adj v w ∧ w ∉ T j), x v w := by
            rw [mul_comm, ← smul_eq_mul, ← sum_const]
            apply sum_congr rfl; intro w hw
            obtain ⟨h1, h2⟩ := (mem_filter.mp hw).2
            exact (hsat v hv w h1 h2).symm
        _ ≤ ∑ w ∈ (T j)ᶜ, x v w := by
            apply sum_le_sum_of_subset
            intro w hw; exact mem_compl.mpr (mem_filter.mp hw).2.2
    have h3 : ∑ w ∈ T j, ∑ v ∈ S (j + 1), x v w + ∑ v ∈ S j, ∑ w ∈ (T j)ᶜ, x v w ≤
        ∑ v ∈ S (j + 1), degB col x v := by
      rw [sum_comm, sum_congr rfl hdegS]
      have : ∀ v, ∑ w, x v w = ∑ w ∈ T j, x v w + ∑ w ∈ (T j)ᶜ, x v w :=
        fun v => (sum_add_sum_compl _ _).symm
      simp_rw [this]
      rw [sum_add_distrib]
      apply add_le_add le_rfl
      exact sum_le_sum_of_subset hSsub
    have h4 : ∑ v ∈ S (j + 1), degB col x v + 1 ≤ L0 * (S (j + 1)).card := by
      have hcardS : (S (j + 1)).card = ((S (j + 1)).erase u0).card + 1 :=
        (card_erase_add_one (hu0S _)).symm
      have hrest : ∑ v ∈ (S (j + 1)).erase u0, degB col x v ≤ ((S (j + 1)).erase u0).card * L0 := by
        calc ∑ v ∈ (S (j + 1)).erase u0, degB col x v ≤ ∑ _v ∈ (S (j + 1)).erase u0, L0 :=
              sum_le_sum fun v _ => hdeg v
          _ = ((S (j + 1)).erase u0).card * L0 := by rw [sum_const, smul_eq_mul]
      have hsplit : ∑ v ∈ S (j + 1), degB col x v =
          degB col x u0 + ∑ v ∈ (S (j + 1)).erase u0, degB col x v := (add_sum_erase _ _ (hu0S _)).symm
      rw [hsplit, hcardS, mul_add, mul_one, mul_comm L0]
      omega
    have h5 := hcut (S j) (T j) (fun v hv => (mem_filter.mp hv).2) (fun w hw => (mem_filter.mp hw).2)
      ⟨u0, hu0S j⟩
    have h6 : L0 * ((S j).card + γ (S j).card) < L0 * (S (j + 1)).card := by
      rw [mul_add]; omega
    have := Nat.lt_of_mul_lt_mul_left h6
    omega
  have := hJ0 (fun j => (S j).card) (card_pos.mpr ⟨u0, hu0S 0⟩) hgrow
  have : (S J0).card ≤ (univ.filter fun v => col v = true).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
  omega

lemma mem_of_mem_pairsOf {α : Type*} : ∀ {l : List α} {p : α × α}, p ∈ pairsOf l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, h => by simp [pairsOf] at h
  | [_], _, h => by simp [pairsOf] at h
  | a :: b :: t, p, hp => by
    simp only [pairsOf, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · obtain ⟨h1, h2⟩ := mem_of_mem_pairsOf hp
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

lemma mem_of_arcsOf_pos {l : List V} {u v : V} (h : 0 < arcsOf l u v) : u ∈ l ∧ v ∈ l :=
  mem_of_mem_pairsOf (List.count_pos_iff.mp h)

lemma augFlow_eq_of_notMem {cap f : V → V → ℕ} {l : List V} {u v : V} (hu : ¬ (u ∈ l ∧ v ∈ l)) :
    augFlow cap f l u v = f u v := by
  unfold augFlow
  have h1 : arcsOf l u v = 0 := by
    by_contra h; exact hu (mem_of_arcsOf_pos (Nat.pos_of_ne_zero h))
  have h2 : arcsOf l v u = 0 := by
    by_contra h; exact hu (mem_of_arcsOf_pos (Nat.pos_of_ne_zero h)).symm
  rw [h1, h2]; simp

open Classical in
lemma fdiv_eq_degB (col : V → Bool) (H : SimpleGraph V) (K : ℕ) (hbip : ∀ u v, H.Adj u v → col u ≠ col v)
    {x : V → V → ℕ} (hx : ∀ u v, x u v ≤ capB col H K u v) (u : V) :
    fdiv x u = if col u = true then (degB col x u : ℤ) else -(degB col x u : ℤ) := by
  have hz : ∀ a b, (col a = false ∨ ¬ H.Adj a b) → x a b = 0 := by
    intro a b h
    have := hx a b
    have hc : capB col H K a b = 0 := by
      unfold capB; rw [if_neg]; rintro ⟨h1, h2⟩; rcases h with h | h
      · rw [h1] at h; exact absurd h (by simp)
      · exact h h2
    omega
  unfold fdiv degB
  by_cases hu : col u = true
  · rw [if_pos hu, if_pos hu]
    have : ∑ y, (x y u : ℤ) = 0 := by
      apply sum_eq_zero; intro y _
      by_cases hy : col y = true
      · by_cases hyu : H.Adj y u
        · exact absurd (hy.trans hu.symm) (hbip y u hyu)
        · simp [hz y u (Or.inr hyu)]
      · simp [hz y u (Or.inl (by simpa using hy))]
    rw [this]; push_cast; ring
  · rw [if_neg hu, if_neg hu]
    have : ∑ y, (x u y : ℤ) = 0 := by
      apply sum_eq_zero; intro y _; simp [hz u y (Or.inl (by simpa using hu))]
    rw [this]; push_cast; ring

open Classical in
/-- **The exact repair, confined to the augmenting paths.** -/
theorem diffuse_repair (col : V → Bool) (H : SimpleGraph V) (K L0 : ℕ)
    (hbip : ∀ u v, H.Adj u v → col u ≠ col v)
    (hshores : (univ.filter fun v => col v = true).card = (univ.filter fun v => col v = false).card)
    (γ : ℕ → ℕ)
    (hcut : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) → S.Nonempty →
      L0 * S.card + L0 * γ S.card ≤ L0 * T.card + K * eB H S T)
    (J0 : ℕ) (hJ0 : ∀ s : ℕ → ℕ, 1 ≤ s 0 → (∀ j < J0, s j + γ (s j) + 1 ≤ s (j + 1)) →
      (univ.filter fun v => col v = true).card < s J0) :
    ∀ D : ℕ, ∀ x0 : V → V → ℕ, (∀ u v, x0 u v ≤ capB col H K u v) → (∀ u, degB col x0 u ≤ L0) →
      ∑ u ∈ univ.filter (fun v => col v = true), (L0 - degB col x0 u) = D →
      ∃ x : V → V → ℕ, (∀ u v, x u v ≤ capB col H K u v) ∧ (∀ u, degB col x u = L0) ∧
        ∃ Ch : Finset V, Ch.card ≤ D * (2 * J0 + 2) ∧
          ∀ u v, x u v ≠ x0 u v → u ∈ Ch ∧ v ∈ Ch := by
  intro D
  induction D with
  | zero =>
    intro x0 hx0 hdeg hD
    refine ⟨x0, hx0, ?_, ∅, by simp, fun u v h => absurd rfl h⟩
    -- no even deficit, hence no odd deficit
    have hE : ∀ u, col u = true → degB col x0 u = L0 := by
      intro u hu
      have := (sum_eq_zero_iff.mp hD) u (mem_filter.mpr ⟨mem_univ _, hu⟩)
      have := hdeg u; omega
    have htot : ∑ u, fdiv x0 u = 0 := sum_fdiv x0
    have hsplit := sum_filter_add_sum_filter_not univ (fun v => col v = true) (fdiv x0)
    rw [htot] at hsplit
    have hEs : ∑ u ∈ univ.filter (fun v => col v = true), fdiv x0 u =
        (univ.filter fun v => col v = true).card * (L0 : ℤ) := by
      rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
      apply sum_congr rfl; intro u hu
      have hu' := (mem_filter.mp hu).2
      rw [fdiv_eq_degB col H K hbip hx0, if_pos hu', hE u hu']; simp
    have hOs : ∑ u ∈ univ.filter (fun v => ¬ col v = true), fdiv x0 u =
        -∑ u ∈ univ.filter (fun v => ¬ col v = true), (degB col x0 u : ℤ) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro u hu
      rw [fdiv_eq_degB col H K hbip hx0, if_neg (mem_filter.mp hu).2]
    intro u
    by_cases hu : col u = true
    · exact hE u hu
    · by_contra hne
      have hlt : degB col x0 u < L0 := lt_of_le_of_ne (hdeg u) hne
      have hsum : ∑ v ∈ univ.filter (fun v => ¬ col v = true), (degB col x0 v : ℤ) <
          (univ.filter fun v => ¬ col v = true).card * (L0 : ℤ) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
        apply sum_lt_sum
        · intro v _; simp only [Nat.cast_one, one_mul]; exact_mod_cast hdeg v
        · refine ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩, ?_⟩
          simp only [Nat.cast_one, one_mul]; exact_mod_cast hlt
      have hcO : (univ.filter fun v => ¬ col v = true) = univ.filter fun v => col v = false := by
        ext v; simp
      rw [hcO, ← hshores] at hsum
      rw [hEs, hOs, hcO] at hsplit
      linarith
  | succ D ih =>
    intro x0 hx0 hdeg hD
    -- a deficient source
    obtain ⟨u0, hu0E, hu0d⟩ : ∃ u0 ∈ univ.filter (fun v => col v = true), 0 < L0 - degB col x0 u0 := by
      by_contra hc; push Not at hc
      have : ∑ u ∈ univ.filter (fun v => col v = true), (L0 - degB col x0 u) = 0 :=
        sum_eq_zero fun u hu => by have := hc u hu; omega
      omega
    have hu0 := (mem_filter.mp hu0E).2
    obtain ⟨w, hwc, hwd, hwR⟩ := aug_short col H K L0 hbip x0 hx0 hdeg γ hcut J0 hJ0 u0 hu0 (by omega)
    obtain ⟨l0, hl0, hh0, hlast0, hlen0⟩ := mem_reachW.mp hwR
    obtain ⟨l, hl, hh, hlast, hnd, hlen⟩ := chain_shorten l0 u0 w hl0 hh0 hlast0
    have hne : l ≠ [] := by rintro rfl; simp at hh
    have hhd : l.head hne = u0 := by
      have := List.head?_eq_some_head hne; rw [hh] at this; exact (Option.some.inj this).symm
    have hld : l.getLast hne = w := by
      have := List.getLast?_eq_some_getLast hne; rw [hlast] at this; exact (Option.some.inj this).symm
    have huw : u0 ≠ w := by rintro rfl; rw [hu0] at hwc; exact absurd hwc (by simp)
    set x1 := augFlow (capB col H K) x0 l
    have hx1 : ∀ u v, x1 u v ≤ capB col H K u v := fun u v => augFlow_le hx0 hnd u v
    have hdiv : ∀ z, fdiv x1 z = fdiv x0 z + ((if u0 = z then 1 else 0) - (if w = z then 1 else 0)) := by
      intro z; rw [augFlow_div hl hnd hne, hhd, hld]
    have hdeg1 : ∀ z, (degB col x1 z : ℤ) = degB col x0 z + (if u0 = z ∨ w = z then 1 else 0) := by
      intro z
      have e1 := fdiv_eq_degB col H K hbip hx1 z
      have e0 := fdiv_eq_degB col H K hbip hx0 z
      have := hdiv z
      by_cases hz : col z = true
      · rw [if_pos hz] at e1 e0
        have hwz : w ≠ z := by rintro rfl; rw [hwc] at hz; exact absurd hz (by simp)
        rw [if_neg hwz] at this
        by_cases h0 : u0 = z
        · rw [if_pos (Or.inl h0)]; rw [if_pos h0] at this; linarith
        · rw [if_neg (by tauto)]; rw [if_neg h0] at this; linarith
      · rw [if_neg hz] at e1 e0
        have huz : u0 ≠ z := by rintro rfl; exact hz hu0
        rw [if_neg huz] at this
        by_cases h0 : w = z
        · rw [if_pos (Or.inr h0)]; rw [if_pos h0] at this; linarith
        · rw [if_neg (by tauto)]; rw [if_neg h0] at this; linarith
    have hdeg1' : ∀ z, degB col x1 z ≤ L0 := by
      intro z
      have := hdeg1 z
      split_ifs at this with h
      · rcases h with rfl | rfl
        · have : degB col x1 u0 = degB col x0 u0 + 1 := by exact_mod_cast this
          omega
        · have : degB col x1 w = degB col x0 w + 1 := by exact_mod_cast this
          omega
      · have : degB col x1 z = degB col x0 z := by exact_mod_cast (by linarith : (degB col x1 z : ℤ) = degB col x0 z)
        rw [this]; exact hdeg z
    have hD1 : ∑ u ∈ univ.filter (fun v => col v = true), (L0 - degB col x1 u) = D := by
      have hpt : ∀ u ∈ univ.filter (fun v => col v = true),
          L0 - degB col x1 u = (L0 - degB col x0 u) - (if u0 = u then 1 else 0) := by
        intro u hu
        have hu' := (mem_filter.mp hu).2
        have hwu : w ≠ u := by rintro rfl; rw [hwc] at hu'; exact absurd hu' (by simp)
        have := hdeg1 u
        by_cases h0 : u0 = u
        · subst h0
          rw [if_pos (Or.inl rfl)] at this
          have : degB col x1 u0 = degB col x0 u0 + 1 := by exact_mod_cast this
          rw [if_pos rfl]; omega
        · rw [if_neg (by tauto)] at this
          have : degB col x1 u = degB col x0 u := by exact_mod_cast (by linarith : (degB col x1 u : ℤ) = degB col x0 u)
          rw [if_neg h0, this]; simp
      rw [sum_congr rfl hpt]
      have : ∑ u ∈ univ.filter (fun v => col v = true), ((L0 - degB col x0 u) - (if u0 = u then 1 else 0)) =
          ∑ u ∈ univ.filter (fun v => col v = true), (L0 - degB col x0 u) - 1 := by
        rw [← add_sum_erase _ _ hu0E, ← add_sum_erase _ (fun u => L0 - degB col x0 u) hu0E, if_pos rfl]
        have : ∑ u ∈ (univ.filter fun v => col v = true).erase u0,
            ((L0 - degB col x0 u) - (if u0 = u then 1 else 0)) =
            ∑ u ∈ (univ.filter fun v => col v = true).erase u0, (L0 - degB col x0 u) :=
          sum_congr rfl fun u hu => by rw [if_neg (Ne.symm (ne_of_mem_erase hu))]; simp
        rw [this]; omega
      rw [this]; omega
    obtain ⟨x, hx, hxd, Ch, hCh, hChx⟩ := ih x1 hx1 hdeg1' hD1
    refine ⟨x, hx, hxd, Ch ∪ l.toFinset, ?_, fun u v huv => ?_⟩
    · have := card_union_le Ch l.toFinset
      have := List.toFinset_card_le l
      nlinarith
    · by_cases h1 : x u v = x1 u v
      · have h2 : x1 u v ≠ x0 u v := by rw [← h1]; exact huv
        by_contra hc
        have : ¬ (u ∈ l ∧ v ∈ l) := by
          rintro ⟨hu, hv⟩; exact hc ⟨mem_union_right _ (List.mem_toFinset.mpr hu),
            mem_union_right _ (List.mem_toFinset.mpr hv)⟩
        exact h2 (augFlow_eq_of_notMem this)
      · obtain ⟨hu, hv⟩ := hChx u v h1
        exact ⟨mem_union_left _ hu, mem_union_left _ hv⟩

end Aug

end X1362
