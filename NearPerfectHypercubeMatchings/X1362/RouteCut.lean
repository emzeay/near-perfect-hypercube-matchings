import X1362.HaxellChoice

/-!
# Routing from a cut criterion

`finite-tools.md` l. 26–49 (routing with a row capacity). In a graph on
rows, integer demands `b` of sum zero with `|b| ≤ B` are carried by an
integral flow on graph arcs with out- and in-loads at most `K + B`. This
holds provided every partition `R, T, U` with no edge from `R` to `T`
satisfies `Σ_R b⁺ ≤ K|U| + Σ_{R∪U} b⁻`. This is the Hall-slot proof of
`lemma9` with a general criterion.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem route_of_cut (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ)
    {b : V → ℤ} (hb0 : ∑ x, b x = 0) {B : ℕ} (hB : ∀ x, |b x| ≤ B)
    (hcrit : ∀ R T U : Finset V, (∀ x, x ∈ R ∨ x ∈ T ∨ x ∈ U) → Disjoint R T → Disjoint R U →
      Disjoint T U → (∀ x ∈ R, ∀ y ∈ T, ¬ G.Adj x y) →
      (∑ x ∈ R, ((b x).toNat : ℤ)) ≤ K * U.card + ∑ y ∈ R ∪ U, ((-b y).toNat : ℤ)) :
    ∃ g : V → V → ℕ, (∀ x y, 0 < g x y → G.Adj x y) ∧
      (∀ x, ((∑ y, g x y : ℕ) : ℤ) - (∑ y, g y x : ℕ) = b x) ∧
      (∀ x, ∑ y, g x y ≤ K + B ∧ ∑ y, g y x ≤ K + B) := by
  classical
  set bp : V → ℕ := fun x => (b x).toNat
  set bm : V → ℕ := fun x => (-b x).toNat
  have hbp : ∀ x, bp x ≤ B := fun x => by
    have := hB x
    exact Int.toNat_le.mpr (by linarith [le_abs_self (b x)])
  have hbm : ∀ x, bm x ≤ B := fun x => by
    have := hB x
    exact Int.toNat_le.mpr (by linarith [neg_abs_le (b x)])
  have hsum : ∑ x, bp x = ∑ x, bm x := by
    have : ∑ x, ((bp x : ℤ) - (bm x : ℤ)) = 0 := by
      simp only [bp, bm]; simp_rw [toNat_diff]; exact hb0
    rw [sum_sub_distrib, sub_eq_zero] at this; exact_mod_cast this
  -- slots
  let ι := Σ x : V, Fin (K + bp x)
  let α := Σ y : V, Fin (K + bm y)
  let t : ι → Finset α := fun s => univ.filter fun a => a.1 = s.1 ∨ G.Adj s.1 a.1
  -- Hall's condition
  have hall : ∀ A : Finset ι, A.card ≤ (A.biUnion t).card := by
    intro A
    set R := A.image Sigma.fst
    set N := R ∪ univ.filter fun y => ∃ x ∈ R, G.Adj x y
    have hA : A.card ≤ ∑ x ∈ R, (K + bp x) := by
      calc A.card ≤ (R.sigma fun x => (univ : Finset (Fin (K + bp x)))).card := by
            apply card_le_card; intro s hs
            exact mem_sigma.mpr ⟨mem_image_of_mem _ hs, mem_univ _⟩
        _ = ∑ x ∈ R, (K + bp x) := by rw [card_sigma]; simp
    have hN : ∑ y ∈ N, (K + bm y) ≤ (A.biUnion t).card := by
      calc ∑ y ∈ N, (K + bm y) = (N.sigma fun y => (univ : Finset (Fin (K + bm y)))).card := by
            rw [card_sigma]; simp
        _ ≤ (A.biUnion t).card := by
            apply card_le_card; intro a ha
            obtain ⟨hy, -⟩ := mem_sigma.mp ha
            rcases mem_union.mp hy with h | h
            · obtain ⟨s, hs, hsa⟩ := mem_image.mp h
              exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, Or.inl hsa.symm⟩⟩
            · obtain ⟨x, hx, hxy⟩ := (mem_filter.mp h).2
              obtain ⟨s, hs, hsx⟩ := mem_image.mp hx
              exact mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, Or.inr (hsx ▸ hxy)⟩⟩
    -- the row inequality
    set U := N \ R
    set T := univ \ N
    have hRU : Disjoint R U := disjoint_sdiff
    have hRT : Disjoint R T := by
      rw [Finset.disjoint_left]; intro x hx hxT
      exact (mem_sdiff.mp hxT).2 (mem_union_left _ hx)
    have hUT : Disjoint U T := by
      rw [Finset.disjoint_left]; intro x hx hxT
      exact (mem_sdiff.mp hxT).2 (mem_sdiff.mp hx).1
    have hcov : ∀ x, x ∈ R ∨ x ∈ T ∨ x ∈ U := by
      intro x
      by_cases h1 : x ∈ R
      · exact Or.inl h1
      by_cases h2 : x ∈ N
      · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨h2, h1⟩))
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_univ _, h2⟩))
    have hnoadj : ∀ x ∈ R, ∀ y ∈ T, ¬ G.Adj x y := by
      intro x hx y hy hxy
      exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, x, hx, hxy⟩))
    have hNRU : N = R ∪ U := by
      ext x; simp only [U, mem_union, mem_sdiff]; constructor
      · intro h; by_cases h' : x ∈ R <;> tauto
      · rintro (h | ⟨h, -⟩); exact mem_union_left _ h; exact h
    have hkey : (∑ x ∈ R, bp x : ℤ) ≤ K * U.card + ∑ y ∈ R ∪ U, (bm y : ℤ) :=
      hcrit R T U hcov hRT hRU hUT.symm hnoadj
    have hineq : ∑ x ∈ R, (K + bp x) ≤ ∑ y ∈ N, (K + bm y) := by
      rw [hNRU, sum_union hRU]
      simp only [sum_add_distrib, sum_const, smul_eq_mul]
      rw [sum_union hRU] at hkey
      have : (∑ x ∈ R, bp x : ℤ) ≤ K * U.card + ((∑ y ∈ R, bm y : ℕ) + (∑ y ∈ U, bm y : ℕ)) := by
        push_cast; linarith
      have : ∑ x ∈ R, bp x ≤ K * U.card + (∑ y ∈ R, bm y + ∑ y ∈ U, bm y) := by exact_mod_cast this
      have := mul_comm K U.card
      linarith
    exact hA.trans (hineq.trans hN)
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hcard : Fintype.card ι = Fintype.card α := by
    simp only [ι, α, Fintype.card_sigma, Fintype.card_fin, sum_add_distrib, hsum]
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  -- the matching counts
  let m : V → V → ℕ := fun x y => (univ.filter fun i : Fin (K + bp x) => (f ⟨x, i⟩).1 = y).card
  have hrow : ∀ x, ∑ y, m x y = K + bp x := by
    intro x
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (K + bp x))))
      (t := univ) (f := fun i => (f ⟨x, i⟩).1) (fun _ _ => mem_univ _)
    simp only [card_univ, Fintype.card_fin] at this
    rw [this]
  have hcol : ∀ y, ∑ x, m x y = K + bm y := by
    intro y
    have h1 : ∑ x, m x y = (univ.filter fun s : ι => (f s).1 = y).card := by
      rw [show (univ.filter fun s : ι => (f s).1 = y) =
          univ.sigma fun x => univ.filter fun i : Fin (K + bp x) => (f ⟨x, i⟩).1 = y by
        ext ⟨x, i⟩; rw [mem_filter, Finset.mem_sigma, mem_filter]; simp, card_sigma]
    have h2 : (univ.filter fun s : ι => (f s).1 = y).card =
        (univ.filter fun a : α => a.1 = y).card := by
      apply card_bij (fun s _ => f s)
      · intro s hs; simpa using hs
      · intro s _ s' _ h; exact hfinj h
      · intro a ha
        obtain ⟨s, rfl⟩ := hfbij.2 a
        exact ⟨s, by simpa using ha, rfl⟩
    have h3 : (univ.filter fun a : α => a.1 = y).card = K + bm y := by
      rw [show (univ.filter fun a : α => a.1 = y) = ({y} : Finset V).sigma fun _ => univ by
        ext ⟨z, j⟩; rw [mem_filter, Finset.mem_sigma, mem_singleton]; simp, card_sigma]
      simp
    rw [h1, h2, h3]
  -- the flow
  let g : V → V → ℕ := fun x y => if x = y then 0 else m x y
  have hgrow : ∀ x, ∑ y, g x y + m x x = K + bp x := by
    intro x; rw [← hrow x, ← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x)]
    simp only [g, ite_true]
    rw [sum_congr rfl fun y hy => if_neg (Ne.symm (ne_of_mem_erase hy))]; ring
  have hgcol : ∀ x, ∑ y, g y x + m x x = K + bm x := by
    intro x; rw [← hcol x, ← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ _ (mem_univ x)]
    simp only [g, ite_true]
    rw [sum_congr rfl fun y hy => if_neg (ne_of_mem_erase hy)]; ring
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [g] at hxy
    split_ifs at hxy with hne
    · exact absurd hxy (lt_irrefl 0)
    obtain ⟨i, hi⟩ := card_pos.mp hxy
    have := hft ⟨x, i⟩
    simp only [t, mem_filter, mem_univ, true_and] at this
    rw [(mem_filter.mp hi).2] at this
    rcases this with h | h
    · exact absurd h.symm hne
    · exact h
  · intro x
    have h1 := hgrow x; have h2 := hgcol x
    have : ((∑ y, g x y : ℕ) : ℤ) - (∑ y, g y x : ℕ) = (bp x : ℤ) - bm x := by
      omega
    rw [this]; exact toNat_diff (b x)
  · intro x
    have h1 := hgrow x; have h2 := hgcol x
    have := hbp x; have := hbm x
    constructor <;> omega


end X1362
