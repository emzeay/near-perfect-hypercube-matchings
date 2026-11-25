import X1362.Separator6
import Mathlib.Combinatorics.Hall.Finite

/-!
# Lemma 9: bounded-load transportation

`packet-transport.md` l. 70–80. In a graph on the rows with the separator
property `min(|S|,|T|) ≤ c |U|`, integer row demands `b` of sum zero with
`|b| ≤ B` are carried by an integral flow on graph arcs. The flow has
divergence `b`, and each row sends and receives at most `⌈cB⌉ + B` units.

**Route.** Integrality comes from Hall's theorem (Mathlib), as the independent
review suggests. Row `x` gets `K + b⁺(x)` source slots and `K + b⁻(x)` target
slots, and a source slot of `x` may use any target slot of `x` or of a
neighbour. Hall's condition is exactly the row-capacity criterion. Summing
the perfect slot matching gives the flow.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The separator property of a graph on rows with constant `c`. -/
def SepProp (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ S T U : Finset V, (∀ x, x ∈ S ∨ x ∈ T ∨ x ∈ U) → Disjoint S T → Disjoint S U →
    Disjoint T U → (∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) → (min S.card T.card : ℝ) ≤ c * U.card

/-- The excess of a row set, bounded by the smaller side. -/
lemma excess_le {b : V → ℤ} (hb0 : ∑ x, b x = 0) {B : ℕ} (hB : ∀ x, |b x| ≤ B)
    (S T U : Finset V) (hcover : ∀ x, x ∈ S ∨ x ∈ T ∨ x ∈ U) (hST : Disjoint S T)
    (hSU : Disjoint S U) (hTU : Disjoint T U) :
    (∑ x ∈ S, (b x).toNat : ℤ) - ∑ x ∈ S ∪ U, ((-b x).toNat : ℤ) ≤ B * min S.card T.card := by
  have hp : ∀ x, ((b x).toNat : ℤ) ≤ B := fun x => by
    have := hB x; have := Int.toNat_le.mpr (show b x ≤ (B : ℤ) by linarith [le_abs_self (b x)])
    exact_mod_cast this
  have hm : ∀ x, ((-b x).toNat : ℤ) ≤ B := fun x => by
    have := hB x
    have := Int.toNat_le.mpr (show -b x ≤ (B : ℤ) by linarith [neg_abs_le (b x)])
    exact_mod_cast this
  have hdiff : ∀ x, ((b x).toNat : ℤ) - ((-b x).toNat : ℤ) = b x := fun x => by
    rcases le_total 0 (b x) with h | h
    · rw [Int.toNat_of_nonneg h, Int.toNat_of_nonpos (by linarith)]; simp
    · rw [Int.toNat_of_nonpos h, Int.toNat_of_nonneg (by linarith)]; ring
  have huniv : (univ : Finset V) = S ∪ T ∪ U := by
    ext x; simp only [mem_univ, mem_union, true_iff]; rcases hcover x with h | h | h <;> tauto
  have hsum : ∑ x, ((b x).toNat : ℤ) = ∑ x, ((-b x).toNat : ℤ) := by
    have : ∑ x, (((b x).toNat : ℤ) - ((-b x).toNat : ℤ)) = 0 := by simp_rw [hdiff]; exact hb0
    rw [sum_sub_distrib] at this; linarith
  have hSTU : Disjoint (S ∪ T) U := disjoint_union_left.mpr ⟨hSU, hTU⟩
  have hsplit : ∀ f : V → ℤ, ∑ x, f x = ∑ x ∈ S, f x + ∑ x ∈ T, f x + ∑ x ∈ U, f x := by
    intro f; rw [huniv, sum_union hSTU, sum_union hST]
  have hSU' : ∀ f : V → ℤ, ∑ x ∈ S ∪ U, f x = ∑ x ∈ S, f x + ∑ x ∈ U, f x :=
    fun f => sum_union hSU
  rw [hSU']
  have hnn : ∀ (A : Finset V) (f : V → ℤ), (∀ x, 0 ≤ f x) → 0 ≤ ∑ x ∈ A, f x :=
    fun A f h => sum_nonneg fun x _ => h x
  have h1 : ∑ x ∈ S, ((b x).toNat : ℤ) ≤ B * S.card := by
    calc ∑ x ∈ S, ((b x).toNat : ℤ) ≤ ∑ _x ∈ S, (B : ℤ) := sum_le_sum fun x _ => hp x
      _ = B * S.card := by rw [sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ x ∈ T, ((-b x).toNat : ℤ) ≤ B * T.card := by
    calc ∑ x ∈ T, ((-b x).toNat : ℤ) ≤ ∑ _x ∈ T, (B : ℤ) := sum_le_sum fun x _ => hm x
      _ = B * T.card := by rw [sum_const, nsmul_eq_mul]; ring
  have e1 := hsplit fun x => ((b x).toNat : ℤ)
  have e2 := hsplit fun x => ((-b x).toNat : ℤ)
  have n1 := hnn S (fun x => ((-b x).toNat : ℤ)) (fun _ => Nat.cast_nonneg _)
  have n2 := hnn U (fun x => ((-b x).toNat : ℤ)) (fun _ => Nat.cast_nonneg _)
  have n3 := hnn T (fun x => ((b x).toNat : ℤ)) (fun _ => Nat.cast_nonneg _)
  have n4 := hnn U (fun x => ((b x).toNat : ℤ)) (fun _ => Nat.cast_nonneg _)
  rcases le_total S.card T.card with h | h
  · rw [min_eq_left (by exact_mod_cast h)]; linarith
  · rw [min_eq_right (by exact_mod_cast h)]; linarith

lemma toNat_diff (z : ℤ) : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by
  rcases le_total 0 z with h | h
  · rw [Int.toNat_of_nonneg h, Int.toNat_of_nonpos (by linarith)]; simp
  · rw [Int.toNat_of_nonpos h, Int.toNat_of_nonneg (by linarith)]; ring

/-- **Lemma 9 (bounded-load transportation)**, flow form: an integral flow on
the graph arcs with divergence `b`, sending and receiving at most
`⌈cB⌉ + B` units at each row. -/
theorem lemma9 (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} (hsep : SepProp G c)
    {b : V → ℤ} (hb0 : ∑ x, b x = 0) {B : ℕ} (hB : ∀ x, |b x| ≤ B) :
    ∃ g : V → V → ℕ, (∀ x y, 0 < g x y → G.Adj x y) ∧
      (∀ x, ((∑ y, g x y : ℕ) : ℤ) - (∑ y, g y x : ℕ) = b x) ∧
      (∀ x, ∑ y, g x y ≤ ⌈c * B⌉₊ + B ∧ ∑ y, g y x ≤ ⌈c * B⌉₊ + B) := by
  classical
  set K := ⌈c * B⌉₊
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
    have hmin := hsep R T U hcov hRT hRU hUT.symm hnoadj
    have hex : (∑ x ∈ R, (bp x : ℤ)) - ∑ y ∈ R ∪ U, (bm y : ℤ) ≤ B * min R.card T.card :=
      excess_le hb0 hB R T U hcov hRT hRU hUT.symm
    have hNRU : N = R ∪ U := by
      ext x; simp only [U, mem_union, mem_sdiff]; constructor
      · intro h; by_cases h' : x ∈ R <;> tauto
      · rintro (h | ⟨h, -⟩); exact mem_union_left _ h; exact h
    have hK : c * B ≤ K := Nat.le_ceil _
    have hkey : (∑ x ∈ R, bp x : ℤ) ≤ K * U.card + ∑ y ∈ R ∪ U, (bm y : ℤ) := by
      have hexR : ((∑ x ∈ R, (bp x : ℤ) : ℤ) : ℝ) - ((∑ y ∈ R ∪ U, (bm y : ℤ) : ℤ) : ℝ) ≤
          (B : ℝ) * min (R.card : ℝ) T.card := by
        have := (Int.cast_le (R := ℝ)).mpr hex
        push_cast at this ⊢; exact this
      have h1 : (B : ℝ) * min (R.card : ℝ) T.card ≤ c * B * U.card := by
        calc (B : ℝ) * min (R.card : ℝ) T.card ≤ B * (c * U.card) :=
              mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg _)
          _ = c * B * U.card := by ring
      have h2 : (c * B * U.card : ℝ) ≤ K * U.card :=
        mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
      have : ((∑ x ∈ R, (bp x : ℤ) : ℤ) : ℝ) ≤ ((K * U.card + ∑ y ∈ R ∪ U, (bm y : ℤ) : ℤ) : ℝ) := by
        push_cast at hexR ⊢; linarith
      have := (Int.cast_le (R := ℝ)).mp this
      push_cast at this ⊢; exact this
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

open Classical in
/-- **Lemma 9 on the cube of rows**: after dispersed edge removal as in Lemma 8
(constant `β` from `lemma8`), demands of sum zero with `|b| ≤ B` are carried
on the kept edges, with at most `⌈2πB√d⌉ + B` units out of and into each row. -/
theorem lemma9_cube (hBB : BonamiBeckner) (k : ℕ) (hk : 1 ≤ k) :
    ∃ β > 0, ∀ (d : ℕ), 1 ≤ d → ∀ Rm : SimpleGraph (Cube d), Rm ≤ cubeGraph d →
      (∀ x, (univ.filter fun i : Fin d => Rm.Adj x (flip i x)).card ≤ k) →
      (∀ i : Fin d, ((univ.filter fun x => Rm.Adj x (flip i x)).card : ℝ) ≤ β * 2 ^ d) →
      ∀ (b : Cube d → ℤ), ∑ x, b x = 0 → ∀ B : ℕ, (∀ x, |b x| ≤ B) →
      ∃ g : Cube d → Cube d → ℕ, (∀ x y, 0 < g x y → (cubeGraph d \ Rm).Adj x y) ∧
        (∀ x, ((∑ y, g x y : ℕ) : ℤ) - (∑ y, g y x : ℕ) = b x) ∧
        (∀ x, ∑ y, g x y ≤ ⌈2 * Real.pi * √d * B⌉₊ + B ∧
          ∑ y, g y x ≤ ⌈2 * Real.pi * √d * B⌉₊ + B) := by
  obtain ⟨β, hβ, h8⟩ := lemma8 hBB k hk
  refine ⟨β, hβ, fun d hd Rm hRm hdeg hdir b hb0 B hB => ?_⟩
  apply lemma9 _ _ hb0 hB
  intro S T U hcov hST hSU hTU hno
  apply h8 d hd Rm hRm hdeg hdir S T U hcov hST hSU hTU
  intro x hx y hy hxy
  by_contra hR
  exact hno x hx y hy ⟨hxy, hR⟩

end X1362
