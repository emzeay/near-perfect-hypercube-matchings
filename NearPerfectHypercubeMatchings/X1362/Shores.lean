import X1362.RepairBox

/-!
# Equal shores of the live nonreserve labels

`X1362-proof.md` l. 3319–3322 (the remark that full flats give equal shores).
In the box `Q_D □ Q_R` with `R ≥ 1` and a proper colouring `col`, every row
is balanced (`row_balanced`). The nonreserve rows minus the internal labels
therefore have equal shores as soon as the internal labels do
(**`shores_of_int`**, in the exact form of `RepairHyp.hshores`).
-/

namespace X1362

open Finset

variable {D R : ℕ}

open Classical in
/-- **A row of the box is balanced.** -/
lemma row_balanced (col : Cube D × Cube R → Bool)
    (hbip : ∀ u v, (boxHost D R).Adj u v → col u ≠ col v) (hR : 1 ≤ R) (x : Cube D) :
    (univ.filter fun τ : Cube R => col (x, τ) = true).card =
      (univ.filter fun τ : Cube R => col (x, τ) = false).card := by
  set i : Fin R := ⟨0, hR⟩
  have hfl : ∀ τ, col (x, flip i τ) = !col (x, τ) := by
    intro τ
    have hadj : (boxHost D R).Adj (x, τ) (x, flip i τ) := by
      rw [SimpleGraph.boxProd_adj]
      right; exact ⟨cubeGraph_adj_iff_flip.mpr ⟨i, rfl⟩, rfl⟩
    have := hbip _ _ hadj
    cases h1 : col (x, τ) <;> cases h2 : col (x, flip i τ) <;> simp_all
  apply card_bij (fun τ _ => flip i τ)
  · intro τ hτ
    have := (Finset.mem_filter.mp hτ).2
    exact Finset.mem_filter.mpr ⟨mem_univ _, by rw [hfl, this]; rfl⟩
  · intro a _ b _ h
    have := congrArg (flip i) h; rwa [flip_flip, flip_flip] at this
  · intro τ hτ
    refine ⟨flip i τ, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, flip_flip i τ⟩
    rw [hfl, (Finset.mem_filter.mp hτ).2]; rfl

open Classical in
lemma card_rows_col (col : Cube D × Cube R → Bool)
    (hbip : ∀ u v, (boxHost D R).Adj u v → col u ≠ col v) (hR : 1 ≤ R) (Rows : Finset (Cube D)) :
    ((Rows ×ˢ (univ : Finset (Cube R))).filter fun q => col q = true).card =
      ((Rows ×ˢ (univ : Finset (Cube R))).filter fun q => col q = false).card := by
  have e : ∀ b : Bool, ((Rows ×ˢ (univ : Finset (Cube R))).filter fun q => col q = b).card =
      ∑ x ∈ Rows, (univ.filter fun τ : Cube R => col (x, τ) = b).card := by
    intro b
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Rows)]
    · apply sum_congr rfl; intro x hx
      apply card_bij (fun q _ => q.2)
      · intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨-, hq3⟩ := Finset.mem_filter.mp hq1
        refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [← hq2]; exact hq3
      · intro a ha b' hb h
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        exact Prod.ext (h1.trans h2.symm) h
      · intro τ hτ
        refine ⟨(x, τ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_univ _⟩,
          (Finset.mem_filter.mp hτ).2⟩, rfl⟩, rfl⟩
    · intro q hq
      exact (mem_product.mp (Finset.mem_filter.mp hq).1).1
  rw [e, e]
  exact sum_congr rfl fun x _ => row_balanced col hbip hR x

open Classical in
/-- **Equal shores**, from balanced internal labels. -/
theorem shores_of_int (col : Cube D × Cube R → Bool)
    (hbip : ∀ u v, (boxHost D R).Adj u v → col u ≠ col v) (hR : 1 ≤ R) (F : Finset (Cube D))
    (Int' : Finset (Cube D × Cube R)) (hInt : Int' ⊆ univ.filter fun q : Cube D × Cube R => q.1 ∉ F)
    (hIb : (Int'.filter fun q => col q = true).card = (Int'.filter fun q => col q = false).card) :
    (univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
      col v = true).card =
    (univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
      col v = false).card := by
  set N := univ.filter fun q : Cube D × Cube R => q.1 ∉ F
  have hsub : ∀ b : Bool, (univ.filter fun v : {q // q ∈ N \ Int'} => col v = b).card =
      ((N \ Int').filter fun q => col q = b).card := by
    intro b
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1; ext q
    simp only [mem_map, Finset.mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨q, h1⟩, h2, rfl⟩
  have hN : N = (univ.filter fun x : Cube D => x ∉ F) ×ˢ (univ : Finset (Cube R)) := by
    ext q; simp [N]
  have hrows := card_rows_col col hbip hR (univ.filter fun x : Cube D => x ∉ F)
  rw [← hN] at hrows
  have hsplit : ∀ b : Bool, ((N \ Int').filter fun q => col q = b).card + (Int'.filter fun q => col q = b).card =
      (N.filter fun q => col q = b).card := by
    intro b
    have e : (N \ Int').filter (fun q => col q = b) = N.filter (fun q => col q = b) \
        Int'.filter (fun q => col q = b) := by
      ext q; simp only [Finset.mem_filter, mem_sdiff]; tauto
    rw [e, card_sdiff_add_card_eq_card]
    exact filter_subset_filter _ hInt
  have h1 := hsplit true; have h2 := hsplit false
  have key : ((N \ Int').filter fun q => col q = true).card = ((N \ Int').filter fun q => col q = false).card := by
    omega
  convert (hsub true).trans (key.trans (hsub false).symm) using 4

end X1362
