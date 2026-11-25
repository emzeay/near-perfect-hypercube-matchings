import X1362.ForwardCut4

/-!
# Transport tools for the repair cut

* `flipIso j`: flipping one coordinate is an automorphism of `Q_N`; it
  exchanges the parities. Phases seen through `flipIso 0 ≫ ψ` are phases
  seen through `ψ` (`phase_card_flip`), for any symmetric edge predicate.
* `eB_swap`: for a bipartite graph the forward count of `(S, T)` equals that
  of `(O \ T, E \ S)` with the colours exchanged (`X1362-proof.md` l. 3258:
  complementing the cut and exchanging parities keeps the forward count).
* `eB_subtype`: the forward count on the subtype of live labels agrees with
  the count in the ambient graph, when the ambient graph lives on them.
-/

namespace X1362

open Finset SimpleGraph

variable {N : ℕ}

/-- Flipping a coordinate is an automorphism of the cube. -/
def flipIso (j : Fin N) : cubeGraph N ≃g cubeGraph N where
  toFun := flip j
  invFun := flip j
  left_inv := flip_flip j
  right_inv := flip_flip j
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, cubeGraph_adj_iff_flip]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [← flip_flip j y, hi, flip_comm, flip_flip]
    · rintro ⟨i, rfl⟩
      exact ⟨i, flip_comm _ _ _⟩

@[simp] lemma flipIso_apply (j : Fin N) (x : Cube N) : flipIso j x = flip j x := rfl

open Classical in
/-- **Phases through `flipIso j ≫ ψ`.** -/
lemma phase_card_flip {β : Type*} (ψ : Cube N → β) (Q : β → β → Prop) (hQ : ∀ a b, Q a b → Q b a)
    (i j : Fin N) (c : Bool) :
    ((phaseSet i c).filter fun x => Q (ψ (flip j x)) (ψ (flip j (flip i x)))).card =
      ((phaseSet i (if i = j then c else !c)).filter fun y => Q (ψ y) (ψ (flip i y))).card := by
  apply card_bij (fun x _ => flip i (flip j x))
  · intro x hx
    simp only [phaseSet, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨⟨hev, hxi⟩, hq⟩ := hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [isEven_flip, isEven_flip, not_not]; exact hev
    · by_cases hij : i = j
      · subst hij; simp [flip_flip, hxi]
      · rw [if_neg hij, flip_apply_self, flip_apply_ne hij, hxi]
    · rw [flip_flip, flip_comm i j]; exact hQ _ _ hq
  · intro x _ y _ h
    have := congrArg (flip j ∘ flip i) h
    simpa [flip_flip] using this
  · intro y hy
    refine ⟨flip j (flip i y), ?_, by rw [flip_flip, flip_flip]⟩
    simp only [phaseSet, mem_filter, mem_univ, true_and] at hy ⊢
    obtain ⟨⟨hev, hyi⟩, hq⟩ := hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [isEven_flip, isEven_flip, not_not]; exact hev
    · by_cases hij : i = j
      · subst hij; rw [if_pos rfl] at hyi; simp [flip_flip, hyi]
      · rw [if_neg hij] at hyi
        rw [flip_apply_ne hij, flip_apply_self, hyi]; simp
    · have e1 : flip j (flip j (flip i y)) = flip i y := flip_flip _ _
      have e2 : flip j (flip i (flip j (flip i y))) = y := by
        rw [flip_comm i j (flip i y), flip_flip, flip_flip]
      rw [e1, e2]; exact hQ _ _ hq

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **Exchanging the sides of the cut.** -/
lemma eB_swap (col : V → Bool) (H : SimpleGraph V) (hbip : ∀ u v, H.Adj u v → col u ≠ col v)
    (S T : Finset V) (hS : ∀ v ∈ S, col v = true) :
    eB H ((univ.filter fun v => col v = false) \ T) ((univ.filter fun v => col v = true) \ S) =
      eB H S T := by
  set E := univ.filter fun v => col v = true
  set O := univ.filter fun v => col v = false
  unfold eB
  have e1 : ∀ v ∈ O \ T, (univ.filter fun w => H.Adj v w ∧ w ∉ E \ S) = S.filter (H.Adj v) := by
    intro v hv
    have hcv : col v = false := (mem_filter.mp (mem_sdiff.mp hv).1).2
    ext w
    simp only [E, mem_filter, mem_univ, true_and, mem_sdiff, not_and, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      have hc := hbip v w h1; rw [hcv] at hc
      exact ⟨h2 (by cases h : col w <;> simp_all), h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun _ => h1⟩
  have e2 : ∀ w ∈ S, (univ.filter fun v => H.Adj w v ∧ v ∉ T) = (O \ T).filter (H.Adj w) := by
    intro w hw
    ext v
    simp only [O, mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      have hc := hbip w v h1; rw [hS w hw] at hc
      exact ⟨⟨by cases h : col v <;> simp_all, h2⟩, h1⟩
    · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩
  calc ∑ v ∈ O \ T, (univ.filter fun w => H.Adj v w ∧ w ∉ E \ S).card
      = ∑ v ∈ O \ T, (S.filter (H.Adj v)).card := sum_congr rfl (fun v hv => by rw [e1 v hv])
    _ = ∑ w ∈ S, ((O \ T).filter (H.Adj w)).card := by
      simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]
      apply sum_congr rfl; intro w _; apply sum_congr rfl; intro v _
      simp only [H.adj_comm]
    _ = _ := sum_congr rfl (fun w hw => by rw [e2 w hw])

open Classical in
/-- **Forward counts on a subtype.** -/
lemma eB_subtype (Lv : Finset V) (G0 : SimpleGraph V) (hG0 : ∀ u v, G0.Adj u v → u ∈ Lv ∧ v ∈ Lv)
    (S T : Finset {q // q ∈ Lv}) :
    eB (G0.comap (Function.Embedding.subtype _)) S T =
      eB G0 (S.map (Function.Embedding.subtype _)) (T.map (Function.Embedding.subtype _)) := by
  unfold eB
  rw [sum_map]
  apply sum_congr rfl; intro v _
  refine card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw; rw [mem_filter]
    refine ⟨mem_univ _, hw.2.1, fun h => hw.2.2 ?_⟩
    obtain ⟨w', hw', he⟩ := mem_map.mp h
    rw [Subtype.ext he] at hw'
    exact hw'
  · intro a _ b _ h; exact Subtype.ext h
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    refine ⟨⟨y, (hG0 _ _ hy.1).2⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, comap_adj, Function.Embedding.subtype_apply]
    exact ⟨hy.1, fun h => hy.2 (mem_map.mpr ⟨_, h, rfl⟩)⟩

end X1362
