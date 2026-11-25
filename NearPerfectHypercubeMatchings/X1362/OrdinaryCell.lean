import X1362.ExceptionalCell
import X1362.PathSplice2
import X1362.BoxRows

/-!
# Ordinary intervals as cells of the box

`guarded-pure-deletions.md` l. 133–139. Along the outer Gray path, a set of
rows inducing a connected subpath, each purely deleted and phase-balanced
with room for two four-label groups, is pairing-Hamiltonian inside
`Q_d □ Q_m` (the path case of tree splicing, `path_splice`).
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- The Gray path restricted to a set of rows. -/
def grayOn (S : Finset (Cube d)) : SimpleGraph S := (grayG d).comap Subtype.val

/-- **Gray intervals are connected.** -/
theorem grayOn_interval_connected (lo hi : ℕ) (S : Finset (Cube d))
    (hS : ∀ x, x ∈ S ↔ lo ≤ grayIdx x ∧ grayIdx x ≤ hi) (hne : S.Nonempty) :
    (grayOn S).Connected := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hlo : lo < (grayList d).length := by
    have := (hS x₀).mp hx₀; have := grayIdx_lt x₀; omega
  set y₀ := (grayList d)[lo]'hlo
  have hy₀ : y₀ ∈ S := (hS _).mpr (by rw [grayIdx_get]; have := (hS x₀).mp hx₀; omega)
  have key : ∀ n, ∀ x (hx : x ∈ S), grayIdx x = lo + n →
      (grayOn S).Reachable ⟨x, hx⟩ ⟨y₀, hy₀⟩ := by
    intro n
    induction n with
    | zero =>
      intro x hx h
      have : x = y₀ := by rw [← gray_get_idx x]; simp only [h, Nat.add_zero, y₀]
      subst this; rfl
    | succ n ih =>
      intro x hx h
      have hlt : lo + n < (grayList d).length := by have := grayIdx_lt x; omega
      set y := (grayList d)[lo + n]'hlt
      have hyi : grayIdx y = lo + n := grayIdx_get _ hlt
      have hy : y ∈ S := (hS _).mpr (by have := (hS x).mp hx; omega)
      refine (Adj.reachable ?_).trans (ih y hy hyi)
      show (grayG d).Adj x y
      right; omega
  haveI : Nonempty S := ⟨⟨x₀, hx₀⟩⟩
  refine ⟨fun a b => ?_⟩
  have ha := (hS a.1).mp a.2
  have hb := (hS b.1).mp b.2
  exact (key (grayIdx a.1 - lo) a.1 a.2 (by omega)).trans
    (key (grayIdx b.1 - lo) b.1 b.2 (by omega)).symm

open Classical in
lemma grayOn_degree (S : Finset (Cube d)) (c : S) :
    (univ.filter fun c' => (grayOn S).Adj c c').card ≤ 2 := by
  classical
  calc (univ.filter fun c' => (grayOn S).Adj c c').card
      ≤ (univ.filter fun y => (grayG d).Adj c.1 y).card := by
        apply card_le_card_of_injOn Subtype.val
        · intro c' hc'
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc' ⊢
          exact hc'
        · intro a _ b _ h; exact Subtype.ext h
    _ ≤ 2 := by convert grayG_degree d c.1

/-- The embedding of the rows of `S` into the box. -/
def rowsEmb (S : Finset (Cube d)) : S × Cube m ↪ Cube d × Cube m :=
  (Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)

lemma liveSet_map (S : Finset (Cube d)) (D : Cube d → Finset (Cube m)) :
    (liveSet (fun c : S => D c.1) univ).map (rowsEmb S) = liveSet D S := by
  ext ⟨x, w⟩
  simp only [mem_map, mem_liveSet, mem_univ, true_and, rowsEmb, Prod.exists]
  constructor
  · rintro ⟨c, w', hw', he⟩
    simp only [Function.Embedding.coe_prodMap, Prod.map, Function.Embedding.coe_subtype,
      Function.Embedding.refl_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨c.2, hw'⟩
  · rintro ⟨hx, hw⟩
    exact ⟨⟨x, hx⟩, w, hw, rfl⟩

/-- **An ordinary interval cell is pairing-Hamiltonian** (l. 133–139). -/
theorem ordinary_cell (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {R : ℕ}
    (hm : 64 * R + 256 ≤ m) (S : Finset (Cube d)) (hS : (grayOn S).Connected)
    (D : Cube d → Finset (Cube m)) (hbal : ∀ x ∈ S, PhaseBal (D x))
    (hcard : ∀ x ∈ S, (D x).card + 8 ≤ 2 * R)
    (L : SimpleGraph (Cube d × Cube m)) (hL : IsPairingOn (liveSet D S) L) :
    ∃ F, IsCompanionOn (boxHost d m) (liveSet D S) L F := by
  classical
  have hmap := liveSet_map (m := m) S D
  rw [← hmap] at hL ⊢
  obtain ⟨C, hC⟩ := path_splice hFink hFM hS (grayOn_degree S) hm (fun c : S => D c.1)
    (fun c => hbal c.1 c.2) (fun c => hcard c.1 c.2) _ (isPairingOn_comap hL)
  refine ⟨_, companion_map (rowsEmb S) (rowHost (grayOn S) m) (boxHost d m) ?_ hL hC⟩
  rintro ⟨a, w⟩ ⟨b, w'⟩ h
  have := rowHost_le_box (m := m) (Tr := grayG d) (grayG_le d)
  rcases h with ⟨hab, hw⟩ | ⟨hab, hw⟩
  · simp only at hab hw; subst hab
    exact boxProd_adj.mpr (Or.inr ⟨hw, rfl⟩)
  · simp only at hab hw; subst hw
    exact boxProd_adj.mpr (Or.inl ⟨grayG_le d hab, rfl⟩)

end X1362
