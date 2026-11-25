import X1362.MarkedAxis

/-!
# Gray paths

`finite-tools.md` l. 81–90. Start with `0, 1`. Given a path list for `Q_d`,
list it with a new leading bit `0`, then its reversal with leading bit `1`.
The result is a duplicate-free list of all labels whose consecutive labels
are adjacent.
-/

namespace X1362

open Finset

/-- The reflected Gray list of `Q_d`. -/
def grayList : (d : ℕ) → List (Cube d)
  | 0 => [fun _ => false]
  | d + 1 => (grayList d).map (Fin.cons false) ++ ((grayList d).reverse.map (Fin.cons true))

lemma grayList_length : ∀ d, (grayList d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by simp [grayList, grayList_length d, pow_succ]; ring

lemma grayList_ne_nil (d : ℕ) : grayList d ≠ [] := by
  intro h; have := grayList_length d; rw [h] at this
  have h2 : 0 < 2 ^ d := by positivity
  simp at this; omega

lemma mem_grayList : ∀ d (x : Cube d), x ∈ grayList d
  | 0, x => by simp [grayList]; funext i; exact i.elim0
  | d + 1, x => by
    simp only [grayList, List.mem_append, List.mem_map, List.mem_reverse]
    rw [← cons_tail_eq x]
    cases h : x 0
    · exact Or.inl ⟨_, mem_grayList d _, rfl⟩
    · exact Or.inr ⟨_, mem_grayList d _, rfl⟩

lemma grayList_nodup : ∀ d, (grayList d).Nodup
  | 0 => by simp [grayList]
  | d + 1 => by
    simp only [grayList]
    rw [List.nodup_append]
    refine ⟨(grayList_nodup d).map (fun _ _ h => (cons_inj.mp h).2),
      ((List.nodup_reverse.mpr (grayList_nodup d))).map (fun _ _ h => (cons_inj.mp h).2), ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    exact absurd (cons_inj.mp hxy).1 (by decide)

lemma cons_adj {d : ℕ} {b : Bool} {x y : Cube d} (h : (cubeGraph d).Adj x y) :
    (cubeGraph (d + 1)).Adj (Fin.cons b x) (Fin.cons b y) := by
  obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h
  rw [← flip_succ_cons]; exact adj_flip _ _

/-- **Consecutive labels of the Gray list are adjacent.** -/
lemma grayList_chain : ∀ d, List.IsChain (cubeGraph d).Adj (grayList d)
  | 0 => by simp [grayList]
  | d + 1 => by
    have hc := grayList_chain d
    simp only [grayList]
    rw [List.isChain_append]
    refine ⟨List.isChain_map_of_isChain _ (fun x y h => cons_adj h) hc,
      List.isChain_map_of_isChain _ (fun x y h => cons_adj h)
        (List.isChain_reverse.mpr (hc.imp (fun x y h => h.symm))), ?_⟩
    intro x hx y hy
    rw [List.getLast?_map] at hx
    rw [List.head?_map, List.head?_reverse] at hy
    obtain ⟨a, ha, rfl⟩ := Option.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Option.mem_map.mp hy
    rw [Option.mem_def] at ha hb
    rw [ha] at hb; cases hb
    have := adj_flip (0 : Fin (d + 1)) (Fin.cons false a : Cube (d + 1))
    rwa [flip_zero_cons] at this

/-! ## The Gray path graph -/

/-- The position of a label in the Gray list. -/
def grayIdx {d : ℕ} (x : Cube d) : ℕ := (grayList d).idxOf x

lemma grayIdx_lt {d : ℕ} (x : Cube d) : grayIdx x < (grayList d).length :=
  List.idxOf_lt_length_iff.mpr (mem_grayList d x)

lemma gray_get_idx {d : ℕ} (x : Cube d) : (grayList d)[grayIdx x]'(grayIdx_lt x) = x :=
  List.getElem_idxOf (grayIdx_lt x)

lemma grayIdx_get {d : ℕ} (k : ℕ) (hk : k < (grayList d).length) :
    grayIdx ((grayList d)[k]) = k := (grayList_nodup d).idxOf_getElem k hk

/-- The outer Hamilton path: labels consecutive in the Gray list. -/
def grayG (d : ℕ) : SimpleGraph (Cube d) where
  Adj x y := grayIdx x + 1 = grayIdx y ∨ grayIdx y + 1 = grayIdx x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

lemma grayG_le (d : ℕ) : grayG d ≤ cubeGraph d := by
  have hc := List.isChain_iff_getElem.mp (grayList_chain d)
  have key : ∀ x y : Cube d, grayIdx x + 1 = grayIdx y → (cubeGraph d).Adj x y := by
    intro x y h
    have hy := grayIdx_lt y
    have := hc (grayIdx x) (by omega)
    rw [gray_get_idx] at this
    have e : (grayList d)[grayIdx x + 1]'(by omega) = y := by
      simp only [h]; exact gray_get_idx y
    rwa [e] at this
  rintro x y (h | h)
  · exact key x y h
  · exact (key y x h).symm

open Classical in
lemma grayG_degree (d : ℕ) (x : Cube d) :
    (Finset.univ.filter fun y => (grayG d).Adj x y).card ≤ 2 := by
  classical
  -- neighbours are determined by their index
  have hinj : Set.InjOn (grayIdx (d := d)) ↑(Finset.univ.filter fun y => (grayG d).Adj x y) := by
    intro y _ y' _ h
    rw [← gray_get_idx y, ← gray_get_idx y']; simp only [h]
  calc (Finset.univ.filter fun y => (grayG d).Adj x y).card
      ≤ ({grayIdx x + 1, grayIdx x - 1} : Finset ℕ).card := by
        apply card_le_card_of_injOn _ _ hinj
        intro y hy
        have := (mem_filter.mp (mem_coe.mp hy)).2
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases this with h | h <;> omega
    _ ≤ 2 := card_le_two

lemma grayG_connected (d : ℕ) : (grayG d).Connected := by
  have hne := grayList_ne_nil d
  have hpos : 0 < (grayList d).length := List.length_pos_of_ne_nil hne
  set x₀ := (grayList d)[0]'hpos
  have key : ∀ k (hk : k < (grayList d).length), (grayG d).Reachable ((grayList d)[k]) x₀ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      refine (SimpleGraph.Adj.reachable ?_).trans (ih (by omega))
      right; rw [grayIdx_get, grayIdx_get]
  haveI : Nonempty (Cube d) := ⟨x₀⟩
  exact ⟨fun x y => by
    have hx := key _ (grayIdx_lt x); have hy := key _ (grayIdx_lt y)
    rw [gray_get_idx] at hx hy
    exact hx.trans hy.symm⟩

end X1362
