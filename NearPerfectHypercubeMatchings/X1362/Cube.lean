import X1362.Duplicate

/-!
# The hypercube `Q_n`, physical parity, and hole counts per parity

`main-proof.md` l. 11–13: "Parity counts are equal because each edge covers
one label of each parity."
-/

namespace X1362

open SimpleGraph

/-- Labels of `Q_n`: binary words of length `n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The hypercube graph `Q_n`: two labels are adjacent iff they differ in
exactly one coordinate. -/
def cubeGraph (n : ℕ) : SimpleGraph (Cube n) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- Physical parity of a label: its Hamming weight mod 2. -/
def parity {n : ℕ} (x : Cube n) : ZMod 2 := ∑ i, if x i then 1 else 0

/-- A label is even if its weight is even. -/
def IsEven {n : ℕ} (x : Cube n) : Prop := parity x = 0

instance {n : ℕ} (x : Cube n) : Decidable (IsEven x) := inferInstanceAs (Decidable (_ = _))

lemma parity_of_differ_one {n : ℕ} {x y : Cube n} (i : Fin n) (hi : x i ≠ y i)
    (hj : ∀ j, j ≠ i → x j = y j) : parity y = parity x + 1 := by
  unfold parity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ j ∈ Finset.univ.erase i, (if y j then (1 : ZMod 2) else 0) =
      ∑ j ∈ Finset.univ.erase i, (if x j then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj'
    rw [hj j (Finset.ne_of_mem_erase hj')]
  rw [this]
  generalize (∑ j ∈ Finset.univ.erase i, (if x j then (1 : ZMod 2) else 0)) = S
  revert S
  cases hx : x i <;> cases hy : y i <;> rw [hx, hy] at hi <;>
    first | exact absurd rfl hi | decide

lemma cubeGraph_adj_iff_exists {n : ℕ} {x y : Cube n} :
    (cubeGraph n).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  change hammingDist x y = 1 ↔ _
  unfold hammingDist
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · have : i ∈ Finset.univ.filter (fun k => x k ≠ y k) := by rw [hi]; simp
      simpa using this
    · by_contra hne
      have : j ∈ Finset.univ.filter (fun k => x k ≠ y k) := by simpa using hne
      rw [hi] at this
      exact hj (Finset.mem_singleton.mp this)
  · rintro ⟨i, hi, hj⟩
    refine ⟨i, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hk; by_contra hki; exact hk (hj k hki)
    · rintro rfl; exact hi

/-- Adjacent labels have opposite parity. -/
lemma parity_of_adj {n : ℕ} {x y : Cube n} (h : (cubeGraph n).Adj x y) :
    parity y = parity x + 1 := by
  obtain ⟨i, hi, hj⟩ := cubeGraph_adj_iff_exists.mp h
  exact parity_of_differ_one i hi hj

lemma ZMod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma isEven_iff_not_of_adj {n : ℕ} {x y : Cube n} (h : (cubeGraph n).Adj x y) :
    IsEven y ↔ ¬ IsEven x := by
  unfold IsEven
  rw [parity_of_adj h]
  rcases ZMod2_eq_zero_or_one (parity x) with h0 | h0 <;> rw [h0] <;> decide

/-- Flip coordinate `i`. -/
def flip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n := fun j => if j = i then !x j else x j

lemma flip_flip {n : ℕ} (i : Fin n) (x : Cube n) : flip i (flip i x) = x := by
  funext j; by_cases hj : j = i <;> simp [flip, hj]

lemma parity_flip {n : ℕ} (i : Fin n) (x : Cube n) : parity (flip i x) = parity x + 1 :=
  parity_of_differ_one i (by simp [flip]) (fun j hj => by simp [flip, hj])

lemma isEven_flip {n : ℕ} (i : Fin n) (x : Cube n) : IsEven (flip i x) ↔ ¬ IsEven x := by
  unfold IsEven
  rw [parity_flip]
  rcases ZMod2_eq_zero_or_one (parity x) with h0 | h0 <;> rw [h0] <;> decide

/-- For `n ≥ 1`, `Q_n` has equally many even and odd labels. -/
lemma card_even_eq_card_odd {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : Cube n => IsEven x)).card =
      (Finset.univ.filter (fun x : Cube n => ¬ IsEven x)).card := by
  let i : Fin n := ⟨0, hn⟩
  apply Finset.card_nbij' (flip i) (flip i)
  · intro x hx; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [isEven_flip]; exact not_not.mpr hx
  · intro x hx; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [isEven_flip]; exact hx
  · intro x _; exact flip_flip i x
  · intro x _; exact flip_flip i x

/-- **Hole counts per parity are equal** for any matching of `Q_n`, `n ≥ 1`
(`main-proof.md` l. 12): the `M`-partner map is a parity-reversing involution
of the covered labels. -/
lemma holes_even_card_eq_odd {n : ℕ} (hn : 1 ≤ n) {M : (cubeGraph n).Subgraph}
    (hM : M.IsMatching) :
    ((holes M).filter (fun x => IsEven x)).card = ((holes M).filter (fun x => ¬ IsEven x)).card := by
  classical
  -- partner map on covered labels
  let mate : Cube n → Cube n := fun v => if h : v ∈ M.verts then (hM h).choose else v
  have mate_adj : ∀ v, v ∈ M.verts → M.Adj v (mate v) := by
    intro v hv; simp only [mate, hv, dite_true]; exact (hM hv).choose_spec.1
  have mate_mem : ∀ v, v ∈ M.verts → mate v ∈ M.verts := fun v hv => M.edge_vert (mate_adj v hv).symm
  have mate_mate : ∀ v, v ∈ M.verts → mate (mate v) = v := by
    intro v hv
    have h1 := mate_adj (mate v) (mate_mem v hv)
    exact ((hM (mate_mem v hv)).unique h1 (mate_adj v hv).symm)
  have mate_par : ∀ v, v ∈ M.verts → (IsEven (mate v) ↔ ¬ IsEven v) := fun v hv =>
    isEven_iff_not_of_adj (M.adj_sub (mate_adj v hv))
  have hcov : (Finset.univ.filter (fun x : Cube n => IsEven x ∧ x ∈ M.verts)).card =
      (Finset.univ.filter (fun x : Cube n => ¬ IsEven x ∧ x ∈ M.verts)).card := by
    apply Finset.card_nbij' mate mate
    · intro x hx; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨fun h => (mate_par x hx.2).mp h hx.1, mate_mem x hx.2⟩
    · intro x hx; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨(mate_par x hx.2).mpr hx.1, mate_mem x hx.2⟩
    · intro x hx; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      exact mate_mate x hx.2
    · intro x hx; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      exact mate_mate x hx.2
  have hE := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun x : Cube n => IsEven x)) (fun x => x ∈ M.verts)
  have hO := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun x : Cube n => ¬ IsEven x)) (fun x => x ∈ M.verts)
  simp only [Finset.filter_filter] at hE hO
  have h1 : (holes M).filter (fun x => IsEven x) =
      Finset.univ.filter (fun x : Cube n => IsEven x ∧ x ∉ M.verts) := by
    ext x; simp [and_comm]
  have h2 : (holes M).filter (fun x => ¬ IsEven x) =
      Finset.univ.filter (fun x : Cube n => ¬ IsEven x ∧ x ∉ M.verts) := by
    ext x; simp [and_comm]
  rw [h1, h2]
  have := card_even_eq_card_odd hn
  omega

end X1362
