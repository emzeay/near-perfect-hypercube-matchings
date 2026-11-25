import X1362.Cube

/-!
# The small-hole corollary

`main-proof.md` l. 16–26: if `1 ≤ k ≤ n/128` and `n ≥ 512`, a maximal
matching with `k` holes of each parity extends to a Hamilton cycle, using
the nonnegative-surplus case of Theorem 7
(`sparse-signed-completion.md` l. 26–29), kept here as the explicit
hypothesis `Theorem7NonnegSurplus`.
-/

namespace X1362

open SimpleGraph

/-- **Unproved dependency (named hypothesis, not an axiom).**
The nonnegative-surplus case of Theorem 7 (`sparse-signed-completion.md`
l. 9–29): let `H` be an independent set of labels of `Q_n` and `A` a disjoint
set of labels, with signed balance
`|H_even| - |A_even| = |H_odd| - |A_odd| = s`, and `r = (h + a)/2`.
If `r ≥ 1`, `n ≥ 64 r + 256` and `s ≥ 0`, the signed host is
pairing-Hamiltonian. -/
def Theorem7NonnegSurplus : Prop :=
  ∀ (n : ℕ) (H A : Finset (Cube n)) (s : ℤ) (r : ℕ),
    (∀ u ∈ H, ∀ v ∈ H, ¬ (cubeGraph n).Adj u v) →
    Disjoint H A →
    ((H.filter (fun x => IsEven x)).card : ℤ) - (A.filter (fun x => IsEven x)).card = s →
    ((H.filter (fun x => ¬ IsEven x)).card : ℤ) - (A.filter (fun x => ¬ IsEven x)).card = s →
    2 * r = H.card + A.card →
    1 ≤ r → 64 * r + 256 ≤ n → 0 ≤ s →
    PairingHamiltonian (signedHost (cubeGraph n) H A)

/-- The dimension bound of `main-proof.md` l. 20:
for `n ≥ 512` and `k ≤ n/128` we have `n ≥ 64 k + 256`. -/
lemma dimension_bound {n k : ℕ} (hn : 512 ≤ n) (hk : 128 * k ≤ n) : 64 * k + 256 ≤ n := by
  omega

/-- Identification of the signed parameters for the duplicated host of a
matching of `Q_n` with `k` even holes (`main-proof.md` l. 19–20): with
`H = holes M` and `A = ∅`, the odd hole count is also `k`, the surplus is
`s = k`, and the defect parameter is `r = (h + a)/2 = k`. -/
lemma surplus_defect_eq {n k : ℕ} (hn : 1 ≤ n) {M : (cubeGraph n).Subgraph}
    (hM : M.IsMatching) (hk : ((holes M).filter (fun x => IsEven x)).card = k) :
    ((holes M).filter (fun x => ¬ IsEven x)).card = k ∧
    (((holes M).filter (fun x => IsEven x)).card : ℤ) -
        ((∅ : Finset (Cube n)).filter (fun x => IsEven x)).card = k ∧
    (((holes M).filter (fun x => ¬ IsEven x)).card : ℤ) -
        ((∅ : Finset (Cube n)).filter (fun x => ¬ IsEven x)).card = k ∧
    2 * k = (holes M).card + (∅ : Finset (Cube n)).card := by
  have hodd : ((holes M).filter (fun x => ¬ IsEven x)).card = k :=
    (holes_even_card_eq_odd hn hM).symm.trans hk
  have hsplit := Finset.card_filter_add_card_filter_not (s := holes M) (fun x => IsEven x)
  refine ⟨hodd, ?_, ?_, ?_⟩
  · simp [hk]
  · simp [hodd]
  · simp only [Finset.card_empty, add_zero]; omega

/-- **Small-hole corollary** (`main-proof.md` l. 16–26).  Assume the
nonnegative-surplus case of Theorem 7.  Let `M` be an inclusion-maximal
matching of `Q_n` with `k` holes of each parity, `1 ≤ k`, `128 k ≤ n` and
`512 ≤ n`.  Then `Q_n` has a Hamiltonian cycle containing every edge of `M`. -/
theorem small_hole_corollary (T7 : Theorem7NonnegSurplus) {n k : ℕ}
    (M : (cubeGraph n).Subgraph) (hM : IsMaximalMatching M)
    (hk : ((holes M).filter (fun x => IsEven x)).card = k)
    (hk1 : 1 ≤ k) (hkn : 128 * k ≤ n) (hn : 512 ≤ n) :
    ∃ (a : Cube n) (p : (cubeGraph n).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges := by
  obtain ⟨-, hse, hso, hr⟩ := surplus_defect_eq (by omega) hM.1 hk
  have hPH : PairingHamiltonian (dupHost (cubeGraph n) M) :=
    T7 n (holes M) ∅ k k hM.holes_indep (Finset.disjoint_empty_right _) hse hso hr hk1
      (dimension_bound hn hkn) (by positivity)
  obtain ⟨F, hF⟩ := hPH (dupPairing M) (dupPairing_isPairing hM.1)
  exact duplicate_and_contract M hM F hF

/-- Extension step of `main-proof.md` l. 10–11: every matching extends to an
inclusion-maximal matching, and extending can only remove holes. -/
lemma exists_maximal_extension {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M₀ : G.Subgraph) (hM₀ : M₀.IsMatching) :
    ∃ M : G.Subgraph, M₀ ≤ M ∧ IsMaximalMatching M ∧ holes M ⊆ holes M₀ := by
  classical
  have hfin : ({M : G.Subgraph | M.IsMatching}).Finite := Set.toFinite _
  obtain ⟨M, hle, hmax⟩ := hfin.exists_le_maximal (a := M₀) hM₀
  refine ⟨M, hle, ⟨hmax.prop, fun M' hM' hMM' => ?_⟩, ?_⟩
  · exact (hmax.eq_of_ge hM' hMM')
  · intro v hv
    rw [mem_holes] at hv ⊢
    exact fun h => hv (hle.1 h)

end X1362
