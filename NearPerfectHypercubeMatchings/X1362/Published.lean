import X1362.GluingBasic
import X1362.Cube

/-!
# Published results used as explicit hypotheses

Each result is a named `Prop`.  Theorems that use one take it as an explicit
argument, so `#print axioms` stays at the standard axioms and the dependency is
visible in every statement.  The translation "extends to a (Hamilton) cycle" ↔
"has a companion" is as follows: if a cycle `C` contains the perfect matching
`M` of `K(H)` covering every vertex, and all edges of `C \ M` are host edges,
then `F = C \ M` is a perfect matching of the host, disjoint from `M`, with
`M ∪ F = C` one spanning cycle; conversely `M ∪ F` is such a cycle.
-/

namespace X1362

open SimpleGraph Finset

/-- **Fink's perfect-pairing theorem.** J. Fink, *Perfect matchings extend to
Hamilton cycles in hypercubes*, J. Combin. Theory Ser. B 97 (2007) 1074–1076,
in the complete-graph pairing form of Fink's technical report (ITI series
2006-331), restated as Theorem 1.1 of the work on pairing-Hamiltonian prisms
cited in `README.md`: for `d ≥ 2`, every perfect matching of `K(Q_d)` extends
to a Hamilton cycle of `Q_d` using hypercube edges for the extension. -/
def FinkPerfectPairing : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ P : SimpleGraph (Cube d), IsPairing P → ∃ F, IsCompanion (cubeGraph d) P F

/-- The labels of `Q_d` with `x` and `y` deleted. -/
def punctured {d : ℕ} (x y : Cube d) : Finset (Cube d) := (univ.erase x).erase y

/-- `M` contains the half-layer of direction `i` whose endpoints with
`i`-th bit `false` have parity `e` (`e = true`: even). -/
def ContainsHalfLayer {d : ℕ} (M : SimpleGraph (Cube d)) (i : Fin d) (e : Bool) : Prop :=
  ∀ v : Cube d, v i = false → (IsEven v ↔ e = true) → M.Adj v (flip i v)

/-- **Fink–Mütze two-fault theorem.** J. Fink and T. Mütze, *Matchings in
hypercubes extend to long cycles*, SIAM J. Discrete Math. 39(3) (2025)
1826–1854, Theorem 12 (the direction used, `signed-cell-preliminaries.md`
l. 148–152): let `d ≥ 5` and let `x, y` be vertices of opposite parity of
`Q_d`; a perfect matching `M` of `K(Q_d \ {x, y})` containing no half-layer
extends to a cycle avoiding `x` and `y`, i.e. has a companion in
`Q_d - {x, y}`. -/
def FinkMutzeTwoFault : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ x y : Cube d, IsEven x → ¬ IsEven y →
    ∀ M : SimpleGraph (Cube d), IsPairingOn (punctured x y) M →
      (∀ i e, ¬ ContainsHalfLayer M i e) →
      ∃ F, IsCompanionOn (cubeGraph d) (punctured x y) M F

end X1362
