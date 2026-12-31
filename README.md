# Near-perfect matchings in large hypercubes extend to Hamilton cycles

> For more related results, please see the [ruskey-savage conjecture](https://github.com/emzeay/ruskey-savage-conjecture) repository.

Lean 4 formalization of a partial result on the **Ruskey-Savage conjecture**, which asks whether every matching in a hypercube extends to a Hamilton cycle.

**Preliminary manuscript.** The proof is an early draft shared for feedback. The exposition may change as the argument is revised and simplified. Lean’s kernel has checked the formal proof with the published results listed below as explicit hypotheses. External independent mathematical review has *not* been completed.

**Reading the result.** The draft in [proof-ai-generated.pdf](proof-ai-generated.pdf) states the theorem and gives the mathematical proof. The verification commands and a guide to the Lean modules are below.

**AI disclosure.** The manuscript was generated with substantial AI assistance. AI tools also assisted with mathematical exploration, checking arguments, and developing the Lean formalization. Citations and attribution to prior work may be incomplete. Corrections and additional references are welcome.

## Statement

There are absolute constants $0<\varepsilon<1$ and $n_0$ such that, for all $n\geq n_0$, every matching in the $n$-dimensional hypercube $Q_n$ extends to a Hamilton cycle if its number $k$ of uncovered vertices per parity satisfies

$$
\delta=n^{-\varepsilon},
\qquad
k\leq 2^{\,n-\delta n}.
$$

A vertex is uncovered if it is incident with no edge of the matching. Each matching edge covers one vertex of each parity, so the uncovered counts agree. The matching can use any coordinate directions, and the uncovered vertices can have any arrangement.

For every fixed $0<\eta<1$, this allows up to $2^{\eta n}$ uncovered vertices per parity once $n$ is sufficiently large.

The main declaration is `NearPerfectHypercubeMatchings.near_perfect_matching_extends_to_hamiltonian_cycle` in [NearPerfectHypercubeMatchings.lean](NearPerfectHypercubeMatchings.lean).

## Verification

Install [Lean and its toolchain manager, elan](https://lean-lang.org/install/). From the repository root, run:

```sh
lake exe cache get
lake build
lake env lean --trust=0 NearPerfectHypercubeMatchings/Audit.lean
```

The project pins Lean **4.36.0** and mathlib through `lean-toolchain` and `lake-manifest.json`. The audit reports the following standard Lean axioms for the main theorem:

```text
[propext, Classical.choice, Quot.sound]
```

There are published results that are explicit hypotheses of the main theorem. They are Fink’s perfect-pairing theorem, the Fink–Mütze two-fault theorem, the Bonami–Beckner inequality, Haxell’s independent-transversal theorem, Win’s bounded-degree spanning-tree theorem, and Brouwer’s fixed-point theorem. All internal proof obligations are discharged in Lean.

## Reading the proof

Start with [proof-ai-generated.pdf](proof-ai-generated.pdf). The proof builds paths through the uncovered vertices, completes a pairing of their endpoints using cube edges, and expands the paths into a Hamilton cycle containing the given matching.

Note that `X1362` was the internal label for this result during development. It appears in the names of the Lean proof modules.

For a route through the formalization:

1. [Reduction to maximal matchings](NearPerfectHypercubeMatchings/X1362/Main.lean) separates the small-
   and large-hole ranges. [The small-hole proof](NearPerfectHypercubeMatchings/X1362/T7Fin9.lean) uses
   signed completion followed by contraction of the duplicated vertices.
2. [The fractional degree witness](NearPerfectHypercubeMatchings/X1362/T13Wit.lean) gives weights for
   preparing the path forest. [The preparatory weight bound](NearPerfectHypercubeMatchings/X1362/T13Main.lean)
   controls how much total weight the construction uses.
3. [The flat reserve](NearPerfectHypercubeMatchings/X1362/FR9.lean) provides endpoints for later joins.
   [Repair and row closure](NearPerfectHypercubeMatchings/X1362/RepairSection.lean) confine the repair
   to a small set of rows, and [cycle opening](NearPerfectHypercubeMatchings/X1362/ClockFinal.lean)
   turns any closed components back into paths.
4. [The survivor estimates](NearPerfectHypercubeMatchings/X1362/SN12.lean) establish the inputs to
   these constructions from a maximal matching. [The final row splice](NearPerfectHypercubeMatchings/X1362/DirectedFinish.lean)
   completes the endpoint pairing, and [Hamilton cycle assembly](NearPerfectHypercubeMatchings/X1362/HighAssembly.lean)
   expands the pairing back into the original cube.

## Attribution and license

Maung Aung (ORCID: [0009-0004-8832-8728](https://orcid.org/0009-0004-8832-8728))

Source and documentation are licensed under the [Apache License, Version 2.0](LICENSE).
