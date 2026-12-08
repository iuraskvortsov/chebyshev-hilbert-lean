# Nonconvex Chebyshev sets in real Hilbert spaces

Lean 4 formalizations accompanying *Nonconvex Chebyshev sets in real Hilbert spaces* by **Ilia Bardamov and Yury Skvortsov**.

A set is Chebyshev if every point of the ambient space has exactly one nearest point in the set. Each project proves the existence of a nonempty, norm-closed, nonconvex Chebyshev set for the standard Hilbert norm.

| Ambient real Hilbert space | Existence theorem | Metric formulation |
| --- | --- | --- |
| Nonseparable ℓ²(ℝ × ℝ; ℝ) | [`ChebyshevCandidate.chebyshev_counterexample`](nonseparable/Counterexample.lean) | [`ChebyshevSpecification.general_is_false`](nonseparable/Specification.lean) refutes universal convexity using `Metric.infDist`. |
| Separable ℓ²(ℕ; ℝ) | [`SeparableChebyshev.counterexample`](separable/SeparableProof.lean) | [`SeparableAudit.Required`](separable/Audit/Expected.lean) uses only mathlib in its formulation. [`the_required_statement`](separable/Audit/Statement.lean) checks that the proof has this type. |

## Build

Install [elan](https://lean-lang.org/install/) and Git. From the repository root, run either or both commands. The first run downloads the pinned Lean toolchain and mathlib dependencies.

```sh
(cd nonseparable && lake exe cache get && lake build)
(cd separable && lake exe cache get && lake build)
```

Each directory is a separate Lake project because the two proofs use different modules with some of the same names. Both projects pin Lean **4.19.0** and the same [mathlib revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). GitHub Actions runs the two builds separately.

## Reading the proofs

In the nonseparable construction, [Anchors.lean](nonseparable/Anchors.lean) assigns a free coordinate to each vector's weight. [Rigidity.lean](nonseparable/Rigidity.lean) and [Boundary.lean](nonseparable/Boundary.lean) give the properties used to construct the nearest point.

In the separable construction, [SeparableWindows.lean](separable/SeparableWindows.lean) and [SeparableSelectors.lean](separable/SeparableSelectors.lean) implement the tests on rational intervals. The formal potential is defined in [SeparablePotential.lean](separable/SeparablePotential.lean) using the recursion in [SeparableRecurrence.lean](separable/SeparableRecurrence.lean). The paper sums that recursion as a geometric series before proving the weighted midpoint estimate.

## Independent kernel checks

Besides Lean's kernel, the exported proof terms were checked with [Nanoda 0.4.13](https://github.com/ammkrn/nanoda_lib/tree/418320295890faed83a96fd97907b12a3b6728c2). To repeat these checks, first build the relevant project as above. Make the pinned [lean4export](https://github.com/leanprover/lean4export/tree/bae5a4a9c1cddec1fd97a82907cb5be9da884b2d) and `nanoda_bin` executables available on your path.

From `nonseparable/` run

```sh
lake env lean4export Specification -- ChebyshevSpecification.general_is_false > general.ndjson
nanoda_bin nanoda.json < general.ndjson
```

From `separable/` run

```sh
lake env lean4export SeparableProof -- SeparableChebyshev.counterexample > separable.ndjson
nanoda_bin nanoda.json < separable.ndjson
```

| Reference export | Declarations checked | SHA-256 of uncompressed export |
| --- | ---: | --- |
| Nonseparable | 25,583 | `0f8e0634db83b84ea9dd3bafd8f1ef3dda478fce81732fbe319c133108a4af8c` |
| Separable | 33,788 | `0d2b552368133924d3f8ea94c376c1c42d39c5a166e8b8094c1f267bf0eff3d4` |

Both Nanoda configurations allow only `propext`, `Classical.choice`, and `Quot.sound`.
