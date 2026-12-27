# Caveats

Active mathematical and formalization constraints. Remove an entry when the limitation no longer
applies.

## Quantum and operator analysis

- **The real spectral trace is not the canonical trace API.**
  Self-adjoint trace-class operators use the general membership predicate with self-adjointness as a separate hypothesis; compactness and absolute spectral summability are derived. The canonical trace on
  general trace-class bounded operators is `IsTraceClass.trace : ℂ`. For self-adjoint trace-class
  operators, `IsTraceClass.realTrace : ℝ` is the lossless real form of that same trace.
  `IsTraceClass.hasSum_eigenvalues_realTrace` gives its spectral sum with multiplicity directly,
  without a second totalized trace definition.

- **Hilbert-basis diagonal operators are not trace-class-specific.**
  `Math/OperatorTheory/Diagonal.lean` constructs the absolutely summable rank-one series and proves
  its basis action, compactness, and positivity for nonnegative real coefficients.
  Trace-class membership follows from the general diagonal criterion in
  `Math/OperatorAlgebra/TraceClass/General.lean`.

- **The general trace-class API is not yet complete as a normed operator ideal.**
  `ContinuousLinearMap.IsTraceClass T` is implemented through Hilbert–Schmidt membership of
  `sqrt(|T|)`, with a basis-independent real trace norm and basis-independent complex trace. Every
  trace-class operator is compact. Membership is closed under addition, scalar multiplication,
  adjoint, and bounded left/right multiplication. The trace norm is invariant under adjoint and nonincreasing under multiplication
  by contractions, with the general bounds `‖WT‖₁ ≤ ‖W‖ ‖T‖₁` and
  `‖TW‖₁ ≤ ‖W‖ ‖T‖₁`. The canonical complex trace is cyclic under bounded
  left/right multiplication; completeness remains missing.

- **Fredholm determinant support is diagonal, not general.**
  `Math/OperatorAlgebra/Fredholm.lean` provides a genuinely infinite-dimensional determinant
  for explicit absolutely summable diagonal coefficients `coeff i`, using the convergent product
  `∏' i, (1 + coeff i)`. This does not define a determinant for arbitrary compact, normal, or
  trace-class operators. Reindexing invariance is proved, but independence from an unrelated
  diagonalizing basis needs a separate spectral-uniqueness theorem.

- **`ContinuousLinearMap.det` is not an infinite-dimensional Fredholm determinant.**
  Mathlib's determinant is used only for finite-dimensional compatibility. It must not be applied
  through fallback behavior or weakened hypotheses to define the infinite-dimensional quantity.
  The general Fredholm theory still requires trace-class approximation/completeness and a
  convergent presentation-independent determinant construction.

- **The bounded-Hamiltonian Gibbs API is finite-dimensional.**
  `gibbsOp hamiltonian β = exp (-β hamiltonian)` is invertible. If it is compact, the identity is compact and the
  Hilbert space is finite-dimensional, so the public bounded `gibbsState` API states
  `FiniteDimensional ℂ H` directly. An infinite-dimensional pure-point Gibbs density
  can instead be built from summable Boltzmann weights and a Hilbert basis.
  For a lower-bounded self-adjoint partial operator and `β > 0`,
  [`LinearPMap.heatOperator_injective`](../LeanCondensedMatter/Math/OperatorTheory/Unbounded/Heat.lean)
  needs neither an eigenbasis nor trace class. Injectivity does not imply bounded
  invertibility: on unit eigenvectors with energies tending to infinity, the
  output norms `exp(−βE)` tend to zero.

- **Von Neumann entropy may be infinite.** A trace-one positive operator can have a summable
  eigenvalue sequence while `∑ -λ log λ` diverges. The canonical entropy is therefore `ENNReal`-
  valued. Use `.toReal` only after proving the entropy is not `⊤`.

- **`Real.log 0 = 0` is a total-function convention.** Arguments involving relative entropy or
  logarithms of density eigenvalues must state the required strict-positivity or support hypotheses.
  Do not reason as though Lean automatically supplies the extended-real value `-∞`.

- **Continuous functional calculus instances may need to be enabled locally.** Consumers using
  `cfc` on bounded operators may require
  `attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus` together with the
  appropriate Mathlib imports.

- **Avoid reindexing dependent spectral index Sigma types when a sum can be split.**
  `EigenvectorIndex hT` requires compactness of `T` so each nonzero eigenspace is finite-dimensional. When the summand
  is independent of the fiber coordinate, use `Summable.tsum_sigma` and evaluate the finite inner
  sum rather than constructing casts and `HEq` proofs between dependent index types.

## State and measurement models

- **Unit vectors are computational representatives, not physical states.**
  Physical pure states are density operators satisfying `QuantumTheory.IsPureDensity`; two
  normalized representatives define the same physical pure state exactly when they differ by a
  unit-modulus global phase. A separate projective/ray quotient presentation is not implemented.

- **Unbounded spectral resolutions and instruments remain incomplete.** `POVM`
  supports measurable outcomes, including continuous ones. The general bounded spectral resolution uses the cyclic L² calculus; instruments/state update and unbounded observables remain outside this construction.

## Second quantization

- **Algebraic Fock space is not a completed Hilbert space.** Coordinate identities on
  `AlgebraicFock` do not automatically establish boundedness, closability, self-adjointness, or
  domain properties on completed Fock space.

- **Bosonic occupation space is infinite even for finitely many modes.**
  `Bosonic.Occupation Mode := Mode →₀ ℕ` is not a finite type. Finite-configuration trace arguments
  cannot be reused without summability proofs.

- **Bosonic creation, annihilation, and number operators are unbounded in the completed theory.**
  They must not be represented as bounded continuous linear maps unless the chosen restriction or
  cutoff makes boundedness true and that fact is proved.

- **Thermal pairing formulas require a free or quasifree state.** An arbitrary interacting Gibbs
  state does not satisfy a pairings-only Bloch–de Dominicis expansion.

## Combinatorics

- **Formal linked-cluster identities do not imply analytic convergence.** Coefficientwise cumulant
  and connected-diagram theorems are valid independently of convergence of the perturbation series,
  existence of `log Z` outside a formal neighborhood, or a thermodynamic limit.
