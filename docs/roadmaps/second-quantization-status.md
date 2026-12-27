# Second quantization — current status

## Algebraic imaginary-time evolution

For a real diagonal free Hamiltonian on any configuration set, conjugation
multiplies the matrix entry from `n` to `m` by `exp(τ(Eₘ − Eₙ))`.
If each factor evolves with multiplier `exp(τδᵢ)` at the same time, the
[ordered product](../../LeanCondensedMatter/SecondQuantization/Common/ImaginaryTime/Heisenberg.lean)
has multiplier `exp(τ ∑ᵢ δᵢ)` without commuting the factors
(`Common.heisenbergEvolve_prod_ofFn_eq_smul`). Creation and annihilation
carry opposite shifts, so a uniform chemical-potential shift cancels for
a number-conserving vertex, not necessarily for an individual field.

For a bounded generator `K`, [exponential conjugation](../../LeanCondensedMatter/Math/Analysis/ODE/Linear.lean)
takes an observable to `exp(t K) A exp(-t K)`. Use the full grand canonical generator
`K = H - μN` for the Heisenberg picture and its free part for the interaction picture.
[Dyson.evolution_expConj](../../LeanCondensedMatter/Math/Analysis/Dyson/Volterra.lean)
identifies the corresponding Dyson evolution with `exp(t K₀) exp(-t (K₀ + λV))`
for nonnegative times in a complex Banach algebra with unit norm at most one.
The finite Fock calculation specializes this theorem.

On an invariant algebraic domain, `heisenbergEvolve` uses invertible linear maps
supplied by the caller. The weak equation for each linear functional gives the
eigenoperator law when the commutator is a scalar multiple of the observable.
The occupation representation verifies this equation on matrix entries.
CAR and CCR imply the same mode-number commutators. Summing them over the
two occupation supports and the affected mode suffices even for infinite mode sets.
These statements do not assume a bounded exponential on the completed bosonic space.

At each Dyson order, an algebraic interaction reaches only finitely many
configurations per input column. This [support bound](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/DysonExpansion.lean)
implies neither spatial locality nor boundedness on the completion.

## Bosonic fields and Wick factorization

The [canonical commutation relations](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/CCR.lean)
include `Bosonic.comm_annihilate_create` on finite-support vectors for any
mode set, independently of a state. On the completion, the [equal-mode products](completed-space-and-infinite-mode.md#completed-bosonic-free-thermal-representation)
have the domain of the mode number operator.

For the [even-list Wick expansion](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/BlochDeDominicis/ConcreteExpectationRecursion.lean)
`grandCanonicalGibbsExpectation_eq_sum_pairing_concrete`, a convergent free grand
partition sum suffices. It [controls every finite word](thermal-expectation-architecture.md#bosonic-boundary).
Positive scaled gaps suffice only with summable one-particle weights.
