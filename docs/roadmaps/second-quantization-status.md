# Second quantization — current status

## Algebraic imaginary-time evolution

For a real diagonal free Hamiltonian on any configuration set, conjugation
multiplies the matrix entry from `n` to `m` by `exp(τ(Eₘ − Eₙ))`.
If each factor evolves with multiplier `exp(τδᵢ)` at the same time, the
[ordered product](../../LeanCondensedMatter/SecondQuantization/Common/ImaginaryTime/DiagonalEvolution.lean)
has multiplier `exp(τ ∑ᵢ δᵢ)` without commuting the factors
(`Common.heisenbergEvolve_prod_ofFn_eq_smul`). Creation and annihilation
carry opposite shifts, so a uniform chemical-potential shift cancels for
a number-conserving vertex, not necessarily for an individual field.

At each Dyson order, an algebraic interaction reaches only finitely many
configurations per input column. This [support bound](../../LeanCondensedMatter/SecondQuantization/Common/Perturbation/DysonExpansion.lean)
implies neither spatial locality nor boundedness on the completion.

## Bosonic fields and Wick factorization

The [canonical commutation relations](../../LeanCondensedMatter/SecondQuantization/Bosonic/Algebra/CCR.lean)
include `Bosonic.comm_annihilate_create` on finite-support vectors for any
mode set, independently of a state. On the completion, the [equal-mode products](completed-space-and-infinite-mode.md#completed-bosonic-free-thermal-representation)
have the domain of the mode number operator.

For the [even-list Wick expansion](../../LeanCondensedMatter/SecondQuantization/Bosonic/Thermal/BlochDeDominicis/ConcreteExpectationRecursion.lean)
`grandCanonicalGibbsExpectation_eq_sum_pairing_concrete`, require summable Gibbs
numerators for all finite field lists. The empty list forces positive scaled gaps
and a nonzero partition trace. For finite modes the gaps suffice; infinitely many
equal positive gaps violate
[one-particle summability](thermal-expectation-architecture.md#bosonic-boundary).
