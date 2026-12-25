# Finite grand-canonical free-fermion entropy

For finitely many free fermionic modes the grand-canonical von Neumann
entropy is the sum of the binary entropies of the mode occupations.
Given one-particle energies `εᵢ`, inverse temperature `β` and chemical
potential `μ`, use the full occupation Fock space:

```text
K(n) = E(n) - μ N(n),    ξᵢ = εᵢ - μ,
fᵢ = 1 / (exp(β ξᵢ) + 1).
```

This is not the sharp-particle-number canonical ensemble. The physical Hamiltonian
remains `H`; `K = H - μN` determines the equilibrium weights, not the real-time generator.

Apply the [Gibbs entropy identity](../../LeanCondensedMatter/QuantumTheory/Gibbs/EigenbasisEntropy.lean)
to `QuantumTheory.eigenbasisGibbsDensityOperator` with `(EuclideanSpace.basisFun (Occupation Mode) ℂ).toHilbertBasis`
and `Common.grandCanonicalEnergy ε μ`:

```text
S = β ⟨K⟩ + log Ξ.
```

The partition function factors over modes. For the mean energy, each occupied
mode contributes `ξᵢ` with probability `⟨cᵢ† cᵢ⟩ = fᵢ`, so

```text
Ξ = ∏ᵢ (1 + exp(-β ξᵢ)),   ⟨K⟩ = ∑ᵢ ξᵢ fᵢ.
```

Combining these identities yields

```text
S = ∑ᵢ [-fᵢ log fᵢ - (1-fᵢ) log(1-fᵢ)].
```

This is the diagonal-symbol case of [Dierckx, Fannes and Pogorzelska,
Proposition 4](https://arxiv.org/pdf/0709.1061#page=11), with one-particle
symbol `Q = diag(fᵢ)` and no condition that `Tr Q = 1`.

The [finite-mode theorem](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/GrandCanonicalEntropy.lean)
`SecondQuantization.Fermionic.vonNeumannEntropy_finiteGrandCanonicalGibbs_toReal_eq_sum_fermiDirac`
uses real `β` and `μ`; positive temperature selects `β > 0`. The entropy is
finite and dimensionless. No fixed-particle-number factorization or
thermodynamic limit follows.
