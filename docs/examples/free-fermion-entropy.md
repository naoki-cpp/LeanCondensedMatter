# Finite grand-canonical free-fermion entropy

For a finite mode type, one-particle energies `ε : Mode → ℝ`, inverse temperature `β`,
and explicit chemical potential `μ`, the grand-canonical Gibbs generator on the full
occupation Fock space is

```text
K(n) = E(n) - μ N(n),    ξᵢ = εᵢ - μ,
fᵢ = 1 / (exp(β ξᵢ) + 1).
```

This is not the sharp-particle-number canonical ensemble. The physical Hamiltonian
remains `H`; `K = H - μN` determines the equilibrium weights, not the real-time generator.

The theorem uses the existing
`QuantumTheory.eigenbasisGibbsDensityOperator`, specialized to
`Common.finiteHilbertBasis` and `Common.grandCanonicalEnergy ε μ`. There is no
additional finite fermionic density-state constructor. The generic entropy identity, for the dimensionless entropy in this finite Gibbs state, gives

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

The physical, explicit-`μ` entropy endpoint is

```lean
SecondQuantization.Fermionic.
  vonNeumannEntropy_finiteGrandCanonicalGibbs_toReal_eq_sum_fermiDirac
```

The theorem is defined in [`Fermionic.Thermal.GrandCanonicalEntropy`](../../LeanCondensedMatter/SecondQuantization/Fermionic/Thermal/GrandCanonicalEntropy.lean)
for real `β` and `μ`; the physical positive-temperature interpretation selects positive `β`.
The left-hand side is the `toReal` of the finite von Neumann entropy, with no `k_B` factor.
The result is finite-mode and finite-dimensional. It does not claim
factorization for a single fixed-`N` sector or the thermodynamic limit.
