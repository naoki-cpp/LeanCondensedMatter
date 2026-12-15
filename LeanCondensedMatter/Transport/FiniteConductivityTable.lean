import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.Transport.Core.ConductivityNormalization

set_option linter.style.header false

/-!
# Finite scalar conductivity evaluation tables

This module is the conductivity-specific adapter downstream of the generic finite Lehmann response
boundary. It owns the representation-independent scalar calculation boundary for finite electrical
conductivity. Once an operator-level response theorem has supplied finite Lehmann data and the
scalar expectation of any explicit observable/contact variation, evaluation requires only

```text
Eₙ, pₙ, Aₘₙ, Bₘₙ, ⟨C⟩,
```

plus the positive physical volume, driving frequency, switching rate, and `ℏ`.

`FiniteConductivityTable` therefore extends the generic finite Lehmann calculation boundary with one
scalar contact value. `finiteConductivityTableValue` evaluates that data using the canonical
finite-volume electric-field normalization from `Transport.Core.ConductivityNormalization`.

Unlike the generic finite Lehmann evaluator, this adapter intentionally depends on the electrical-
conductivity contact term and positive-volume vector-potential-to-electric-field normalization.
It remains independent of particle statistics, Fock-space realization, lattice geometry, Peierls
currents, and any concrete model. The operator-to-scalar adapter for a supplied eigenbasis and
response channel is owned by `Transport.FiniteConductivityTable.Eigenbasis`.
-/

namespace QuantumTheory
namespace Transport

open LinearResponse

noncomputable section

/-- Scalar data sufficient to evaluate a finite electrical conductivity once an operator-level
response theorem has supplied the measured/source Lehmann data and explicit contact variation. -/
structure FiniteConductivityTable (ι : Type*) where
  /-- Finite spectral measured/source Lehmann data. -/
  lehmann : FiniteLehmannTable ι
  /-- Scalar expectation of the explicit observable/contact variation. -/
  contact : ℂ

/-- Evaluate finite electrical conductivity from a scalar Lehmann table and contact value.

For `J = -∂H/∂A`, the contact is `⟨-∂²H/∂A²⟩` (Benfatto et al.,
arXiv:cond-mat/0407443, Eqs. (2.8)–(2.11)). The table does not impose this coupling. -/
noncomputable def finiteConductivityTableValue
    {ι : Type*} [Fintype ι]
    (volume : PositiveVolume)
    (hbar omega eta : ℝ) (table : FiniteConductivityTable ι) : ℂ :=
  (finiteLehmannTableResponse hbar omega eta table.lehmann + table.contact) *
    finiteVolumeConductivityNormalization volume omega eta

/-- Static subtraction gives a Kubo–Greenwood-type term plus a static residual.
The sum pairs an unshifted gap with a causal shifted gap, not two independently
broadened Green functions. Equal occupations at equal energies remove zero-gap
transitions; no intraband derivative is taken (compare Calderín et al.,
arXiv:1707.08437, Eq. (2) and §2.2.1).

Cancellation of the static Lehmann response against the contact requires a separate
argument for the chosen coupling. No thermodynamic or DC limit is taken. -/
theorem finiteConductivityTableValue_eq_subtractedLehmann
    {ι : Type*} [Fintype ι]
    (volume : PositiveVolume) (hbar ω η : ℝ) (table : FiniteConductivityTable ι)
    (hhbar : 0 < hbar) (hη : 0 < η)
    (hdeg : ∀ m n, table.lehmann.energy m = table.lehmann.energy n →
      table.lehmann.probability m = table.lehmann.probability n) :
    finiteConductivityTableValue volume hbar ω η table =
      (∑ mn : ι × ι,
        Complex.I * (hbar : ℂ) *
          ((table.lehmann.probability mn.2 - table.lehmann.probability mn.1 : ℝ) : ℂ) *
          table.lehmann.matrixA mn.1 mn.2 * table.lehmann.matrixB mn.2 mn.1 /
          ((((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ)) *
            (((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ) +
              (hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))) /
        (volume.volume : ℂ) +
      (finiteLehmannTableResponse hbar 0 0 table.lehmann + table.contact) *
        finiteVolumeConductivityNormalization volume ω η := by
  have hq := (mul_ne_zero_iff.mp
    (finiteVolumeConductivityDenominator_ne_zero volume ω η (Or.inr hη.ne'))).2
  have hsub := finiteLehmannTableResponse_sub_static hbar ω η table.lehmann hhbar hη
    (fun m n e => by simp [FiniteLehmannTable.transitionNumerator, hdeg m n e])
  rw [finiteConductivityTableValue, sub_eq_iff_eq_add.mp hsub,
    ← adiabaticElectricFieldFactor, add_assoc, add_mul, finiteVolumeConductivityNormalization,
    ← div_eq_mul_inv, mul_comm (adiabaticElectricFieldFactor ω η), mul_div_mul_right _ _ hq]
  simp only [FiniteLehmannTable.transitionNumerator, mul_assoc]

end
end Transport
end QuantumTheory
