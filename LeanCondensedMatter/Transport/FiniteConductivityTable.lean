import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.Transport.Core.ConductivityNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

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

The conversion from vector-potential response to current-density/electric-field response uses the
canonical positive-volume normalization. -/
noncomputable def finiteConductivityTableValue
    {ι : Type*} [Fintype ι]
    (volume : PositiveVolume)
    (hbar omega eta : ℝ) (table : FiniteConductivityTable ι) : ℂ :=
  (finiteLehmannTableResponse hbar omega eta table.lehmann + table.contact) *
    finiteVolumeConductivityNormalization volume omega eta

/-- Exact finite Kubo–Greenwood subtraction formula, with the possible uncancelled
static response displayed separately. The first sum has one unshifted energy
difference and one causal shifted difference, not two independently broadened
single-particle Green functions. The only zero-gap condition is that occupations
agree within each degenerate eigenspace.

If the static paramagnetic response and contact cancel, the last term vanishes.
Such cancellation must be established from the physical source/observable coupling;
it is not an assumption of this identity. No thermodynamic or DC limit is taken. -/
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
  let q := adiabaticElectricFieldFactor ω η
  let K (mn : ι × ι) : ℂ :=
    Complex.I * (hbar : ℂ) *
      ((table.lehmann.probability mn.2 - table.lehmann.probability mn.1 : ℝ) : ℂ) *
      table.lehmann.matrixA mn.1 mn.2 * table.lehmann.matrixB mn.2 mn.1 /
      ((((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ)) *
        (((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ) +
          (hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))
  have hsub : finiteLehmannTableResponse hbar ω η table.lehmann -
      finiteLehmannTableResponse hbar 0 0 table.lehmann = q * ∑ mn, K mn := by
    simpa only [q, K, adiabaticElectricFieldFactor] using
      finiteLehmannTableResponse_sub_static hbar ω η table.lehmann hhbar hη hdeg
  have hV : (volume.volume : ℂ) ≠ 0 := by exact_mod_cast volume.volume_pos.ne'
  have hq : q ≠ 0 := by
    intro hz
    exact finiteVolumeConductivityDenominator_ne_zero volume ω η (Or.inr hη.ne')
      (by change (volume.volume : ℂ) * q = 0; rw [hz, mul_zero])
  change (finiteLehmannTableResponse hbar ω η table.lehmann + table.contact) *
    finiteVolumeConductivityNormalization volume ω η =
    (∑ mn, K mn) / (volume.volume : ℂ) +
      (finiteLehmannTableResponse hbar 0 0 table.lehmann + table.contact) *
        finiteVolumeConductivityNormalization volume ω η
  have heq : finiteLehmannTableResponse hbar ω η table.lehmann =
      q * (∑ mn, K mn) + finiteLehmannTableResponse hbar 0 0 table.lehmann := by
    rw [← hsub]
    ring
  rw [heq]
  change (q * (∑ mn, K mn) + finiteLehmannTableResponse hbar 0 0 table.lehmann +
    table.contact) * ((volume.volume : ℂ) * q)⁻¹ =
      (∑ mn, K mn) / (volume.volume : ℂ) +
        (finiteLehmannTableResponse hbar 0 0 table.lehmann + table.contact) *
          ((volume.volume : ℂ) * q)⁻¹
  field_simp [hV, hq]
  ring

end
end Transport
end QuantumTheory
