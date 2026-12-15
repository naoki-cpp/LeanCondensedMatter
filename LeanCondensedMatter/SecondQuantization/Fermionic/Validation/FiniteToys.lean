import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.Bounded
import LeanCondensedMatter.Transport.Streda.TraceSpectral

set_option linter.style.header false

/-!
# Finite transport toy models

This module begins the validation layer for the clean finite Kubo–Středa chain. It keeps the toy
models separate from the general theorems and introduces:

* a concrete two-level Hilbert space with a degenerate zero Hamiltonian;
* zero-current and independently supplied scalar-current validation data;
* a zero-current check of the canonical Bastin/Středa identity; and
* a nontrivial two-site Hermitian dimer hopping model.

The zero-current Středa statement below is a concrete consequence of the general pointwise
identity, while sign-reversal is recorded once at the general operator level.
No numerical approximation, disorder average, or limiting statement occurs here.
-/

namespace SecondQuantization
namespace Fermionic
namespace Validation

open _root_.SecondQuantization.Fermionic.Lattice

open QuantumTheory.Transport

noncomputable section

/-- Independently supplied scalar current on the two-level space. -/
def twoLevelScalarCurrent :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  1

/-- A zero vertex annihilates the pointwise Středa sum for the zero Hamiltonian. -/
theorem twoLevel_zeroCurrent_streda_sum_zero
    (energy broadening : ℝ) :
    regularizedStredaSurfacePrimitiveTraceDerivative
        0 (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        twoLevelScalarCurrent energy broadening +
      regularizedStredaIITraceKernel
        0 (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        twoLevelScalarCurrent energy broadening = 0 := by
  rw [← regularizedBastinTraceIntegrand_eq_surfaceDerivative_add_stredaII]
  simp [regularizedBastinTraceIntegrand, regularizedBastinOperatorIntegrand,
    bastinOperatorKernelFromPropagators]

/-- Two-site type used by the finite tight-binding dimer validation. -/
abbrev TwoSite := Fin 2

/-- Hermitian two-site dimer hopping with oriented amplitudes `t` and `star t` and no on-site
terms. -/
noncomputable def twoSiteDimerHopping (t : ℂ) : (TwoSite →₀ ℂ) →ₗ[ℂ] (TwoSite →₀ ℂ) :=
  LinearMap.ofFiniteAmplitudes fun x y =>
    if y = 0 then (if x = 1 then t else 0) else (if x = 0 then star t else 0)


end
end Validation
end Fermionic
end SecondQuantization
