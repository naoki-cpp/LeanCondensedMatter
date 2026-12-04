import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.Bounded
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Data
import LeanCondensedMatter.Transport.Streda.TraceSpectral

set_option linter.style.header false

/-!
# Finite transport toy models

This module begins the validation layer for the clean finite Kubo–Středa chain. It keeps the toy
models separate from the general theorems and introduces:

* a concrete two-level Hilbert space with a degenerate zero Hamiltonian;
* its canonical finite pure-point basis and uniform diagonal state;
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

open QuantumTheory.LinearResponse QuantumTheory.Transport

noncomputable section

/-- Degenerate two-level free system with `H = 0` and `ℏ = 1`. -/
noncomputable def twoLevelSystem : BoundedFreeSystem (EuclideanSpace ℂ (Fin 2)) where
  hamiltonian := ⟨0, by simp⟩
  hbar := 1
  hbar_pos := by norm_num

/-- Uniform pure-point state on the degenerate two-level basis. -/
noncomputable def twoLevelData : EnergyEigenbasisLehmannData twoLevelSystem (Fin 2) where
  basis := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  energy := fun _ => 0
  hamiltonian_apply_basis := by
    intro i
    simp [twoLevelSystem]
  probability := fun _ => (1 : ℝ) / 2
  probability_nonneg := by
    intro i
    norm_num
  probability_hasSum := by
    convert (Summable.of_finite : Summable fun _ : Fin 2 => (1 : ℝ) / 2).hasSum using 1
    rw [tsum_fintype]
    norm_num [Fin.sum_univ_two]

/-- Independently supplied scalar current on the two-level space. -/
def twoLevelScalarCurrent :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  1

/-- Consequently, the corresponding pointwise Středa surface-derivative plus residual-sea trace
also vanishes. -/
theorem twoLevel_zeroCurrent_streda_sum_zero
    (energy broadening : ℝ) :
    regularizedStredaSurfacePrimitiveTraceDerivative
        twoLevelSystem.hamiltonian.1
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        twoLevelScalarCurrent energy broadening +
      regularizedStredaResidualSeaTraceKernel
        twoLevelSystem.hamiltonian.1
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        twoLevelScalarCurrent energy broadening = 0 := by
  rw [← regularizedBastinTraceIntegrand_eq_surfaceDerivative_add_residualSea]
  simp [regularizedBastinTraceIntegrand, regularizedBastinOperatorIntegrand]

/-- Two-site type used by the finite tight-binding dimer validation. -/
abbrev TwoSite := Fin 2

/-- Hermitian two-site dimer hopping with oriented amplitudes `t` and `star t` and no on-site
terms. -/
noncomputable def twoSiteDimerHopping (t : ℂ) : LocallyFiniteOperator ℂ TwoSite where
  column y := if y = 0 then Finsupp.single 1 t else Finsupp.single 0 (star t)
  incident _ := Finset.univ
  outside_incident := by
    intro x y hy
    simp at hy

end
end Validation
end Fermionic
end SecondQuantization
