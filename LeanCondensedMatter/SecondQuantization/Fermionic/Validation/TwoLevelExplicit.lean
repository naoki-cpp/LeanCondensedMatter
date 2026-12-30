import LeanCondensedMatter.Transport.Resolvent.Spectral
import LeanCondensedMatter.Transport.Streda.TraceSpectral

set_option linter.style.header false

/-!
# Exact two-level Bastin and Středa checks

For the degenerate zero Hamiltonian, a zero vertex gives a zero Středa sum.
An independently chosen identity current tests the nonzero canonical finite pure-point
Bastin trace at `E = 1`, `γ = 1`.

The result is the nonzero value `-2`. It therefore checks the overall retarded/advanced sign and the
multiplicity of the two-level trace independently of the abstract Bastin/Středa decomposition. The
same value is then transferred to the Středa surface-plus-sea side by the proved pointwise identity.
No numerical approximation, disorder average, or limiting procedure is used.
-/

namespace SecondQuantization
namespace Fermionic
namespace Validation

open scoped BigOperators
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

/-- Closed scalar form of the canonical Bastin spectral trace for the identity-current two-level
toy. Both levels have the same zero energy, so the outer trace contributes the explicit factor two. -/
theorem twoLevel_scalarCurrent_spectralTraceSum
    (basis : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
    (energy broadening : ℝ) (_hb : broadening ≠ 0) :
    regularizedBastinSpectralTraceSum
        basis (fun _ => 0)
        twoLevelScalarCurrent twoLevelScalarCurrent energy broadening =
      2 *
        ((spectralParameter .retarded energy broadening)⁻¹ -
          (spectralParameter .advanced energy broadening)⁻¹) *
        (((spectralParameter .retarded energy broadening)⁻¹) ^ 2 -
          ((spectralParameter .advanced energy broadening)⁻¹) ^ 2) := by
  classical
  have hr : spectralParameterOfRegulator energy broadening ≠ 0 := by
    simpa using spectralParameterOfRegulator_sub_real_ne_zero energy broadening 0 _hb
  have ha : spectralParameterOfRegulator energy (-broadening) ≠ 0 := by
    simpa using spectralParameterOfRegulator_sub_real_ne_zero energy (-broadening) 0 (neg_ne_zero.mpr _hb)
  simp [regularizedBastinSpectralTraceSum, scalarBastinBandPairContribution,
    scalarSpectralDifferenceCoefficient, Fintype.sum_prod_type, scalarResolventCoefficient,
    Complex.simplePoleFinitePart_eq_div _ _ hr, Complex.simplePoleFinitePart_eq_div _ _ ha, one_div,
    twoLevelScalarCurrent, orthonormal_iff_ite.mp basis.orthonormal]
  ring

/-- At `E = 1` and `γ = 1`, the two-level scalar-current spectral trace is exactly `-2`. -/
theorem twoLevel_scalarCurrent_spectralTraceSum_one_one
    (basis : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) :
    regularizedBastinSpectralTraceSum
        basis (fun _ => 0)
        twoLevelScalarCurrent twoLevelScalarCurrent 1 1 = -2 := by
  have hr : spectralParameterOfRegulator 1 1 ≠ 0 := by
    simpa using spectralParameterOfRegulator_sub_real_ne_zero 1 1 0 one_ne_zero
  have ha : spectralParameterOfRegulator 1 (-1) ≠ 0 := by
    simpa using spectralParameterOfRegulator_sub_real_ne_zero 1 (-1) 0 (neg_ne_zero.mpr one_ne_zero)
  have _hd : Complex.normSq (QuantumTheory.Transport.spectralParameterOfRegulator 1 1) ≠ 0 := by
    norm_num [QuantumTheory.Transport.spectralParameterOfRegulator, Complex.normSq_apply]
  have _hd' : Complex.normSq (QuantumTheory.Transport.spectralParameterOfRegulator 1 (-1)) ≠ 0 := by
    norm_num [QuantumTheory.Transport.spectralParameterOfRegulator, Complex.normSq_apply]
  rw [twoLevel_scalarCurrent_spectralTraceSum _ _ _ one_ne_zero]
  apply Complex.ext <;> norm_num [Complex.normSq, pow_two]

/-- The canonical ordinary-trace Bastin integrand has the same explicit nonzero value. -/
theorem twoLevel_scalarCurrent_bastinTrace_one_one :
    regularizedBastinTraceIntegrand
        0 twoLevelScalarCurrent twoLevelScalarCurrent 1 1 = -2 := by
  rw [regularizedBastinTraceIntegrand_eq_spectral_sum
    (EuclideanSpace.basisFun (Fin 2) ℂ) (fun _ => 0) twoLevelScalarCurrent twoLevelScalarCurrent
    (hamiltonian := 0) (by simp) (by simp) 1 1]
  exact twoLevel_scalarCurrent_spectralTraceSum_one_one _

/-- The corresponding Středa surface-derivative plus residual-sea trace evaluates to the same
nonzero value, giving a concrete sign check of the pointwise decomposition. -/
theorem twoLevel_scalarCurrent_streda_sum_one_one :
    regularizedStredaSurfacePrimitiveTraceDerivative
        0 twoLevelScalarCurrent twoLevelScalarCurrent 1 1 +
      regularizedStredaIITraceKernel
        0 twoLevelScalarCurrent twoLevelScalarCurrent 1 1 = -2 := by
  rw [← regularizedBastinTraceIntegrand_eq_surfaceDerivative_add_stredaII]
  exact twoLevel_scalarCurrent_bastinTrace_one_one

end
end Validation
end Fermionic
end SecondQuantization
