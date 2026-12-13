import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import LeanCondensedMatter.QuantumTheory.TwoBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Models.MassiveDirac.Model.Spectral
import LeanCondensedMatter.Models.MassiveDirac.Model.OperatorSpectral.BerryPointwise

set_option linter.style.header false

/-!
# Force-matrix / Berry-curvature bridge for the massive Dirac model

The model layer owns the gauge-independent two-band force-matrix numerator and interband energy gap.
This file identifies their Hall combination with the closed massive-Dirac Berry-curvature benchmark.
For target band `n` and opposite band `m`,

```text
Im Tr(P_m vₓ P_n vᵧ) = -s m v² / E,
E_n - E_m = 2 s E,
```

so the two-band force-matrix curvature reduces to `-s m v² / (2 E³)`.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

open BerryGeometry
open ContinuousLinearMap

/-- The gauge-independent interband force numerator is exactly the product of the corresponding
generic Hamiltonian-derivative matrix elements. -/
theorem forceMatrixTraceNumerator_eq_hamiltonianDerivativeMatrixElements
    (μ ν : Fin 2) (band : TwoBand) (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    Algebra.projectorBlockTrace Matrix.trace
      (bandProjector (oppositeBand band) v m px py) (velocity μ v)
      (bandProjector band v m px py) (velocity ν v) =
      (pointwiseEigenbasisData v m px py hE).hamiltonianDerivativeMatrixElement
          μ (oppositeBand band) band *
        (pointwiseEigenbasisData v m px py hE).hamiltonianDerivativeMatrixElement
          ν band (oppositeBand band) := by
  let data := pointwiseEigenbasisData v m px py hE
  let opposite := data.eigenbasis (oppositeBand band)
  let current := data.eigenbasis band
  have htrace :
      Algebra.projectorBlockTrace Matrix.trace
        (bandProjector (oppositeBand band) v m px py) (velocity μ v)
        (bandProjector band v m px py) (velocity ν v) =
        finiteDimensionalOperatorTrace
          (bandProjectorOperator (oppositeBand band) v m px py * velocityOperator μ v *
            bandProjectorOperator band v m px py * velocityOperator ν v) := by
    symm
    simpa [Algebra.projectorBlockTrace, bandProjectorOperator, velocityOperator, matrixOperator] using
      finiteDimensionalOperatorTrace_toEuclideanCLM
        (bandProjector (oppositeBand band) v m px py * velocity μ v *
          bandProjector band v m px py * velocity ν v)
  rw [htrace]
  rw [bandProjectorOperator_eq_rankOne_pointwiseEigenbasis
      (oppositeBand band) v m px py hE]
  rw [bandProjectorOperator_eq_rankOne_pointwiseEigenbasis band v m px py hE]
  change
    finiteDimensionalOperatorTrace
        (InnerProductSpace.rankOne ℂ opposite opposite * velocityOperator μ v *
          InnerProductSpace.rankOne ℂ current current * velocityOperator ν v) =
      inner ℂ opposite (velocityOperator μ v current) *
        inner ℂ current (velocityOperator ν v opposite)
  simp [finiteDimensionalOperatorTrace_apply, ContinuousLinearMap.mul_def,
    InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp,
    InnerProductSpace.trace_rankOne, ContinuousLinearMap.adjoint_inner_left]

/-- The real two-band force-matrix Berry-curvature expression obtained from the Hall component of
the generic formula `2 Im(Fˣ_mn Fʸ_nm)/(E_n-E_m)²` after using that the energy denominator is real. -/
def forceMatrixBerryCurvature (band : TwoBand) (v m px py : ℝ) : ℝ :=
  2 * (Algebra.projectorBlockTrace Matrix.trace
    (bandProjector (oppositeBand band) v m px py) (velocity 0 v)
    (bandProjector band v m px py) (velocity 1 v)).im /
    interbandEnergyGap band v m px py ^ 2

/-- The generic pointwise Berry curvature in the physical x-y directions is exactly the
model projector/force-matrix curvature away from the Dirac degeneracy. -/
theorem pointwiseBerryCurvature_xy_eq_forceMatrixBerryCurvature
    (band : TwoBand) (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    (pointwiseEigenbasisData v m px py hE).berryCurvature 0 1 band =
      forceMatrixBerryCurvature band v m px py := by
  classical
  let data := pointwiseEigenbasisData v m px py hE
  have hself : ∀ direction, IsSelfAdjoint (data.hamiltonianDerivative direction) :=
    fun direction => velocityOperator_isSelfAdjoint direction v
  have hnondegenerate :
      ∀ source, source ≠ band → data.energy source ≠ data.energy band :=
    fun _ hsource => (bandEnergy_injective v m px py hE).ne hsource
  unfold forceMatrixBerryCurvature
  rw [forceMatrixTraceNumerator_eq_hamiltonianDerivativeMatrixElements
    0 1 band v m px py hE]
  change data.berryCurvature 0 1 band =
    2 * (data.hamiltonianDerivativeMatrixElement 0 (oppositeBand band) band *
      data.hamiltonianDerivativeMatrixElement 1 band (oppositeBand band)).im /
        interbandEnergyGap band v m px py ^ 2
  rw [data.berryCurvature_eq_sum_hamiltonianDerivativeMatrixElements
    0 1 band hself hnondegenerate, sum_band_eq_add_oppositeBand _ band,
    ite_eq_left (show band = band from rfl), ite_eq_right (ne_oppositeBand band).symm, zero_add]
  rfl

/-- The projector/force-matrix expression equals the closed massive-Dirac Berry curvature away
from the band degeneracy. -/
theorem forceMatrixBerryCurvature_eq_berryCurvature (band : TwoBand) (v m px py : ℝ)
    (hE : energy v m px py ≠ 0) :
    forceMatrixBerryCurvature band v m px py = berryCurvature band v m px py := by
  rw [forceMatrixBerryCurvature, forceMatrixTraceNumerator_xy_eq band v m px py hE,
    interbandEnergyGap_eq]
  simpa only [berryCurvature, Complex.ofReal_neg, mul_assoc] using
    (BerryGeometry.signedInterbandBerryWeight_eq
      (-(v ^ 4 * (px * py) / energy v m px py ^ 2))
      (bandSign band) (energy v m px py) (m * v ^ 2) (bandSign_sq band) hE)

/-- Canonical specialization from the generic pointwise Berry curvature to the closed
massive-Dirac formula. -/
theorem pointwiseBerryCurvature_xy_eq_berryCurvature
    (band : TwoBand) (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    (pointwiseEigenbasisData v m px py hE).berryCurvature 0 1 band =
      berryCurvature band v m px py := by
  rw [pointwiseBerryCurvature_xy_eq_forceMatrixBerryCurvature band v m px py hE,
    forceMatrixBerryCurvature_eq_berryCurvature band v m px py hE]

end

end QuantumTheory.Models.MassiveDirac
