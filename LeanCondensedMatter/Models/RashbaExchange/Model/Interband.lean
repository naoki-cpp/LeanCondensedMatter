import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Models.RashbaExchange.Model.Spectral
import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import LeanCondensedMatter.QuantumTheory.TwoBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Interband spectral algebra for the Rashba-exchange model

This module isolates the clean energy gap and gauge-independent interband velocity trace used by
Berry and Bastin Hall calculations. These definitions require only `HamiltonianParameters`.
The scalar parabolic dispersion shifts both bands and contributes identity pieces to the
velocities; the shared real-Pauli interband formula proves that those pieces do not enter Berry
curvature. See Cayssol and Fuchs, J. Phys. Mater. 4, 034007 (2021), two-band curvature,
[doi:10.1088/2515-7639/abf0b5](https://doi.org/10.1088/2515-7639/abf0b5).
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.TwoBand

noncomputable section

/-- Energy denominator between one band and its opposite partner. -/
def interbandEnergyGap
    (params : HamiltonianParameters) (band : TwoBand) (px py : ℝ) : ℝ :=
  bandEnergy params band px py -
    bandEnergy params (oppositeBand band) px py

@[simp] theorem interbandEnergyGap_oppositeBand
    (params : HamiltonianParameters) (band : TwoBand) (px py : ℝ) :
    interbandEnergyGap params (oppositeBand band) px py =
      -interbandEnergyGap params band px py := by
  simp only [interbandEnergyGap, oppositeBand_oppositeBand, neg_sub]

theorem interbandEnergyGap_ne_zero (params : HamiltonianParameters) (band : TwoBand) (px py : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) :
    interbandEnergyGap params band px py ≠ 0 :=
  sub_ne_zero.mpr ((bandEnergy_injective params px py hE).ne (ne_oppositeBand band))

/-- The force-matrix expression for the x-y Berry curvature. -/
def forceMatrixBerryCurvature
    (params : HamiltonianParameters) (band : TwoBand) (px py : ℝ)
    (_hE : spinOrbitEnergy params px py ≠ 0) : ℝ :=
  BerryGeometry.interbandBerryWeight Matrix.trace
      (bandProjector params (oppositeBand band) px py) (velocityOperator params 0 px py)
      (bandProjector params band px py) (velocityOperator params 1 px py)
    _ (interbandEnergyGap_ne_zero params band px py _hE)

/-- The gauge-independent force-matrix curvature equals the model's closed Berry-curvature formula
away from the band degeneracy. -/
theorem forceMatrixBerryCurvature_eq_berryCurvature
    (params : HamiltonianParameters) (band : TwoBand) (px py : ℝ)
    (hE : spinOrbitEnergy params px py ≠ 0) :
    forceMatrixBerryCurvature params band px py hE =
      berryCurvature params band px py := by
  let h : InternalSpace.PauliAxis → ℝ := fun a =>
    InternalSpace.pauliAxisComponent a (params.rashbaVelocity * py)
      (-params.rashbaVelocity * px) params.exchangeSplitting
  let v : InternalSpace.PauliAxis → ℝ := fun a =>
    InternalSpace.pauliAxisComponent a 0 (-params.rashbaVelocity) 0
  let w : InternalSpace.PauliAxis → ℝ := fun a =>
    InternalSpace.pauliAxisComponent a params.rashbaVelocity 0 0
  have hu : (fun a => ((bandSign band / spinOrbitEnergy params px py * h a : ℝ) : ℂ)) =
      (((bandSign band / spinOrbitEnergy params px py : ℝ) : ℂ)) •
        rashbaPauliCoefficients params px py := by
    funext a
    cases a <;> simp [h, InternalSpace.pauliAxisComponent, rashbaPauliCoefficients,
      Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]
  have hx : ((px / params.effectiveMass : ℝ) : ℂ) • (1 : InternalSpace.PauliMatrix) +
      InternalSpace.pauliCombination (fun a => (v a : ℂ)) =
        velocityOperator params 0 px py := by
    simp [v, InternalSpace.pauliCombination_eq_components, InternalSpace.pauliAxisComponent,
      velocityOperator, ← sub_eq_add_neg]
  have hy : ((py / params.effectiveMass : ℝ) : ℂ) • (1 : InternalSpace.PauliMatrix) +
      InternalSpace.pauliCombination (fun a => (w a : ℂ)) =
        velocityOperator params 1 px py := by
    simp [w, InternalSpace.pauliCombination_eq_components, InternalSpace.pauliAxisComponent,
      velocityOperator]
  have hcurv := BerryGeometry.pauliInterbandBerryWeight_eq h v w
    (bandSign band) (spinOrbitEnergy params px py)
    (px / params.effectiveMass) (py / params.effectiveMass) (bandSign_sq band) hE
  dsimp only at hcurv
  rw [hu] at hcurv
  rw [forceMatrixBerryCurvature, BerryGeometry.interbandBerryWeight,
    Algebra.projectorBlockTrace,
    bandProjector_eq_pauliCombination, bandProjector_eq_pauliCombination,
    TwoBand.projectorCoefficient_eq _ hE, TwoBand.projectorCoefficient_eq _ hE,
    show interbandEnergyGap params band px py =
      2 * bandSign band * spinOrbitEnergy params px py from
        TwoBand.shiftedEnergy_sub_oppositeBand band
          (kineticEnergy params px py) (spinOrbitEnergy params px py)]
  simp only [bandSign_oppositeBand, neg_div, Complex.ofReal_neg, neg_smul,
    map_neg, ← sub_eq_add_neg]
  rw [← hx, ← hy]
  convert hcurv using 1
  simp [berryCurvature, hE, h, v, w, InternalSpace.pauliAxisComponent]
  ring

end

end QuantumTheory.Models.RashbaExchange
