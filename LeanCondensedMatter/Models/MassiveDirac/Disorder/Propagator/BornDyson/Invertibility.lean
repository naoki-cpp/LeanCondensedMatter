import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.Basic
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.Denominator
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.DysonShift
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Field.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Born-Dyson invertibility at nonzero external regulator

For nonzero external broadening, nonnegative scalar-disorder strength, and a nonnegative radial
cutoff, the finite-cutoff continuum Born self-energy is dissipative with the sign selected by the
spectral regulator. Consequently the corresponding Born-Dyson shift is a unit, and its explicit
Pauli quadratic denominator is nonzero at every momentum.

This closes the invertibility boundary of the finite-`η` Born-Dyson propagator. No equality with the
exact disorder average, SCBA closure, Ward identity, or broadening/disorder limit is asserted here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

/-- The arbitrary-regulator finite-cutoff continuum Born self-energy is dissipative: in the
physicists' quadratic-form orientation `⟪ψ,Σψ⟫`, its imaginary part has sign opposite to the signed
spectral regulator. -/
theorem finiteCutoffContinuumBornSelfEnergyOfRegulator_dissipative
    (v m probeEnergy regulator disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hregulator : regulator ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) (ψ : DiracHilbert) :
    regulator *
      (inner ℂ ψ
        (finiteCutoffContinuumBornSelfEnergyOfRegulator
          v m probeEnergy regulator disorderStrength hbar pMax hregulator ψ)).im ≤ 0 := by
  have hpoint (p : ℝ) :
      regulator * (inner ℂ ψ (pauliGreenOperatorOfRegulator
        v m p 0 probeEnergy regulator hregulator ψ)).im ≤ 0 := by
    rw [← resolvent_spectralParameterOfRegulator_eq_pauliGreenOperatorOfRegulator
      v m p 0 probeEnergy regulator hregulator]
    have h := QuantumTheory.signed_im_inner_rightInverse_nonpos
      (hamiltonianOperator v m p 0) 0
      (resolvent (hamiltonianOperator v m p 0)
        (spectralParameterOfRegulator probeEnergy regulator))
      (hamiltonianOperator_isSelfAdjoint v m p 0)
      (spectralParameterOfRegulator probeEnergy regulator) (by simp)
      (by
        rw [sub_zero]
        exact spectralShift_mul_resolvent_spectralParameterOfRegulator
          (hamiltonianOperator v m p 0) (hamiltonianOperator_isSelfAdjoint v m p 0)
          probeEnergy regulator hregulator) ψ
    simpa only [spectralParameterOfRegulator_im] using h
  unfold finiteCutoffContinuumBornSelfEnergyOfRegulator
  apply QuantumTheory.signed_im_inner_smul_nonpos
  · exact mul_nonneg hdisorder (by
      unfold fullAngleMomentumMeasurePrefactor momentumMeasurePrefactor
      positivity)
  unfold finiteCutoffContinuumBornGreenIntegralOfRegulator
  apply QuantumTheory.signed_im_inner_intervalIntegral_nonpos _ _ _ _ _ hpMax
  · exact (continuous_continuumBornRadialGreenKernelOfRegulator
      v m probeEnergy regulator hregulator).intervalIntegrable 0 pMax
  intro p hp
  rw [continuumBornRadialGreenKernelOfRegulator,
    inversionSymmetrizedPauliGreenOperatorOfRegulator,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, neg_zero]
  apply QuantumTheory.signed_im_inner_smul_nonpos _ _ _ _ hp.1
  apply QuantumTheory.signed_im_inner_smul_nonpos _ _ _ _ (by norm_num)
  exact QuantumTheory.signed_im_inner_add_nonpos _ _ _ _ (hpoint p) (hpoint (-p))

/-- In the finite-broadening regime with nonnegative scalar disorder and radial cutoff, the
finite-cutoff Born-Dyson quadratic denominator is nonzero at every momentum. -/
theorem finiteCutoffContinuumBornDysonDenominator_ne_zero
    (side : SpectralSide)
    (v m px py probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonDenominator
      side v m px py probeEnergy broadening disorderStrength hbar pMax ≠ 0 := by
  let M := finiteCutoffContinuumBornDysonShiftMatrix
    side v m px py probeEnergy broadening disorderStrength hbar pMax
  let φ : InternalSpace.PauliMatrix ≃⋆ₐ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert) := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  have hmatrixUnit : IsUnit M := by
    apply (isUnit_map_iff φ M).mp
    change IsUnit ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) M)
    rw [← finiteCutoffContinuumBornDysonShiftOperator_eq_matrix
      side v m px py probeEnergy broadening disorderStrength hbar pMax hbroadening]
    unfold finiteCutoffContinuumBornDysonShiftOperator
    apply QuantumTheory.dissipativeSpectralShift_isUnit
      _ _ (hamiltonianOperator_isSelfAdjoint v m px py)
    · rw [spectralParameter_im]
      exact side.regulator_ne_zero hbroadening
    · intro ψ
      rw [finiteCutoffContinuumBornSelfEnergy_eq_ofRegulator
        side v m probeEnergy broadening disorderStrength hbar pMax hbroadening]
      simpa only [spectralParameter_im] using
        finiteCutoffContinuumBornSelfEnergyOfRegulator_dissipative
          v m probeEnergy (side.regulator broadening) disorderStrength hbar pMax
          (side.regulator_ne_zero hbroadening) hdisorder hpMax ψ
  have hdet : M.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hmatrixUnit)
  simpa only [M, finiteCutoffContinuumBornDysonShiftMatrix_det] using hdet

/-- The common finite-`η` RA denominator product is nonzero whenever the Born-Dyson invertibility
hypotheses hold. -/
theorem finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
    (v m p probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
      v m p probeEnergy broadening disorderStrength hbar pMax ≠ 0 := by
  rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_eq_mul]
  exact mul_ne_zero
    (finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax)
    (finiteCutoffContinuumBornDysonDenominator_ne_zero
      .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax)

/-- The inverse finite-cutoff Born-Dyson denominator is continuous on the radial momentum axis. -/
theorem continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    Continuous fun p : ℝ =>
      (finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ := by
  have hden : ∀ p : ℝ,
      finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax ≠ 0 := by
    intro p
    exact finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have hdenContinuous : Continuous fun p : ℝ =>
      finiteCutoffContinuumBornDysonDenominator
        side v m p 0 probeEnergy broadening disorderStrength hbar pMax := by
    unfold finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator
    fun_prop
  exact hdenContinuous.inv₀ hden

/-- The product of the two regulated radial resolvents is continuous in momentum. -/
theorem continuous_finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_inv
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    Continuous fun p : ℝ =>
      (finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct
        v m p probeEnergy broadening disorderStrength hbar pMax)⁻¹ := by
  have hn (p : ℝ) := finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_ne_zero
    v m p probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  refine Continuous.inv₀ ?_ hn
  simp_rw [finiteCutoffContinuumBornDysonRetardedAdvancedDenominatorProduct_eq_mul]
  unfold finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator
  fun_prop

/-- Advanced minus retarded quadratic spectral center, not a band gap.
It is independent of the radial momentum, even though each Dyson
spectral parameter depends on the fixed Born reference cutoff. -/
noncomputable def finiteCutoffContinuumBornDysonRACenterDifference
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  (finiteCutoffContinuumBornEffectiveEnergy
    .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
    finiteCutoffContinuumBornEffectiveMass
      .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2) -
  (finiteCutoffContinuumBornEffectiveEnergy
    .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
    finiteCutoffContinuumBornEffectiveMass
      .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2)

/-- The *physical* RA two-resolvent radial weight is the spectral
difference of single Dyson resolvents. This equation stays valid even
if the center difference itself vanishes, because it is not divided out. -/
theorem finiteCutoffContinuumBornDysonRACenterDifference_mul_inv_product
    (v m probeEnergy broadening disorderStrength hbar pMax p : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonRACenterDifference
        v m probeEnergy broadening disorderStrength hbar pMax *
      ((finiteCutoffContinuumBornDysonDenominator
          .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ *
       (finiteCutoffContinuumBornDysonDenominator
          .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹) =
      (finiteCutoffContinuumBornDysonDenominator
        .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ -
      (finiteCutoffContinuumBornDysonDenominator
        .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ := by
  have h (side : SpectralSide) := finiteCutoffContinuumBornDysonDenominator_ne_zero
    side v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  exact RadialResolvent.center_sub_mul_inv_mul _ _ _ (h .retarded) (h .advanced)

/-- The finite-broadening retarded and advanced massive-Dirac Dyson spectral
centers are distinct in the metallic-center region. The real part of the
retarded center is positive, so if its imaginary part vanished there would
be a pole at real momentum. Dyson invertibility excludes that pole; spectral
conjugation then makes the advanced-minus-retarded center gap nonzero.
No zero-broadening, disorder, or cutoff limit is taken. -/
theorem finiteCutoffContinuumBornDysonRACenterDifference_ne_zero_of_re_pos
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax)
    (hcenterR : 0 <
      (finiteCutoffContinuumBornEffectiveEnergy
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2).re) :
    finiteCutoffContinuumBornDysonRACenterDifference v m probeEnergy broadening disorderStrength hbar pMax ≠ 0 := by
  unfold finiteCutoffContinuumBornDysonRACenterDifference
  let energyR := finiteCutoffContinuumBornEffectiveEnergy
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
  let energyA := finiteCutoffContinuumBornEffectiveEnergy
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
  let massR := finiteCutoffContinuumBornEffectiveMass
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
  let massA := finiteCutoffContinuumBornEffectiveMass
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
  have hden (p : ℝ) : massiveDiracRadialDenominator v p energyR massR ≠ 0 := by
    rw [finiteCutoffContinuumBornDysonDenominator_eq_radial]
    exact finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have him : (energyR ^ 2 - massR ^ 2).im ≠ 0 :=
    RadialResolvent.im_ne_zero_of_re_pos
      v (energyR ^ 2 - massR ^ 2) hvelocity hcenterR
      (fun p => by simpa only [massiveDiracRadialDenominator] using hden p)
  have hstar : star (energyR ^ 2 - massR ^ 2) = energyA ^ 2 - massA ^ 2 := by
    have hx := star_finiteCutoffContinuumBornDysonDenominator
      .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax hbroadening
    simpa [finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator, SpectralSide.opposite,
      energyR, energyA, massR, massA] using hx
  intro hgap
  apply him
  apply Complex.conj_eq_iff_im.mp
  exact hstar.trans (sub_eq_zero.mp hgap)

/-- The regulated finite-cutoff Born–Dyson Green matrix is continuous in Cartesian momentum. -/
theorem continuous_finiteCutoffContinuumBornDysonGreenMatrix
    (side : SpectralSide) (v m μ η g hbar pMax : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hg : 0 ≤ g) (hpMax : 0 ≤ pMax) :
    Continuous (fun p : Fin 2 → ℝ =>
      finiteCutoffContinuumBornDysonGreenMatrix side v m (p 0) (p 1) μ η g hbar pMax) := by
  let D (p : Fin 2 → ℝ) :=
    finiteCutoffContinuumBornDysonDenominator side v m (p 0) (p 1) μ η g hbar pMax
  have hd : Continuous D := by
    unfold D finiteCutoffContinuumBornDysonDenominator massiveDiracDenominator
    fun_prop
  have hn (p : Fin 2 → ℝ) : D p ≠ 0 :=
    finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m (p 0) (p 1) μ η g hbar pMax hη hg hpMax
  have hi : Continuous (fun p => diracGreenReciprocal (D p)) := by
    simp only [diracGreenReciprocal_of_ne_zero (hn _)]
    exact hd.inv₀ hn
  have hx : Continuous (fun p : Fin 2 → ℝ => ((v * p 0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply 0))
  have hy : Continuous (fun p : Fin 2 → ℝ => ((v * p 1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply 1))
  apply continuous_matrix
  intro i j
  simp only [finiteCutoffContinuumBornDysonGreenMatrix_eq_pauli, finiteCutoffContinuumBornDysonScalarCoefficient,
    finiteCutoffContinuumBornDysonPauliCoefficient, InternalSpace.pauliAxisComponent,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (((hi.mul continuous_const).mul continuous_const).add
    ((hi.mul hx).mul continuous_const) |>.add
    ((hi.mul hy).mul continuous_const)).add ((hi.mul continuous_const).mul continuous_const)

end

end QuantumTheory.Models.MassiveDirac
