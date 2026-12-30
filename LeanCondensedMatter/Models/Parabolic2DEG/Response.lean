import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import LeanCondensedMatter.Models.Parabolic2DEG.Model
import LeanCondensedMatter.Transport.Core.FiniteResponseParameters
import LeanCondensedMatter.Transport.Streda.TraceKernel
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-cutoff finite-broadening parabolic-2DEG response

At fixed cutoff and width, the conventional Smrčka–Středa I primitive is
`RA - (RR + AA)/2` for `-f′` (Bonbien–Manchon,
[Eqs. (6), (8a), (9), (11)](https://arxiv.org/pdf/2005.04678#page=2)).
Here the scalar currents commute, so the antisymmetric overlap vanishes and I coincides
with the symmetric surface term. The raw response includes the momentum measure;
the conductivity additionally includes `ℏ/(2π)`.

Scalar vertex exchange rules out a Hall part even before angular integration.
The full angular integral gives the stronger `σᵢⱼ = σₓₓ δᵢⱼ`; proper planar rotations
alone would allow an antisymmetric Hall term.
-/

namespace QuantumTheory.Models.Parabolic2DEG

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

/-- Clean Hamiltonian parameters together with the common finite continuum response data. -/
structure Parameters extends HamiltonianParameters, QuantumTheory.Transport.FiniteResponseParameters

/-- Retain only the clean Hamiltonian data. -/
instance : Coe Parameters HamiltonianParameters where
  coe params := params.toHamiltonianParameters

/-- Regular finite-response parameters, including positive effective mass. -/
structure Parameters.IsRegular (params : Parameters) : Prop
    extends QuantumTheory.Transport.FiniteResponseParameters.IsRegular params.toFiniteResponseParameters where
  effectiveMass_pos : 0 < params.effectiveMass

/-- Cartesian electrical-current component in the explicit convention `j_i = q v_i`. -/
def currentComponent
    (params : Parameters) (direction : Fin 2) (px py : ℝ) : ℝ :=
  params.signedCharge * velocityComponent params direction px py

/-- One-band current operator, represented as scalar multiplication by the named current component. -/
noncomputable def currentOperator
    (params : Parameters) (direction : Fin 2) (px py : ℝ) :
    BandHilbert →L[ℂ] BandHilbert :=
  (((currentComponent params direction px py : ℝ) : ℂ)) •
    (1 : BandHilbert →L[ℂ] BandHilbert)

/-- The bounded current vertex is the signed carrier charge multiplying the bounded velocity. -/
@[simp]
theorem currentOperator_eq_charge_smul_velocityOperator
    (params : Parameters) (direction : Fin 2) (px py : ℝ) :
    currentOperator params direction px py =
      (((params.signedCharge : ℝ) : ℂ)) • velocityOperator params direction px py := by
  simp only [currentOperator, velocityOperator, currentComponent, Complex.ofReal_mul, mul_smul]

/-- For a uniform vector potential in direction `i`, the current vertex is
`−∂ H(p − q A eᵢ) / ∂A` at zero field, with signed charge `q`. This is the one-band
specialization of [Nourafkan and Tremblay, Eq. (1)](https://arxiv.org/abs/1807.03852). -/
theorem hasDerivAt_hamiltonianOperator_vectorPotential
    (params : Parameters) (direction : Fin 2) (px py : ℝ) :
    HasDerivAt (fun A : ℝ => hamiltonianOperator params
      (px + momentumComponent direction (-params.signedCharge * A) 0)
      (py + momentumComponent direction 0 (-params.signedCharge * A)))
      (-currentOperator params direction px py) 0 := by
  have hshift := (hasDerivAt_id' (0 : ℝ)).const_mul (-params.signedCharge)
  fin_cases direction
  · simpa [momentumComponent] using hasDerivAt_hamiltonianOperator_momentum
      params (hshift.const_add px) (hasDerivAt_const (0 : ℝ) py)
  · simpa [momentumComponent] using hasDerivAt_hamiltonianOperator_momentum
      params (hasDerivAt_const (0 : ℝ) px) (hshift.const_add py)

/-- The current operator is self-adjoint because the signed charge and velocity are real. -/
theorem currentOperator_isSelfAdjoint
    (params : Parameters) (direction : Fin 2) (px py : ℝ) :
    IsSelfAdjoint (currentOperator params direction px py) := by
  simp [currentOperator, isSelfAdjoint_iff]


/-- Predicate stating that the explicitly stored measure normalization is the canonical
two-dimensional physical-momentum convention owned by `Transport.Analysis.ContinuumMeasure`. -/
def UsesCanonicalMomentumMeasure (params : Parameters) [NeZero params.hbar] : Prop :=
  params.momentumMeasureNormalization = momentumMeasurePrefactor params.hbar

/-- Under the canonical physical-momentum convention, the stored measure followed by exact
full-angle reduction is the shared radial measure prefactor. -/
theorem UsesCanonicalMomentumMeasure.mul_two_pi_eq_fullAngleMomentumMeasurePrefactor
    {params : Parameters} [NeZero params.hbar] (hmeasure : UsesCanonicalMomentumMeasure params) :
    params.momentumMeasureNormalization * (2 * Real.pi) =
      fullAngleMomentumMeasurePrefactor params.hbar := by
  rw [hmeasure, mul_comm, fullAngleMomentumMeasurePrefactor]

/-- Radial current scale before angular projection, routed through the model's named current
component rather than reconstructing the charge/velocity normalization in the response layer. -/
def radialCurrentScale (params : Parameters) (p : ℝ) : ℝ :=
  currentComponent params 0 p 0

@[simp]
theorem radialCurrentScale_eq (params : Parameters) (p : ℝ) :
    radialCurrentScale params p =
      params.signedCharge * p / params.effectiveMass := by
  simp [radialCurrentScale, currentComponent, velocityComponent, momentumComponent, mul_div_assoc]

/-- Each polar current is the radial scale times its Cartesian direction cosine. -/
theorem currentComponent_polar
    (params : Parameters) (direction : Fin 2) (p θ : ℝ) :
    currentComponent params direction (p * Real.cos θ) (p * Real.sin θ) =
      radialCurrentScale params p * momentumComponent direction (Real.cos θ) (Real.sin θ) := by
  simp only [radialCurrentScale_eq, currentComponent, velocityComponent, momentumComponent]
  split <;> ring

private theorem continuous_currentComponent_polar
    (params : Parameters) (direction : Fin 2) (p : ℝ) :
    Continuous (fun θ : ℝ => currentComponent params direction (p * Real.cos θ) (p * Real.sin θ)) := by
  simp_rw [currentComponent_polar]
  by_cases h : direction = 0 <;> simp only [momentumComponent, h, ite_true, ite_false] <;> fun_prop

private theorem intervalIntegrable_currentProduct_polar
    (params : Parameters) (measured source : Fin 2) (p : ℝ) :
    IntervalIntegrable (fun θ : ℝ =>
      currentComponent params measured (p * Real.cos θ) (p * Real.sin θ) *
        currentComponent params source (p * Real.cos θ) (p * Real.sin θ))
      volume 0 (2 * Real.pi) :=
  ((continuous_currentComponent_polar params measured p).mul
    (continuous_currentComponent_polar params source p)).intervalIntegrable _ _

/-- Angular integral of the two physical current components on the momentum circle. -/
def angularIntegratedCurrentProduct
    (params : Parameters) (measured source : Fin 2) (p : ℝ) : ℝ :=
  have _hi := intervalIntegrable_currentProduct_polar params measured source p
  ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    currentComponent params measured (p * Real.cos θ) (p * Real.sin θ) *
      currentComponent params source (p * Real.cos θ) (p * Real.sin θ)

/-- The unnormalized angular integral is `π (q p / m_eff)² δᵢⱼ`. -/
theorem angularIntegratedCurrentProduct_eq
    (params : Parameters) (measured source : Fin 2) (p : ℝ) :
    angularIntegratedCurrentProduct params measured source p =
      if measured = source then Real.pi * radialCurrentScale params p ^ 2 else 0 := by
  have _hi := intervalIntegrable_currentProduct_polar params measured source p
  have hc (i : Fin 2) : Continuous fun θ : ℝ => momentumComponent i (Real.cos θ) (Real.sin θ) := by
    by_cases h : i = 0 <;> simp only [momentumComponent, h, ite_true, ite_false] <;> fun_prop
  have _hscale := (((hc measured).const_mul (radialCurrentScale params p)).mul
    ((hc source).const_mul (radialCurrentScale params p))).intervalIntegrable
      (μ := volume) 0 (2 * Real.pi)
  have _hprod := ((hc measured).mul (hc source)).intervalIntegrable
      (μ := volume) 0 (2 * Real.pi)
  have _hc := _hprod.const_mul (radialCurrentScale params p * radialCurrentScale params p)
  unfold angularIntegratedCurrentProduct
  dsimp only
  simp_rw [currentComponent_polar, mul_mul_mul_comm (radialCurrentScale params p) _
    (radialCurrentScale params p), intervalIntegral.integral_const_mul]
  fin_cases measured <;> fin_cases source <;>
    simp [momentumComponent, ← sq, mul_comm (Real.cos _) (Real.sin _),
      integral_cos_sq, integral_sin_sq] <;> ring

/-- Smrčka–Středa I kernel at fixed momentum, with both current vertices. -/
noncomputable def stredaIPointKernel
    (params : Parameters) (_hη : params.broadening ≠ 0) (measured source : Fin 2) (px py : ℝ) : ℂ :=
  regularizedStredaSurfacePrimitiveTrace
    (hamiltonianOperator params px py) (currentOperator params measured px py)
    (currentOperator params source px py) params.chemicalPotential params.broadening

/-- Radial Smrčka–Středa I weight with the two scalar current factors removed. -/
noncomputable def stredaIGreenWeight (params : Parameters) (_hη : params.broadening ≠ 0) (p : ℝ) : ℂ :=
  regularizedStredaSurfacePrimitiveTrace (hamiltonianOperator params p 0)
    (1 : BandHilbert →L[ℂ] BandHilbert) 1 params.chemicalPotential params.broadening

/-- In one band a radial change in kinetic energy is a shift of the probe energy.
The signed imaginary part stays nonzero along this path. -/
private theorem continuous_radialResolvent
    (params : Parameters) (hη : params.broadening ≠ 0) (side : SpectralSide) :
    Continuous (fun p : ℝ => spectralResolvent side (hamiltonianOperator params p 0)
      params.chemicalPotential params.broadening) := by
  have he : Continuous (fun p : ℝ => params.chemicalPotential - bandEnergy params p 0) := by
    unfold bandEnergy
    fun_prop
  have hz := continuous_spectralResolvent_energy side (0 : BandHilbert →L[ℂ] BandHilbert)
    (by simp [isSelfAdjoint_iff]) params.broadening hη
  apply (hz.comp he).congr
  intro p
  simp only [Function.comp_apply, spectralResolvent, resolvent, spectralParameter,
    spectralParameterOfRegulator, hamiltonianOperator, Algebra.algebraMap_eq_smul_one,
    sub_zero, Complex.ofReal_sub]
  congr 1
  module

theorem continuous_stredaIGreenWeight (params : Parameters) (hη : params.broadening ≠ 0) :
    Continuous (stredaIGreenWeight params hη) := by
  have hR := continuous_radialResolvent params hη .retarded
  have hA := continuous_radialResolvent params hη .advanced
  unfold stredaIGreenWeight
  simp_rw [regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen]
  exact (continuous_twoGreenVertexTraceKernel 1 1 hR hA).sub
    (((continuous_twoGreenVertexTraceKernel 1 1 hR hR).add
      (continuous_twoGreenVertexTraceKernel 1 1 hA hA)).const_mul (1 / 2))

/-- Radial finite-broadening Smrčka–Středa I kernel after full-angle reduction. The leading `p`
is the polar Jacobian; current and Green normalizations are each attached at one named boundary. -/
noncomputable def finiteBroadeningRadialKernel
    (params : Parameters) (hη : params.broadening ≠ 0) (measured source : Fin 2) (p : ℝ) : ℂ :=
  ((p : ℝ) : ℂ) *
    (angularIntegratedCurrentProduct params measured source p : ℂ) *
      stredaIGreenWeight params hη p

private theorem stredaIPointKernel_polar
    (params : Parameters) (hη : params.broadening ≠ 0) (measured source : Fin 2) (p θ : ℝ) :
    stredaIPointKernel params hη measured source (p * Real.cos θ) (p * Real.sin θ) =
      ((currentComponent params measured (p * Real.cos θ) (p * Real.sin θ) *
        currentComponent params source (p * Real.cos θ) (p * Real.sin θ) : ℝ) : ℂ) *
          stredaIGreenWeight params hη p := by
  have hradial : hamiltonianOperator params (p * Real.cos θ) (p * Real.sin θ) =
      hamiltonianOperator params p 0 := by
    simp [hamiltonianOperator, bandEnergy, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]
  unfold stredaIPointKernel stredaIGreenWeight
  rw [hradial, regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen,
    regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen]
  simp only [suppliedGreenStredaIPrimitiveTraceKernel, sameSideVertexTraceRemainder,
    twoGreenVertexTraceKernel, currentOperator, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

private theorem continuous_stredaIPointKernel_polar
    (params : Parameters) (hη : params.broadening ≠ 0) (measured source : Fin 2) (p : ℝ) :
    Continuous (fun θ : ℝ =>
      stredaIPointKernel params hη measured source (p * Real.cos θ) (p * Real.sin θ)) := by
  simp_rw [stredaIPointKernel_polar]
  exact (Complex.continuous_ofReal.comp ((continuous_currentComponent_polar params measured p).mul
    (continuous_currentComponent_polar params source p))).mul_const _

/-- The reduced radial kernel integrates the original operator trace, including the polar
Jacobian. Isotropy is used only to evaluate the Hamiltonian at `(p, 0)`. -/
theorem finiteBroadeningRadialKernel_eq_integral
    (params : Parameters) (hη : params.broadening ≠ 0) (measured source : Fin 2) (p : ℝ) :
    finiteBroadeningRadialKernel params hη measured source p =
      (p : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        stredaIPointKernel params hη measured source (p * Real.cos θ) (p * Real.sin θ) := by
  have _hi := (continuous_stredaIPointKernel_polar params hη measured source p
    ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have _hc := intervalIntegrable_currentProduct_polar params measured source p
  have _hC : IntervalIntegrable (fun θ : ℝ =>
      ((currentComponent params measured (p * Real.cos θ) (p * Real.sin θ) *
        currentComponent params source (p * Real.cos θ) (p * Real.sin θ) : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp ((continuous_currentComponent_polar params measured p).mul
      (continuous_currentComponent_polar params source p))).intervalIntegrable _ _
  have _hweight := _hC.mul_const (stredaIGreenWeight params hη p)
  unfold finiteBroadeningRadialKernel angularIntegratedCurrentProduct
  rw [mul_assoc, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  exact (stredaIPointKernel_polar params hη measured source p θ).symm

private theorem continuous_angularIntegratedCurrentProduct
    (params : Parameters) (measured source : Fin 2) :
    Continuous (angularIntegratedCurrentProduct params measured source) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  change ContinuousAt (fun x => angularIntegratedCurrentProduct params measured source x) p
  simp_rw [angularIntegratedCurrentProduct_eq, radialCurrentScale_eq]
  split <;> fun_prop

theorem continuous_finiteBroadeningRadialKernel
    (params : Parameters) (hη : params.broadening ≠ 0) (measured source : Fin 2) :
    Continuous (finiteBroadeningRadialKernel params hη measured source) :=
  (Complex.continuous_ofReal.mul (Complex.continuous_ofReal.comp
    (continuous_angularIntegratedCurrentProduct params measured source))).mul
    (continuous_stredaIGreenWeight params hη)

/-- Finite-cutoff, finite-broadening ordered response component before the Kubo trace prefactor.
The explicit momentum-measure normalization is attached exactly once here. -/
noncomputable def finiteCutoffResponseComponent
    (params : Parameters) (hη : params.broadening ≠ 0) (measured source : Fin 2) : ℂ :=
  have _hi := (continuous_finiteBroadeningRadialKernel params hη measured source
    ).intervalIntegrable (μ := volume) 0 params.momentumCutoff
  ((params.momentumMeasureNormalization : ℝ) : ℂ) *
    ∫ p : ℝ in (0 : ℝ)..params.momentumCutoff,
      finiteBroadeningRadialKernel params hη measured source p

private theorem intervalIntegrable_diagonal (params : Parameters) (hη : params.broadening ≠ 0) :
    IntervalIntegrable (fun p : ℝ =>
      (p : ℂ) * ((Real.pi * radialCurrentScale params p ^ 2 : ℝ) : ℂ) * stredaIGreenWeight params hη p)
      volume 0 params.momentumCutoff := by
  apply Continuous.intervalIntegrable
  apply Continuous.mul _ (continuous_stredaIGreenWeight params hη)
  simp_rw [radialCurrentScale_eq]
  fun_prop

/-- The raw response has a common radial integral on the diagonal and zero cross terms. -/
theorem finiteCutoffResponseComponent_eq_ite (params : Parameters) (hη : params.broadening ≠ 0) (i j : Fin 2) :
    finiteCutoffResponseComponent params hη i j =
      if i = j then (params.momentumMeasureNormalization : ℂ) *
        ∫ p : ℝ in (0 : ℝ)..params.momentumCutoff,
          (p : ℂ) * ((Real.pi * radialCurrentScale params p ^ 2 : ℝ) : ℂ) * stredaIGreenWeight params hη p
      else 0 := by
  have _hi := (continuous_finiteBroadeningRadialKernel params hη i j
    ).intervalIntegrable (μ := volume) 0 params.momentumCutoff
  have _hd := intervalIntegrable_diagonal params hη
  by_cases h : i = j
  · simp only [finiteCutoffResponseComponent, finiteBroadeningRadialKernel,
      angularIntegratedCurrentProduct_eq, h, ite_true]
  · simp only [finiteCutoffResponseComponent, finiteBroadeningRadialKernel,
      angularIntegratedCurrentProduct_eq, h, ite_false, Complex.ofReal_zero, mul_zero, zero_mul,
      intervalIntegral.integral_zero]

/-- The Kubo trace prefactor converts the raw response to the physical conductivity tensor. -/
def finiteCutoffConductivityTensor (params : Parameters) (hη : params.broadening ≠ 0) : ConductivityTensor (Fin 2) where
  component i j := (bastinStredaTraceConductivityPrefactor params.hbar : ℂ) *
    finiteCutoffResponseComponent params hη i j

@[simp]
theorem finiteCutoffConductivityTensor_component (params : Parameters) (hη : params.broadening ≠ 0) (i j : Fin 2) :
    (finiteCutoffConductivityTensor params hη).component i j =
      (bastinStredaTraceConductivityPrefactor params.hbar : ℂ) *
        finiteCutoffResponseComponent params hη i j := rfl

/-- Full-angle integration gives the scalar form `σᵢⱼ = σₓₓ δᵢⱼ`. -/
theorem finiteCutoffConductivityTensor_component_eq_ite (params : Parameters) (hη : params.broadening ≠ 0) (i j : Fin 2) :
    (finiteCutoffConductivityTensor params hη).component i j =
      if i = j then (finiteCutoffConductivityTensor params hη).longitudinal 0 else 0 := by
  have _hd := intervalIntegrable_diagonal params hη
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, ConductivityTensor.longitudinal, finiteCutoffConductivityTensor_component,
      finiteCutoffConductivityTensor_component, finiteCutoffResponseComponent_eq_ite,
      finiteCutoffResponseComponent_eq_ite, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, finiteCutoffConductivityTensor_component,
      finiteCutoffResponseComponent_eq_ite, ite_eq_right h, mul_zero]

/-- The Hall projection vanishes by scalar current exchange without evaluating the angle integral. -/
theorem finiteCutoffConductivityTensor_hallComponent_eq_zero (params : Parameters) (hη : params.broadening ≠ 0) (i j : Fin 2) :
    (finiteCutoffConductivityTensor params hη).hallComponent i j = 0 := by
  have he : finiteCutoffResponseComponent params hη i j =
      finiteCutoffResponseComponent params hη j i := by
    have hswap : angularIntegratedCurrentProduct params i j =
        angularIntegratedCurrentProduct params j i := by
      funext p
      have _hi := intervalIntegrable_currentProduct_polar params i j p
      have _hj := intervalIntegrable_currentProduct_polar params j i p
      apply intervalIntegral.integral_congr
      intro θ _
      exact mul_comm _ _
    unfold finiteCutoffResponseComponent
    apply congrArg (_ * ·)
    apply intervalIntegral.integral_congr
    intro p _
    unfold finiteBroadeningRadialKernel
    rw [hswap]
  simp only [ConductivityTensor.hallComponent, finiteCutoffConductivityTensor_component, he,
    sub_self, zero_div]

end

end QuantumTheory.Models.Parabolic2DEG
