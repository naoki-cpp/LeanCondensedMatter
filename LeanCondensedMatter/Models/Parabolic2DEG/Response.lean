import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import LeanCondensedMatter.Models.Parabolic2DEG.Model
import LeanCondensedMatter.Transport.Core.FiniteResponseParameters
import LeanCondensedMatter.Transport.Streda.TraceKernel
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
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

/-- Angular integral of the two physical current components on the momentum circle. -/
def angularIntegratedCurrentProduct
    (params : Parameters) (measured source : Fin 2) (p : ℝ) : ℝ :=
  ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    currentComponent params measured (p * Real.cos θ) (p * Real.sin θ) *
      currentComponent params source (p * Real.cos θ) (p * Real.sin θ)

/-- The unnormalized angular integral is `π (q p / m_eff)² δᵢⱼ`. -/
theorem angularIntegratedCurrentProduct_eq
    (params : Parameters) (measured source : Fin 2) (p : ℝ) :
    angularIntegratedCurrentProduct params measured source p =
      if measured = source then Real.pi * radialCurrentScale params p ^ 2 else 0 := by
  unfold angularIntegratedCurrentProduct
  simp_rw [currentComponent_polar, mul_mul_mul_comm (radialCurrentScale params p) _
    (radialCurrentScale params p), intervalIntegral.integral_const_mul]
  fin_cases measured <;> fin_cases source <;>
    simp [momentumComponent, ← sq, mul_comm (Real.cos _) (Real.sin _),
      integral_cos_sq, integral_sin_sq] <;> ring

/-- Smrčka–Středa I kernel at fixed momentum, with both current vertices. -/
noncomputable def stredaIPointKernel
    (params : Parameters) (measured source : Fin 2) (px py : ℝ) : ℂ :=
  regularizedStredaSurfacePrimitiveTrace
    (hamiltonianOperator params px py) (currentOperator params measured px py)
    (currentOperator params source px py) params.chemicalPotential params.broadening

/-- Radial Smrčka–Středa I weight with the two scalar current factors removed. -/
noncomputable def stredaIGreenWeight (params : Parameters) (p : ℝ) : ℂ :=
  regularizedStredaSurfacePrimitiveTrace (hamiltonianOperator params p 0)
    (1 : BandHilbert →L[ℂ] BandHilbert) 1 params.chemicalPotential params.broadening

/-- Radial finite-broadening Smrčka–Středa I kernel after full-angle reduction. The leading `p`
is the polar Jacobian; current and Green normalizations are each attached at one named boundary. -/
noncomputable def finiteBroadeningRadialKernel
    (params : Parameters) (measured source : Fin 2) (p : ℝ) : ℂ :=
  ((p : ℝ) : ℂ) *
    (angularIntegratedCurrentProduct params measured source p : ℂ) *
      stredaIGreenWeight params p

/-- The reduced radial kernel integrates the original operator trace, including the polar
Jacobian. Isotropy is used only to evaluate the Hamiltonian at `(p, 0)`. -/
theorem finiteBroadeningRadialKernel_eq_integral
    (params : Parameters) (measured source : Fin 2) (p : ℝ) :
    finiteBroadeningRadialKernel params measured source p =
      (p : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        stredaIPointKernel params measured source (p * Real.cos θ) (p * Real.sin θ) := by
  unfold finiteBroadeningRadialKernel angularIntegratedCurrentProduct
  rw [mul_assoc, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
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

/-- Finite-cutoff, finite-broadening ordered response component before the Kubo trace prefactor.
The explicit momentum-measure normalization is attached exactly once here. -/
noncomputable def finiteCutoffResponseComponent
    (params : Parameters) (measured source : Fin 2) : ℂ :=
  ((params.momentumMeasureNormalization : ℝ) : ℂ) *
    ∫ p : ℝ in (0 : ℝ)..params.momentumCutoff,
      finiteBroadeningRadialKernel params measured source p

/-- The raw response has a common radial integral on the diagonal and zero cross terms. -/
theorem finiteCutoffResponseComponent_eq_ite (params : Parameters) (i j : Fin 2) :
    finiteCutoffResponseComponent params i j =
      if i = j then (params.momentumMeasureNormalization : ℂ) *
        ∫ p : ℝ in (0 : ℝ)..params.momentumCutoff,
          (p : ℂ) * ((Real.pi * radialCurrentScale params p ^ 2 : ℝ) : ℂ) * stredaIGreenWeight params p
      else 0 := by
  by_cases h : i = j <;> simp [finiteCutoffResponseComponent, finiteBroadeningRadialKernel,
    angularIntegratedCurrentProduct_eq, h]

/-- The Kubo trace prefactor converts the raw response to the physical conductivity tensor. -/
def finiteCutoffConductivityTensor (params : Parameters) : ConductivityTensor (Fin 2) where
  component i j := (bastinStredaTraceConductivityPrefactor params.hbar : ℂ) *
    finiteCutoffResponseComponent params i j

@[simp]
theorem finiteCutoffConductivityTensor_component (params : Parameters) (i j : Fin 2) :
    (finiteCutoffConductivityTensor params).component i j =
      (bastinStredaTraceConductivityPrefactor params.hbar : ℂ) *
        finiteCutoffResponseComponent params i j := rfl

/-- Full-angle integration gives the scalar form `σᵢⱼ = σₓₓ δᵢⱼ`. -/
theorem finiteCutoffConductivityTensor_component_eq_ite (params : Parameters) (i j : Fin 2) :
    (finiteCutoffConductivityTensor params).component i j =
      if i = j then (finiteCutoffConductivityTensor params).longitudinal 0 else 0 := by
  by_cases h : i = j <;> simp [ConductivityTensor.longitudinal, finiteCutoffResponseComponent_eq_ite, h]

/-- The Hall projection vanishes by scalar current exchange without evaluating the angle integral. -/
theorem finiteCutoffConductivityTensor_hallComponent_eq_zero (params : Parameters) (i j : Fin 2) :
    (finiteCutoffConductivityTensor params).hallComponent i j = 0 := by
  simp [ConductivityTensor.hallComponent, finiteCutoffResponseComponent,
    finiteBroadeningRadialKernel, angularIntegratedCurrentProduct, mul_comm]

end

end QuantumTheory.Models.Parabolic2DEG
