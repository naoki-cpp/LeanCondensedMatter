import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import LeanCondensedMatter.Models.Parabolic2DEG.Green
import LeanCondensedMatter.Transport.Streda.TraceKernel
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-cutoff finite-broadening parabolic-2DEG response

This module owns the radial/angular reduction and normalization boundary for the parabolic benchmark.
The finite response keeps `p_max`, `η`, and the momentum-measure normalization explicit. The
Green-function factor is the conventional Smrčka–Středa I primitive `RA - (RR + AA)/2`
with the sign for `-f′` (Bonbien–Manchon, [Eqs. (6), (8a), (11)](https://arxiv.org/abs/2005.04678)).
For these scalar vertices the product is symmetric, so there is no antisymmetric overlap.

The raw finite-cutoff response and the physical conductivity boundary are distinct. The raw response
contains the explicit momentum-measure normalization; the conductivity tensor additionally receives
the named static Kubo trace prefactor `ℏ/(2π)`.

The off-diagonal cancellation proved below is a consequence of the isotropic angular harmonics of
this benchmark. It is not a claim about a generic two-dimensional system and does not introduce a
nonzero Hall response.
-/

namespace QuantumTheory.Models.Parabolic2DEG

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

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
def UsesCanonicalMomentumMeasure (params : Parameters) : Prop :=
  params.momentumMeasureNormalization = momentumMeasurePrefactor params.hbar

/-- Under the canonical physical-momentum convention, the stored measure followed by exact
full-angle reduction is the shared radial measure prefactor. -/
theorem UsesCanonicalMomentumMeasure.mul_two_pi_eq_fullAngleMomentumMeasurePrefactor
    {params : Parameters} (hmeasure : UsesCanonicalMomentumMeasure params) :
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

/-- On a polar momentum circle, every Cartesian current component is the named radial current scale
times the corresponding sine/cosine factor. This pins the angular reduction to the model current
convention. -/
theorem currentComponent_polar
    (params : Parameters) (direction : Fin 2) (p θ : ℝ) :
    currentComponent params direction (p * Real.cos θ) (p * Real.sin θ) =
      radialCurrentScale params p *
        (if direction = 0 then Real.cos θ else Real.sin θ) := by
  fin_cases direction <;>
    simp [radialCurrentScale, currentComponent, velocityComponent, momentumComponent] <;>
    ring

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
    simp [← sq, mul_comm (Real.cos _) (Real.sin _), integral_cos_sq, integral_sin_sq] <;> ring

/-- Pointwise clean finite-broadening Středa surface kernel using the model's named current and
Green operators. This is the direct model-to-common-response seam before angular/radial reduction. -/
noncomputable def stredaSurfacePointKernel
    (params : Parameters) (measured source : Fin 2) (px py : ℝ) : ℂ :=
  regularizedStredaSurfacePrimitiveTrace
    (hamiltonianOperator params px py) (currentOperator params measured px py)
    (currentOperator params source px py) params.chemicalPotential params.broadening

/-- Radial Green-sector weight of the clean Středa surface primitive. Current factors are replaced
by identities here because their complete angular dependence is owned separately by
`angularIntegratedCurrentProduct`. -/
noncomputable def stredaSurfaceGreenWeight (params : Parameters) (p : ℝ) : ℂ :=
  regularizedStredaSurfacePrimitiveTrace (hamiltonianOperator params p 0)
    (1 : BandHilbert →L[ℂ] BandHilbert) 1 params.chemicalPotential params.broadening

/-- Radial finite-broadening Středa surface kernel after full-angle reduction. The leading `p`
is the polar Jacobian; current and Green normalizations are each attached at one named boundary. -/
noncomputable def finiteBroadeningRadialKernel
    (params : Parameters) (measured source : Fin 2) (p : ℝ) : ℂ :=
  ((p : ℝ) : ℂ) *
    (angularIntegratedCurrentProduct params measured source p : ℂ) *
      stredaSurfaceGreenWeight params p

/-- The reduced radial kernel integrates the original operator trace, including the polar
Jacobian. Isotropy is used only to evaluate the Hamiltonian at `(p, 0)`. -/
theorem finiteBroadeningRadialKernel_eq_integral
    (params : Parameters) (measured source : Fin 2) (p : ℝ) :
    finiteBroadeningRadialKernel params measured source p =
      (p : ℂ) * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        stredaSurfacePointKernel params measured source (p * Real.cos θ) (p * Real.sin θ) := by
  unfold finiteBroadeningRadialKernel angularIntegratedCurrentProduct
  rw [mul_assoc, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have hradial : hamiltonianOperator params (p * Real.cos θ) (p * Real.sin θ) =
      hamiltonianOperator params p 0 := by
    simp [hamiltonianOperator, bandEnergy, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]
  unfold stredaSurfacePointKernel stredaSurfaceGreenWeight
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

/-- Finite-cutoff conductivity component obtained from the raw model response by the named Kubo
trace normalization. -/
noncomputable def finiteCutoffConductivityComponent
    (params : Parameters) (measured source : Fin 2) : ℂ :=
  ((bastinStredaTraceConductivityPrefactor params.hbar : ℝ) : ℂ) *
    finiteCutoffResponseComponent params measured source

/-- Common physical conductivity seam for the finite parabolic benchmark. -/
noncomputable def finiteCutoffConductivityTensor
    (params : Parameters) : ConductivityTensor (Fin 2) where
  component := finiteCutoffConductivityComponent params

@[simp]
theorem finiteCutoffConductivityTensor_component
    (params : Parameters) (measured source : Fin 2) :
    (finiteCutoffConductivityTensor params).component measured source =
      finiteCutoffConductivityComponent params measured source := rfl

/-- Under the explicit off-diagonal hypothesis, the finite isotropic raw response vanishes. -/
theorem finiteCutoffResponseComponent_eq_zero_of_ne
    (params : Parameters) (measured source : Fin 2) (hne : measured ≠ source) :
    finiteCutoffResponseComponent params measured source = 0 := by
  simp [finiteCutoffResponseComponent, finiteBroadeningRadialKernel, angularIntegratedCurrentProduct_eq, hne]

/-- Under the explicit off-diagonal hypothesis, the normalized conductivity component vanishes. -/
theorem finiteCutoffConductivityComponent_eq_zero_of_ne
    (params : Parameters) (measured source : Fin 2) (hne : measured ≠ source) :
    finiteCutoffConductivityComponent params measured source = 0 := by
  simp [finiteCutoffConductivityComponent,
    finiteCutoffResponseComponent_eq_zero_of_ne params measured source hne]

/-- Under the explicit off-diagonal hypothesis, the Hall projection of the isotropic benchmark
vanishes. -/
theorem finiteCutoffConductivityTensor_hallComponent_eq_zero_of_ne
    (params : Parameters) (i j : Fin 2) (hne : i ≠ j) :
    (finiteCutoffConductivityTensor params).hallComponent i j = 0 := by
  simp [ConductivityTensor.hallComponent, finiteCutoffConductivityComponent_eq_zero_of_ne params i j hne,
    finiteCutoffConductivityComponent_eq_zero_of_ne params j i (Ne.symm hne)]

/-- Finite broadening interpreted as a transport lifetime through the linewidth convention
`η = ℏ / (2 τ_η)`. This is a finite-parameter convention, not a zero-broadening limit; it matches
the standard single-particle retarded self-energy convention `Σᴿ = -iℏ/(2τ)`; see G. D. Mahan,
*Many-Particle Physics*, 3rd ed. (Kluwer/Plenum, 2000), for the impurity-broadened Green-function
linewidth convention. -/
def broadeningTransportLifetime (params : Parameters) : ℝ :=
  params.hbar / (2 * params.broadening)

/-- Lorentzian normalization associated with the same finite broadening. -/
def lorentzianNormalization (params : Parameters) : ℝ :=
  params.broadening / Real.pi

/-- Finite-parameter Drude/Kubo normalization identity under the model's explicit physical
regularity assumptions. No cutoff, thermodynamic, or zero-broadening limit is used. -/
theorem broadeningTransportLifetime_mul_lorentzianNormalization_eq_bastinStredaTracePrefactor
    (params : Parameters) (hregular : params.IsRegular) :
    broadeningTransportLifetime params * lorentzianNormalization params =
      bastinStredaTraceConductivityPrefactor params.hbar := by
  unfold broadeningTransportLifetime lorentzianNormalization bastinStredaTraceConductivityPrefactor
  field_simp [ne_of_gt hregular.broadening_pos, Real.pi_ne_zero]


end

end QuantumTheory.Models.Parabolic2DEG
