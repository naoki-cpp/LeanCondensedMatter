import LeanCondensedMatter.Transport.Resolvent.EnergyDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false

/-!
# Regularized Středa operator kernels

This module records the dimension-independent operator algebra needed before taking an ordinary
finite-dimensional trace. At fixed positive broadening it defines:

* the retarded-minus-advanced Green operator;
* the standard Smrčka–Středa surface factor;
* a scaled surface primitive compatible with the sign convention used by the integration-by-parts
  layer;
* its exact real-energy derivative;
* the canonical static Kubo–Bastin operator integrand and its simultaneous-current-sign symmetry.

The conventional Smrčka–Středa II kernel and the permutation-symmetrized split belong to
`Streda.TraceKernel`: their identification uses trace cyclicity, not an operator identity.
No trace, occupation integral, zero-broadening, DC-limit, disorder, or thermodynamic statement is
made here.
-/

namespace QuantumTheory.Transport

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Difference between retarded and advanced resolvents at the same real energy and broadening. -/
noncomputable def retardedAdvancedResolventDifference
    (hamiltonian : H →L[ℂ] H) (energy broadening : ℝ) : H →L[ℂ] H :=
  retardedResolvent hamiltonian energy broadening -
    advancedResolvent hamiltonian energy broadening

/-- Real-energy derivative of the retarded-minus-advanced resolvent difference. -/
noncomputable def retardedAdvancedResolventDifferenceDerivative
    (hamiltonian : H →L[ℂ] H) (energy broadening : ℝ) : H →L[ℂ] H :=
  -(retardedResolvent hamiltonian energy broadening) ^ 2 -
    (-(advancedResolvent hamiltonian energy broadening) ^ 2)

/-- The operator factor multiplying the occupation derivative in the traditional
Smrčka–Středa `I` contribution, before its overall scalar normalization. -/
noncomputable def smrckaStredaSurfaceFactor
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : H →L[ℂ] H :=
  (current₁ * retardedResolvent hamiltonian energy broadening * current₂ -
      current₂ * advancedResolvent hamiltonian energy broadening * current₁) *
    retardedAdvancedResolventDifference hamiltonian energy broadening

/-- Exact real-energy derivative of `smrckaStredaSurfaceFactor`. -/
noncomputable def smrckaStredaSurfaceFactorDerivative
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : H →L[ℂ] H :=
  (current₁ * (-(retardedResolvent hamiltonian energy broadening) ^ 2) * current₂ -
      current₂ * (-(advancedResolvent hamiltonian energy broadening) ^ 2) * current₁) *
      retardedAdvancedResolventDifference hamiltonian energy broadening +
    (current₁ * retardedResolvent hamiltonian energy broadening * current₂ -
      current₂ * advancedResolvent hamiltonian energy broadening * current₁) *
      retardedAdvancedResolventDifferenceDerivative hamiltonian energy broadening

/-- Surface primitive with the `-1/2` scaling required by the repository's convention
`surface = -∫ f' P`. -/
noncomputable def regularizedStredaSurfacePrimitiveOperator
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : H →L[ℂ] H :=
  (-(1 / 2 : ℂ)) •
    smrckaStredaSurfaceFactor hamiltonian current₁ current₂ energy broadening

/-- Exact derivative assigned to `regularizedStredaSurfacePrimitiveOperator`. -/
noncomputable def regularizedStredaSurfacePrimitiveOperatorDerivative
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : H →L[ℂ] H :=
  (-(1 / 2 : ℂ)) •
    smrckaStredaSurfaceFactorDerivative
      hamiltonian current₁ current₂ energy broadening

/-- The scaled surface primitive has the explicitly stored derivative. -/
theorem hasDerivAt_regularizedStredaSurfacePrimitiveOperator
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) (hbroadening : 0 < broadening) :
    HasDerivAt
      (fun x : ℝ => regularizedStredaSurfacePrimitiveOperator
        hamiltonian current₁ current₂ x broadening)
      (regularizedStredaSurfacePrimitiveOperatorDerivative
        hamiltonian current₁ current₂ energy broadening)
      energy := by
  have hretarded := hasDerivAt_resolvent_spectralParameterOfRegulator_energy
    hamiltonian hself energy broadening hbroadening.ne'
  have hadvanced := hasDerivAt_resolvent_spectralParameterOfRegulator_energy
    hamiltonian hself energy (-broadening) (neg_ne_zero.mpr hbroadening.ne')
  have hvertex := ((hretarded.const_mul current₁).mul_const current₂).sub
    ((hadvanced.const_mul current₂).mul_const current₁)
  simpa only [regularizedStredaSurfacePrimitiveOperator,
    regularizedStredaSurfacePrimitiveOperatorDerivative, smrckaStredaSurfaceFactor,
    smrckaStredaSurfaceFactorDerivative, retardedAdvancedResolventDifference,
    retardedAdvancedResolventDifferenceDerivative, retardedResolvent, advancedResolvent,
    spectralResolvent_retarded_ofRegulator, spectralResolvent_advanced_ofRegulator,
    Pi.smul_def, Pi.mul_def, Pi.sub_def] using
      (hvertex.mul (hretarded.sub hadvanced)).const_smul (-(1 / 2 : ℂ))

/-- Shared energy continuity of the retarded and advanced resolvents. -/
private theorem continuous_retardedAdvancedResolvents_energy
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (broadening : ℝ) (hbroadening : 0 < broadening) :
    Continuous (fun energy : ℝ => retardedResolvent hamiltonian energy broadening) ∧
    Continuous (fun energy : ℝ => advancedResolvent hamiltonian energy broadening) := by
  constructor
  · simpa [retardedResolvent] using
      continuous_resolvent_spectralParameterOfRegulator_energy
        hamiltonian hself broadening (ne_of_gt hbroadening)
  · simpa [advancedResolvent] using
      continuous_resolvent_spectralParameterOfRegulator_energy
        hamiltonian hself (-broadening) (neg_ne_zero.mpr (ne_of_gt hbroadening))

/-- Shared continuity of the derivative-bearing vertex factor in the Středa surface
primitive and the Bastin operator kernel. -/
private theorem continuous_stredaVertexDerivativeFactor_energy
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (current₁ current₂ : H →L[ℂ] H)
    (broadening : ℝ) (hbroadening : 0 < broadening) :
    Continuous (fun energy : ℝ =>
      current₁ * (-(retardedResolvent hamiltonian energy broadening) ^ 2) * current₂ -
        current₂ * (-(advancedResolvent hamiltonian energy broadening) ^ 2) * current₁) := by
  obtain ⟨hretarded, hadvanced⟩ :=
    continuous_retardedAdvancedResolvents_energy hamiltonian hself broadening hbroadening
  exact
    ((continuous_const.mul (hretarded.pow 2).neg).mul continuous_const).sub
      ((continuous_const.mul (hadvanced.pow 2).neg).mul continuous_const)

/-- At fixed positive broadening, the exact surface-primitive derivative is continuous in energy. -/
theorem continuous_regularizedStredaSurfacePrimitiveOperatorDerivative_energy
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (current₁ current₂ : H →L[ℂ] H)
    (broadening : ℝ) (hbroadening : 0 < broadening) :
    Continuous (fun energy : ℝ =>
      regularizedStredaSurfacePrimitiveOperatorDerivative
        hamiltonian current₁ current₂ energy broadening) := by
  obtain ⟨hretarded, hadvanced⟩ :=
    continuous_retardedAdvancedResolvents_energy hamiltonian hself broadening hbroadening
  have hdifference := hretarded.sub hadvanced
  have hdifferenceDerivative := (hretarded.pow 2).neg.sub ((hadvanced.pow 2).neg)
  have hleftDerivative :=
    continuous_stredaVertexDerivativeFactor_energy
      hamiltonian hself current₁ current₂ broadening hbroadening
  have hleft :
      Continuous (fun energy : ℝ =>
        current₁ * retardedResolvent hamiltonian energy broadening * current₂ -
          current₂ * advancedResolvent hamiltonian energy broadening * current₁) := by
    exact
      ((continuous_const.mul hretarded).mul continuous_const).sub
        ((continuous_const.mul hadvanced).mul continuous_const)
  exact ((hleftDerivative.mul hdifference).add (hleft.mul hdifferenceDerivative)).const_smul
    (-(1 / 2 : ℂ))

/-- Canonical static Kubo–Bastin operator integrand at fixed finite broadening, with the overall
physical prefactor omitted. The Green-function conductivity kernel is sourced to Bastin et al.,
*J. Phys. Chem. Solids* **32**, 1811–1824 (1971),
[doi:10.1016/S0022-3697(71)80147-6](https://doi.org/10.1016/S0022-3697(71)80147-6); the physical
prefactor and trace realization remain external to this operator definition. -/
noncomputable def regularizedBastinOperatorIntegrand
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : H →L[ℂ] H :=
  -((current₁ * (-(retardedResolvent hamiltonian energy broadening) ^ 2) * current₂ -
      current₂ * (-(advancedResolvent hamiltonian energy broadening) ^ 2) * current₁) *
    retardedAdvancedResolventDifference hamiltonian energy broadening)

omit [CompleteSpace H] in
/-- Squared-resolvent form of Bonbien–Manchon (arXiv:2005.04678, Eq. (5)).
The two derivative signs cancel the overall minus; the advanced term has
the reversed current order. This algebraic identity takes no regulator limit. -/
theorem regularizedBastinOperatorIntegrand_eq_squared_resolvents
    (hamiltonian X Y : H →L[ℂ] H) (energy broadening : ℝ) :
    regularizedBastinOperatorIntegrand hamiltonian X Y energy broadening =
      (X * (retardedResolvent hamiltonian energy broadening) ^ 2 * Y -
        Y * (advancedResolvent hamiltonian energy broadening) ^ 2 * X) *
      retardedAdvancedResolventDifference hamiltonian energy broadening := by
  simp only [regularizedBastinOperatorIntegrand, mul_neg, neg_mul, neg_sub_neg]
  rw [← neg_mul, neg_sub]

omit [CompleteSpace H] in
/-- Simultaneously reversing both current vertices leaves the canonical Bastin operator
integrand unchanged. -/
theorem regularizedBastinOperatorIntegrand_neg_neg
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) :
    regularizedBastinOperatorIntegrand
        hamiltonian (-current₁) (-current₂) energy broadening =
      regularizedBastinOperatorIntegrand
        hamiltonian current₁ current₂ energy broadening := by
  unfold regularizedBastinOperatorIntegrand
  noncomm_ring

/-- At fixed positive broadening, the canonical static Bastin operator integrand is continuous in
real energy. -/
theorem continuous_regularizedBastinOperatorIntegrand_energy
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (current₁ current₂ : H →L[ℂ] H)
    (broadening : ℝ) (hbroadening : 0 < broadening) :
    Continuous (fun energy : ℝ =>
      regularizedBastinOperatorIntegrand
        hamiltonian current₁ current₂ energy broadening) := by
  obtain ⟨hretarded, hadvanced⟩ :=
    continuous_retardedAdvancedResolvents_energy hamiltonian hself broadening hbroadening
  have hleftDerivative :=
    continuous_stredaVertexDerivativeFactor_energy
      hamiltonian hself current₁ current₂ broadening hbroadening
  unfold regularizedBastinOperatorIntegrand
  exact (hleftDerivative.mul (hretarded.sub hadvanced)).neg

end

end QuantumTheory.Transport
