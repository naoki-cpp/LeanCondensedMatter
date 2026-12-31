import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false

/-!
# Regularized Středa operator kernels

This module records the dimension-independent operator algebra needed before taking an ordinary
finite-dimensional trace. At fixed positive broadening it defines:

* the retarded-minus-advanced Green operator;
* the scaled Smrčka–Středa I primitive and its exact real-energy derivative,
  in the convention `surface = -∫ f' P`;
* the canonical static Kubo–Bastin operator integrand and its simultaneous-current-sign symmetry.

The conventional Smrčka–Středa II kernel and the permutation-symmetrized split belong to
`Streda.TraceKernel`: their identification uses trace cyclicity, not an operator identity.
No trace, occupation integral, zero-broadening, DC-limit, disorder, or thermodynamic statement is
made here.
-/

namespace QuantumTheory.Transport

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Retarded-minus-advanced scalar coefficient at a real target energy. -/
noncomputable def scalarSpectralDifferenceCoefficient
    (targetEnergy probeEnergy broadening : ℝ) : ℂ :=
  scalarResolventCoefficient
      (spectralParameter .retarded probeEnergy broadening) targetEnergy -
    scalarResolventCoefficient
      (spectralParameter .advanced probeEnergy broadening) targetEnergy

/-- Ordered finite-broadening Bastin pair for arbitrary source and target energies
and the two current-trace orderings. -/
noncomputable def scalarBastinBandPairContribution
    (sourceEnergy targetEnergy probeEnergy broadening : ℝ) (forward reverse : ℂ) : ℂ :=
  let r := scalarResolventCoefficient (spectralParameter .retarded probeEnergy broadening) sourceEnergy
  let a := scalarResolventCoefficient (spectralParameter .advanced probeEnergy broadening) sourceEnergy
  let d := scalarSpectralDifferenceCoefficient targetEnergy probeEnergy broadening
  r ^ 2 * d * forward - a ^ 2 * d * reverse

/-- Difference between retarded and advanced resolvents at the same real energy and broadening. -/
noncomputable def retardedAdvancedResolventDifference
    (hamiltonian : H →L[ℂ] H) (energy broadening : ℝ) : H →L[ℂ] H :=
  retardedResolvent hamiltonian energy broadening -
    advancedResolvent hamiltonian energy broadening

/-- Conventional I primitive, scaled for `surface = -∫ f' P`.
See [Bonbien–Manchon, Eq. (6)](https://arxiv.org/pdf/2005.04678#page=2). -/
noncomputable def regularizedStredaSurfacePrimitiveOperator
    (hamiltonian current₁ current₂ : H →L[ℂ] H) (energy broadening : ℝ) : H →L[ℂ] H :=
  let R := retardedResolvent hamiltonian energy broadening
  let A := advancedResolvent hamiltonian energy broadening
  (-(1 / 2 : ℂ)) • ((current₁ * R * current₂ - current₂ * A * current₁) *
    retardedAdvancedResolventDifference hamiltonian energy broadening)

/-- Product-rule expression for the derivative of the conventional I primitive. -/
noncomputable def regularizedStredaSurfacePrimitiveOperatorDerivative
    (hamiltonian current₁ current₂ : H →L[ℂ] H) (energy broadening : ℝ) : H →L[ℂ] H :=
  let R := retardedResolvent hamiltonian energy broadening
  let A := advancedResolvent hamiltonian energy broadening
  let R' := -R ^ 2
  let A' := -A ^ 2
  (-(1 / 2 : ℂ)) •
    ((current₁ * R' * current₂ - current₂ * A' * current₁) *
      retardedAdvancedResolventDifference hamiltonian energy broadening +
      (current₁ * R * current₂ - current₂ * A * current₁) * (R' - A'))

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
    regularizedStredaSurfacePrimitiveOperatorDerivative, retardedAdvancedResolventDifference,
    retardedResolvent, advancedResolvent,
    spectralResolvent_retarded_ofRegulator, spectralResolvent_advanced_ofRegulator,
    Pi.smul_def, Pi.mul_def, Pi.sub_def] using
      (hvertex.mul (hretarded.sub hadvanced)).const_smul (-(1 / 2 : ℂ))

/-- At fixed positive broadening, the exact surface-primitive derivative is continuous in energy. -/
theorem continuous_regularizedStredaSurfacePrimitiveOperatorDerivative_energy
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (current₁ current₂ : H →L[ℂ] H)
    (broadening : ℝ) (hbroadening : 0 < broadening) :
    Continuous (fun energy : ℝ =>
      regularizedStredaSurfacePrimitiveOperatorDerivative
        hamiltonian current₁ current₂ energy broadening) := by
  have hretarded := continuous_spectralResolvent_energy .retarded hamiltonian hself broadening hbroadening.ne'
  have hadvanced := continuous_spectralResolvent_energy .advanced hamiltonian hself broadening hbroadening.ne'
  have hdifference := hretarded.sub hadvanced
  have hdifferenceDerivative := (hretarded.pow 2).neg.sub ((hadvanced.pow 2).neg)
  have hleftDerivative :
      Continuous (fun energy : ℝ =>
        current₁ * (-(retardedResolvent hamiltonian energy broadening) ^ 2) * current₂ -
          current₂ * (-(advancedResolvent hamiltonian energy broadening) ^ 2) * current₁) :=
    ((continuous_const.mul (hretarded.pow 2).neg).mul continuous_const).sub
      ((continuous_const.mul (hadvanced.pow 2).neg).mul continuous_const)
  have hleft :
      Continuous (fun energy : ℝ =>
        current₁ * retardedResolvent hamiltonian energy broadening * current₂ -
          current₂ * advancedResolvent hamiltonian energy broadening * current₁) := by
    exact
      ((continuous_const.mul hretarded).mul continuous_const).sub
        ((continuous_const.mul hadvanced).mul continuous_const)
  exact ((hleftDerivative.mul hdifference).add (hleft.mul hdifferenceDerivative)).const_smul
    (-(1 / 2 : ℂ))

/-- Bonbien–Manchon, arXiv:2005.04678, Eq. (5), in squared-resolvent form
with the prefactor omitted. Substituting `G′ = −G²` cancels the overall minus.
The advanced term reverses the current order. No adjoint or trace is needed. -/
def bastinOperatorKernelFromPropagators {A : Type*} [Ring A] (J K retarded advanced : A) : A :=
  (J * retarded ^ 2 * K - K * advanced ^ 2 * J) * (retarded - advanced)

/-- Exchanging both the vertices and the spectral sides leaves the Bastin polynomial unchanged.
This is a finite-regulator algebraic identity, not time reversal. -/
theorem bastinOperatorKernelFromPropagators_swap {A : Type*} [Ring A] (J K R A' : A) :
    bastinOperatorKernelFromPropagators K J A' R =
      bastinOperatorKernelFromPropagators J K R A' := by
  unfold bastinOperatorKernelFromPropagators
  rw [← neg_sub (J * R ^ 2 * K) (K * A' ^ 2 * J), ← neg_sub R A', neg_mul_neg]

/-- Static Kubo–Bastin kernel at fixed broadening, before applying the physical
prefactor and trace (Bastin et al., [1971](https://doi.org/10.1016/S0022-3697(71)80147-6)).
This is the same polynomial used with finite spectral projectors. -/
noncomputable def regularizedBastinOperatorIntegrand
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (energy broadening : ℝ) : H →L[ℂ] H :=
  bastinOperatorKernelFromPropagators current₁ current₂
    (retardedResolvent hamiltonian energy broadening)
    (advancedResolvent hamiltonian energy broadening)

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
  simp only [regularizedBastinOperatorIntegrand, bastinOperatorKernelFromPropagators,
    neg_mul, mul_neg, neg_neg]

/-- At fixed positive broadening, the canonical static Bastin operator integrand is continuous in
real energy. -/
theorem continuous_regularizedBastinOperatorIntegrand_energy
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (current₁ current₂ : H →L[ℂ] H)
    (broadening : ℝ) (hbroadening : 0 < broadening) :
    Continuous (fun energy : ℝ =>
      regularizedBastinOperatorIntegrand
        hamiltonian current₁ current₂ energy broadening) := by
  have hretarded := continuous_spectralResolvent_energy .retarded hamiltonian hself broadening hbroadening.ne'
  have hadvanced := continuous_spectralResolvent_energy .advanced hamiltonian hself broadening hbroadening.ne'
  unfold regularizedBastinOperatorIntegrand bastinOperatorKernelFromPropagators
  exact (((continuous_const.mul (hretarded.pow 2)).mul continuous_const).sub
    ((continuous_const.mul (hadvanced.pow 2)).mul continuous_const)).mul (hretarded.sub hadvanced)

end

end QuantumTheory.Transport
