import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Models.RashbaExchange.FiniteMomentumSpinResponse
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.SpinCurrent
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.SpinHalf
import LeanCondensedMatter.QuantumMechanics.SingleParticle.SpinfulModes
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.QuantumTheory.Dynamics.EquationsOfMotion
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# In-plane spin torque and the conventional Rashba spin current

For a parabolic band with linear Rashba coupling and no exchange splitting,
the total in-plane spin derivative measures the uniform z-polarized current.
This is the finite-grid version of Chalaev and Loss,
[Eqs. (42)–(45)](https://arxiv.org/pdf/cond-mat/0407342#page=5), with no
Dresselhaus term. Here the physical spin is `ℏ σ/2` and `α` is a velocity.
The current is the fixed bare observable in `finiteRashbaMomentumSpinChargeChannel`;
no proper current, approach to stationarity or DC conductivity limit is inferred.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.SpinfulModes
open QuantumTheory.LinearResponse
open SecondQuantization SecondQuantization.Fermionic
open SpinHalf InternalSpace QuantumTheory.ConservationLaw

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem lie_pauliX_pauliY : ⁅pauliX, pauliY⁆ = (2 * Complex.I) • pauliZ := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, smul_eq_mul] <;> ring

private theorem lie_hamiltonian_inPlaneSpin
    (params : HamiltonianParameters) (hm : params.effectiveMass ≠ 0)
    (hΔ : params.exchangeSplitting = 0) (direction : Fin 2) (px py ℏ : ℝ) :
    ⁅hamiltonian params px py, spinMatrix ℏ (cartesianBasisVector (inPlanePauliAxis direction))⁆ =
      (2 * Complex.I * params.effectiveMass * params.rashbaVelocity : ℂ) •
        conventionalCurrent (velocityOperator params direction px py)
          (spinMatrix ℏ (cartesianBasisVector .z)) := by
  have hc (A : PauliMatrix) : ⁅(1 : PauliMatrix), A⁆ = 0 :=
    commute_iff_lie_eq.mp (Commute.one_left A)
  have hyx : ⁅pauliY, pauliX⁆ = -((2 * Complex.I) • pauliZ) := by
    rw [← lie_pauliX_pauliY, lie_skew]
  have hz₀ : cartesianBasisVector .z 0 = 0 := by
    change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 0 = 0
    simp
  have hz₁ : cartesianBasisVector .z 1 = 0 := by
    change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 1 = 0
    simp
  rw [conventionalSpinCurrentMatrix_eq]
  simp only [hamiltonian, pauliCombination_eq_components, rashbaPauliCoefficients,
    hΔ, hz₀, hz₁, neg_zero, ite_self, mul_zero, Complex.ofReal_zero, zero_smul, add_zero,
    spinMatrix_cartesianBasisVector, add_lie, smul_lie, lie_smul, hc, smul_zero, zero_add]
  have hm' := Complex.ofReal_ne_zero.mpr hm
  fin_cases direction
  · change (_ • (_ • ⁅pauliX, pauliX⁆ + _ • ⁅pauliY, pauliX⁆)) = _
    rw [lie_self, smul_zero, zero_add, hyx, smul_neg, smul_neg, ← neg_smul]
    simp only [smul_smul, pauliBasis, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_neg]
    congr 1
    simp
    field_simp
  · change (_ • (_ • ⁅pauliX, pauliY⁆ + _ • ⁅pauliY, pauliY⁆)) = _
    rw [lie_self, smul_zero, add_zero, lie_pauliX_pauliY]
    simp only [smul_smul, pauliBasis, Complex.ofReal_div, Complex.ofReal_mul]
    congr 1
    simp
    field_simp

variable {Grid : Type*}

private theorem lie_finiteRashbaMomentumHamiltonian_inPlaneSpin
    (params : HamiltonianParameters) (hm : params.effectiveMass ≠ 0)
    (hΔ : params.exchangeSplitting = 0) (momentum : Grid → ℝ × ℝ)
    (direction : Fin 2) (ℏ : ℝ) :
    ⁅finiteRashbaMomentumHamiltonian params momentum,
      spinOneBodyLinear ℏ (cartesianBasisVector (inPlanePauliAxis direction))⁆ =
      (2 * Complex.I * params.effectiveMass * params.rashbaVelocity : ℂ) •
        conventionalCurrent (finiteRashbaMomentumVelocity params momentum direction)
          (spinOneBodyLinear ℏ (cartesianBasisVector .z)) := by
  let D := Finsupp.blockDiagonalLinear (R := ℂ) (toLex : Grid × Fin 2 ≃ SpinfulMode Grid)
  let H := fun k => hamiltonian params (momentum k).1 (momentum k).2
  let V := fun k => velocityOperator params direction (momentum k).1 (momentum k).2
  let S := fun a (_ : Grid) => spinMatrix ℏ (cartesianBasisVector a)
  let c := 2 * Complex.I * params.effectiveMass * params.rashbaVelocity
  let A := S (inPlanePauliAxis direction)
  have h : H * A - A * H = c • ((1 / 2 : ℂ) • (V * S .z + S .z * V)) :=
    funext fun k => lie_hamiltonian_inPlaneSpin params hm hΔ direction
      (momentum k).1 (momentum k).2 ℏ
  change D H * D A - D A * D H = c • ((1 / 2 : ℂ) • (D V * D (S .z) + D (S .z) * D V))
  simpa only [D, map_sub, map_smul, map_add, Finsupp.blockDiagonalLinear_mul] using congrArg D h

variable [LinearOrder Grid] [Fintype Grid]

variable (params : HamiltonianParameters) (hm : params.effectiveMass ≠ 0)
    (hΔ : params.exchangeSplitting = 0) (momentum : Grid → ℝ × ℝ)
    (direction : Fin 2)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation (SpinfulMode Grid))))
    (expectation : NormalizedFunctional
      (Common.FiniteHilbertFock (Occupation (SpinfulMode Grid)) →L[ℂ]
        Common.FiniteHilbertFock (Occupation (SpinfulMode Grid))))

include hm hΔ in
/-- A perturbation conserving the chosen spin component contributes no direct torque.
The Heisenberg derivative is evaluated at every time, with no state-invariance assumption. -/
theorem hasDerivAt_inPlaneSpin
    (hspin : Commute (system.hamiltonian.1 - finiteRashbaMomentumFockHamiltonian params momentum)
      (boundedOneBodyOperator
        (spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction)))))
    (t : ℝ) :
    HasDerivAt (fun s => expectation (heisenbergEvolution (freePropagatorGroup system) s
        (boundedOneBodyOperator
          (spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction))))))
      ((-(2 * params.effectiveMass * params.rashbaVelocity : ℂ) / system.hbar) *
        expectation (heisenbergEvolution (freePropagatorGroup system) t
          (boundedOneBodyOperator (conventionalCurrent
            (finiteRashbaMomentumVelocity params momentum direction)
            (spinOneBodyLinear system.hbar (cartesianBasisVector .z)))))) t := by
  rw [commute_iff_lie_eq, sub_lie, sub_eq_zero] at hspin
  have h := heisenbergEquation_initial system (boundedOneBodyOperator
    (spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction)))) t
  have hc : heisenbergScale system.hbar *
      (2 * Complex.I * params.effectiveMass * params.rashbaVelocity) =
      -(2 * params.effectiveMass * params.rashbaVelocity : ℂ) / system.hbar := by
    unfold heisenbergScale
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [heisenbergDerivation_apply, hspin, finiteRashbaMomentumFockHamiltonian, ← LieHom.map_lie,
    lie_finiteRashbaMomentumHamiltonian_inPlaneSpin params hm hΔ, map_smul boundedOneBodyOperator,
    smul_smul, hc, map_smul] at h
  rw [← smul_eq_mul, ← map_smul]
  exact (expectation.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

include hm hΔ in
/-- For spin-independent scattering `V ⊗ I`, stationarity of the corresponding
in-plane spin alone forces the uniform conventional z-spin current to vanish.
The momentum matrix may mix any two grid points: no isotropy or averaging
over the potential is required. -/
theorem conventionalSpinCurrent_eq_zero_of_stationarySpin
    (hα : params.rashbaVelocity ≠ 0) (V : Matrix Grid Grid ℂ)
    (hH : system.hamiltonian.1 - finiteRashbaMomentumFockHamiltonian params momentum =
      boundedOneBodyOperator (Finsupp.blockDiagonalLinear
        ((Equiv.prodComm (Fin 2) Grid).trans toLex) (fun _ => V)))
    (hstat :
      let S := boundedOneBodyOperator (Site := SpinfulMode Grid)
        (spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction)))
      ∀ t, expectation (heisenbergEvolution (freePropagatorGroup system) t S) = expectation S) :
    expectation (boundedOneBodyOperator (conventionalCurrent
      (finiteRashbaMomentumVelocity params momentum direction)
      (spinOneBodyLinear system.hbar (cartesianBasisVector .z)))) = 0 := by
  have hcomm := Finsupp.blockDiagonalLinear_commute_swap
    (toLex : Grid × Fin 2 ≃ SpinfulMode Grid) V
    (spinMatrix system.hbar (cartesianBasisVector (inPlanePauliAxis direction)))
  have h := hasDerivAt_inPlaneSpin params hm hΔ momentum direction system expectation
    (by
      rw [hH, commute_iff_lie_eq, ← LieHom.map_lie]
      exact (congrArg boundedOneBodyOperator (commute_iff_lie_eq.mp hcomm)).trans
        (map_zero _)) 0
  dsimp only at hstat
  simp only [hstat, heisenbergEvolution_zero] at h
  have hz := h.unique (hasDerivAt_const (0 : ℝ) _)
  exact (mul_eq_zero.mp hz).resolve_left (div_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hm))
      (Complex.ofReal_ne_zero.mpr hα))) (Complex.ofReal_ne_zero.mpr system.hbar_pos.ne'))

end
end QuantumTheory.Models.RashbaExchange
