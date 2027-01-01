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
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# In-plane spin torque and the conventional Rashba spin current

For a parabolic band with linear Rashba coupling and no exchange splitting,
the total in-plane spin derivative measures the uniform z-polarized current.
This is the finite-grid version of Chalaev and Loss,
[Eqs. (42)–(43)](https://arxiv.org/pdf/cond-mat/0407342#page=5), with no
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

private theorem lie_hamiltonian_inPlaneSpin
    (params : HamiltonianParameters) (hm : params.effectiveMass ≠ 0)
    (hΔ : params.exchangeSplitting = 0) (direction : Fin 2) (px py ℏ : ℝ) :
    ⁅hamiltonian params px py, spinMatrix ℏ (cartesianBasisVector (inPlanePauliAxis direction))⁆ =
      (2 * Complex.I * params.effectiveMass * params.rashbaVelocity : ℂ) •
        conventionalCurrent (velocityOperator params direction px py)
          (spinMatrix ℏ (cartesianBasisVector .z)) := by
  have hc (A : PauliMatrix) : ⁅(1 : PauliMatrix), A⁆ = 0 :=
    commute_iff_lie_eq.mp (Commute.one_left A)
  have hz₀ : cartesianBasisVector .z 0 = 0 := by
    change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 0 = 0
    simp
  have hz₁ : cartesianBasisVector .z 1 = 0 := by
    change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 1 = 0
    simp
  have hcross :
      pauliCombination (pauliCross (rashbaPauliCoefficients params px py)
        (Pi.single (inPlanePauliAxis direction) (1 : ℂ))) =
      ((params.rashbaVelocity * (if direction = 0 then px else py) : ℝ) : ℂ) • pauliZ := by
    fin_cases direction <;>
      simp [pauliCombination_eq_components, pauliCross, pauliAxisComponent, cross_apply,
        inPlanePauliAxis, rashbaPauliCoefficients, hΔ]
  rw [conventionalSpinCurrentMatrix_eq]
  simp only [hamiltonian, hz₀, hz₁, neg_zero, ite_self, mul_zero, Complex.ofReal_zero,
    zero_smul, smul_zero, add_zero, zero_add, spinMatrix_cartesianBasisVector, lie_smul, add_lie, smul_lie, hc]
  rw [LieRing.of_associative_ring_bracket, ← pauliCombination_single (inPlanePauliAxis direction),
    pauliCombination_commutator, hcross]
  simp only [smul_smul, pauliBasis, Complex.ofReal_div, Complex.ofReal_mul]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hm]

variable {Grid : Type*}

/-- The block-diagonal in-plane spin torque is the longitudinally matched conventional
z-spin current, without requiring a finite grid or any disorder model. -/
theorem lie_finiteRashbaMomentumHamiltonian_inPlaneSpin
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
    (expectation :
      (Common.FiniteHilbertFock (Occupation (SpinfulMode Grid)) →L[ℂ]
        Common.FiniteHilbertFock (Occupation (SpinfulMode Grid))) →L[ℂ] ℂ)

include hm hΔ in
private theorem heisenbergDerivation_inPlaneSpin
    (hspin : Commute (system.hamiltonian.1 - finiteRashbaMomentumFockHamiltonian params momentum)
      (boundedOneBodyOperator
        (spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction))))) :
    heisenbergDerivation system.hbar system.hamiltonian.1
      (boundedOneBodyOperator
        (spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction)))) =
      (-(2 * params.effectiveMass * params.rashbaVelocity : ℂ) / system.hbar) •
        boundedOneBodyOperator (conventionalCurrent
          (finiteRashbaMomentumVelocity params momentum direction)
          (spinOneBodyLinear system.hbar (cartesianBasisVector .z))) := by
  rw [commute_iff_lie_eq, sub_lie, sub_eq_zero] at hspin
  have hc : heisenbergScale system.hbar *
      (2 * Complex.I * params.effectiveMass * params.rashbaVelocity) =
      -(2 * params.effectiveMass * params.rashbaVelocity : ℂ) / system.hbar := by
    unfold heisenbergScale
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [heisenbergDerivation_apply, hspin, finiteRashbaMomentumFockHamiltonian, ← LieHom.map_lie,
    lie_finiteRashbaMomentumHamiltonian_inPlaneSpin params hm hΔ, map_smul boundedOneBodyOperator,
    smul_smul, hc]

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
  have h := heisenbergEquation_initial system (boundedOneBodyOperator
    (spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction)))) t
  rw [heisenbergDerivation_inPlaneSpin params hm hΔ momentum direction system hspin, map_smul] at h
  rw [← smul_eq_mul, ← map_smul]
  exact (expectation.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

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

include hm hΔ in
/-- Transverse spin Hall and in-plane spin responses to the same charge-current
source at positive switching rate. The source commutes with the in-plane spin,
so the equal-time term vanishes. The identity uses physical spin and precedes
any conversion from vector potential to electric field or removal of the rate. -/
theorem spinHallResponse_eq_inPlaneSpinResponse
    (source : Fin 2) (hne : direction ≠ source) (charge ω η : ℝ) (hη : 0 < η)
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (hspin : Commute (system.hamiltonian.1 - finiteRashbaMomentumFockHamiltonian params momentum)
      (boundedOneBodyOperator
        (spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction))))) :
    let C := finiteRashbaMomentumSpinChargeChannel params momentum system.hbar
      (cartesianBasisVector .z) direction source charge 0
    let S := boundedOneBodyOperator (Site := SpinfulMode Grid)
      (spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction)))
    (-(2 * params.effectiveMass * params.rashbaVelocity : ℂ) / system.hbar) *
        C.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar expectation ω η
          (adiabaticIntegrable_of_bounded_pos system expectation C.measured C.source ω η hη).lag =
      -(Complex.I * (ω : ℂ) - (η : ℂ)) *
        adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system)
          system.hbar expectation S C.source ω η
          (adiabaticIntegrable_of_bounded_pos system expectation S C.source ω η hη).integrable := by
  intro C S
  let D := Finsupp.blockDiagonalLinear (R := ℂ) (toLex : Grid × Fin 2 ≃ SpinfulMode Grid)
  let V := fun k => velocityOperator params source (momentum k).1 (momentum k).2
  let A := fun _ : Grid => spinMatrix system.hbar (cartesianBasisVector (inPlanePauliAxis direction))
  have hVA : V * A = A * V := by
    funext k
    simp only [Pi.mul_apply, V, A, velocityOperator, spinMatrix_cartesianBasisVector]
    fin_cases direction <;> fin_cases source <;>
      simp only [Fin.zero_eta, Fin.mk_one, ne_eq, not_true_eq_false, one_ne_zero,
        ↓reduceIte, Complex.ofReal_div, Complex.coe_smul, Complex.ofReal_ofNat,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hne ⊢ <;>
      congr 1 <;>
      simp [inPlanePauliAxis, pauliBasis, sub_mul, mul_sub, add_mul, mul_add]
  have hcomm : ⁅C.source, S⁆ = 0 := by
    have h : ⁅(charge : ℂ) • D V, D A⁆ = 0 := by
      rw [smul_lie, LieRing.of_associative_ring_bracket]
      have he : D V * D A = D A * D V := by
        simpa only [D, Finsupp.blockDiagonalLinear_mul] using congrArg D hVA
      rw [he, sub_self, smul_zero]
    have h₁ : ⁅(charge : ℂ) • finiteRashbaMomentumVelocity params momentum source,
        spinOneBodyLinear system.hbar (cartesianBasisVector (inPlanePauliAxis direction))⁆ = 0 := h
    dsimp only [C, S, finiteRashbaMomentumSpinChargeChannel]
    rw [← LieHom.map_lie, h₁, map_zero]
  have hv : heisenbergDerivation system.hbar (-C.source) S = 0 := by
    rw [heisenbergDerivation_apply, neg_lie, hcomm, neg_zero, smul_zero]
  let L := ResponseChannel.infiniteTimeAdiabaticResponseMeasuredLinearMap
    system expectation C.source ω η hη
  let c := -(2 * params.effectiveMass * params.rashbaVelocity : ℂ) / system.hbar
  have hd : heisenbergDerivation system.hbar system.hamiltonian.1 S = c • C.measured :=
    heisenbergDerivation_inPlaneSpin params hm hΔ momentum direction system hspin
  have h := ResponseChannel.infiniteTimeAdiabaticResponse_of_displacement
    system expectation hstationary S C.source ω η hη
  change L (heisenbergDerivation system.hbar system.hamiltonian.1 S,
    ((1 : ℝ) : ℂ) • heisenbergDerivation system.hbar (-C.source) S) = _ at h
  rw [hd, hv, smul_zero] at h
  change c * L (C.measured, 0) = _
  rw [← smul_eq_mul, ← map_smul]
  change L (c • C.measured, c • (0 : _)) = _
  rwa [smul_zero]

end
end QuantumTheory.Models.RashbaExchange
