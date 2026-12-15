import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.ConservationLaws
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Eigenstate
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.OneBodyExpectation
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse
import LeanCondensedMatter.Transport.Core.ConductivityNormalization
import LeanCondensedMatter.Transport.FiniteConductivityTable
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Quadratic Fock response in a finite grand-canonical state

The real-time generator is `H = dΓ(h)`; only the Boltzmann weights use
`H − μN`. The bounded commutator response for source `−F B`
(Panhans and Ortmann, arXiv:2104.08608, Eqs. (1)–(3)) and a separate
one-body contact reduce to the usual one-particle Lehmann table with
Fermi–Dirac occupation differences. The mode occupations do not form a
normalized one-particle probability distribution.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.LinearResponse
open _root_.SecondQuantization.Fermionic.AlgebraicFock
  (finiteSecondQuantization finiteSecondQuantization_lie finiteSecondQuantization_ofAlgebraic)
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

local notation "OneBody" => EuclideanSpace ℂ Mode
local notation "Fock" => Common.FiniteHilbertFock (Occupation Mode)
local notation "basis" => (Common.finiteHilbertOrthonormalBasis (Config := Mode))

/-- The finite grand-canonical state on all occupation sectors, with Gibbs
energy `E − μN` (Dereziński, arXiv:math-ph/0511030, Eq. (96), with `γ = exp(−β(h − μI))`). -/
noncomputable def finiteQuadraticGibbsState (ε : Mode → ℝ) (β μ : ℝ) :
    DensityOperator Fock :=
  eigenbasisGibbsDensityOperator Common.finiteHilbertBasis
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
    (eigenbasisGibbsSummable_of_finite _ _)

/-- The one-particle scalar table of a finite free-fermion Gibbs response.
The scalar evaluator only uses differences of occupation numbers. -/
noncomputable def finiteQuadraticGibbsLehmannTable
    (ε : Mode → ℝ) (β μ : ℝ) (A B : OneBody →L[ℂ] OneBody) : FiniteLehmannTable Mode where
  energy := ε
  probability := Common.thermalOccupation .fermion (fun i => ε i - μ) β
  matrixA := fun i j => inner ℂ (basis i) (A (basis j))
  matrixB := fun i j => inner ℂ (basis i) (B (basis j))

private theorem finiteQuadraticGibbsState_mean
    (ε : Mode → ℝ) (β μ : ℝ) (A : OneBody →L[ℂ] OneBody) :
    (finiteQuadraticGibbsState ε β μ).toNormalizedFunctional (finiteSecondQuantization A) =
      ∑ i, inner ℂ (basis i) (A (basis i)) *
        (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ) := by
  change (finiteQuadraticGibbsState ε β μ).expectation (finiteSecondQuantization A) = _
  rw [finiteQuadraticGibbsState,
    finiteGrandCanonicalGibbsDensityOperator_expectation_finiteSecondQuantization]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  change ((Common.finiteHilbertOperatorAlgEquiv.symm A) (Finsupp.single i 1)) i =
    inner ℂ (EuclideanSpace.single i 1) (A (Common.finiteHilbertBasisState i))
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  simpa only [AlgEquiv.apply_symm_apply, Common.matrixCoeff, Common.basisState] using
    (Common.finiteHilbertOperator_basis_apply (Common.finiteHilbertOperatorAlgEquiv.symm A) i i).symm

/-- The full-Fock grand-canonical state is stationary under the unshifted
quadratic Hamiltonian in the same energy mode basis. -/
theorem isStationary_finiteQuadraticGibbsState
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (β μ : ℝ) :
    IsStationary (freePropagatorGroup many) (finiteQuadraticGibbsState ε β μ).toNormalizedFunctional := by
  apply isStationary_toNormalizedFunctional_of_commute_hamiltonian
  let E := Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ
  let bF : HilbertBasis (Occupation Mode) ℂ Fock := Common.finiteHilbertBasis
  have hdiag : many.hamiltonian.1 =
      Common.finiteHilbertOperatorAlgEquiv (freeHamiltonian ε) := by
    have hop : finiteSecondQuantization one.hamiltonian.1 =
        AlgebraicFock.finiteHilbertOperatorAlgEquiv Finsupp.basisSingleOne
          (AlgebraicFock.dGamma _ (Common.finiteHilbertOperatorAlgEquiv.symm one.hamiltonian.1)) := by
      simpa only [AlgEquiv.apply_symm_apply] using
        finiteSecondQuantization_ofAlgebraic (Common.finiteHilbertOperatorAlgEquiv.symm one.hamiltonian.1)
    rw [hH, hop]
    change Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate Finsupp.basisSingleOne (AlgebraicFock.dGamma _
        (Common.finiteHilbertOperatorAlgEquiv.symm one.hamiltonian.1))) =
      Common.finiteHilbertOperatorAlgEquiv (freeHamiltonian ε)
    congr 1
    rw [AlgebraicFock.occupationConjugate_dGamma_eq_diagonalOperator
      Finsupp.basisSingleOne _ (fun i => (ε i : ℂ))]
    · simp only [freeHamiltonian, fermionEnergy_eq_sum, Complex.ofReal_sum]
    · intro i
      apply (Common.finiteHilbertFockEquiv (Config := Mode)).injective
      have h := Common.finiteHilbertOperator_basisState
        (Common.finiteHilbertOperatorAlgEquiv.symm one.hamiltonian.1) i
      rw [AlgEquiv.apply_symm_apply] at h
      change Common.finiteHilbertFockEquiv
          ((Common.finiteHilbertOperatorAlgEquiv.symm one.hamiltonian.1)
            (Common.basisState i)) = Common.finiteHilbertFockEquiv ((ε i : ℂ) • Common.basisState i)
      rw [← h, map_smul, Common.finiteHilbertFockEquiv_basisState]
      exact heigen i
  have hamiltonian (n : Occupation Mode) :
      many.hamiltonian.1 (bF n) = (fermionEnergy ε n : ℂ) • bF n := by
    simp only [hdiag, bF, Common.finiteHilbertBasis_apply, Common.finiteHilbertOperator_basisState,
      freeHamiltonian_basisState, map_smul, Common.finiteHilbertFockEquiv_basisState]
  have state (n : Occupation Mode) :
      (finiteQuadraticGibbsState ε β μ).op (bF n) =
        (eigenbasisGibbsProbability E β n : ℂ) • bF n :=
    eigenbasisGibbsDensityOperator_apply_basis bF E β _ n
  change many.hamiltonian.1 * (finiteQuadraticGibbsState ε β μ).op =
    (finiteQuadraticGibbsState ε β μ).op * many.hamiltonian.1
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr bF.dense_span)
  rintro _ ⟨n, rfl⟩
  simp only [mul_apply_eq_comp, state, map_smul, hamiltonian, smul_smul, mul_comm]

/-- The Fock Gibbs commutator at source time zero has exactly the
one-particle Lehmann weights and phases. The order is measured `A`,
source `B`, so the weight is `(i/ℏ)(fᵢ−fⱼ) Aᵢⱼ Bⱼᵢ`. -/
theorem commutatorSusceptibility_finiteQuadraticGibbs_eq_lehmann
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (β μ : ℝ) (A B : OneBody →L[ℂ] OneBody) (t : ℝ) :
    commutatorSusceptibility (freePropagatorGroup many) many.hbar
      (finiteQuadraticGibbsState ε β μ).toNormalizedFunctional
      (finiteSecondQuantization A) (finiteSecondQuantization B) t 0 =
      ∑ p : Mode × Mode, (finiteLehmannTableTransitionData one.hbar
        (finiteQuadraticGibbsLehmannTable ε β μ A B) p).timeTerm t := by
  let C := heisenbergEvolution (freePropagatorGroup one) t A
  let c (X : OneBody →L[ℂ] OneBody) (i j : Mode) := inner ℂ (basis i) (X (basis j))
  let f (i : Mode) := (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ)
  have hmul (X Y : OneBody →L[ℂ] OneBody) (i : Mode) :
      c (X * Y) i i = ∑ j, c X i j * c Y j i := by
    have h := OrthonormalBasis.sum_inner_mul_inner basis (X.adjoint (basis i)) (Y (basis i))
    simpa only [c, ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp] using h.symm
  have hphase (i j : Mode) :
      c C i j = Complex.exp (Complex.I * ((((ε i - ε j) * t) / one.hbar : ℝ) : ℂ)) * c A i j :=
    inner_heisenbergEvolution_of_eigenvectors one (basis j) (basis i) (ε j) (ε i)
      (heigen j) (heigen i) A t
  rw [commutatorSusceptibility, heisenbergEvolution_zero, hhbar,
    ← finiteSecondQuantization_heisenbergEvolution one many hH hhbar A t,
    ← finiteSecondQuantization_lie (b := basis)]
  change (Complex.I / (one.hbar : ℂ)) *
    (finiteQuadraticGibbsState ε β μ).toNormalizedFunctional (finiteSecondQuantization ⁅C, B⁆) = _
  rw [finiteQuadraticGibbsState_mean, LieRing.of_associative_ring_bracket]
  change (Complex.I / (one.hbar : ℂ)) * (∑ i, c (C * B - B * C) i i * f i) = _
  have hsub (i : Mode) : c (C * B - B * C) i i = c (C * B) i i - c (B * C) i i := by
    simp only [c, sub_apply, inner_sub_right]
  simp only [hsub, hmul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => c B i j * c C j i * f i)]
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [hphase, finiteLehmannTableTransitionData, finiteQuadraticGibbsLehmannTable,
    LehmannTransitionData.timeTerm, orderedLehmannTransitionData_weight,
    orderedLehmannTransitionData_energyGap, orderedLehmannTransitionWeight,
    orderedLehmannEnergyGap, Complex.ofReal_sub, c, f]
  ring

/-- At fixed positive switching rate the full-Fock response channel, including
its explicit one-body observable variation, reduces to the ordinary finite
Lehmann response plus the Fermi-weighted contact. `V` is supplied, not inferred
from the two current vertices. -/
theorem infiniteTimeAdiabaticResponse_finiteQuadraticGibbs_eq_finiteLehmannTable
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (β μ : ℝ) (A B V : OneBody →L[ℂ] OneBody) (ω η : ℝ) (hη : 0 < η) :
    (⟨finiteSecondQuantization A, finiteSecondQuantization B, finiteSecondQuantization V⟩
        : ResponseChannel Fock).infiniteTimeAdiabaticResponse (freePropagatorGroup many)
      many.hbar (finiteQuadraticGibbsState ε β μ).toNormalizedFunctional ω η =
    finiteLehmannTableResponse one.hbar ω η (finiteQuadraticGibbsLehmannTable ε β μ A B) +
      ∑ i, inner ℂ (basis i) (V (basis i)) *
        (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ) := by
  unfold ResponseChannel.infiniteTimeAdiabaticResponse
  dsimp only
  rw [finiteQuadraticGibbsState_mean]
  refine congrArg (· + _) ?_
  let T := finiteLehmannTableTransitionData one.hbar (finiteQuadraticGibbsLehmannTable ε β μ A B)
  simp only [infiniteTimeAdiabaticTransform,
    commutatorSusceptibility_finiteQuadraticGibbs_eq_lehmann one many hH hhbar ε heigen,
    finiteLehmannTableResponse, Finset.mul_sum]
  change (∫ t : ℝ in Set.Ioi 0, ∑ p : Mode × Mode, (T p).adiabaticTimeTerm ω η t) =
    ∑ p : Mode × Mode, (T p).frequencyTerm ω η
  simpa only [tsum_fintype] using
    LehmannTransitionData.integral_tsum_adiabaticTimeTerm_Ioi_zero T ω η hη
      Summable.of_finite

/-- The finite electrical normalization can be applied to the same reduced
one-particle table and explicit contact, for a supplied vector-potential
response channel. No static subtraction or current/contact identification
is imposed. -/
theorem infiniteTimeAdiabaticResponse_finiteQuadraticGibbs_conductivity_eq_finiteTable
    (volume : QuantumTheory.Transport.PositiveVolume)
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (β μ : ℝ) (A B V : OneBody →L[ℂ] OneBody) (ω η : ℝ) (hη : 0 < η) :
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η
      ((⟨finiteSecondQuantization A, finiteSecondQuantization B, finiteSecondQuantization V⟩
          : ResponseChannel Fock).infiniteTimeAdiabaticResponse (freePropagatorGroup many)
        many.hbar (finiteQuadraticGibbsState ε β μ).toNormalizedFunctional ω η) =
    QuantumTheory.Transport.finiteConductivityTableValue volume one.hbar ω η
      ⟨finiteQuadraticGibbsLehmannTable ε β μ A B, ∑ i, inner ℂ (basis i) (V (basis i)) *
        (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ)⟩ := by
  rw [QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential,
    infiniteTimeAdiabaticResponse_finiteQuadraticGibbs_eq_finiteLehmannTable
      one many hH hhbar ε heigen β μ A B V ω η hη]
  rfl

end
end SecondQuantization.Fermionic.Transport
