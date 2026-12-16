import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaws
import LeanCondensedMatter.QuantumTheory.Dynamics.Eigenstate
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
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
# Quadratic Fock response with diagonal one-particle density

For `H = dΓ(h)`, the commutator of two one-body observables is again one-body.
Only its one-particle mean is needed, not Wick factorization or stationarity
of the full state. Compare Panhans and Ortmann (arXiv:2104.08608, Eqs. (1)–(3))
for the source `−F B`. The grand-canonical specialization uses `H − μN`
only for the weights.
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

/-- Spectral weights are mean occupations, not normalized one-particle probabilities. -/
def oneBodyLehmannTable (ε n : Mode → ℝ) (A B : OneBody →L[ℂ] OneBody) :
    FiniteLehmannTable Mode where
  energy := ε
  probability := n
  matrixA := fun i j => inner ℂ (basis i) (A (basis j))
  matrixB := fun i j => inner ℂ (basis i) (B (basis j))

/-- The full-Fock grand-canonical state is stationary under the unshifted
quadratic Hamiltonian in the same energy mode basis. -/
theorem isStationary_finiteGrandCanonicalGibbsDensityOperator
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (β μ : ℝ) :
    IsStationary (freePropagatorGroup many) (finiteGrandCanonicalGibbsDensityOperator ε β μ).toNormalizedFunctional := by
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
      (finiteGrandCanonicalGibbsDensityOperator ε β μ).op (bF n) =
        (eigenbasisGibbsProbability E β n : ℂ) • bF n :=
    eigenbasisGibbsDensityOperator_apply_basis bF E β _ n
  change many.hamiltonian.1 * (finiteGrandCanonicalGibbsDensityOperator ε β μ).op =
    (finiteGrandCanonicalGibbsDensityOperator ε β μ).op * many.hamiltonian.1
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr bF.dense_span)
  rintro _ ⟨n, rfl⟩
  simp only [mul_apply_eq_comp, state, map_smul, hamiltonian, smul_smul, mul_comm]

/-- In the energy basis of a diagonal one-particle density, the two-time
commutator depends only on the lag. Its ordered weight is
`(i/ℏ)(nᵢ−nⱼ) Aᵢⱼ Bⱼᵢ`, even for correlated mode occupations. -/
theorem commutatorSusceptibility_eq_lehmann_of_diagonal_oneBody
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (ρ : DensityOperator Fock) (n : Mode → ℝ)
    (hmean : ∀ X, ρ.expectation (finiteSecondQuantization X) =
      ∑ i, inner ℂ (basis i) (X (basis i)) * (n i : ℂ))
    (A B : OneBody →L[ℂ] OneBody) (t s : ℝ) :
    commutatorSusceptibility (freePropagatorGroup many) many.hbar
      ρ.toNormalizedFunctional (finiteSecondQuantization A) (finiteSecondQuantization B) t s =
      ∑ p : Mode × Mode, (finiteLehmannTableTransitionData one.hbar
        (oneBodyLehmannTable ε n A B) p).timeTerm (t - s) := by
  let C := heisenbergEvolution (freePropagatorGroup one) t A
  let D := heisenbergEvolution (freePropagatorGroup one) s B
  let c (X : OneBody →L[ℂ] OneBody) (i j : Mode) := inner ℂ (basis i) (X (basis j))
  let f (i : Mode) := (n i : ℂ)
  have hmul (X Y : OneBody →L[ℂ] OneBody) (i : Mode) :
      c (X * Y) i i = ∑ j, c X i j * c Y j i := by
    have h := OrthonormalBasis.sum_inner_mul_inner basis (X.adjoint (basis i)) (Y (basis i))
    simpa only [c, ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp] using h.symm
  rw [commutatorSusceptibility, hhbar,
    ← finiteSecondQuantization_heisenbergEvolution one many hH hhbar A t,
    ← finiteSecondQuantization_heisenbergEvolution one many hH hhbar B s,
    ← finiteSecondQuantization_lie (b := basis),
    DensityOperator.toNormalizedFunctional_apply, hmean, LieRing.of_associative_ring_bracket]
  change (Complex.I / (one.hbar : ℂ)) * (∑ i, c (C * D - D * C) i i * f i) = _
  have hsub (i : Mode) : c (C * D - D * C) i i = c (C * D) i i - c (D * C) i i := by
    simp only [c, sub_apply, inner_sub_right]
  simp only [hsub, hmul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => c D i j * c C j i * f i),
    ← Finset.sum_sub_distrib, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have lag : Complex.exp (Complex.I * ((((ε i - ε j) * (t - s)) / one.hbar : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((((ε i - ε j) * t) / one.hbar : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((((ε j - ε i) * s) / one.hbar : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [finiteLehmannTableTransitionData, oneBodyLehmannTable,
    LehmannTransitionData.timeTerm, orderedLehmannTransitionData_weight,
    orderedLehmannTransitionData_energyGap, orderedLehmannTransitionWeight,
    orderedLehmannEnergyGap, c, C, D, f, lag,
    inner_heisenbergEvolution_of_eigenvectors one (basis j) (basis i) (ε j) (ε i)
      (heigen j) (heigen i) A t,
    inner_heisenbergEvolution_of_eigenvectors one (basis i) (basis j) (ε i) (ε j)
      (heigen i) (heigen j) B s]
  push_cast
  ring

/-- At fixed positive switching rate the full-Fock response channel, including
its explicit one-body observable variation, reduces to the ordinary finite
Lehmann response plus the occupation-weighted contact. `V` is supplied, not inferred
from the two current vertices. -/
theorem infiniteTimeAdiabaticResponse_eq_finiteLehmannTable_of_diagonal_oneBody
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (ρ : DensityOperator Fock) (n : Mode → ℝ)
    (hmean : ∀ X, ρ.expectation (finiteSecondQuantization X) =
      ∑ i, inner ℂ (basis i) (X (basis i)) * (n i : ℂ))
    (A B V : OneBody →L[ℂ] OneBody) (ω η : ℝ) (hη : 0 < η) :
    (⟨finiteSecondQuantization A, finiteSecondQuantization B, finiteSecondQuantization V⟩
        : ResponseChannel Fock).infiniteTimeAdiabaticResponse (freePropagatorGroup many)
      many.hbar ρ.toNormalizedFunctional ω η =
    finiteLehmannTableResponse one.hbar ω η (oneBodyLehmannTable ε n A B) +
      ∑ i, inner ℂ (basis i) (V (basis i)) * (n i : ℂ) := by
  unfold ResponseChannel.infiniteTimeAdiabaticResponse
  dsimp only
  rw [DensityOperator.toNormalizedFunctional_apply, hmean]
  refine congrArg (· + _) ?_
  let T := finiteLehmannTableTransitionData one.hbar (oneBodyLehmannTable ε n A B)
  simp only [infiniteTimeAdiabaticTransform,
    commutatorSusceptibility_eq_lehmann_of_diagonal_oneBody one many hH hhbar ε heigen ρ n hmean,
    sub_zero,
    finiteLehmannTableResponse, Finset.mul_sum]
  change (∫ t : ℝ in Set.Ioi 0, ∑ p : Mode × Mode, (T p).adiabaticTimeTerm ω η t) =
    ∑ p : Mode × Mode, (T p).frequencyTerm ω η
  simpa only [tsum_fintype] using
    LehmannTransitionData.integral_tsum_adiabaticTimeTerm_Ioi_zero T ω η hη
      Summable.of_finite

/-- In the grand-canonical state the table and contact use Fermi occupations.
The vector-potential channel is supplied; no static subtraction is imposed. -/
theorem finiteVolumeConductivity_finiteGrandCanonicalGibbs_eq_finiteTable
    (volume : QuantumTheory.Transport.PositiveVolume)
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (β μ : ℝ) (A B V : OneBody →L[ℂ] OneBody) (ω η : ℝ) (hη : 0 < η) :
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η
      ((⟨finiteSecondQuantization A, finiteSecondQuantization B, finiteSecondQuantization V⟩
          : ResponseChannel Fock).infiniteTimeAdiabaticResponse (freePropagatorGroup many)
        many.hbar (finiteGrandCanonicalGibbsDensityOperator ε β μ).toNormalizedFunctional ω η) =
    QuantumTheory.Transport.finiteConductivityTableValue volume one.hbar ω η
      ⟨oneBodyLehmannTable ε (Common.thermalOccupation .fermion (fun j => ε j - μ) β) A B,
        ∑ i, inner ℂ (basis i) (V (basis i)) *
        (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ)⟩ := by
  rw [QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential,
    infiniteTimeAdiabaticResponse_eq_finiteLehmannTable_of_diagonal_oneBody
      one many hH hhbar ε heigen _ _
      (finiteGrandCanonicalGibbsDensityOperator_expectation_finiteSecondQuantization ε β μ) A B V ω η hη]
  rfl

end
end SecondQuantization.Fermionic.Transport
