import LeanCondensedMatter.QuantumTheory.POVM.PVM
import LeanCondensedMatter.QuantumTheory.POVM.ScalarSpectral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Finite-dimensional sharp measurements

A self-adjoint operator admits a rank-one PVM in an orthonormal eigenbasis. Repeated
eigenvalues are allowed: outcomes are basis labels and the measured real value is the
corresponding eigenvalue. This is a refinement of the spectral measurement, not a
claim of uniqueness of the labeled PVM.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]

namespace PVM

/-- The sharp measurement in an orthonormal basis, on the general measurable space. -/
noncomputable def ofOrthonormalBasis (b : OrthonormalBasis M ℂ H) : PVM H M := by
  classical
  let F : M → H →L[ℂ] H := fun m => InnerProductSpace.rankOne ℂ (b m) (b m)
  have hF : ∀ m, (F m).IsPositive :=
    fun m => InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (b m)
  have hnorm : ∀ x : H, HasSum (fun m => F m x) x := by
    intro x
    simpa only [F, InnerProductSpace.rankOne_apply, HilbertBasis.repr_apply_apply,
      OrthonormalBasis.coe_toHilbertBasis] using b.toHilbertBasis.hasSum_repr x
  refine { POVM.ofEffects F hF hnorm with effect_inter := ?_ }
  intro s t _ _
  have hsum (u : Set M) : (POVM.ofEffects F hF hnorm).effect u =
      ∑ m ∈ Finset.univ.filter (fun m => m ∈ u), F m := by
    ext x
    rw [POVM.ofEffects_effect_apply, tsum_subtype, tsum_fintype]
    simp [Finset.sum_filter, Set.indicator_apply]
  rw [hsum, hsum, hsum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m ∈ s
  · simp only [hm, if_true, Set.mem_inter_iff, true_and]
    by_cases ht : m ∈ t
    · rw [if_pos ht, Finset.sum_eq_single m]
      · exact InnerProductSpace.isIdempotentElem_rankOne_self (𝕜 := ℂ) (b.orthonormal.1 m)
      · intro n _ hnm
        change F m * F n = 0
        rw [F, ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
          b.inner_eq_zero (Ne.symm hnm), zero_smul]
      · simp [ht]
    · rw [if_neg ht]
      apply Finset.sum_eq_zero
      intro n hn
      have hmn : m ≠ n := fun h => ht (h ▸ (Finset.mem_filter.mp hn).2)
      rw [F, ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
        b.inner_eq_zero hmn, zero_smul]
  · simp [hm, Set.mem_inter_iff]

/-- An eigenbasis measurement with its eigenvalues reconstructs the operator. -/
theorem firstMoment_ofOrthonormalBasis_eq (b : OrthonormalBasis M ℂ H)
    (f : M → ℝ) (A : Observable H)
    (hA : ∀ m, A.1 (b m) = (f m : ℂ) • b m) :
    (ofOrthonormalBasis b).toPOVM.firstMoment f = A.1 := by
  classical
  ext x
  simp only [POVM.firstMoment, ofOrthonormalBasis, PVM.toPOVM_mk, POVM.ofEffects_E]
  change (∑ m, (f m : ℂ) • InnerProductSpace.rankOne ℂ (b m) (b m)) x = A.1 x
  calc
    _ = ∑ m, (f m : ℂ) • (inner ℂ (b m) x • b m) := by
      simp [InnerProductSpace.rankOne_apply]
    _ = ∑ m, inner ℂ (b m) x • A.1 (b m) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [hA, smul_smul, smul_smul, mul_comm]
    _ = A.1 x := by
      simpa only [map_sum, map_smul] using
        congrArg (fun y : H => A.1 y) (b.sum_repr' x)

end PVM

namespace Observable

variable [FiniteDimensional ℂ H]

/-- A finite sharp measurement refining the spectral measurement of a self-adjoint operator. -/
noncomputable def spectralPVM (A : Observable H) : PVM H (Fin (Module.finrank ℂ H)) :=
  PVM.ofOrthonormalBasis (A.2.isSymmetric.eigenvectorBasis rfl)

/-- The real measurement value attached to a spectral outcome. -/
noncomputable def spectralValue (A : Observable H) : Fin (Module.finrank ℂ H) → ℝ :=
  A.2.isSymmetric.eigenvalues rfl

/-- The spectral measurement recovers the original self-adjoint operator. -/
theorem spectralPVM_firstMoment (A : Observable H) :
    A.spectralPVM.toPOVM.firstMoment A.spectralValue = A.1 :=
  PVM.firstMoment_ofOrthonormalBasis_eq _ _ A
    (fun m => A.2.isSymmetric.apply_eigenvectorBasis rfl m)

/-- The finite eigenbasis measurement gives the same mean as the general scalar spectral measure. -/
theorem measurementExpectation_eq_discrete (A : Observable H) (ρ : DensityOperator H) :
    A.measurementExpectation ρ =
      A.spectralPVM.toPOVM.measurementExpectation ρ A.spectralValue := by
  rw [A.measurementExpectation_eq_observableExpectation]
  apply Complex.ofReal_injective
  rw [← ρ.expectation_observable A,
    ← POVM.expectation_firstMoment, spectralPVM_firstMoment]

end Observable

end QuantumTheory
