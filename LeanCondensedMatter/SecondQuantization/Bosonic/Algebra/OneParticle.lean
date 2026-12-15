import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.FiniteModes
import Mathlib.LinearAlgebra.Finsupp.Supported

set_option linter.style.header false

/-!
# The one-particle embedding into algebraic bosonic Fock space

A finite one-particle amplitude is sent to the same linear combination of occupation
states with one boson. The map is injective and intertwines every one-particle
endomorphism with its number-conserving second quantization. No completed-space
inner product or isometry is asserted.
-/

namespace SecondQuantization.Bosonic

open scoped BigOperators
noncomputable section
variable {Mode : Type*} [Fintype Mode]

/-- File-local classical decidable equality matching finite-mode second quantization. -/
local instance instDecidableEqOneParticle : DecidableEq Mode := Classical.decEq Mode

/-- Embed one particle by applying the creation field to the vacuum. -/
def oneParticleEmbedding : EuclideanSpace ℂ Mode →ₗ[ℂ] FockSpace Mode :=
  createVector.flip (basisState vacuum)

/-- The one-particle embedding sends a site basis vector to its one-boson occupation state. -/
@[simp]
theorem oneParticleEmbedding_single (i : Mode) :
    oneParticleEmbedding (EuclideanSpace.single i 1) = basisState (singleOccupation i) := by
  rw [oneParticleEmbedding, LinearMap.flip_apply, createVector_single, create_fockVacuum]

/-- The embedded vector is obtained by creating that one-particle amplitude from the vacuum. -/
theorem createVector_fockVacuum (v : EuclideanSpace ℂ Mode) :
    createVector v (basisState (vacuum : Occupation Mode)) = oneParticleEmbedding v := rfl

/-- Annihilation recovers the corresponding one-particle amplitude as a vacuum coefficient. -/
@[simp]
theorem annihilate_oneParticleEmbedding (i : Mode) (v : EuclideanSpace ℂ Mode) :
    annihilate i (oneParticleEmbedding v) = v i • (basisState (vacuum : Occupation Mode)) := by
  simpa [ScalarExchange.qCommutator_apply, createVector_fockVacuum,
    EuclideanSpace.inner_single_left] using
    LinearMap.congr_fun (comm_annihilateVector_createVector (EuclideanSpace.single i 1) v)
      (basisState (vacuum : Occupation Mode))

/-- Distinct one-particle amplitudes define distinct algebraic one-boson states. -/
theorem oneParticleEmbedding_injective :
    Function.Injective (oneParticleEmbedding (Mode := Mode)) := by
  intro v w h
  ext i
  have hi := congrArg (fun ψ : FockSpace Mode => annihilate i ψ vacuum) h
  simpa [basisState] using hi

/-- The embedding is supported entirely on occupation configurations of total particle number one. -/
theorem oneParticleEmbedding_mem_supported (v : EuclideanSpace ℂ Mode) :
    oneParticleEmbedding v ∈
      Finsupp.supported ℂ ℂ {n : Occupation Mode | particleNumber n = 1} := by
  change (∑ i, v i • create i) (basisState vacuum) ∈ _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, create_fockVacuum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Finsupp.single_mem_supported ℂ 1 (particleNumber_singleOccupation i))

/-- Second quantization restricts to the original operator on embedded one-boson states. -/
theorem dGamma_comp_oneParticleEmbedding
    (T : Module.End ℂ (EuclideanSpace ℂ Mode)) :
    (dGamma T).comp oneParticleEmbedding = oneParticleEmbedding.comp T := by
  have hΩ : dGamma T (basisState vacuum) = 0 := by
    rw [dGamma_eq_sum_of_basis (EuclideanSpace.basisFun Mode ℂ)]
    simp [LinearMap.sum_apply, Module.End.mul_eq_comp, EuclideanSpace.basisFun_apply]
  apply LinearMap.ext
  intro v
  simpa only [LinearMap.comp_apply, ScalarExchange.qCommutator_apply, hΩ, map_zero, smul_zero, sub_zero,
    createVector_fockVacuum] using
    LinearMap.congr_fun (comm_dGamma_createVector T v) (basisState vacuum)

end
end SecondQuantization.Bosonic
