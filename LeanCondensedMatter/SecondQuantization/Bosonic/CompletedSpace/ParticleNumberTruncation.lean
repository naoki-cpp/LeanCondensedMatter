import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.CoordinateProjection

set_option linter.style.header false

/-!
# Bosonic completed-Fock particle-number truncation

The projection onto the subspace with total occupation at most `N` is contractive and
converges strongly to the identity as `N → ∞`. This is a particle-number cutoff,
not a finite-mode cutoff: if the mode type is infinite, the retained subspace
need not have finite dimension. With even one mode the convergence is not in operator norm.
-/

namespace SecondQuantization
namespace Bosonic

open Filter Topology

noncomputable section

variable {Mode : Type*}

/-- Bounded coordinate projection onto bosonic configurations of particle number at most `N`. -/
noncomputable def completedParticleNumberTruncation (N : ℕ) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  Common.completedCoordinateProjection (fun n : Occupation Mode => particleNumber n ≤ N)

@[simp]
theorem completedParticleNumberTruncation_apply (N : ℕ)
    (ψ : CompletedFockSpace Mode) (n : Occupation Mode) :
    completedParticleNumberTruncation N ψ n =
      if particleNumber n ≤ N then ψ n else 0 := by
  classical
  simpa only [completedParticleNumberTruncation] using
    (Common.completedCoordinateProjection_apply
      (fun m : Occupation Mode => particleNumber m ≤ N) ψ n)

/-- Particle-number cutoffs converge strongly on completed bosonic Fock space, for arbitrary
mode types and without an assumption that the cutoff is finite rank. -/
theorem tendsto_completedParticleNumberTruncation (ψ : CompletedFockSpace Mode) :
    Tendsto (fun N : ℕ => completedParticleNumberTruncation N ψ) atTop (𝓝 ψ) := by
  change Tendsto (fun N : ℕ =>
    Common.completedCoordinateProjection
      (fun n : Occupation Mode => particleNumber n ≤ N) ψ) atTop (𝓝 ψ)
  exact Common.tendsto_completedCoordinateProjection_of_eventually atTop
    (fun N (n : Occupation Mode) => particleNumber n ≤ N)
    (fun n => eventually_ge_atTop (particleNumber n)) ψ

/-- The discarded tail has unit operator norm at every cutoff if a mode exists.
A unit vector in sector `N + 1` witnesses the failure of uniform convergence;
see the sector decomposition of the number operator in Lewin–Nam–Rougerie,
arXiv:1410.0335, (2.5). -/
theorem norm_one_sub_completedParticleNumberTruncation [Nonempty Mode] (N : ℕ) :
    ‖1 - completedParticleNumberTruncation (Mode := Mode) N‖ = 1 := by
  classical
  have htail : 1 - completedParticleNumberTruncation (Mode := Mode) N =
      Common.completedCoordinateProjection (fun n : Occupation Mode => N < particleNumber n) := by
    refine ContinuousLinearMap.ext fun ψ => lp.ext (funext fun n => ?_)
    by_cases hn : particleNumber n ≤ N
    · simp [hn, not_lt_of_ge hn]
    · simp [hn, lt_of_not_ge hn]
  rw [htail]
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
      simpa using Common.norm_completedCoordinateProjection_le
        (fun n : Occupation Mode => N < particleNumber n) ψ
  · obtain ⟨n, hn⟩ := Classical.choice
      (inferInstance : Nonempty (Common.ParticleNumberSector Mode (Occupation Mode) (N + 1)))
    have hN : N < particleNumber n := Nat.lt_of_succ_le (le_of_eq hn.symm)
    have hu := Common.completedHilbertBasis.orthonormal.1 n
    rw [Common.completedHilbertBasis_apply] at hu
    simpa [hN, hu] using
      (Common.completedCoordinateProjection (fun m : Occupation Mode => N < particleNumber m)).le_opNorm
        (Common.completedBasisState n)

end
end Bosonic
end SecondQuantization
