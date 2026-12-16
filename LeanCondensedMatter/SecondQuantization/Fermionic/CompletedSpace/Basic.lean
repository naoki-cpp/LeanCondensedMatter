import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Occupation
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.CoordinateProjection

set_option linter.style.header false

/-!
# Completed fermionic Fock space

The completed fermionic occupation representation is
`ℓ²(Fermionic.Occupation Mode, ℂ)`, obtained by specializing the generic completed Fock
construction to fermionic occupation configurations.

The common basis and dense inclusion are indexed by `Occupation Mode`.
The single-mode number operator and finite-mode projections use fermionic membership.
Finite-mode truncation converges as a net indexed by inclusion of finite mode sets.
-/

namespace SecondQuantization
namespace Fermionic

open scoped ENNReal

noncomputable section

/-- The completed fermionic Fock space: the generic completed Fock space on fermionic occupations. -/
abbrev CompletedFockSpace (Mode : Type*) :=
  Common.CompletedFock (Occupation Mode)

variable {Mode : Type*}

/-! ## Finite-mode projections -/

section ModeTruncation

open Filter Topology

/-- Classical decidable equality used internally by finite-mode truncation. -/
local instance completedModeTruncationDecidableEq : DecidableEq Mode := Classical.decEq Mode

/-- Finite-mode truncation as a bounded projection of norm at most one. -/
noncomputable def completedModeTruncation (S : Finset Mode) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  Common.completedCoordinateProjection (fun n : Occupation Mode => n ⊆ S)

@[simp]
theorem completedModeTruncation_apply (S : Finset Mode)
    (ψ : CompletedFockSpace Mode) (n : Occupation Mode) :
    completedModeTruncation S ψ n = if n ⊆ S then ψ n else 0 := by
  simpa [completedModeTruncation] using
    (Common.completedCoordinateProjection_apply
      (Config := Occupation Mode) (fun m : Occupation Mode => m ⊆ S) ψ n)

/-- Finite-mode truncations converge strongly to the identity as the finite mode set increases.
This is a net convergence theorem over `Finset Mode`, not a sequential statement. -/
theorem tendsto_completedModeTruncation (ψ : CompletedFockSpace Mode) :
    Tendsto (fun S : Finset Mode => completedModeTruncation S ψ) atTop (𝓝 ψ) := by
  change Tendsto (fun S : Finset Mode =>
    Common.completedCoordinateProjection (fun n : Occupation Mode => n ⊆ S) ψ)
      atTop (𝓝 ψ)
  exact Common.tendsto_completedCoordinateProjection_of_eventually atTop
    (fun S (n : Occupation Mode) => n ⊆ S)
    (fun n => eventually_ge_atTop n) ψ

end ModeTruncation

variable [DecidableEq Mode]

/-- The completed single-mode number operator. It is the orthogonal coordinate projection onto
occupation configurations containing `i`, hence has operator norm at most one. -/
noncomputable def completedNumberOperator (i : Mode) :
    CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode :=
  Common.completedCoordinateProjection (fun n : Occupation Mode => i ∈ n)

@[simp]
theorem completedNumberOperator_apply (i : Mode) (ψ : CompletedFockSpace Mode)
    (n : Occupation Mode) :
    completedNumberOperator i ψ n = if i ∈ n then ψ n else 0 := by
  simpa [completedNumberOperator] using
    (Common.completedCoordinateProjection_apply
      (Config := Occupation Mode) (fun m : Occupation Mode => i ∈ m) ψ n)

/-- The completed number operator acts diagonally on occupation-basis states. -/
@[simp]
theorem completedNumberOperator_basisState (i : Mode) (n : Occupation Mode) :
    completedNumberOperator i (Common.completedBasisState n) =
      if i ∈ n then Common.completedBasisState n else 0 := by
  simpa [completedNumberOperator] using
    (Common.completedCoordinateProjection_basisState
      (Config := Occupation Mode) (fun m : Occupation Mode => i ∈ m) n)

end
end Fermionic
end SecondQuantization
