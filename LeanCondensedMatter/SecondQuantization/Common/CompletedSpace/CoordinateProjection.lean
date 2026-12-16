import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Diagonal
import Mathlib.Order.Filter.Finite

set_option linter.style.header false

/-!
# Coordinate projections on completed Fock space

A predicate on configurations determines a contractive coordinate projection on the generic
completed Fock space: retain the amplitude of a configuration exactly when the predicate holds.

This is the indicator-weight specialization of bounded diagonal multiplication. Statistics-specific
layers keep only the predicates and their physical or combinatorial semantics.
-/

namespace SecondQuantization
namespace Common

open Filter Topology

noncomputable section

variable {Config : Type*}

/-- The bounded coordinate projection associated with a predicate on configurations. Its operator
norm is at most one. -/
noncomputable def completedCoordinateProjection (P : Config → Prop) :
    CompletedFock Config →L[ℂ] CompletedFock Config := by
  classical
  exact completedBoundedDiagonalOperator (fun c => if P c then 1 else 0) zero_le_one fun c => by
    by_cases h : P c <;> simp [h]

open scoped Classical in
@[simp]
theorem completedCoordinateProjection_apply (P : Config → Prop)
    (ψ : CompletedFock Config) (c : Config) :
    completedCoordinateProjection P ψ c = if P c then ψ c else 0 := by
  classical
  rw [completedCoordinateProjection, completedBoundedDiagonalOperator_apply]
  by_cases h : P c <;> simp [h]

/-- Coordinate projections are contractive. -/
theorem norm_completedCoordinateProjection_le (P : Config → Prop) (ψ : CompletedFock Config) :
    ‖completedCoordinateProjection P ψ‖ ≤ ‖ψ‖ := by
  classical
  simpa only [completedCoordinateProjection, one_mul] using
    norm_completedBoundedDiagonalOperator_apply_le
      (w := fun c : Config => if P c then 1 else 0) zero_le_one
      (fun c => by by_cases h : P c <;> simp [h]) ψ

/-- Coordinate projections are nonexpansive. -/
theorem dist_completedCoordinateProjection_le (P : Config → Prop)
    (ψ φ : CompletedFock Config) :
    dist (completedCoordinateProjection P ψ) (completedCoordinateProjection P φ) ≤ dist ψ φ := by
  simpa [dist_eq_norm, map_sub] using norm_completedCoordinateProjection_le P (ψ - φ)

open scoped Classical in
/-- A canonical basis state survives a coordinate projection exactly when its configuration
satisfies the predicate. -/
@[simp]
theorem completedCoordinateProjection_basisState (P : Config → Prop)
    (c : Config) :
    completedCoordinateProjection P (completedBasisState c) =
      if P c then completedBasisState c else 0 := by
  classical
  by_cases hc : P c <;> simp [completedCoordinateProjection, hc]

/-- A coordinate projection fixes an algebraic vector whenever its mask retains every
configuration in that vector's finite support. -/
theorem completedCoordinateProjection_algebraicToCompleted_of_support
    (P : Config → Prop) (x : AlgebraicFock Config)
    (hP : ∀ c ∈ x.support, P c) :
    completedCoordinateProjection P (algebraicToCompleted x) = algebraicToCompleted x := by
  classical
  ext c
  rw [completedCoordinateProjection_apply]
  by_cases hc : x c = 0
  · simp [algebraicToCompleted_apply, hc]
  · have hpc : P c := hP c (Finsupp.mem_support_iff.mpr hc)
    simp [algebraicToCompleted_apply, hpc]

/-- Coordinate projections converge strongly to the identity along any filter of masks
eventually retaining each fixed configuration. The configuration type and filter index
need not be countable; no finite-rank assumption is made. -/
theorem tendsto_completedCoordinateProjection_of_eventually
    {ι : Type*} (l : Filter ι) (P : ι → Config → Prop)
    (hP : ∀ c : Config, ∀ᶠ i in l, P i c) (ψ : CompletedFock Config) :
    Tendsto (fun i => completedCoordinateProjection (P i) ψ) l (𝓝 ψ) := by
  classical
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨x, hx⟩ := algebraicToCompleted_denseRange.exists_dist_lt ψ (half_pos hε)
  filter_upwards [(Finset.eventually_all x.support).2 (fun c _ => hP c)] with i hi
  have hcontract := dist_completedCoordinateProjection_le (P i) ψ (algebraicToCompleted x)
  rw [completedCoordinateProjection_algebraicToCompleted_of_support (P i) x hi] at hcontract
  refine (dist_triangle _ (algebraicToCompleted x) _).trans_lt ?_
  rw [dist_comm (algebraicToCompleted x) ψ]
  exact (add_lt_add (hcontract.trans_lt hx) hx).trans_eq (add_halves ε)

end
end Common
end SecondQuantization
