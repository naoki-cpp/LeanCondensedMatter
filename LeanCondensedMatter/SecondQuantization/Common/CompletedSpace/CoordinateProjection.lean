import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Diagonal
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Finsupp.Defs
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

/-- The discarded coordinates form the projection for the complementary predicate. -/
theorem one_sub_completedCoordinateProjection (P : Config → Prop) :
    1 - completedCoordinateProjection P = completedCoordinateProjection (fun c => ¬ P c) := by
  refine completedHilbertBasis.ext_continuousLinearMap fun c => ?_
  simp only [completedHilbertBasis_apply]
  by_cases h : P c <;> simp [h]

open scoped Classical in
/-- A coordinate projection has operator norm one exactly when it retains a configuration.
An empty mask gives the zero operator, including on the empty configuration space. -/
theorem norm_completedCoordinateProjection (P : Config → Prop) :
    ‖completedCoordinateProjection P‖ = if ∃ c, P c then 1 else 0 := by
  classical
  split
  next h =>
    obtain ⟨c, hc⟩ := h
    apply le_antisymm
    · exact norm_completedBoundedDiagonalOperator_le (fun i => if P i then 1 else 0)
        zero_le_one (fun i => by by_cases hi : P i <;> simp [hi])
    · simpa [hc] using (completedCoordinateProjection P).le_opNorm (completedBasisState c)
  next h =>
    rw [norm_eq_zero]
    exact completedHilbertBasis.ext_continuousLinearMap fun c => by simp [not_exists.mp h c]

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
  obtain ⟨x, hx⟩ := algebraicToCompleted_denseRange.exists_dist_lt ψ hε
  filter_upwards [(Finset.eventually_all x.support).2 (fun c _ => hP c)] with i hi
  rw [dist_eq_norm] at hx ⊢
  refine lt_of_le_of_lt (lp.norm_mono (by norm_num) ?_) hx
  intro c
  change ‖completedCoordinateProjection (P i) ψ c - ψ c‖ ≤ ‖ψ c - x c‖
  by_cases hc : P i c
  · simp [hc]
  · have hz : x c = 0 := Finsupp.notMem_support_iff.mp (mt (hi c) hc)
    simp [hc, hz]

end
end Common
end SecondQuantization
