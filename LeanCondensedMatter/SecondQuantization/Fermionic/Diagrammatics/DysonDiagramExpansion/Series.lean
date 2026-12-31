import LeanCondensedMatter.Math.RingTheory.PowerSeries.Normalization
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Amplitude
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

set_option linter.style.header false

/-!
# Fermionic Dyson series with external sources

This module fixes the external fermionic ladder labels and packages the integrated diagram amplitudes
into perturbative coefficients and formal power series. The vacuum-free series only removes pure
vacuum connected components; distinct externally supported components remain allowed.

The coefficientwise factorization against the free-state-normalized, zero-external-leg
Dyson partition series is downstream. The component-counting polynomial selects fully
externally connected amplitudes by taking its linear coefficient; this is a formal
combinatorial selection, not a replicated operator theory or an analytic replica limit.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Wick diagrams for a fixed even family of operator insertions. -/
abbrev FixedWickDiagram
    (Mode : Type*) (r E n : ℕ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode) : Type _ :=
  {d : WickDiagram Mode r E n // d.externalLabel = externalLabel}

/-- Fixed-external diagrams with no purely vacuum connected component.

Several disconnected components meeting the external sector remain allowed. -/
abbrev VacuumFreeFixedWickDiagram
    (Mode : Type*) (r E n : ℕ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode) : Type _ :=
  {d : FixedWickDiagram Mode r E n externalLabel //
    Function.Surjective (d.1.vertexGraph.connectedComponentMk ∘ Sum.inl)}

/-- Order-`n` integrated diagram coefficient for a fixed even family of operator insertions. -/
noncomputable def sourceDysonCoefficient {r E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d : FixedWickDiagram Mode r E n externalLabel,
    d.1.dysonAmplitude ε β g externalTime

/-- Order-`n` coefficient after discarding diagrams with pure vacuum components. -/
noncomputable def vacuumFreeSourceDysonCoefficient {r E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d : VacuumFreeFixedWickDiagram Mode r E n externalLabel,
    d.1.1.dysonAmplitude ε β g externalTime

/-- Formal Dyson series for a fixed even family of operator insertions. -/
noncomputable def sourceDysonSeries {r E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (sourceDysonCoefficient ε β g externalLabel externalTime)

/-- Formal Dyson series restricted to diagrams with no pure vacuum connected component. -/
noncomputable def vacuumFreeSourceDysonSeries {r E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (vacuumFreeSourceDysonCoefficient
    ε β g externalLabel externalTime)

/-- Partition-function-normalized arbitrary-external Dyson series.

The normalization cancels only vacuum connected components. It does not enforce
connectivity among distinct externally supported components.

The partition series is normalized to constant coefficient one because the diagram amplitudes use
free Gibbs expectations, exactly as in the two-point expansion. -/
noncomputable def partitionFunctionNormalizedSourceDysonSeries {r E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) : PowerSeries ℂ :=
  sourceDysonSeries ε β g externalLabel externalTime *
    (PowerSeries.normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy ε) β
        (Common.ladderInteractionOn Finset.univ create annihilate
          Common.NumberConservingVertexLabel.localLeg g)))⁻¹

/-- Order-`n` vacuum-free Wick diagrams with fixed external labels, weighted by
the number of connected components that meet the external sector. -/
noncomputable def vacuumFreeExternalComponentPolynomial {r E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : Polynomial ℂ := by
  classical
  exact ∑ d : VacuumFreeFixedWickDiagram Mode r E n externalLabel,
    Polynomial.C (d.1.1.dysonAmplitude ε β g externalTime) *
      Polynomial.X ^ (d.1.1.vertexGraph.componentPartitionAlong Sum.inl).parts.card

open Classical in
/-- For a nonempty family of external insertions, the degree-one coefficient is
the sum of signed amplitudes whose external vertices are mutually connected. Pure vacuum components
are excluded by the input diagram family, not by taking the linear coefficient. -/
theorem vacuumFreeExternalComponentPolynomial_coeff_one
    {r E : ℕ} (anchor : Fin (2 * E))
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    (vacuumFreeExternalComponentPolynomial
      ε β g externalLabel externalTime n).coeff 1 =
      ∑ d : VacuumFreeFixedWickDiagram Mode r E n externalLabel,
        if (Set.range (d.1.1.vertexGraph.connectedComponentMk ∘ Sum.inl)).Subsingleton then
          d.1.1.dysonAmplitude ε β g externalTime else 0 := by
  classical
  letI : Nonempty (Fin (2 * E)) := ⟨anchor⟩
  simp only [vacuumFreeExternalComponentPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro d _
  exact if_congr
    (eq_comm.trans
      (Finpartition.subsingleton_range_iff_fibers_parts_card_eq_one
        (d.1.1.vertexGraph.connectedComponentMk ∘ Sum.inl)).symm) rfl rfl

end Fermionic
end SecondQuantization
