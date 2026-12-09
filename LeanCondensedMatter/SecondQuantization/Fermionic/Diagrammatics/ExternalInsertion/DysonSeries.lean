import LeanCondensedMatter.Math.RingTheory.PowerSeries.Normalization
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Integral
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

set_option linter.style.header false

/-!
# Arbitrary external-insertion Dyson series

This module fixes the external fermionic field labels and packages the integrated diagram amplitudes
into perturbative coefficients and formal power series. The vacuum-free series only removes pure
vacuum connected components; distinct externally supported components remain allowed.

The coefficientwise factorization against the free-state-normalized, zero-external-leg
Dyson partition series is downstream. The component-counting polynomial selects fully
externally connected amplitudes by taking its linear coefficient; this is a formal
combinatorial selection, not a replicated field theory or an analytic replica limit.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Arbitrary external-insertion Wick diagrams with the external field labels fixed. -/
abbrev FixedExternalInsertionWickDiagram
    (Mode : Type*) (E n : ℕ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode) : Type _ :=
  {d : ExternalInsertionWickDiagram Mode E n // d.externalLabel = externalLabel}

/-- Fixed-external diagrams with no purely vacuum connected component.

Several disconnected components meeting the external sector remain allowed. -/
abbrev VacuumFreeFixedExternalInsertionWickDiagram
    (Mode : Type*) (E n : ℕ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode) : Type _ :=
  {d : FixedExternalInsertionWickDiagram Mode E n externalLabel //
    HasNoVacuumComponent d.1.vertexGraph}

/-- Order-`n` integrated diagram coefficient for fixed arbitrary external insertions. -/
noncomputable def externalInsertionDysonCoefficient {E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d : FixedExternalInsertionWickDiagram Mode E n externalLabel,
    d.1.dysonAmplitude ε β g externalTime

/-- Order-`n` coefficient after discarding diagrams with pure vacuum components. -/
noncomputable def vacuumFreeExternalInsertionDysonCoefficient {E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode E n externalLabel,
    d.1.1.dysonAmplitude ε β g externalTime

/-- Formal Dyson series for fixed arbitrary external insertions. -/
noncomputable def externalInsertionDysonSeries {E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (externalInsertionDysonCoefficient ε β g externalLabel externalTime)

/-- Formal Dyson series restricted to diagrams with no pure vacuum connected component. -/
noncomputable def vacuumFreeExternalInsertionDysonSeries {E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (vacuumFreeExternalInsertionDysonCoefficient
    ε β g externalLabel externalTime)

/-- Partition-function-normalized arbitrary-external Dyson series.

The normalization cancels only vacuum connected components. It does not enforce
connectivity among distinct externally supported components.

The partition series is normalized to constant coefficient one because the diagram amplitudes use
free Gibbs expectations, exactly as in the two-point expansion. -/
noncomputable def partitionFunctionNormalizedExternalInsertionDysonSeries {E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) : PowerSeries ℂ :=
  externalInsertionDysonSeries ε β g externalLabel externalTime *
    (PowerSeries.normalizeByConstantCoeff
      (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)))⁻¹

/-- Order-`n` vacuum-free Wick diagrams with fixed external labels, weighted by
the number of connected components that meet the external sector. -/
noncomputable def vacuumFreeExternalComponentPolynomial {E : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : Polynomial ℂ := by
  classical
  exact ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode E n externalLabel,
    Polynomial.C (d.1.1.dysonAmplitude ε β g externalTime) *
      Polynomial.X ^ (externalComponentPartition d.1.1.vertexGraph).parts.card

open Classical in
/-- For a nonempty family of external insertions, the degree-one coefficient is
the sum of signed amplitudes whose external vertices are mutually connected. Pure vacuum components
are excluded by the input diagram family, not by taking the linear coefficient. -/
theorem vacuumFreeExternalComponentPolynomial_coeff_one
    {E : ℕ} (anchor : Fin (2 * E))
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    (vacuumFreeExternalComponentPolynomial
      ε β g externalLabel externalTime n).coeff 1 =
      ∑ d : VacuumFreeFixedExternalInsertionWickDiagram Mode E n externalLabel,
        if AllExternalVerticesConnected d.1.1.vertexGraph then
          d.1.1.dysonAmplitude ε β g externalTime else 0 := by
  classical
  letI : Nonempty (Fin (2 * E)) := ⟨anchor⟩
  simp only [vacuumFreeExternalComponentPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro d _
  exact if_congr
    (eq_comm.trans
      (allExternalVerticesConnected_iff_externalComponentPartition_parts_card_eq_one
        d.1.1.vertexGraph).symm) rfl rfl

end Fermionic
end SecondQuantization
