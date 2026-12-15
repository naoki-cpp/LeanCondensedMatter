import Mathlib.RingTheory.PowerSeries.Basic
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Bosonic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs

set_option linter.style.header false

/-!
# Bosonic Dyson Gibbs formal series

This file packages the explicit-μ grand-canonical free-Gibbs trace ratios of finite-order
physical-H bosonic Dyson coefficients into a formal power series. The trace ratio is totalized:
for a general interaction, the series definition alone does not prove summability of its
individual Gibbs numerators.

For quartic interactions, downstream diagrammatic theorems prove Gibbs-domain membership at every
finite Dyson order by expanding each coefficient into a finite sum of thermal-field products. No
interchange of an infinite Gibbs sum with the recursive operator-valued Dyson integral is built into
this definition.

Physical Dyson time evolution continues to use H, while the thermal weighting uses K = H - μN.
Unlike finite-dimensional fermionic trace series, no interacting bosonic partition function or
analytic convergence statement is asserted here.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- Grand-canonical expectation of a physical-H Dyson coefficient at explicit chemical potential. -/
noncomputable def grandCanonicalGibbsDysonCoeff
    (ε : Mode → ℝ) (β μ : ℝ)
    (V : FockSpace Mode →ₗ[ℂ] FockSpace Mode) (order : ℕ) (t : ℝ) : ℂ :=
  grandCanonicalGibbsExpectation ε β μ
    (Common.dysonCoeff (freeEigenvalue ε) V order t)

/-- Formal series of grand-canonical Dyson trace ratios at imaginary time `β`. -/
noncomputable def grandCanonicalGibbsDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ)
    (V : FockSpace Mode →ₗ[ℂ] FockSpace Mode) : PowerSeries ℂ :=
  PowerSeries.mk fun n => grandCanonicalGibbsDysonCoeff ε β μ V n β

@[simp]
theorem coeff_grandCanonicalGibbsDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ)
    (V : FockSpace Mode →ₗ[ℂ] FockSpace Mode) (n : ℕ) :
    PowerSeries.coeff n (grandCanonicalGibbsDysonSeries ε β μ V) =
      grandCanonicalGibbsDysonCoeff ε β μ V n β := by
  simp [grandCanonicalGibbsDysonSeries]

/-- Normalization of the free Gibbs expectation fixes the constant term. -/
theorem constantCoeff_grandCanonicalGibbsDysonSeries
    [Finite Mode]
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (V : FockSpace Mode →ₗ[ℂ] FockSpace Mode) :
    PowerSeries.constantCoeff (grandCanonicalGibbsDysonSeries ε β μ V) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_grandCanonicalGibbsDysonSeries,
    grandCanonicalGibbsDysonCoeff, Common.dysonCoeff_zero]
  exact grandCanonicalGibbsExpectation_id ε β μ hpos

end
end Bosonic
end SecondQuantization
