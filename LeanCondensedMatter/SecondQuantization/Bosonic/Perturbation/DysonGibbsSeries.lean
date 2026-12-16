import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import Mathlib.RingTheory.PowerSeries.Basic
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.FreeHamiltonian
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs

set_option linter.style.header false

/-!
# Bosonic Dyson Gibbs formal series

This file packages the explicit-μ grand-canonical free-Gibbs trace ratios of finite-order
physical-H bosonic Dyson coefficients into a formal power series. The trace ratio is totalized:
for a general interaction, the series definition alone does not prove summability of its
individual Gibbs numerators.

Finite field-vertex interactions admit a coefficientwise argument: expand each order into
finitely many static field words with scalar ordered integrals. No exchange of an infinite
trace with an integral is required. Compare the ordered Duhamel terms of Fröhlich et al.
(arXiv:1605.07095, (2.10)–(2.11)); their remainder estimate is not part of this formal series.

Time evolution uses H, while the Gibbs weight uses K = H − μN. These evolutions agree on
number-conserving vertices, not on arbitrary fields. Even a word of zero total charge can
carry a chemical-potential factor when charged fields occur at different times. No interacting
partition function or analytic convergence is asserted here.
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
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (V : FockSpace Mode →ₗ[ℂ] FockSpace Mode) :
    PowerSeries.constantCoeff (grandCanonicalGibbsDysonSeries ε β μ V) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_grandCanonicalGibbsDysonSeries,
    grandCanonicalGibbsDysonCoeff, Common.dysonCoeff_zero]
  exact grandCanonicalGibbsExpectation_id ε β μ hs

end
end Bosonic
end SecondQuantization
