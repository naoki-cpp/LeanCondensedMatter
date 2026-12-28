import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import Mathlib.RingTheory.PowerSeries.Basic
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.FreeHamiltonian
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs

set_option linter.style.header false

/-!
# Bosonic Dyson Gibbs formal series

This file packages the explicit-μ grand-canonical free-Gibbs trace ratios of finite-order
physical-H bosonic Dyson coefficients into a formal power series. Each coefficient requires a summable Gibbs numerator
and a convergent free partition sum.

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

/-- Grand-canonical expectation of a physical-H Dyson coefficient. -/
noncomputable def grandCanonicalGibbsDysonCoeff
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (V : FockSpace Mode →ₗ[ℂ] FockSpace Mode) (n : ℕ) (t : ℝ)
    (hV : Common.dysonCoeff (freeEigenvalue ε) V n t ∈ grandCanonicalGibbsDomain ε β μ) : ℂ :=
  grandCanonicalGibbsExpectation ε β μ hs ⟨Common.dysonCoeff (freeEigenvalue ε) V n t, hV⟩

/-- Formal Gibbs series with coefficientwise summability at time β. -/
noncomputable def grandCanonicalGibbsDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (V : FockSpace Mode →ₗ[ℂ] FockSpace Mode)
    (hV : ∀ n, Common.dysonCoeff (freeEigenvalue ε) V n β ∈ grandCanonicalGibbsDomain ε β μ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => grandCanonicalGibbsDysonCoeff ε β μ hs V n β (hV n)

@[simp]
theorem coeff_grandCanonicalGibbsDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (V : FockSpace Mode →ₗ[ℂ] FockSpace Mode)
    (hV : ∀ n, Common.dysonCoeff (freeEigenvalue ε) V n β ∈ grandCanonicalGibbsDomain ε β μ) (n : ℕ) :
    PowerSeries.coeff n (grandCanonicalGibbsDysonSeries ε β μ hs V hV) =
      grandCanonicalGibbsDysonCoeff ε β μ hs V n β (hV n) := by
  simp [grandCanonicalGibbsDysonSeries]

/-- Normalization of the free Gibbs expectation fixes the constant term. -/
theorem constantCoeff_grandCanonicalGibbsDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (V : FockSpace Mode →ₗ[ℂ] FockSpace Mode)
    (hV : ∀ n, Common.dysonCoeff (freeEigenvalue ε) V n β ∈ grandCanonicalGibbsDomain ε β μ) :
    PowerSeries.constantCoeff (grandCanonicalGibbsDysonSeries ε β μ hs V hV) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_grandCanonicalGibbsDysonSeries]
  unfold grandCanonicalGibbsDysonCoeff
  apply grandCanonicalGibbsExpectation_id
  exact Common.dysonCoeff_zero (freeEigenvalue ε) V β

end
end Bosonic
end SecondQuantization
