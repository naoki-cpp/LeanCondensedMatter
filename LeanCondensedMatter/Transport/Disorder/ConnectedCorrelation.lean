import LeanCondensedMatter.Transport.Disorder.Finite
import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation

set_option linter.style.header false

/-!
# Quenched connected correlations in a finite disorder ensemble

Each configuration supplies a scalar-valued function on a common multiplicative domain.
The generic `connectedCorrelation` is evaluated within each configuration before averaging.
The law of total covariance expresses this average as the connected correlation of the
averaged function minus the connected correlation of the two configuration-wise one-point families.
All products preserve their indicated order; the scalar covariance here is bilinear, not Hermitian.
The identities require neither normalization nor linearity of those functions; physical
expectations are a specialization.

The connected product is `⟨A B⟩ω - ⟨A⟩ω ⟨B⟩ω`. Subtracting the product of
disorder-averaged one-point expectations instead differs by their disorder covariance.
No Gaussian law, Wick factorization, linked-cluster expansion, or analytic continuation is assumed.
-/

namespace QuantumTheory.Transport.FiniteDisorderEnsemble

open scoped BigOperators

noncomputable section

variable {H Ω Obs : Type*} [Mul Obs]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype Ω]

/-- Average the connected product after taking the supplied expectation in each configuration. -/
noncomputable def averagedConnectedCorrelation
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (expectation : Ω → Obs → ℂ) (A B : Obs) : ℂ :=
  ensemble.average (fun ω => connectedCorrelation (expectation ω) A B)

/-- The disconnected product remains inside the disorder average. -/
theorem averagedConnectedCorrelation_eq_average_sub
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (expectation : Ω → Obs → ℂ) (A B : Obs) :
    ensemble.averagedConnectedCorrelation expectation A B =
      ensemble.average (fun ω => expectation ω (A * B)) -
        ensemble.average (fun ω => expectation ω A * expectation ω B) := by
  change ensemble.average (fun ω =>
      expectation ω (A * B) - expectation ω A * expectation ω B) = _
  exact map_sub ensemble.average _ _

/-- The law of total covariance, written using the same ordered connected correlation at both
levels. Averaging the configuration functions is not a partition-function reweighting. -/
theorem averagedConnectedCorrelation_eq_connectedCorrelation_sub_disorderCovariance
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (expectation : Ω → Obs → ℂ) (A B : Obs) :
    ensemble.averagedConnectedCorrelation expectation A B =
      connectedCorrelation (fun X => ensemble.average (fun ω => expectation ω X)) A B -
      connectedCorrelation (fun X : Ω → ℂ => ensemble.average X)
        (fun ω => expectation ω A) (fun ω => expectation ω B) := by
  rw [averagedConnectedCorrelation_eq_average_sub]
  change
    ensemble.average (fun ω => expectation ω (A * B)) -
        ensemble.average (fun ω => expectation ω A * expectation ω B) =
      (ensemble.average (fun ω => expectation ω (A * B)) -
        ensemble.average (fun ω => expectation ω A) *
          ensemble.average (fun ω => expectation ω B)) -
      (ensemble.average (fun ω => expectation ω A * expectation ω B) -
        ensemble.average (fun ω => expectation ω A) *
          ensemble.average (fun ω => expectation ω B))
  ring

/-- A supplied configuration-wise four-leg expansion commutes with finite averaging.
The expansion is a required hypothesis, not a consequence of the ensemble interface. -/
theorem averagedConnectedCorrelation_eq_fourLegAverage
    {α : Type*} [Fintype α]
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (expectation : Ω → Obs → ℂ) (A B : Obs)
    (coefficient : α → ℂ) (fourLeg : Ω → α → ℂ)
    (hfourLeg : ∀ ω, expectation ω (A * B) =
      ∑ a : α, coefficient a * fourLeg ω a) :
    ensemble.averagedConnectedCorrelation expectation A B =
      (∑ a : α, coefficient a * ensemble.average (fun ω => fourLeg ω a)) -
        ensemble.average (fun ω => expectation ω A * expectation ω B) := by
  rw [averagedConnectedCorrelation_eq_average_sub]
  congr 1
  calc
    ensemble.average (fun ω => expectation ω (A * B)) =
        ensemble.average (∑ a : α, coefficient a • (fun ω => fourLeg ω a)) := by
      apply congrArg ensemble.average
      funext ω
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hfourLeg ω
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

end
end QuantumTheory.Transport.FiniteDisorderEnsemble
