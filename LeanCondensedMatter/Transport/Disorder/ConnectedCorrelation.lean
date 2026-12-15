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

The subtraction `⟨A B⟩ω - ⟨A⟩ω ⟨B⟩ω` precedes disorder averaging; cf. Efrat–Schwartz,
arXiv:cond-mat/0212602, Eq. (5). Subtracting the product of disorder-averaged one-point
expectations instead adds their disorder covariance.
No Gaussian law, Wick factorization, linked-cluster expansion, or analytic continuation is assumed.
-/

namespace QuantumTheory.Transport.FiniteDisorderEnsemble

noncomputable section

variable {H Ω Obs : Type*} [Mul Obs]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
  (expectation : Ω → Obs → ℂ) (A B : Obs)

/-- Average the connected product after taking the supplied expectation in each configuration. -/
noncomputable def averagedConnectedCorrelation : ℂ :=
  ensemble.average (fun ω => connectedCorrelation (expectation ω) A B)

/-- The disconnected product remains inside the disorder average. -/
theorem averagedConnectedCorrelation_eq_average_sub :
    ensemble.averagedConnectedCorrelation expectation A B =
      ensemble.average (fun ω => expectation ω (A * B)) -
        ensemble.average (fun ω => expectation ω A * expectation ω B) := by
  change ensemble.average (fun ω =>
      expectation ω (A * B) - expectation ω A * expectation ω B) = _
  exact map_sub ensemble.average _ _

/-- The law of total covariance, written using the same ordered connected correlation at both
levels. Averaging the configuration functions is not a partition-function reweighting. -/
theorem averagedConnectedCorrelation_eq_connectedCorrelation_sub_disorderCovariance :
    ensemble.averagedConnectedCorrelation expectation A B =
      connectedCorrelation (fun X => ensemble.average (fun ω => expectation ω X)) A B -
      connectedCorrelation (fun X : Ω → ℂ => ensemble.average X)
        (fun ω => expectation ω A) (fun ω => expectation ω B) := by
  rw [averagedConnectedCorrelation_eq_average_sub]
  unfold connectedCorrelation
  rw [sub_sub_sub_cancel_right]
  rfl

/-- A fixed linear contraction (e.g. a weighted sum of four-leg data) can be applied
after averaging the pair data. The disconnected product stays inside the average;
the pair representation is a hypothesis, not a factorization rule. -/
theorem averagedConnectedCorrelation_eq_linearMap_average_sub
    {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (L : E →ₗ[ℂ] ℂ) (pair : Ω → E)
    (hpair : ∀ ω, expectation ω (A * B) = L (pair ω)) :
    ensemble.averagedConnectedCorrelation expectation A B =
      L (ensemble.average pair) -
        ensemble.average (fun ω => expectation ω A * expectation ω B) := by
  rw [averagedConnectedCorrelation_eq_average_sub, funext hpair]
  congr 1
  exact (LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ)) L pair).symm

end
end QuantumTheory.Transport.FiniteDisorderEnsemble
