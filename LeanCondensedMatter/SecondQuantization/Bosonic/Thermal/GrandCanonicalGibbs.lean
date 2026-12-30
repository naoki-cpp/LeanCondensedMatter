import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction

set_option linter.style.header false

/-!
# Grand-canonical Gibbs expectation for free bosons

The algebraic trace ratio for `K = H₀ - μN` (Tsutsui–Kita, arXiv:1610.03617,
after Eq. (8)) acts on observables with summable diagonal numerators.
The free partition sum must converge. No completed-space trace is assumed.
-/

namespace SecondQuantization.Bosonic

variable {Mode : Type*}

/-- The free-boson Gibbs numerator domain as a specialization of the common diagonal trace domain. -/
noncomputable def grandCanonicalGibbsDomain (ε : Mode → ℝ) (β μ : ℝ) :
    Submodule ℂ (FockSpace Mode →ₗ[ℂ] FockSpace Mode) :=
  Finsupp.summableDiagonalTraceDomain
    (Common.diagonalEvolution (freeEigenvalue (fun i => ε i - μ)) (-β))

/-- The diagonal heat trace represents the common grand partition sum. -/
theorem tsumTrace_diagonalEvolution_eq_grandCanonicalPartitionFunction
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β) :
    Finsupp.tsumTrace (Common.diagonalEvolution (freeEigenvalue (fun i => ε i - μ)) (-β)) =
      (Common.grandCanonicalPartitionFunction (Config := Occupation Mode) ε β μ
        ((Common.grandCanonicalGibbsSummable_iff_shifted ε β μ).mpr hs) : ℂ) := by
  rw [Common.grandCanonicalPartitionFunction_eq_shifted]
  have _hs : Summable fun n : Occupation Mode =>
      Real.exp (-β * freeEigenvalue (fun i => ε i - μ) n) :=
    QuantumTheory.eigenbasisBoltzmannWeight_summable _ _ hs
  have h : HasSum (fun n : Occupation Mode =>
      Common.matrixCoeff (Common.diagonalEvolution
        (freeEigenvalue (fun i => ε i - μ)) (-β)) n n)
      (QuantumTheory.eigenbasisPartitionFunction (freeEigenvalue (fun i => ε i - μ)) β hs : ℂ) := by
    simp only [Common.matrixCoeff_diagonalEvolution_eq_ite, ite_true]
    simpa only [QuantumTheory.eigenbasisPartitionFunction,
      QuantumTheory.eigenbasisBoltzmannWeight, Complex.ofReal_exp] using
      (Complex.hasSum_ofReal.mpr (QuantumTheory.eigenbasisBoltzmannWeight_summable _ _ hs).hasSum)
  exact h.tsum_eq

/-- The vacuum contributes a strictly positive weight to the convergent heat trace. -/
theorem tsumTrace_diagonalEvolution_ne_zero (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β) :
    Finsupp.tsumTrace (Common.diagonalEvolution (freeEigenvalue (fun i => ε i - μ)) (-β)) ≠ 0 := by
  rw [tsumTrace_diagonalEvolution_eq_grandCanonicalPartitionFunction ε β μ hs,
    Common.grandCanonicalPartitionFunction_eq_shifted]
  exact Complex.ofReal_ne_zero.2 (QuantumTheory.eigenbasisPartitionFunction_pos _ _ hs).ne'

/-- Free Gibbs expectation on the domain of summable weighted diagonals. -/
noncomputable def grandCanonicalGibbsExpectation (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β) :
    grandCanonicalGibbsDomain ε β μ →ₗ[ℂ] ℂ :=
  Finsupp.summableDiagonalTraceRatioLinear
    (Common.diagonalEvolution (freeEigenvalue (fun i => ε i - μ)) (-β))
    (tsumTrace_diagonalEvolution_ne_zero ε β μ hs)

/-- Normalization for any representative of the identity in the trace domain. -/
theorem grandCanonicalGibbsExpectation_id (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (A : grandCanonicalGibbsDomain ε β μ) (hA : A.val = LinearMap.id) :
    grandCanonicalGibbsExpectation ε β μ hs A = 1 := by
  let W := Common.diagonalEvolution (freeEigenvalue (fun i => ε i - μ)) (-β)
  have hW : Finsupp.tsumTrace W ≠ 0 :=
    tsumTrace_diagonalEvolution_ne_zero ε β μ hs
  change Finsupp.tsumTrace (W.comp A.val) / Finsupp.tsumTrace W = 1
  rw [hA, LinearMap.comp_id]
  exact div_self hW

end SecondQuantization.Bosonic
