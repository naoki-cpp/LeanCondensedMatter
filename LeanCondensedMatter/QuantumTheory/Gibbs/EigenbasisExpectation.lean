import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.DensityOperator.Diagonal

/-!
# Gibbs energy expectations in an energy eigenbasis

A pure-point Gibbs density state exists under summability of its Boltzmann weights. Potentially
unbounded energy data require the stronger weighted summability condition
`EigenbasisGibbsEnergyIntegrable`; their expectation is therefore represented directly as an
absolutely convergent real series rather than through a parallel generic diagonal-observable API. Common-basis bounded energy
expectations provide the bridge to density-operator expectations.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {ι : Type*}

/-- Thermal expectation of potentially unbounded pure-point energy data. -/
noncomputable def eigenbasisGibbsEnergyExpectation (E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑' i, eigenbasisGibbsProbability E β i * E i

/-- Energy integrability gives the expected absolutely convergent spectral series. -/
theorem hasSum_eigenbasisGibbsEnergyExpectation
    (E : ι → ℝ) (β : ℝ) (hint : EigenbasisGibbsEnergyIntegrable E β) :
    HasSum (fun i => eigenbasisGibbsProbability E β i * E i)
      (eigenbasisGibbsEnergyExpectation E β) := by
  exact (Summable.of_norm hint).hasSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `ρ` and `hamiltonian` are diagonal in the same Hilbert basis, then
the real trace expectation equals `∑' i, w i * E i`. The series is absolutely convergent through the generic
Hilbert–Schmidt diagonal-expectation theorem. -/
theorem real_expectation_eq_tsum_common_eigenbasis (ρ : DensityOperator H) (hamiltonian : Observable H)
    (b : HilbertBasis ι ℂ H) (w E : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i)
    (hE : ∀ i, hamiltonian.1 (b i) = (E i : ℂ) • b i) :
    Complex.selfAdjointEquiv ⟨ρ.expectation hamiltonian.1,
      ρ.expectation_isSelfAdjoint_of_isSymmetric hamiltonian.2.isSymmetric⟩ = ∑' i, w i * E i := by
  rw [← (ρ.hasSum_real_expectation_diagonal hamiltonian b w hρ).tsum_eq]
  apply tsum_congr
  intro i
  have hdiag : diagonalExpectationValue hamiltonian.1 hamiltonian.2 (b i) = E i := by
    apply Complex.ofReal_injective
    rw [coe_diagonalExpectationValue_right, hE i, inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  rw [hdiag]

/-- If the same energy data are represented by a bounded observable, the spectral-series energy
expectation agrees with the density-operator energy expectation. -/
theorem eigenbasisGibbsEnergyExpectation_eq_real_expectation [Nonempty ι]
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (β : ℝ)
    (hsum : EigenbasisGibbsSummable E β) (hamiltonian : Observable H)
    (hE : ∀ i, hamiltonian.1 (b i) = (E i : ℂ) • b i) :
    eigenbasisGibbsEnergyExpectation E β =
      Complex.selfAdjointEquiv
        ⟨(eigenbasisGibbsDensityOperator b E β hsum).expectation hamiltonian.1,
          (eigenbasisGibbsDensityOperator b E β hsum).expectation_isSelfAdjoint_of_isSymmetric
            hamiltonian.2.isSymmetric⟩ := by
  simpa only [eigenbasisGibbsEnergyExpectation] using
    (real_expectation_eq_tsum_common_eigenbasis
      (eigenbasisGibbsDensityOperator b E β hsum) hamiltonian b
      (eigenbasisGibbsProbability E β) E
      (eigenbasisGibbsDensityOperator_apply_basis b E β hsum) hE).symm

end QuantumTheory
