import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticResponse

set_option linter.style.header false

/-! # High Matsubara frequency of the finite Peierls response

The equal-time commutator fixes the leading dispersive coefficient; the normalized
instantaneous contact is a separate contribution. Compare Shimizu and Yuge,
arXiv:1101.1585, Eqs. (17), (20), (22), and Rostami et al., arXiv:2102.04425,
Eqs. (5), (39)–(41) for the ordered spectral numerator.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.LinearResponse

noncomputable section

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode] [AddCommGroup E] [Module ℝ E]
variable {r : ℕ}

/-- For the interacting finite Peierls response at positive Matsubara index,
the zeroth high-frequency term is the normalized contact and the coefficient
of inverse complex energy is the expectation of source times measured minus
measured times source. The bounds are configuration-wise at a fixed coupling,
not termwise convergence in the coupling or a zero-rate limit. -/
theorem peierlsThermalResponse_positiveMatsubara_highFrequency
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q : ℝ) (hβ : 0 < β) (n : ℤ) (hn : 0 < n)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : system.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
        lam • Common.fieldInteractionOn Finset.univ create annihilate
          Common.NumberConservingVertexLabel.localLeg g))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let channel := peierlsResponseChannel b geometry measured source K system.hbar q
    let table := finiteLehmannTableOfEigenbasis system data channel.measured channel.source
    let ν := 2 * Real.pi * (n : ℝ) / β
    let z := Complex.I * (ν : ℂ)
    let ϕ := eigenbasisNormalizedFunctional system data
    let Δ := peierlsThermalResponse b geometry measured source K ε β μ q system.hbar n g lam -
      ϕ channel.observableVariation
    ‖Δ‖ ≤ (∑ mn : ι × ι, ‖table.transitionNumerator mn.1 mn.2‖) / ν ∧
    ‖z * Δ - ϕ (channel.source * channel.measured - channel.measured * channel.source)‖ ≤
      (∑ mn : ι × ι, ‖table.transitionNumerator mn.1 mn.2‖ *
        |table.energy mn.1 - table.energy mn.2|) / ν := by
  intro channel table ν z ϕ Δ
  have hν : 0 < ν := by
    dsimp only [ν]
    positivity
  have hz : z.im = ν := by simp [z, Complex.mul_im]
  have hΔ : Δ = finiteLehmannTableComplexEnergyResponse table z := by
    dsimp only [Δ, ϕ, z, ν, table, channel]
    rw [peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode
      b geometry measured source K ε β μ q hβ.ne' n g lam system hK hH data hp,
      ite_eq_right hn.ne', zero_mul, add_zero, ResponseChannel.finiteComplexEnergyResponse,
      add_sub_cancel_right]
  have hzpos : 0 < z.im := hz.symm ▸ hν
  rw [hΔ, ← hz]
  refine ⟨norm_finiteLehmannTableComplexEnergyResponse_le table hzpos, ?_⟩
  change ‖z * finiteLehmannTableComplexEnergyResponse table z -
    eigenbasisNormalizedFunctional system data
      (channel.source * channel.measured - channel.measured * channel.source)‖ ≤ _
  rw [← sum_transitionNumerator_eq_eigenbasisExpectation_reverse_commutator]
  exact norm_mul_finiteLehmannTableComplexEnergyResponse_sub_sum_le table hzpos

end

end SecondQuantization.Fermionic.Transport
