import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Limits
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.FrequencyDomain
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime

set_option linter.style.header false

/-! # Eigenbasis and physical response limits -/

namespace QuantumTheory
namespace LinearResponse

open Set MeasureTheory Filter Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]
variable (system : BoundedFreeSystem H)

/-- After taking the long-time limit at positive switching rate, both local
orders yield the finite static Lehmann value iff the zero-gap weights sum to zero.
The diagonal state need not be Gibbs or scalar on each degenerate eigenspace. -/
theorem finiteTime_eigenbasisPhysicalSusceptibility_has_both_local_three_stage_limits_iff
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H) :
    HasLongTimeThenLocalStaticThenAdiabaticLimit
        (fun T omega eta =>
          finiteTimeAdiabaticTransform
            (fun τ => retardedSusceptibility (freePropagatorGroup system) system.hbar
              ((eigenbasisDensityOperator system data).expectation) A B τ 0) omega eta T)
        (Finset.univ.sum fun mn : ι × ι =>
          (eigenbasisTransitionData system data A B mn).frequencyTerm 0 0) ∧
      HasLongTimeThenLocalAdiabaticThenStaticLimit
        (fun T omega eta =>
          finiteTimeAdiabaticTransform
            (fun τ => retardedSusceptibility (freePropagatorGroup system) system.hbar
              ((eigenbasisDensityOperator system data).expectation) A B τ 0) omega eta T)
        (Finset.univ.sum fun mn : ι × ι =>
          (eigenbasisTransitionData system data A B mn).frequencyTerm 0 0) ↔
      ∑ mn : ι × ι with (eigenbasisTransitionData system data A B mn).energyGap = 0,
        (eigenbasisTransitionData system data A B mn).weight = 0 := by
  let F : ℝ → ℝ → ℂ := fun omega eta =>
    Finset.univ.sum fun mn : ι × ι =>
      (eigenbasisTransitionData system data A B mn).frequencyTerm omega eta
  have hlong : ∀ omega eta, 0 < eta →
      Tendsto
        (fun T =>
          finiteTimeAdiabaticTransform
            (fun τ => retardedSusceptibility (freePropagatorGroup system) system.hbar
              ((eigenbasisDensityOperator system data).expectation) A B τ 0) omega eta T)
        atTop
        (𝓝 (F omega eta)) := by
    intro omega eta hη
    have hi := (adiabaticIntegrable_of_bounded_pos system
      (eigenbasisDensityOperator system data).expectation A B omega eta hη).integrable
    have hhalf := hi.integrableOn (s := Ioi (0 : ℝ))
    unfold F
    rw [← adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_finite_sum
      system data A B omega eta hη, adiabaticFrequencyDomainSusceptibility,
      integral_adiabaticFrequencySusceptibilityIntegrand_eq_Ioi_zero _ _ _ _ _ _ _ hi]
    exact hasInfiniteObservationTimeLimit_finiteTimeAdiabaticTransform _ _ _ hhalf
  rw [← finset_frequencyTerm_has_both_local_iterated_limits_iff Finset.univ system.hbar
    (eigenbasisTransitionData system data A B)]
  constructor
  · rintro ⟨⟨G, hG, g, hg, hg₀⟩, ⟨K, hK, k, hk, hk₀⟩⟩
    refine ⟨⟨g, ?_, hg₀⟩, ⟨k, ?_, hk₀⟩⟩
    · filter_upwards [hg, self_mem_nhdsWithin] with η hη hpos
      exact Tendsto.congr (fun ω => tendsto_nhds_unique (hG ω η hpos) (hlong ω η hpos)) hη
    · filter_upwards [hk] with ω hω
      refine Tendsto.congr' ?_ hω
      filter_upwards [self_mem_nhdsWithin] with η hpos
      exact tendsto_nhds_unique (hK ω η hpos) (hlong ω η hpos)
  · exact fun h => ⟨⟨F, hlong, h.1⟩, ⟨F, hlong, h.2⟩⟩

end
end LinearResponse
end QuantumTheory
