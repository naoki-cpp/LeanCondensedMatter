import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.LimitOrder
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Transition

set_option linter.style.header false

/-! # Limits of scalar Lehmann transition families -/

namespace QuantumTheory
namespace LinearResponse

open Set MeasureTheory Filter Topology

noncomputable section

/-- At zero switching rate, nonzero detuning makes the scalar denominator nonzero. -/
theorem lehmannDenominator_zero_rate_ne_zero
    (hbar omega energyGap : ℝ) [NeZero hbar]
    (hdetuning : omega + energyGap / hbar ≠ 0) :
    lehmannDenominator hbar omega 0 energyGap ≠ 0 := by
  intro hzero
  have him : -(omega + energyGap / hbar) = 0 := by
    simpa [lehmannDenominator] using congrArg Complex.im hzero
  exact hdetuning (neg_eq_zero.mp him)

/-- At fixed nonzero rate, a scalar Lehmann term has the direct static limit. -/
theorem hasStaticLimit_lehmannTerm
    (hbar eta energyGap : ℝ) [NeZero hbar] (weight : ℂ) (heta : eta ≠ 0) :
    HasStaticLimit
      (fun omega : ℝ => lehmannTerm hbar omega eta energyGap weight)
      (lehmannTerm hbar 0 eta energyGap weight) := by
  simpa [HasStaticLimit] using
    (continuousAt_lehmannTerm hbar energyGap weight continuousAt_id continuousAt_const
      (Or.inr (lehmannDenominator_ne_zero hbar 0 eta energyGap heta))).tendsto

/-- Regulator removal for one scalar term, provided its weight vanishes or it is nonresonant. -/
theorem hasAdiabaticRemovalLimit_lehmannTerm
    (hbar omega energyGap : ℝ) [NeZero hbar] (weight : ℂ)
    (hregular : weight = 0 ∨ omega + energyGap / hbar ≠ 0) :
    HasAdiabaticRemovalLimit
      (fun eta : ℝ => lehmannTerm hbar omega eta energyGap weight)
      (lehmannTerm hbar omega 0 energyGap weight) := by
  have hden : weight = 0 ∨ lehmannDenominator hbar omega 0 energyGap ≠ 0 :=
    hregular.imp id (lehmannDenominator_zero_rate_ne_zero hbar omega energyGap)
  exact (continuousAt_lehmannTerm hbar energyGap weight continuousAt_const
    continuousAt_id hden).tendsto.mono_left nhdsWithin_le_nhds

/-- Static continuity of one zero-rate term under zero weight or nonzero energy gap. -/
theorem hasStaticLimit_lehmannTerm_zero_rate
    (hbar energyGap : ℝ) [NeZero hbar] (weight : ℂ)
    (hregular : weight = 0 ∨ energyGap ≠ 0) :
    HasStaticLimit
      (fun omega : ℝ => lehmannTerm hbar omega 0 energyGap weight)
      (lehmannTerm hbar 0 0 energyGap weight) := by
  have hden : weight = 0 ∨ lehmannDenominator hbar 0 0 energyGap ≠ 0 := by
    rcases hregular with hweight | hgap
    · exact Or.inl hweight
    · exact Or.inr (lehmannDenominator_zero_rate_ne_zero hbar 0 energyGap
        (by simpa only [zero_add] using div_ne_zero hgap (NeZero.ne hbar)))
  simpa [HasStaticLimit] using
    (continuousAt_lehmannTerm hbar energyGap weight continuousAt_id
      continuousAt_const hden).tendsto

/-- For a finite Lehmann sum the two local orders yield its algebraic static value
iff the *sum* of the zero-gap weights vanishes. At zero frequency they share one
pole in the switching rate. In Gibbs states the commutator weights already vanish
termwise (Watzenböck et al., arXiv:2112.02903, Eqs. (9)–(11)). -/
theorem finset_frequencyTerm_has_both_local_iterated_limits_iff
    {κ : Type*} (s : Finset κ)
    (hbar : ℝ) [NeZero hbar] (transition : κ → LehmannTransitionData hbar) :
    HasLocalStaticThenAdiabaticLimit
        (fun omega eta => ∑ j ∈ s, (transition j).frequencyTerm omega eta)
        (∑ j ∈ s, (transition j).frequencyTerm 0 0) ∧
      HasLocalAdiabaticThenStaticLimit
        (fun omega eta => ∑ j ∈ s, (transition j).frequencyTerm omega eta)
        (∑ j ∈ s, (transition j).frequencyTerm 0 0) ↔
      ∑ j ∈ s with (transition j).energyGap = 0, (transition j).weight = 0 := by
  have hhbar := NeZero.ne hbar
  let t := s.filter fun j => (transition j).energyGap ≠ 0
  let F := fun ω η => ∑ j ∈ t, (transition j).frequencyTerm ω η
  let R := ∑ j ∈ s with (transition j).energyGap = 0, (transition j).weight
  have hsplit (ω η : ℝ) :
      ∑ j ∈ s, (transition j).frequencyTerm ω η =
        R * (if lehmannDenominator hbar ω η 0 = 0 then 0 else (lehmannDenominator hbar ω η 0)⁻¹) + F ω η := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun j => (transition j).energyGap = 0)]
    unfold R
    rw [Finset.sum_mul]
    refine congrArg (· + F ω η) (Finset.sum_congr rfl ?_)
    intro j hj
    rw [LehmannTransitionData.frequencyTerm, lehmannTerm, (Finset.mem_filter.mp hj).2]
    by_cases h : lehmannDenominator hbar ω η 0 = 0
    · rw [ite_eq_left h, h, Complex.simplePoleFinitePart_at_zero, mul_zero]
    · rw [ite_eq_right h, Complex.simplePoleFinitePart_eq_div _ _ h, div_eq_mul_inv]
  have hgap (j) (hj : j ∈ t) : (transition j).energyGap ≠ 0 := (Finset.mem_filter.mp hj).2
  have hnear : ∀ᶠ ω : ℝ in 𝓝 0, ∀ j ∈ t, ω + (transition j).energyGap / hbar ≠ 0 := by
    refine (Filter.eventually_all_finset t).2 fun j hj => ?_
    have hc : ContinuousAt (fun ω : ℝ => ω + (transition j).energyGap / hbar) 0 := by fun_prop
    exact hc.eventually_ne (by simpa only [zero_add] using div_ne_zero (hgap j hj) hhbar)
  have hremove : ∀ᶠ ω : ℝ in 𝓝 0, HasAdiabaticRemovalLimit (F ω) (F ω 0) := by
    filter_upwards [hnear] with ω hω
    exact tendsto_finsetSum t fun j hj =>
      hasAdiabaticRemovalLimit_lehmannTerm hbar ω _ _ (.inr (hω j hj))
  constructor
  · rintro ⟨_, g, hg, _⟩
    -- The frequency neighborhood contains zero. Multiplication by η recovers the residue.
    have hdiff := (show Tendsto _ _ _ from hg.self_of_nhds).sub hremove.self_of_nhds
    have hη : Tendsto (fun η : ℝ => (η : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hlim := hdiff.mul hη
    rw [mul_zero] at hlim
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim ?_
    filter_upwards [self_mem_nhdsWithin] with η hpos
    have hne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    simp [hsplit, lehmannDenominator, hne, R]
  · intro hz
    change R = 0 at hz
    simp_rw [hsplit, hz, zero_mul, zero_add]
    refine ⟨⟨F 0, ?_, hremove.self_of_nhds⟩, ⟨fun ω => F ω 0, hremove, ?_⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact tendsto_finsetSum t fun j _ =>
        hasStaticLimit_lehmannTerm hbar η _ _ (ne_of_gt hη)
    · exact tendsto_finsetSum t fun j hj =>
        hasStaticLimit_lehmannTerm_zero_rate hbar _ _ (.inr (hgap j hj))

end
end LinearResponse
end QuantumTheory
