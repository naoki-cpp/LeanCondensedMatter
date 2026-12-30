import LeanCondensedMatter.Transport.FiniteConductivityTable
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.FrequencyDomain

set_option linter.style.header false

/-!
# Conductivity evaluation data from an eigenbasis response channel

This adapter constructs scalar Lehmann data and the observable-variation expectation from
a supplied energy eigenbasis and response channel. It is independent of particle statistics,
Fock space, lattice geometry, and the physical realization of measured and source operators.
The scalar evaluator remains in `Transport.FiniteConductivityTable` without operator dependencies.
Physical use as electrical conductivity requires appropriate current/source conventions.
-/

namespace QuantumTheory.Transport

open LinearResponse

noncomputable section

variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar evaluation data for the measured/source operators and observable variation of a
supplied channel in an eigenbasis state. -/
noncomputable def finiteConductivityTableOfEigenbasis
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (channel : ResponseChannel H) : FiniteConductivityTable ι where
  lehmann := finiteLehmannTableOfEigenbasis system data channel.measured channel.source
  contact := (eigenbasisDensityOperator system data).expectation channel.observableVariation

/-- At positive switching rate the normalized infinite-observation-time response
of any channel in a finite eigenbasis state is the Lehmann response plus the
explicit contact, with the same normalization. No static subtraction or
current realization is required. -/
theorem infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable
    [Fintype ι]
    (volume : PositiveVolume)
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (channel : ResponseChannel H) (ω η : ℝ) (hη : 0 < η) :
    finiteVolumeConductivityFromVectorPotential volume ω η (Or.inr hη.ne')
      (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar ((eigenbasisDensityOperator system data).expectation) ω η
          (adiabaticIntegrable_of_bounded_pos system _ _ _ ω η hη).lag) =
      finiteConductivityTableValue volume system.hbar ω η (Or.inr hη.ne')
        (finiteConductivityTableOfEigenbasis system data channel) := by
  rw [ResponseChannel.infiniteTimeAdiabaticResponse_eq_finiteComplexEnergyResponse
    channel system data ω η hη]
  unfold finiteConductivityTableValue finiteConductivityTableOfEigenbasis
  rw [finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ system.hbar_pos.ne']
  rfl

/-- The normalized response of a displacement derivative in a stationary state
is minus its displacement/source susceptibility per physical volume. The
unit-source contact cancels the lower integration boundary. -/
theorem displacementConductivity_eq
    (volume : PositiveVolume) (system : BoundedFreeSystem H)
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (D B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    finiteVolumeConductivityFromVectorPotential volume ω η (Or.inr hη.ne')
      (ResponseChannel.infiniteTimeAdiabaticResponse
          (ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1 D B 1)
          (freePropagatorGroup system)
          system.hbar expectation ω η
          (adiabaticIntegrable_of_bounded_pos system _ _ _ ω η hη).lag) =
      -adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system)
        system.hbar expectation D B ω η
        (adiabaticIntegrable_of_bounded_pos system _ _ _ _ _ hη).integrable / (volume.volume : ℂ) := by
  rw [ResponseChannel.infiniteTimeAdiabaticResponse_of_displacement
    system expectation hstationary D B ω η hη,
    sub_eq_add_neg, add_comm (Complex.I * (ω : ℂ)), ← adiabaticElectricFieldFactor,
    neg_mul, neg_mul_eq_mul_neg, finiteVolumeConductivityFromVectorPotential,
    finiteVolumeConductivityNormalization_cancel_factor volume ω η (Or.inr hη.ne')]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The normalized proper-current response is the sum of transport and source-moment
responses, including both contact variations. For angular momentum the source
moment is the torque dipole. The dipole is formed before applying the complex
Lie homomorphism `F`.
This includes one-body second quantization, which does not preserve products.
The realized Hamiltonian and perturbation are `F h` and `-a • F B`.
No local torque cancellation, thermodynamic or DC limit is asserted. -/
theorem properCurrentConductivity_eq_transport_add_sourceMoment
    {A : Type*} [Ring A] [Algebra ℂ A]
    (volume : PositiveVolume) (system : BoundedFreeSystem H)
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (F : A →ₗ⁅ℂ⁆ (H →L[ℂ] H)) (h X m B : A)
    (hH : system.hamiltonian.1 = F h) (ω η : ℝ) (hη : 0 < η) :
    let j := fun k : A => F (ConservationLaw.conventionalCurrent
      (ConservationLaw.heisenbergDerivation system.hbar k X) m)
    let P := fun k : A => F (LinearMap.symmetrizedProduct (K := ℂ)
      X (ConservationLaw.heisenbergDerivation system.hbar k m))
    let σ := fun channel : ResponseChannel H =>
      finiteVolumeConductivityFromVectorPotential volume ω η (Or.inr hη.ne')
        (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
          system.hbar expectation ω η
          (adiabaticIntegrable_of_bounded_pos system _ _ _ ω η hη).lag)
    σ (ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1
      (F (LinearMap.symmetrizedProduct (K := ℂ) X m)) (F B) 1) =
      σ { measured := j h, source := F B, observableVariation := j (-B) } +
      σ { measured := P h, source := F B, observableVariation := P (-B) } := by
  intro j P σ
  have hsplit (k : A) :
      ConservationLaw.heisenbergDerivation system.hbar (F k)
        (F (LinearMap.symmetrizedProduct (K := ℂ) X m)) = j k + P k := by
    rw [← ConservationLaw.map_heisenbergDerivation F]
    exact ConservationLaw.map_heisenbergDerivation_symmetrizedProduct
      F.toLinearMap system.hbar k X m
  rw [ResponseChannel.ofDisplacement, hH, Complex.ofReal_one, one_smul,
    ← map_neg F, hsplit, hsplit]
  let R := ResponseChannel.infiniteTimeAdiabaticResponseMeasuredLinearMap
    system expectation (F B) ω η hη
  exact (congrArg (· * finiteVolumeConductivityNormalization volume ω η (Or.inr hη.ne'))
    (R.map_add (j h, j (-B)) (P h, P (-B)))).trans (add_mul ..)

/-- In a finite energy eigenbasis the same normalized displacement derivative
requires only the displacement/source Lehmann table, not a separate contact table. -/
theorem displacementConductivity_eq_finiteLehmannTable
    [Fintype ι] (volume : PositiveVolume) (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (D B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    finiteVolumeConductivityFromVectorPotential volume ω η (Or.inr hη.ne')
      (ResponseChannel.infiniteTimeAdiabaticResponse
          (ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1 D B 1)
          (freePropagatorGroup system)
          system.hbar ((eigenbasisDensityOperator system data).expectation) ω η
          (adiabaticIntegrable_of_bounded_pos system _ _ _ ω η hη).lag) =
      -finiteLehmannTableResponse system.hbar ω η
        (finiteLehmannTableOfEigenbasis system data D B) / (volume.volume : ℂ) := by
  rw [displacementConductivity_eq volume system _
    (isStationary_eigenbasisDensityOperator system data) D B ω η hη,
    finiteLehmannTableResponse_ofEigenbasis,
    adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries _ _ _ _ _ _ hη]

private theorem summable_zeroGapTransitionWeights
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    (D B : H →L[ℂ] H) :
    Summable (fun mn : {mn : ι × ι | data.energy mn.1 = data.energy mn.2} =>
      (eigenbasisTransitionData system data D B mn.1).weight) :=
  (hasSum_eigenbasisTransitionWeight system data D B).summable.subtype
    (fun mn => data.energy mn.1 = data.energy mn.2)

/-- For a bounded displacement the nonzero-gap static Lehmann terms sum to
the zero-gap displacement weights minus the contact. The equal-time sign
follows the `−F B` coupling of Panhans–Ortmann (arXiv:2104.08608, Eqs. 2–3).
This spectral identity needs no minimum gap or switching limit. -/
theorem hasSum_displacement_staticLehmann
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    (D B : H →L[ℂ] H) :
    let channel := ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1 D B 1
    HasSum (fun mn : ι × ι => if data.energy mn.1 = data.energy mn.2 then 0 else
      (eigenbasisTransitionData system data channel.measured B mn).frequencyTerm 0 0)
      ((∑' mn : {mn : ι × ι | data.energy mn.1 = data.energy mn.2},
        (eigenbasisTransitionData system data D B mn.1).weight) -
        (eigenbasisDensityOperator system data).expectation channel.observableVariation) := by
  intro channel
  have hs : HasSum (fun mn => (eigenbasisTransitionData system data D B mn).weight)
      ((eigenbasisDensityOperator system data).expectation channel.observableVariation) := by
    simpa only [channel, ResponseChannel.ofDisplacement, Complex.ofReal_one, one_smul,
      ConservationLaw.heisenbergDerivation_apply, LieRing.of_associative_ring_bracket,
      neg_mul, mul_neg, neg_sub_neg, map_smul, smul_eq_mul] using
      hasSum_eigenbasisTransitionWeight system data D B
  have hdeg := summable_zeroGapTransitionWeights system data D B
  rw [tsum_subtype _ (fun mn => (eigenbasisTransitionData system data D B mn).weight)]
  refine ((hs.summable.indicator _).hasSum.sub hs).congr_fun ?_
  intro mn
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, eigenbasisTransitionData,
    orderedLehmannTransitionData_frequencyTerm_eq_energy _ _ _ _ _ _ _ _ _ system.hbar_pos.ne',
    Complex.ofReal_zero, mul_zero, add_zero, orderedLehmannTransitionData_weight]
  by_cases he : data.energy mn.1 = data.energy mn.2
  · simp only [ite_eq_left he, sub_self]
  have hgap := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr he)
  simp only [ite_eq_right he, zero_sub, channel, ResponseChannel.ofDisplacement,
    ConservationLaw.heisenbergDerivation_apply, ConservationLaw.heisenbergScale,
    LieRing.of_associative_ring_bracket, smul_apply, inner_smul_right,
    EnergyEigenbasisLehmannData.hamiltonianCommutator_matrixEntry system data D,
    orderedLehmannTransitionWeight]
  rw [Complex.simplePoleFinitePart_eq_div _ _ hgap, div_eq_iff hgap]
  push_cast
  ring

/-- Equal populations within each eigenspace cancel the static contact.
Compare the distinct momentum limit in Benfatto et al. (arXiv:cond-mat/0407443, Eq. 2.20). -/
theorem displacement_staticLehmann_add_contact_eq_zero
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    (D B : H →L[ℂ] H)
    (hdeg : ∀ m n, data.energy m = data.energy n →
      data.probability m = data.probability n) :
    let channel := ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1 D B 1
    (∑' mn : ι × ι, if data.energy mn.1 = data.energy mn.2 then 0 else
      (eigenbasisTransitionData system data channel.measured B mn).frequencyTerm 0 0) +
      (eigenbasisDensityOperator system data).expectation channel.observableVariation = 0 := by
  have hs := hasSum_displacement_staticLehmann system data D B
  have hsum := hs.summable
  have hdiag := summable_zeroGapTransitionWeights system data D B
  have hw (mn : {mn : ι × ι | data.energy mn.1 = data.energy mn.2}) :
      (eigenbasisTransitionData system data D B mn.1).weight = 0 := by
    simp [eigenbasisTransitionData, hdeg _ _ mn.2]
  simpa only [hw, tsum_zero] using
    eq_sub_iff_add_eq.mp hs.tsum_eq

end
end QuantumTheory.Transport
