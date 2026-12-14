import LeanCondensedMatter.Transport.FiniteConductivityTable
import LeanCondensedMatter.QuantumTheory.ConservationLaw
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
  contact := eigenbasisNormalizedFunctional system data channel.observableVariation

/-- Generic table evaluation preserves the aggregate eigenbasis response, contact, and the
explicit volume/electric-field normalization. -/
theorem finiteConductivityTableValue_ofEigenbasis
    [Fintype ι]
    (volume : PositiveVolume)
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (channel : ResponseChannel H) (omega eta : ℝ) :
    finiteConductivityTableValue volume system.hbar omega eta
        (finiteConductivityTableOfEigenbasis system data channel) =
      (eigenbasisLehmannSeries system data channel.measured channel.source omega eta +
        eigenbasisNormalizedFunctional system data channel.observableVariation) *
        finiteVolumeConductivityNormalization volume omega eta := by
  unfold finiteConductivityTableValue finiteConductivityTableOfEigenbasis
  rw [finiteLehmannTableResponse_ofEigenbasis]

/-- At positive switching rate the normalized infinite-observation-time response
of any channel in a finite eigenbasis state is exactly its scalar conductivity
table evaluation (the finite Kubo–Greenwood representation).
No current realization or particle statistics enters the identity. -/
theorem infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable
    [Fintype ι]
    (volume : PositiveVolume)
    (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (channel : ResponseChannel H) (ω η : ℝ) (hη : 0 < η) :
    finiteVolumeConductivityFromVectorPotential volume ω η
      (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar (eigenbasisNormalizedFunctional system data) ω η) =
      finiteConductivityTableValue volume system.hbar ω η
        (finiteConductivityTableOfEigenbasis system data channel) := by
  rw [finiteVolumeConductivityFromVectorPotential, finiteConductivityTableValue_ofEigenbasis,
    ResponseChannel.infiniteTimeAdiabaticResponse,
    infiniteTimeAdiabaticTransform_commutator_eq_susceptibility,
    adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
      system data _ _ ω η hη]

/-- The normalized response of a displacement derivative in a stationary state
is minus its displacement/source susceptibility per physical volume. The
unit-source contact cancels the lower integration boundary. -/
theorem displacementConductivity_eq
    (volume : PositiveVolume) (system : BoundedFreeSystem H)
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (D B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    finiteVolumeConductivityFromVectorPotential volume ω η
      (ResponseChannel.infiniteTimeAdiabaticResponse
          (ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1 D B 1)
          (freePropagatorGroup system)
          system.hbar expectation ω η) =
      -adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system)
        system.hbar expectation D B ω η / (volume.volume : ℂ) := by
  rw [ResponseChannel.infiniteTimeAdiabaticResponse_of_displacement
    _ system expectation hstationary D rfl
    (by simp only [ResponseChannel.ofDisplacement, Complex.ofReal_one, one_smul,
      QuantumTheory.ConservationLaw.heisenbergDerivation_apply,
      QuantumTheory.ConservationLaw.heisenbergScale]) ω η hη]
  change finiteVolumeConductivityFromVectorPotential volume ω η
    (-(Complex.I * (ω : ℂ) - (η : ℂ)) *
      adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system)
        system.hbar expectation D B ω η) = _
  have hz : Complex.I * (ω : ℂ) - (η : ℂ) = adiabaticElectricFieldFactor ω η := by
    rw [adiabaticElectricFieldFactor, sub_eq_add_neg, add_comm]
  rw [hz]
  exact finiteVolumeConductivityFromVectorPotential_neg_factor
    volume ω η (Or.inr (ne_of_gt hη)) _

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The normalized proper-current response is the sum of transport and source-moment
responses, including both contact variations. For angular momentum the source
moment is the torque dipole. The dipole is formed before applying the complex
Lie homomorphism `F`.
This includes one-body second quantization, which does not preserve products.
The realized Hamiltonian and perturbation are `F h` and `-a • F B`.
No local torque cancellation, thermodynamic or DC limit is asserted. -/
theorem properCurrentConductivity_eq_add
    {A : Type*} [Ring A] [Algebra ℂ A]
    (volume : PositiveVolume) (system : BoundedFreeSystem H)
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (F : A →ₗ⁅ℂ⁆ (H →L[ℂ] H)) (h X m B : A)
    (hH : system.hamiltonian.1 = F h) (ω η : ℝ) (hη : 0 < η) :
    let J := fun k : A => F (LinearMap.symmetrizedProduct (K := ℂ)
      (ConservationLaw.heisenbergDerivation system.hbar k X) m)
    let P := fun k : A => F (LinearMap.symmetrizedProduct (K := ℂ)
      X (ConservationLaw.heisenbergDerivation system.hbar k m))
    let σ := fun channel : ResponseChannel H =>
      finiteVolumeConductivityFromVectorPotential volume ω η
        (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
          system.hbar expectation ω η)
    σ (ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1
      (F (LinearMap.symmetrizedProduct (K := ℂ) X m)) (F B) 1) =
      σ { measured := J h, source := F B, observableVariation := J (-B) } +
      σ { measured := P h, source := F B, observableVariation := P (-B) } := by
  intro J P σ
  have hsplit (k : A) :
      ConservationLaw.heisenbergDerivation system.hbar (F k)
        (F (LinearMap.symmetrizedProduct (K := ℂ) X m)) = J k + P k := by
    rw [← ConservationLaw.map_heisenbergDerivation F]
    exact ConservationLaw.map_heisenbergDerivation_symmetrizedProduct
      F.toLinearMap system.hbar k X m
  have hcontact :
      ConservationLaw.heisenbergDerivation system.hbar (-(F B))
        (F (LinearMap.symmetrizedProduct (K := ℂ) X m)) = J (-B) + P (-B) := by
    simpa only [map_neg] using hsplit (-B)
  have hchannel :
      ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1
        (F (LinearMap.symmetrizedProduct (K := ℂ) X m)) (F B) 1 =
      { measured := J h + P h, source := F B, observableVariation := J (-B) + P (-B) } := by
    change ResponseChannel.mk
      (ConservationLaw.heisenbergDerivation system.hbar system.hamiltonian.1
        (F (LinearMap.symmetrizedProduct (K := ℂ) X m))) (F B)
      (((1 : ℝ) : ℂ) • ConservationLaw.heisenbergDerivation system.hbar (-(F B))
        (F (LinearMap.symmetrizedProduct (K := ℂ) X m))) = _
    rw [hH, Complex.ofReal_one, one_smul, hsplit h, hcontact]
  rw [hchannel]
  dsimp only [σ]
  let R := ResponseChannel.infiniteTimeAdiabaticResponseMeasuredLinearMap
    system expectation (F B) ω η hη
  change R ((J h, J (-B)) + (P h, P (-B))) *
      finiteVolumeConductivityNormalization volume ω η =
    R (J h, J (-B)) * finiteVolumeConductivityNormalization volume ω η +
      R (P h, P (-B)) * finiteVolumeConductivityNormalization volume ω η
  rw [map_add, add_mul]

/-- In a finite energy eigenbasis the same normalized displacement derivative
requires only the displacement/source Lehmann table, not a separate contact table. -/
theorem displacementConductivity_eq_finiteLehmannTable
    [Fintype ι] (volume : PositiveVolume) (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (D B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    finiteVolumeConductivityFromVectorPotential volume ω η
      (ResponseChannel.infiniteTimeAdiabaticResponse
          (ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1 D B 1)
          (freePropagatorGroup system)
          system.hbar (eigenbasisNormalizedFunctional system data) ω η) =
      -finiteLehmannTableResponse system.hbar ω η
        (finiteLehmannTableOfEigenbasis system data D B) / (volume.volume : ℂ) := by
  rw [displacementConductivity_eq volume system _
    (isStationary_eigenbasisNormalizedFunctional system data) D B ω η hη,
    finiteLehmannTableResponse_ofEigenbasis,
    adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries _ _ _ _ _ _ hη]

open Filter Topology in
/-- Static contact cancellation for the current obtained by differentiating a bounded
displacement. This is the finite-system analogue of Benfatto et al.,
arXiv:cond-mat/0407443, Eq. (2.20), with the contact included with its response sign.
Equal occupations at equal energies ensure regularity of the displacement susceptibility.
We take only the switching rate to zero at fixed zero frequency; this is neither a
momentum limit nor a claim about arbitrary current vertices or the DC conductivity. -/
theorem displacement_staticLehmann_add_contact_eq_zero
    [Finite ι] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (D B : H →L[ℂ] H)
    (hdeg : ∀ m n, data.energy m = data.energy n →
      data.probability m = data.probability n) :
    let channel := ResponseChannel.ofDisplacement system.hbar system.hamiltonian.1 D B 1
    eigenbasisLehmannSeries system data channel.measured B 0 0 +
      eigenbasisNormalizedFunctional system data channel.observableVariation = 0 := by
  intro channel
  letI := Fintype.ofFinite ι
  have hη : Tendsto (fun η : ℝ => (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Set.Ioi 0) (x := 0)).tendsto
  have hlimit (A : H →L[ℂ] H) :
      Tendsto (eigenbasisLehmannSeries system data A B 0) (𝓝[>] (0 : ℝ))
        (𝓝 (eigenbasisLehmannSeries system data A B 0 0)) := by
    have hreg := analyticAt_finiteLehmannTableComplexEnergyResponse
      (finiteLehmannTableOfEigenbasis system data A B) 0 (by
        intro m n
        by_cases h : data.energy m = data.energy n
        · exact Or.inl (hdeg m n h)
        · right
          rw [add_zero]
          change ((data.energy m - data.energy n : ℝ) : ℂ) ≠ 0
          exact_mod_cast sub_ne_zero.mpr h)
    have hz := (hη.const_mul (system.hbar : ℂ)).const_mul Complex.I
    simp only [mul_zero] at hz
    change Tendsto (fun η => eigenbasisLehmannSeries system data A B 0 η) _ _
    simpa only [← finiteLehmannTableResponse_ofEigenbasis,
      finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ system.hbar_pos.ne',
      Complex.ofReal_zero, mul_zero, zero_add, Function.comp_def] using
      hreg.continuousAt.tendsto.comp hz
  have hr := hη.mul (hlimit D)
  rw [zero_mul] at hr
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hlimit channel.measured).add tendsto_const_nhds)
    hr ?_
  filter_upwards [self_mem_nhdsWithin] with η hpos
  have h := ResponseChannel.infiniteTimeAdiabaticResponse_of_displacement
    channel system _ (isStationary_eigenbasisNormalizedFunctional system data) D rfl
    (by simp only [channel, ResponseChannel.ofDisplacement, Complex.ofReal_one, one_smul,
      QuantumTheory.ConservationLaw.heisenbergDerivation_apply,
      QuantumTheory.ConservationLaw.heisenbergScale])
    0 η hpos
  rw [ResponseChannel.infiniteTimeAdiabaticResponse,
    infiniteTimeAdiabaticTransform_commutator_eq_susceptibility,
    adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries _ _ _ _ _ _ hpos,
    adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries _ _ _ _ _ _ hpos,
    Complex.ofReal_zero, mul_zero, zero_sub, neg_neg] at h
  exact h

/-- The physical finite-eigenbasis channel conductivity admits the exact static-subtracted
Lehmann representation. The leftover static response, including the actual contact, is
kept explicit. Equal probabilities on degenerate energy levels suffice; no trace-level
Bastin identity or Ward identity is assumed. -/
theorem infiniteTimeAdiabaticResponse_conductivity_eq_subtractedLehmann
    [Fintype ι] (volume : PositiveVolume) (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι)
    (channel : ResponseChannel H) (ω η : ℝ) (hη : 0 < η)
    (hdeg : ∀ m n, data.energy m = data.energy n →
      data.probability m = data.probability n) :
    finiteVolumeConductivityFromVectorPotential volume ω η
      (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar (eigenbasisNormalizedFunctional system data) ω η) =
      (∑ mn : ι × ι,
        Complex.I * (system.hbar : ℂ) *
          ((data.probability mn.2 - data.probability mn.1 : ℝ) : ℂ) *
          inner ℂ (data.basis mn.1) (channel.measured (data.basis mn.2)) *
          inner ℂ (data.basis mn.2) (channel.source (data.basis mn.1)) /
          ((((data.energy mn.1 - data.energy mn.2 : ℝ) : ℂ)) *
            (((data.energy mn.1 - data.energy mn.2 : ℝ) : ℂ) +
              (system.hbar : ℂ) * (ω : ℂ) +
                Complex.I * ((system.hbar : ℂ) * (η : ℂ))))) / (volume.volume : ℂ) +
      (eigenbasisLehmannSeries system data channel.measured channel.source 0 0 +
        eigenbasisNormalizedFunctional system data channel.observableVariation) *
        finiteVolumeConductivityNormalization volume ω η := by
  rw [infiniteTimeAdiabaticResponse_conductivity_eq_finiteTable volume system data channel ω η hη]
  rw [finiteConductivityTableValue_eq_subtractedLehmann volume system.hbar ω η
    (finiteConductivityTableOfEigenbasis system data channel) system.hbar_pos hη hdeg]
  change _ + (finiteLehmannTableResponse system.hbar 0 0
      (finiteLehmannTableOfEigenbasis system data channel.measured channel.source) +
        eigenbasisNormalizedFunctional system data channel.observableVariation) *
      finiteVolumeConductivityNormalization volume ω η = _
  rw [finiteLehmannTableResponse_ofEigenbasis]
  simp only [finiteConductivityTableOfEigenbasis, finiteLehmannTableOfEigenbasis]

end
end QuantumTheory.Transport
