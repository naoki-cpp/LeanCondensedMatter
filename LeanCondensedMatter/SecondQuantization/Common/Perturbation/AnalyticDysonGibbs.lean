import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonInsertion
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.QuantumTheory.DensityOperator.Diagonal
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Dynamics
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Matsubara
import LeanCondensedMatter.QuantumTheory.Gibbs.HeatOperator
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime

set_option linter.style.header false

/-!
# Hilbert-space Gibbs interpretation of finite Dyson traces

The normed coordinate and Euclidean Hilbert realizations transport the
same algebraic endomorphisms. For a self-adjoint interacting Hamiltonian,
the connected trace with its second insertion at zero is the canonical
Gibbs connected correlation used by the finite Lehmann response.

At finite dimension the two ordered thermal products extend in complex time.
Their real-time difference gives the causal commutator of
[Panhans–Ortmann, Eqs. (1)–(3)](https://arxiv.org/pdf/2104.08608#page=2),
with the source convention `H′ = -f B`. This is a time-domain identity, not
continuation of a zero-index Matsubara anomaly; compare the distinct ordered
correlations and the frequency subtraction in
[Watzenböck et al., Eqs. (10)–(13), (27)](https://arxiv.org/pdf/2112.02903#page=6).
-/

namespace SecondQuantization.Common

open QuantumTheory QuantumTheory.LinearResponse ContinuousLinearMap

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Config : Type*} [Fintype Config]

private def hilbertTransport : FiniteContinuousOperator Config ≃ₐ[ℂ]
    (FiniteHilbertFock Config →L[ℂ] FiniteHilbertFock Config) :=
  (finiteContinuousOperatorAlgEquiv (Config := Config)).symm.trans finiteHilbertOperatorAlgEquiv

private theorem hilbertTransport_apply (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    hilbertTransport (finiteContinuousOperatorAlgEquiv A) = finiteHilbertOperatorAlgEquiv A := by
  simp [hilbertTransport]

private theorem trace_eq_trace_hilbertTransport (X : FiniteContinuousOperator Config) :
    finiteDimensionalOperatorTrace X = finiteDimensionalOperatorTrace (hilbertTransport X) := by
  obtain ⟨Y, rfl⟩ := finiteContinuousOperatorAlgEquiv.surjective X
  rw [hilbertTransport_apply, finiteDimensionalOperatorTrace_finiteContinuousOperator,
    finiteDimensionalOperatorTrace_apply]
  exact (LinearMap.trace_map ((finiteHilbertFockEquiv (Config := Config)).conjAlgEquiv ℂ) Y).symm

private theorem hilbertTransport_exp_interacting
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (lam : ℂ) (t : ℝ) :
    hilbertTransport (NormedSpace.exp ((-t) • continuousInteractingHamiltonian energy V lam)) =
      NormedSpace.exp ((-t) • finiteHilbertOperatorAlgEquiv
        (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) := by
  letI : NormedAlgebra ℚ (FiniteContinuousOperator Config) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (FiniteHilbertFock Config →L[ℂ] FiniteHilbertFock Config) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have he : Continuous (hilbertTransport (Config := Config)) :=
    (hilbertTransport (Config := Config)).toLinearMap.continuous_of_finiteDimensional
  rw [NormedSpace.map_exp _ he]
  simp only [continuousInteractingHamiltonian, continuousDiagonalHamiltonian,
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_add, hilbertTransport_apply]

private theorem hilbertTransport_exp
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (lam : ℂ) (H : Observable (FiniteHilbertFock Config))
    (hH : H.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) (t : ℝ) :
    hilbertTransport (NormedSpace.exp ((-t) • continuousInteractingHamiltonian energy V lam)) =
      gibbsOp H t := by
  rw [hilbertTransport_exp_interacting, gibbsOp_eq_exp, hH]

/-- At a self-adjoint interacting Hamiltonian, the normalized one-insertion
trace is the canonical Gibbs expectation of the same Hilbert operator. -/
theorem analyticNormalizedOneInsertionTrace_eq_gibbs_expectation
    [Nonempty Config] (energy : Config → ℝ)
    (V A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β : ℝ) (lam : ℂ)
    (H : Observable (FiniteHilbertFock Config))
    (hH : H.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) :
    analyticNormalizedOneInsertionTrace energy V (finiteContinuousOperatorAlgEquiv A) β lam =
      (gibbsState H β).expectation (finiteHilbertOperatorAlgEquiv A) := by
  simp only [analyticNormalizedOneInsertionTrace, analyticDysonPartitionFunction,
    gibbsState_expectation_eq_trace_mul_inv, trace_eq_trace_hilbertTransport, map_mul,
    hilbertTransport_exp energy V lam H hH, hilbertTransport_apply]

/-- The connected thermal trace with the source at zero time is the
canonical Gibbs connected correlation of the corresponding Hilbert operators.
Self-adjointness is required of the supplied interacting Hamiltonian;
no spectral basis, contact convention or frequency limit is assumed. -/
theorem analyticConnectedTwoInsertionTrace_zero_eq_gibbs_connectedCorrelation
    [Nonempty Config] (energy : Config → ℝ)
    (V A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β τ : ℝ) (lam : ℂ)
    (H : Observable (FiniteHilbertFock Config))
    (hH : H.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) :
    analyticConnectedTwoInsertionTrace energy V
      (finiteContinuousOperatorAlgEquiv A) (finiteContinuousOperatorAlgEquiv B)
      β τ 0 lam =
      connectedCorrelation (fun X => (gibbsState H β).expectation X)
        (imaginaryTimeEvolution H τ (finiteHilbertOperatorAlgEquiv A))
        (finiteHilbertOperatorAlgEquiv B) := by
  have hcompose : gibbsOp H β * gibbsOp H (-τ) = gibbsOp H (β - τ) := by
    rw [gibbsOp_mul, sub_eq_add_neg]
  simp only [analyticConnectedTwoInsertionTrace, analyticDysonPartitionFunction,
    sub_zero, neg_zero, zero_smul, NormedSpace.exp_zero, mul_one, trace_eq_trace_hilbertTransport,
    map_mul, hilbertTransport_exp energy V lam H hH, hilbertTransport_apply,
    connectedCorrelation, imaginaryTimeEvolution, gibbsState_expectation_eq_trace_mul_inv,
    ← mul_assoc, hcompose]

section ComplexTime

variable {ℱ : Type*} [NormedAddCommGroup ℱ] [NormedSpace ℂ ℱ] [CompleteSpace ℱ]
  [FiniteDimensional ℂ ℱ]

/-- The ordinary finite Gibbs trace functional of a possibly complex Hamiltonian.
At a zero of the partition function the scalar inverse is totalized; no normalized
state is asserted there. -/
def finiteComplexGibbsFunctional (K : ℱ →L[ℂ] ℱ) (β : ℝ) :
    (ℱ →L[ℂ] ℱ) →L[ℂ] ℂ :=
  let W := NormedSpace.exp ((-β) • K)
  (finiteDimensionalOperatorTrace W)⁻¹ •
    finiteDimensionalOperatorTrace.comp ((ContinuousLinearMap.mul ℂ _) W)

omit [CompleteSpace ℱ] in
theorem finiteComplexGibbsFunctional_apply (K A : ℱ →L[ℂ] ℱ) (β : ℝ) :
    finiteComplexGibbsFunctional K β A =
      finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K) * A) *
        (finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K)))⁻¹ := by
  change (finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K)))⁻¹ *
    finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K) * A) = _
  exact mul_comm _ _

/-- The Gibbs state really is the restriction of the ordinary complex Gibbs
functional to a compatible self-adjoint Hamiltonian. -/
theorem finiteComplexGibbsFunctional_eq_gibbs_expectation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [Nontrivial H] (K : Observable H) (β : ℝ) (A : H →L[ℂ] H) :
    finiteComplexGibbsFunctional K.1 β A = (gibbsState K β).expectation A := by
  rw [finiteComplexGibbsFunctional_apply, ← gibbsOp_eq_exp,
    gibbsState_expectation_eq_trace_mul_inv]

/-- For a holomorphic Hamiltonian family, normalized Gibbs expectation is
holomorphic as a continuous linear functional wherever its partition trace
is nonzero. No analyticity of eigenvectors or eigenvalues is needed. -/
theorem analyticAt_finiteComplexGibbsFunctional
    (K : ℂ → ℱ →L[ℂ] ℱ) (β : ℝ) (lam : ℂ) (hK : AnalyticAt ℂ K lam)
    (hZ : finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K lam)) ≠ 0) :
    AnalyticAt ℂ (fun w => finiteComplexGibbsFunctional (K w) β) lam := by
  let Op := ℱ →L[ℂ] ℱ
  let tr : Op →L[ℂ] ℂ := finiteDimensionalOperatorTrace
  let F : Op →L[ℂ] Op →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ Op Op ℂ tr).comp (ContinuousLinearMap.mul ℂ Op)
  have hW : AnalyticAt ℂ (fun w => NormedSpace.exp ((-β) • K w)) lam := by
    have hc : AnalyticAt ℂ (fun _ : ℂ => ((-β : ℝ) : ℂ)) lam := analyticAt_const
    have hA : AnalyticAt ℂ (fun w => ((-β : ℝ) : ℂ) • K w) lam := hc.fun_smul hK
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
      Function.comp_def] using (NormedSpace.exp_analytic _).comp hA
  exact (((tr.analyticAt _).comp hW).inv hZ).fun_smul ((F.analyticAt _).comp hW)

/-- The actual complex Gibbs functional on the finite Hilbert realization is
the normalized Dyson insertion trace on the same operator. This is an
pointwise identity of totalized trace expressions, including at zeros of
the partition function. At those zeros it does not define a normalized
state or imply analyticity. -/
theorem finiteComplexGibbsFunctional_eq_analyticNormalizedOneInsertionTrace
    (energy : Config → ℝ) (V A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β : ℝ) (lam : ℂ) :
    finiteComplexGibbsFunctional (finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) β
      (finiteHilbertOperatorAlgEquiv A) =
      analyticNormalizedOneInsertionTrace energy V (finiteContinuousOperatorAlgEquiv A) β lam := by
  simp only [finiteComplexGibbsFunctional_apply, analyticNormalizedOneInsertionTrace,
    analyticDysonPartitionFunction, trace_eq_trace_hilbertTransport, map_mul,
    hilbertTransport_exp_interacting, hilbertTransport_apply]

/-- Each fixed-operator insertion in the actual affine finite Gibbs functional,
including the contact, has the normalized Dyson coefficient. The insertion
operator is fixed, but its normalized expectation can vary with coupling. Nonempty finite
configurations ensure a nonzero free partition function; no eigenbasis of the
perturbed generator or uniform coupling disk in a volume limit is asserted. -/
theorem hasFPowerSeriesAt_finiteComplexGibbsFunctional_affine_apply [Nonempty Config]
    (energy : Config → ℝ) (V A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    {β : ℝ} (hβ : 0 ≤ β) :
    let A' := finiteContinuousOperatorAlgEquiv A
    let S := PowerSeries.mk (dysonOneInsertionTraceCoeff energy V A' β 0) *
      (dysonTraceSeries energy β V)⁻¹
    HasFPowerSeriesAt (fun lam => finiteComplexGibbsFunctional (finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) β
      (finiteHilbertOperatorAlgEquiv A)) (.ofScalars ℂ fun n => PowerSeries.coeff n S) 0 := by
  simp only [finiteComplexGibbsFunctional_eq_analyticNormalizedOneInsertionTrace]
  exact hasFPowerSeriesAt_analyticNormalizedOneInsertionTrace energy V
    (finiteContinuousOperatorAlgEquiv A) hβ

private def complexTimeOrbit (K A : ℱ →L[ℂ] ℱ) (z : ℂ) : ℱ →L[ℂ] ℱ :=
  NormedSpace.exp (z • K) * A * NormedSpace.exp ((-z) • K)

omit [CompleteSpace ℱ] [FiniteDimensional ℂ ℱ] in
@[simp]
private theorem complexTimeOrbit_zero (K A : ℱ →L[ℂ] ℱ) : complexTimeOrbit K A 0 = A := by
  simp [complexTimeOrbit]

/-- Ordered connected continuation, with independent complex times in
inverse-energy units. The first argument remains on the left; the operation
does not impose time ordering, insert a contact, or take a frequency limit. -/
def finiteComplexTimeConnectedTrace (K A B : ℱ →L[ℂ] ℱ) (β : ℝ) (z w : ℂ) : ℂ :=
  connectedCorrelation (finiteComplexGibbsFunctional K β)
    (complexTimeOrbit K A z) (complexTimeOrbit K B w)

/-- The ordered complex-time trace is entire in its first time, even when
the second time is held at a nonreal value. -/
theorem analyticAt_finiteComplexTimeConnectedTrace
    (K A B : ℱ →L[ℂ] ℱ) (β : ℝ) (z w : ℂ) :
    AnalyticAt ℂ (fun x => finiteComplexTimeConnectedTrace K A B β x w) z := by
  let ω := finiteComplexGibbsFunctional K β
  have hL : AnalyticAt ℂ (fun x : ℂ => NormedSpace.exp (x • K)) z :=
    (NormedSpace.exp_analytic _).comp (analyticAt_id.smul analyticAt_const)
  have hR : AnalyticAt ℂ (fun x : ℂ => NormedSpace.exp ((-x) • K)) z :=
    (NormedSpace.exp_analytic _).comp (analyticAt_id.neg.smul analyticAt_const)
  have hA : AnalyticAt ℂ (fun x => complexTimeOrbit K A x) z :=
    (hL.mul analyticAt_const).mul hR
  exact ((ω.analyticAt _).comp (hA.mul analyticAt_const)).sub
    (((ω.analyticAt _).comp hA).mul analyticAt_const)

end ComplexTime

private theorem complexTimeOrbit_real_eq_heisenberg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (system : BoundedFreeSystem H) (A : H →L[ℂ] H) (t : ℝ) :
    complexTimeOrbit system.hamiltonian.1 A (Complex.I * (t : ℂ) / (system.hbar : ℂ)) =
      heisenbergEvolution (freePropagatorGroup system) t A := by
  have hep (s : ℝ) : NormedSpace.exp
      ((-(Complex.I * (s : ℂ) / (system.hbar : ℂ))) • system.hamiltonian.1) =
      freePropagator system s := by
    have hcoef : -(Complex.I * (s : ℂ) / (system.hbar : ℂ)) =
        (s : ℂ) * (-(Complex.I / (system.hbar : ℂ))) := by ring
    rw [freePropagator_eq_exp, schrodingerGenerator, smul_smul, hcoef]
  rw [complexTimeOrbit, heisenbergEvolution_freePropagatorGroup_apply, ← hep (-t), ← hep t]
  simp only [Complex.ofReal_neg, mul_neg, neg_div, neg_neg]

/-- At a physical real time, the difference of the two ordered connected traces
is the finite retarded channel kernel after imposing causality. The two products
of Gibbs means cancel; the explicit source-variation contact is separate. -/
theorem retardedKernel_eq_finiteComplexTimeConnectedTrace_sub {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [Nontrivial H] (system : BoundedFreeSystem H) (channel : ResponseChannel H)
    (β t : ℝ) (ht : 0 ≤ t) :
    let z := Complex.I * (t : ℂ) / (system.hbar : ℂ)
    channel.retardedKernel (freePropagatorGroup system) system.hbar
      (gibbsState system.hamiltonian β).toNormalizedFunctional t 0 =
      (Complex.I / (system.hbar : ℂ)) *
        (finiteComplexTimeConnectedTrace system.hamiltonian.1 channel.measured channel.source β z 0 -
          finiteComplexTimeConnectedTrace system.hamiltonian.1 channel.source channel.measured β 0 z) := by
  dsimp only [ResponseChannel.retardedKernel]
  rw [retardedSusceptibility_eq_commutatorSusceptibility_of_le _ _ _ _ _ ht]
  simp only [commutatorSusceptibility, heisenbergEvolution_zero, finiteComplexTimeConnectedTrace,
    complexTimeOrbit_zero, complexTimeOrbit_real_eq_heisenberg, connectedCorrelation,
    finiteComplexGibbsFunctional_eq_gibbs_expectation, DensityOperator.toNormalizedFunctional_apply]
  congr 1
  change (gibbsState system.hamiltonian β).expectation (_ - _) = _
  rw [map_sub]
  ring

/-- The same entire ordered branch restricts on the imaginary-time axis to
the existing two-insertion Dyson trace with second insertion at zero.
The nonnegative ordered interval used for its Dyson coefficients remains
unmodified. -/
theorem analyticConnectedTwoInsertionTrace_zero_eq_finiteComplexTimeConnectedTrace
    [Nonempty Config] (energy : Config → ℝ)
    (V A B : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β τ : ℝ) (lam : ℂ)
    (H : Observable (FiniteHilbertFock Config))
    (hH : H.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V)) :
    analyticConnectedTwoInsertionTrace energy V
      (finiteContinuousOperatorAlgEquiv A) (finiteContinuousOperatorAlgEquiv B) β τ 0 lam =
      finiteComplexTimeConnectedTrace H.1
        (finiteHilbertOperatorAlgEquiv A) (finiteHilbertOperatorAlgEquiv B) β (τ : ℂ) 0 := by
  rw [analyticConnectedTwoInsertionTrace_zero_eq_gibbs_connectedCorrelation energy V A B β τ lam H hH]
  have horbit : complexTimeOrbit H.1 (finiteHilbertOperatorAlgEquiv A) (τ : ℂ) =
      imaginaryTimeEvolution H τ (finiteHilbertOperatorAlgEquiv A) := by
    simp only [complexTimeOrbit, imaginaryTimeEvolution, gibbsOp_eq_exp, neg_neg,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_neg]
  simp only [finiteComplexTimeConnectedTrace, complexTimeOrbit_zero, connectedCorrelation,
    finiteComplexGibbsFunctional_eq_gibbs_expectation, horbit]

/-- On the entire integer Matsubara grid, the integrated connected trace
plus the normalized contact is the channel's complex-energy response
plus the static covariance at zero index. The covariance includes every
equal-energy pair, rather than only diagonal matrix elements. -/
theorem integral_analyticConnectedTwoInsertionTrace_add_oneInsertion_eq_complexEnergyResponse_add_zeroMode
    [Nonempty Config] {ι : Type*} [Fintype ι] [Nonempty ι]
    (energy : Config → ℝ) (V A B C : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (β : ℝ) (hβ : β ≠ 0) (n : ℤ) (lam : ℂ)
    (system : BoundedFreeSystem (FiniteHilbertFock Config))
    (hH : system.hamiltonian.1 = finiteHilbertOperatorAlgEquiv
      (Finsupp.diagonalOperator (fun c => (energy c : ℂ)) + lam • V))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m)
    (channel : ResponseChannel (FiniteHilbertFock Config))
    (hA : channel.measured = finiteHilbertOperatorAlgEquiv A)
    (hB : channel.source = finiteHilbertOperatorAlgEquiv B)
    (hC : channel.observableVariation = finiteHilbertOperatorAlgEquiv C) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      analyticConnectedTwoInsertionTrace energy V (finiteContinuousOperatorAlgEquiv A)
        (finiteContinuousOperatorAlgEquiv B) β τ 0 lam) +
      analyticNormalizedOneInsertionTrace energy V (finiteContinuousOperatorAlgEquiv C) β lam =
      channel.finiteComplexEnergyResponse system data (Complex.I * (ν : ℂ)) +
        (if n = 0 then (β : ℂ) else 0) *
          (finiteLehmannTableOfEigenbasis system data channel.measured channel.source).zeroModeCovariance := by
  have hc : analyticNormalizedOneInsertionTrace energy V (finiteContinuousOperatorAlgEquiv C) β lam =
      eigenbasisNormalizedFunctional system data channel.observableVariation := by
    rw [analyticNormalizedOneInsertionTrace_eq_gibbs_expectation energy V C β lam
      system.hamiltonian hH, ← hC, gibbsState_eq_eigenbasisGibbsDensityOperator
      system.hamiltonian β data.basis data.energy (eigenbasisGibbsSummable_of_finite data.energy β)
      data.hamiltonian_apply_basis, eigenbasisNormalizedFunctional_apply]
    apply DensityOperator.expectation_eq_tsum_diagonal
    intro i
    rw [eigenbasisGibbsDensityOperator_apply_basis, hp]
  dsimp only
  simp_rw [analyticConnectedTwoInsertionTrace_zero_eq_gibbs_connectedCorrelation
    energy V A B β _ lam system.hamiltonian hH]
  rw [gibbsState_eq_eigenbasisGibbsDensityOperator system.hamiltonian β
    data.basis data.energy (eigenbasisGibbsSummable_of_finite data.energy β)
    data.hamiltonian_apply_basis, ← hA, ← hB,
    integral_gibbs_connectedCorrelation_imaginaryTime_eq_response_add_zeroMode
      system data channel.measured channel.source β hβ n hp,
    hc, ResponseChannel.finiteComplexEnergyResponse]
  abel

end

end SecondQuantization.Common
