import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonGibbs

set_option linter.style.header false

/-!
# Coupling Taylor coefficients of finite-time Gibbs response

On a fixed compact observation window, the complex-coupling Gibbs commutator
is analytic with values in continuous functions, so the weighted lag integral
commutes with taking Taylor coefficients. This concerns the finite-window
response of [Panhans–Ortmann, Eqs. (1)–(3)](https://arxiv.org/pdf/2104.08608#page=2),
using the entire finite-dimensional orbit before taking any limit, as in
[Giuliani–Mastropietro–Porta, Eq. (6.4)](https://arxiv.org/pdf/1511.04047#page=43).
The Gibbs contact is added once. Neither a positive switching rate nor a
long-time bound is required for the finite-window coefficient formula.
-/

namespace SecondQuantization.Common

open QuantumTheory QuantumTheory.LinearResponse ContinuousLinearMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Complex-coupling lag kernel with the measured operator evolved forward
and the source fixed at time zero. Causality is imposed by integrating over
nonnegative lags, not by making the kernel itself discontinuous. -/
def finiteComplexGibbsLagKernel (K : H →L[ℂ] H) (β hbar : ℝ) (_hhbar : hbar ≠ 0)
    (channel : ResponseChannel H) (t : ℝ) : ℂ :=
  let z := Complex.I * (t : ℂ) / (hbar : ℂ)
  (Complex.I / (hbar : ℂ)) *
    (finiteComplexTimeConnectedTrace K channel.measured channel.source β z 0 -
      finiteComplexTimeConnectedTrace K channel.source channel.measured β 0 z)

private theorem finiteComplexGibbsLagKernel_eq_trace (K : H →L[ℂ] H) (β hbar : ℝ) (hhbar : hbar ≠ 0)
    (channel : ResponseChannel H) (t : ℝ) :
    let z := Complex.I * (t : ℂ) / (hbar : ℂ)
    let A := NormedSpace.exp (z • K) * channel.measured * NormedSpace.exp ((-z) • K)
    (finiteComplexGibbsLagKernel K β hbar hhbar channel t) =
      (Complex.I / (hbar : ℂ)) *
        finiteComplexGibbsFunctional K β (A * channel.source - channel.source * A) := by
  let z := Complex.I * (t : ℂ) / (hbar : ℂ)
  let A := NormedSpace.exp (z • K) * channel.measured * NormedSpace.exp ((-z) • K)
  let ω := finiteComplexGibbsFunctional K β
  let B₀ := NormedSpace.exp ((0 : ℂ) • K) * channel.source *
    NormedSpace.exp ((-(0 : ℂ)) • K)
  have hB : B₀ = channel.source := by simp [B₀]
  change (Complex.I / (hbar : ℂ)) * ((ω (A * B₀) - ω A * ω B₀) -
      (ω (B₀ * A) - ω B₀ * ω A)) = (Complex.I / (hbar : ℂ)) *
      ω (A * channel.source - channel.source * A)
  rw [hB, map_sub]
  ring

/-- On each finite window the complex Gibbs lag is continuous in time, even away
from self-adjoint Hamiltonians. This uses no bound as the observation time grows. -/
private theorem intervalIntegrable_finiteComplexGibbsLagKernel
    (K : H →L[ℂ] H) (β hbar : ℝ) (hhbar : hbar ≠ 0)
    (channel : ResponseChannel H) (ω η T : ℝ) :
    IntervalIntegrable (fun t => adiabaticFrequencyPhase ω η t *
      finiteComplexGibbsLagKernel K β hbar hhbar channel t) MeasureTheory.volume 0 T := by
  apply intervalIntegrable_adiabaticFrequencyPhase_mul
  apply Continuous.intervalIntegrable
  letI : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  have he : Continuous (NormedSpace.exp : (H →L[ℂ] H) → H →L[ℂ] H) := NormedSpace.exp_continuous
  have hf := (finiteComplexGibbsFunctional K β).continuous
  change Continuous (fun t => finiteComplexGibbsLagKernel K β hbar hhbar channel t)
  simp_rw [finiteComplexGibbsLagKernel_eq_trace]
  fun_prop

/-- The analytic continuation in coupling of the finite-time adiabatic
response, with a separate normalized contact expectation. The physical
interpretation below uses a nonnegative observation time and the
self-adjoint system's positive Planck constant. -/
def finiteComplexGibbsAdiabaticResponse (K : H →L[ℂ] H) (β hbar : ℝ) (hhbar : hbar ≠ 0)
    (channel : ResponseChannel H) (ω η T : ℝ) : ℂ :=
  finiteTimeAdiabaticTransform (finiteComplexGibbsLagKernel K β hbar hhbar channel) ω η T
      (intervalIntegrable_finiteComplexGibbsLagKernel K β hbar hhbar channel ω η T) +
    finiteComplexGibbsFunctional K β channel.observableVariation

omit [FiniteDimensional ℂ H] in
private theorem exp_continuousMap_apply {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (X : C(I, H →L[ℂ] H)) (s : I) :
    NormedSpace.exp X s = NormedSpace.exp (X s) := by
  let Op := H →L[ℂ] H
  let e : C(I, Op) →+* Op :=
    (Pi.evalRingHom (fun _ : I => Op) s).comp ContinuousMap.coeFnRingHom
  have he : Continuous e := (ContinuousMap.evalCLM ℂ s).continuous
  change e (NormedSpace.exp X) = _
  have hball : X ∈ Metric.eball (0 : C(I, Op)) (NormedSpace.expSeries ℂ C(I, Op)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  exact NormedSpace.map_exp_of_mem_ball e he _ hball

private def timeSmulCLM {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (c : C(I, ℂ)) : (H →L[ℂ] H) →L[ℂ] C(I, H →L[ℂ] H) :=
  ({ toFun := fun X => c • ContinuousMap.const I X
     map_add' := fun X Y => by
       apply ContinuousMap.ext
       intro s
       simp [ContinuousMap.smul_apply', smul_add]
     map_smul' := fun d X => by
       apply ContinuousMap.ext
       intro s
       simp only [ContinuousMap.smul_apply', ContinuousMap.smul_apply, ContinuousMap.const_apply,
         RingHom.id_apply]
       exact smul_comm _ _ _ } : (H →L[ℂ] H) →ₗ[ℂ] C(I, H →L[ℂ] H)).mkContinuous ‖c‖
       (fun X => (ContinuousMap.norm_smul_const c X).le)

/-- The fixed observation interval exchanges coupling Taylor coefficients
with its lag integral. The contact contributes its own coefficient and
is not multiplied by the lag phase. The only coupling hypotheses are
analyticity of the Hamiltonian and a nonzero partition trace at the center. -/
theorem analyticAt_and_coeff_finiteComplexGibbsAdiabaticResponse
    (K : ℂ → H →L[ℂ] H) (β hbar : ℝ) (hhbar : hbar ≠ 0) (channel : ResponseChannel H)
    (ω η : ℝ) {T : ℝ} (hT : 0 ≤ T) (hK : AnalyticAt ℂ K 0)
    (hZ : finiteDimensionalOperatorTrace (NormedSpace.exp ((-β) • K 0)) ≠ 0) (n : ℕ) :
    AnalyticAt ℂ (fun z => finiteComplexGibbsAdiabaticResponse (K z) β hbar hhbar channel ω η T) 0 ∧
    PowerSeries.coeff n (PowerSeries.taylorSeries
      (fun z => finiteComplexGibbsAdiabaticResponse (K z) β hbar hhbar channel ω η T)) =
      (∫ t in (0 : ℝ)..T, adiabaticFrequencyPhase ω η t * PowerSeries.coeff n
        (PowerSeries.taylorSeries (fun z => finiteComplexGibbsLagKernel (K z) β hbar hhbar channel t))) +
      PowerSeries.coeff n (PowerSeries.taylorSeries
        (fun z => finiteComplexGibbsFunctional (K z) β channel.observableVariation)) := by
  let I := Set.Icc (0 : ℝ) T
  let Op := H →L[ℂ] H
  let c : C(I, ℂ) := ⟨fun s => Complex.I * ((s : ℝ) : ℂ) / (hbar : ℂ), by fun_prop⟩
  let j : Op →L[ℂ] C(I, Op) := timeSmulCLM c
  let G (z : ℂ) := NormedSpace.exp (j (K z))
  let R (z : ℂ) := NormedSpace.exp (-(j (K z)))
  let A := ContinuousMap.const I channel.measured
  let B := ContinuousMap.const I channel.source
  let O (z : ℂ) := G z * A * R z
  let W (z : ℂ) := NormedSpace.exp ((-β) • K z)
  let tr : Op →L[ℂ] ℂ := finiteDimensionalOperatorTrace
  let Wc : Op →L[ℂ] C(I, Op) := timeSmulCLM (ContinuousMap.const I 1)
  let F (z : ℂ) : C(I, ℂ) :=
    ((Complex.I / (hbar : ℂ)) * gibbsGermWeight (tr (W z))) •
      (tr.compLeftContinuous ℂ I) (Wc (W z) * (O z * B - B * O z))
  have hJ : AnalyticAt ℂ (fun z => j (K z)) 0 := (j.analyticAt _).comp hK
  have hG : AnalyticAt ℂ G 0 := (NormedSpace.exp_analytic _).comp hJ
  have hR : AnalyticAt ℂ R 0 := (NormedSpace.exp_analytic _).comp hJ.neg
  have hO : AnalyticAt ℂ O 0 := (hG.mul analyticAt_const).mul hR
  have hW : AnalyticAt ℂ W 0 := by
    have hA : AnalyticAt ℂ (fun z => ((-β : ℝ) : ℂ) • K z) 0 :=
      (analyticAt_const (v := ((-β : ℝ) : ℂ))).fun_smul hK
    simpa only [W, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal,
      Function.comp_def] using (NormedSpace.exp_analytic _).comp hA
  have hF : AnalyticAt ℂ F 0 := by
    have hWO : AnalyticAt ℂ (fun z => Wc (W z) * (O z * B - B * O z)) 0 :=
      ((Wc.analyticAt _).comp hW).mul ((hO.mul analyticAt_const).sub (analyticAt_const.mul hO))
    have hn : AnalyticAt ℂ (fun z => gibbsGermWeight (tr (W z))) 0 :=
      analyticAt_gibbsGermWeight ((tr.analyticAt _).comp hW) hZ
    have hphase : AnalyticAt ℂ (fun _ : ℂ => Complex.I / (hbar : ℂ)) 0 := analyticAt_const
    exact (hphase.fun_mul hn).fun_smul
      (((tr.compLeftContinuous ℂ I).analyticAt _).comp hWO)
  have hMatch (z : ℂ) (t : I) : F z t = finiteComplexGibbsLagKernel (K z) β hbar hhbar channel t := by
    rw [finiteComplexGibbsLagKernel_eq_trace, finiteComplexGibbsFunctional_apply_germ]
    change ((Complex.I / (hbar : ℂ)) * gibbsGermWeight (tr (W z))) *
      tr ((Wc (W z)) t *
        ((G z t * A t * R z t) * B t - B t * (G z t * A t * R z t))) = _
    have hWc : Wc (W z) t = W z := by
      change (1 : ℂ) • W z = W z
      rw [one_smul]
    have hG' : G z t = NormedSpace.exp (c t • K z) := exp_continuousMap_apply _ _
    have hR' : R z t = NormedSpace.exp ((-c t) • K z) := by
      calc
        R z t = NormedSpace.exp ((-(j (K z))) t) := exp_continuousMap_apply _ _
        _ = _ := by
          change NormedSpace.exp (-(c t • K z)) = NormedSpace.exp ((-c t) • K z)
          rw [neg_smul]
    rw [hWc, hG', hR']
    change ((Complex.I / (hbar : ℂ)) * gibbsGermWeight (tr (W z))) *
      tr (W z * ((NormedSpace.exp (c t • K z) * channel.measured *
        NormedSpace.exp ((-c t) • K z)) * channel.source - channel.source *
        (NormedSpace.exp (c t • K z) * channel.measured * NormedSpace.exp ((-c t) • K z)))) = _
    simp only [c, ContinuousMap.coe_mk, tr, W]
    ring
  have hw : Continuous (adiabaticFrequencyPhase ω η) := by unfold adiabaticFrequencyPhase; fun_prop
  have _hint := PowerSeries.intervalIntegrable_of_continuousMap hT _ hw
    (fun z => finiteComplexGibbsLagKernel (K z) β hbar hhbar channel) F hMatch
  have _hcoef := PowerSeries.intervalIntegrable_taylorSeries_coeff hT _ hw
    (fun z => finiteComplexGibbsLagKernel (K z) β hbar hhbar channel) F hF hMatch n
  have hi := PowerSeries.analyticAt_and_coeff_taylorSeries_intervalIntegral hT _ hw _ F hF hMatch n
  have hc : AnalyticAt ℂ
      (fun z => finiteComplexGibbsFunctional (K z) β channel.observableVariation) 0 :=
    ((ContinuousLinearMap.apply ℂ ℂ channel.observableVariation).analyticAt _).comp
      (analyticAt_finiteComplexGibbsFunctional K β 0 hK hZ)
  change AnalyticAt ℂ ((fun z => ∫ t in (0 : ℝ)..T,
    adiabaticFrequencyPhase ω η t * finiteComplexGibbsLagKernel (K z) β hbar hhbar channel t) +
      (fun z => finiteComplexGibbsFunctional (K z) β channel.observableVariation)) 0 ∧ _
  refine ⟨hi.1.add hc, ?_⟩
  change PowerSeries.coeff n (PowerSeries.taylorSeries
    ((fun z => ∫ t in (0 : ℝ)..T, adiabaticFrequencyPhase ω η t *
      finiteComplexGibbsLagKernel (K z) β hbar hhbar channel t) +
      (fun z => finiteComplexGibbsFunctional (K z) β channel.observableVariation))) = _
  rw [PowerSeries.taylorSeries_add hi.1 hc, map_add, hi.2]

variable [Nontrivial H]

private theorem isStationary_finiteGibbs (system : BoundedFreeSystem H) (β : ℝ) :
    IsStationary (freePropagatorGroup system)
      (gibbsState system.hamiltonian β).expectation :=
  isStationary_expectation_of_commute_hamiltonian system _
    (commute_gibbsState_op _ β (Commute.refl _))

/-- At any compatible self-adjoint Hamiltonian the compact-window germ
evaluates to the actual finite-time response channel. Gibbs stationarity is
derived from commutation with the Hamiltonian; no spectral data are needed. -/
theorem finiteComplexGibbsAdiabaticResponse_eq_finiteTimeAdiabaticResponse
    (system : BoundedFreeSystem H) (β : ℝ) (channel : ResponseChannel H)
    (ω η : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    finiteComplexGibbsAdiabaticResponse system.hamiltonian.1 β system.hbar system.hbar_pos.ne' channel ω η T =
      channel.finiteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        (gibbsState system.hamiltonian β).expectation ω η T
        (intervalIntegrable_finiteTimeRetardedIntegrand system _ _ _ ω η T hT) := by
  let U := freePropagatorGroup system
  let ρ := (gibbsState system.hamiltonian β).expectation
  have hC : finiteComplexGibbsFunctional system.hamiltonian.1 β channel.observableVariation =
      ρ channel.observableVariation := by
    rw [finiteComplexGibbsFunctional_eq_gibbs_expectation]
  have hi := intervalIntegrable_finiteComplexGibbsLagKernel system.hamiltonian.1
    β system.hbar system.hbar_pos.ne' channel ω η T
  have hc := intervalIntegrable_finiteTimeCommutatorIntegrand system ρ channel.measured channel.source ω η T
  have hLag : finiteTimeAdiabaticTransform
      (finiteComplexGibbsLagKernel system.hamiltonian.1 β system.hbar system.hbar_pos.ne' channel) ω η T hi =
      finiteTimeAdiabaticTransform
        (fun t => commutatorSusceptibility U system.hbar ρ channel.measured channel.source t 0) ω η T hc := by
    unfold finiteTimeAdiabaticTransform
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have h := retardedKernel_eq_finiteComplexTimeConnectedTrace_sub system channel β t ht.1
    rw [ResponseChannel.retardedKernel, retardedSusceptibility_eq_commutatorSusceptibility_of_le
      U system.hbar ρ channel.measured channel.source ht.1] at h
    apply congrArg (adiabaticFrequencyPhase ω η t * ·)
    exact h.symm
  calc
    _ = _ + _ := congrArg₂ (· + ·) hLag hC
    _ = _ := (channel.finiteTimeAdiabaticResponse_eq_stationaryLag U system.hbar ρ
      (isStationary_finiteGibbs system β) ω η hT hc).symm

/-- At a physical Hamiltonian the compact part and the shifted half-line tail
reassemble the adiabatic response at the same positive rate. Only the
compact part is expanded above. The tail has no further contact. -/
theorem finiteComplexGibbsAdiabaticResponse_add_shiftedTail
    (system : BoundedFreeSystem H) (β : ℝ) (channel : ResponseChannel H)
    (ω η : ℝ) (hη : 0 < η) {T : ℝ} (hT : 0 ≤ T) :
    let U := freePropagatorGroup system
    let ρ := (gibbsState system.hamiltonian β).expectation
    finiteComplexGibbsAdiabaticResponse system.hamiltonian.1 β system.hbar system.hbar_pos.ne' channel ω η T +
      adiabaticFrequencyPhase ω η T *
        ResponseChannel.infiniteTimeAdiabaticResponse
          (ResponseChannel.fixed (heisenbergEvolution U T channel.measured) channel.source)
          U system.hbar ρ ω η (adiabaticIntegrable_of_bounded_pos system _ _ _ ω η hη).lag =
      channel.infiniteTimeAdiabaticResponse U system.hbar ρ ω η
        (adiabaticIntegrable_of_bounded_pos system _ _ _ ω η hη).lag := by
  dsimp only
  rw [finiteComplexGibbsAdiabaticResponse_eq_finiteTimeAdiabaticResponse system β channel ω η hT]
  exact channel.finiteTimeAdiabaticResponse_add_shiftedTail system _
    (isStationary_finiteGibbs system β) ω η hη hT

end

end SecondQuantization.Common
