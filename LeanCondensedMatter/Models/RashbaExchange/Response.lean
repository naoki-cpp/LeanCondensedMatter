import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import LeanCondensedMatter.Models.RashbaExchange.Operator
import LeanCondensedMatter.Models.RashbaExchange.Current
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite Rashba-exchange anomalous-Hall response

The physical clean finite-broadening path uses the canonical traced Kubo–Bastin energy integral at
each momentum and integrates each ordered measured/source component over the explicit finite
physical-momentum disk. The stored continuum-measure normalization is attached exactly once, and
the common static Bastin–Středa trace prefactor is attached only when constructing the full physical
`ConductivityTensor`. Its Hall response is then the canonical antisymmetric
`ConductivityTensor.hallComponent` projection of that completed tensor.

The conventional Středa I primitive is an independent response kernel, and its antisymmetric
projection is the overlap contribution rather than the full physical Hall tensor. No phenomenological broadening factor is attached to the Berry
curvature, which remains independent clean-band data in `Model`. No cutoff-removal,
zero-broadening, weak-disorder, or universal-Hall-value statement is made here.
-/

namespace QuantumTheory.Models.RashbaExchange

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

/-- The explicit momentum normalization equals the canonical physical-momentum measure. -/
def UsesCanonicalMomentumMeasure (params : Parameters) [NeZero params.hbar] : Prop :=
  params.momentumMeasureNormalization = momentumMeasurePrefactor params.hbar

open Filter Topology
open InternalSpace ContinuousLinearMap

private theorem continuousH (params : Parameters) :
    Continuous (fun p : ℝ × ℝ => hamiltonianOperator params p.1 p.2) := by
  simp only [hamiltonianOperator, hamiltonian, kineticEnergy, pauliCombination_eq_components,
    rashbaPauliCoefficients, map_add, map_smul]
  fun_prop

private theorem continuousJ (params : Parameters) (i : Fin 2) :
    Continuous (fun p : ℝ × ℝ => currentBoundedOperator params i p.1 p.2) := by
  by_cases h : i = 0 <;>
    simp only [currentBoundedOperator, currentOperator, velocityOperator, h, ite_true, ite_false,
      map_smul, map_add, map_sub] <;> fun_prop

/-- The imaginary part stays off the spectrum throughout momentum and energy space. -/
private theorem continuousGreen (params : Parameters) (hη : 0 < params.broadening)
    (s : SpectralSide) :
    Continuous (fun q : (ℝ × ℝ) × ℝ =>
      spectralResolvent s (hamiltonianOperator params q.1.1 q.1.2) q.2 params.broadening) := by
  let V := EuclideanSpace ℂ (Fin 2)
  let A (q : (ℝ × ℝ) × ℝ) := algebraMap ℂ (V →L[ℂ] V)
    (spectralParameter s q.2 params.broadening) - hamiltonianOperator params q.1.1 q.1.2
  have hc : Continuous A := by
    have hH := (continuousH params).comp (continuous_fst (Y := ℝ))
    unfold A
    simp only [Algebra.algebraMap_eq_smul_one, spectralParameter, spectralParameterOfRegulator]
    exact Continuous.sub (by fun_prop) hH
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hu : IsUnit (A q) := spectrum.notMem_iff.mp
    (spectralParameterOfRegulator_not_mem_spectrum _
      (hamiltonianOperator_isSelfAdjoint params q.1.1 q.1.2) q.2 _ (s.regulator_ne_zero hη.ne'))
  have hi : ContinuousAt Ring.inverse (A q) := NormedRing.inverse_continuousAt hu.unit
  exact hi.comp hc.continuousAt

private def bastinTrace (params : Parameters) (i j : Fin 2) (q : (ℝ × ℝ) × ℝ) :=
  regularizedBastinTraceIntegrand (hamiltonianOperator params q.1.1 q.1.2)
    (currentBoundedOperator params i q.1.1 q.1.2) (currentBoundedOperator params j q.1.1 q.1.2)
    q.2 params.broadening

private theorem continuous_bastinTrace (params : Parameters) (i j : Fin 2)
    (hη : 0 < params.broadening) : Continuous (bastinTrace params i j) := by
  have hR := continuousGreen params hη .retarded
  have hA := continuousGreen params hη .advanced
  have hi := (continuousJ params i).comp (continuous_fst (Y := ℝ))
  have hj := (continuousJ params j).comp (continuous_fst (Y := ℝ))
  apply (finiteDimensionalOperatorTrace (H := EuclideanSpace ℂ (Fin 2))).continuous.comp
    (f := fun q : (ℝ × ℝ) × ℝ => regularizedBastinOperatorIntegrand
      (hamiltonianOperator params q.1.1 q.1.2) (currentBoundedOperator params i q.1.1 q.1.2)
      (currentBoundedOperator params j q.1.1 q.1.2) q.2 params.broadening)
  exact (((hi.mul (hR.pow 2)).mul hj).sub ((hj.mul (hA.pow 2)).mul hi)).mul (hR.sub hA)

theorem intervalIntegrable_weighted_bastinTrace (params : Parameters) (i j : Fin 2)
    (px py a b : ℝ) (f : ℝ → ℂ) (hη : 0 < params.broadening)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun E => f E * regularizedBastinTraceIntegrand
      (hamiltonianOperator params px py) (currentBoundedOperator params i px py)
      (currentBoundedOperator params j px py) E params.broadening) volume a b :=
  hf.mul_continuousOn ((continuous_bastinTrace params i j hη).comp
    (show Continuous fun E : ℝ => ((px, py), E) by fun_prop)).continuousOn

/-- Exact clean finite-broadening conventional Středa I primitive. -/
noncomputable def cleanSurfaceHallPointKernel
    (params : Parameters) (measured source : Fin 2) (px py : ℝ)
    (_hη : 0 < params.broadening) : ℂ :=
  regularizedStredaSurfacePrimitiveTrace
    (hamiltonianOperator params px py)
    (currentBoundedOperator params measured px py) (currentBoundedOperator params source px py)
    params.chemicalPotential params.broadening

/-- Full finite-broadening Bastin response at one momentum point over an explicit finite energy
window. Unlike the surface primitive above, this is the complete canonical traced Bastin energy
integral and therefore retains both the conventional I and II contributions. -/
noncomputable def cleanBastinPointResponse
    (params : Parameters) (measured source : Fin 2) (px py : ℝ)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) : ℂ :=
  have _hi := intervalIntegrable_weighted_bastinTrace params measured source px py
    lowerEnergy upperEnergy occupation hη hocc
  regularizedTracedBastinEnergyIntegral
    (hamiltonianOperator params px py)
    (currentBoundedOperator params measured px py)
    (currentBoundedOperator params source px py)
    params.broadening lowerEnergy upperEnergy occupation

/-- Ordered Hall projection of the full finite-broadening Bastin response. -/
noncomputable def antisymmetricCleanBastinPointResponse
    (params : Parameters) (measured source : Fin 2) (px py : ℝ)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) : ℂ :=
  (1 / 2 : ℂ) *
    (cleanBastinPointResponse params measured source px py lowerEnergy upperEnergy occupation hη hocc -
      cleanBastinPointResponse params source measured px py lowerEnergy upperEnergy occupation hη hocc)

theorem antisymmetricCleanBastinPointResponse_swap
    (params : Parameters) (measured source : Fin 2) (px py : ℝ)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) :
    antisymmetricCleanBastinPointResponse params source measured px py
        lowerEnergy upperEnergy occupation hη hocc =
      -antisymmetricCleanBastinPointResponse params measured source px py
        lowerEnergy upperEnergy occupation hη hocc := by
  unfold antisymmetricCleanBastinPointResponse
  rw [← mul_neg, neg_sub]

/-- With zero Rashba coupling the two current vertices are scalar identity operators, so exchanging
the measured and source directions leaves the full finite-broadening Bastin response unchanged. -/
theorem cleanBastinPointResponse_rashba_zero_swap
    (params : Parameters) (measured source : Fin 2) (px py : ℝ)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy)
    (hAlpha : params.rashbaVelocity = 0) :
    cleanBastinPointResponse params measured source px py
        lowerEnergy upperEnergy occupation hη hocc =
      cleanBastinPointResponse params source measured px py
        lowerEnergy upperEnergy occupation hη hocc := by
  have _hi := intervalIntegrable_weighted_bastinTrace params measured source px py
    lowerEnergy upperEnergy occupation hη hocc
  have _hj := intervalIntegrable_weighted_bastinTrace params source measured px py
    lowerEnergy upperEnergy occupation hη hocc
  unfold cleanBastinPointResponse regularizedTracedBastinEnergyIntegral
  apply intervalIntegral.integral_congr
  intro energy _
  apply congrArg (fun z : ℂ => occupation energy * z)
  rw [currentBoundedOperator_rashba_zero params measured px py hAlpha,
    currentBoundedOperator_rashba_zero params source px py hAlpha]
  simp only [regularizedBastinTraceIntegrand, regularizedBastinOperatorIntegrand,
    bastinOperatorKernelFromPropagators, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul, mul_comm]

/-- The full finite-broadening Hall projection vanishes pointwise when the Rashba coupling is zero. -/
@[simp] theorem antisymmetricCleanBastinPointResponse_rashba_zero
    (params : Parameters) (measured source : Fin 2) (px py : ℝ)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy)
    (hAlpha : params.rashbaVelocity = 0) :
    antisymmetricCleanBastinPointResponse params measured source px py
        lowerEnergy upperEnergy occupation hη hocc = 0 := by
  unfold antisymmetricCleanBastinPointResponse
  rw [cleanBastinPointResponse_rashba_zero_swap
    params measured source px py lowerEnergy upperEnergy occupation hη hocc hAlpha]
  ring

/-- Ordered Hall projection of the clean point response. Antisymmetry is algebraic and therefore
does not assume a rotational symmetry or a limiting procedure. -/
noncomputable def antisymmetricCleanSurfaceHallPointKernel
    (params : Parameters) (measured source : Fin 2) (px py : ℝ)
    (hη : 0 < params.broadening) : ℂ :=
  (1 / 2 : ℂ) *
    (cleanSurfaceHallPointKernel params measured source px py hη -
      cleanSurfaceHallPointKernel params source measured px py hη)

@[simp] theorem antisymmetricCleanSurfaceHallPointKernel_self
    (params : Parameters) (direction : Fin 2) (px py : ℝ) (hη : 0 < params.broadening) :
    antisymmetricCleanSurfaceHallPointKernel params direction direction px py hη = 0 := by
  simp [antisymmetricCleanSurfaceHallPointKernel]

private theorem continuous_surface (params : Parameters) (i j : Fin 2) (hη : 0 < params.broadening) :
    Continuous (fun p : ℝ × ℝ => cleanSurfaceHallPointKernel params i j p.1 p.2 hη) := by
  have hR := (continuousGreen params hη .retarded).comp
    (show Continuous fun p : ℝ × ℝ => (p, params.chemicalPotential) by fun_prop)
  have hA := (continuousGreen params hη .advanced).comp
    (show Continuous fun p : ℝ × ℝ => (p, params.chemicalPotential) by fun_prop)
  have hi := continuousJ params i
  have hj := continuousJ params j
  simp only [Function.comp_def] at hR hA
  simp only [cleanSurfaceHallPointKernel, regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen,
    retardedResolvent, advancedResolvent, suppliedGreenStredaIPrimitiveTraceKernel,
    sameSideVertexTraceRemainder, twoGreenVertexTraceKernel]
  fun_prop

/-- An integrable occupation is enough. On each compact momentum neighbourhood the
continuous operator trace has one bound for the whole closed energy window. -/
private theorem continuous_pointResponse (params : Parameters) (i j : Fin 2)
    (a b : ℝ) (f : ℝ → ℂ) (hη : 0 < params.broadening) (hf : IntervalIntegrable f volume a b) :
    Continuous (fun p : ℝ × ℝ => cleanBastinPointResponse params i j p.1 p.2 a b f hη hf) := by
  have h := continuous_bastinTrace params i j hη
  have hi (p : ℝ × ℝ) : IntervalIntegrable (fun E => f E * bastinTrace params i j (p, E))
      volume a b := intervalIntegrable_weighted_bastinTrace params i j p.1 p.2 a b f hη hf
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨U, hU, hu⟩ := exists_compact_mem_nhds p
  obtain ⟨C, hC⟩ := (hU.prod (isCompact_uIcc (a := a) (b := b))).bddAbove_image h.norm.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun p E => f E * bastinTrace params i j (p, E)) (bound := fun E => ‖f E‖ * C)
    (μ := volume) (a := a) (b := b) ?_ ?_ (hf.norm.mul_const C) ?_
  · exact Eventually.of_forall fun q => (hi q).def'.aestronglyMeasurable
  · filter_upwards [hu] with q hq
    filter_upwards with E hE
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact hC (Set.mem_image_of_mem _ (Set.mk_mem_prod hq (Set.Ioc_subset_Icc_self hE)))
  · filter_upwards with E _
    exact (continuous_const.mul
      (h.comp (show Continuous fun q : ℝ × ℝ => (q, E) by fun_prop))).continuousAt

private def diskSection (P : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :=
  if x ^ 2 + y ^ 2 ≤ P ^ 2 then f x y else 0

private theorem diskSection_integrable (P : ℝ) (f : ℝ → ℝ → ℂ) (hf : Continuous (Function.uncurry f))
    (x : ℝ) : IntervalIntegrable (diskSection P f x) volume (-P) P := by
  have hc : Continuous (f x) := hf.comp (show Continuous fun y : ℝ => (x, y) by fun_prop)
  have hd : MeasurableSet {y : ℝ | x ^ 2 + y ^ 2 ≤ P ^ 2} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  exact intervalIntegrable_iff.mpr ((hc.intervalIntegrable (-P) P).def'.indicator hd)

private theorem diskOuter_integrable (P : ℝ) (f : ℝ → ℝ → ℂ) (hf : Continuous (Function.uncurry f)) :
    have _hi := diskSection_integrable P f hf
    IntervalIntegrable (fun x => ∫ y in (-P)..P, diskSection P f x y) volume (-P) P := by
  intro hi
  let s := Ι (-P) P
  have hd : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ P ^ 2} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have h : IntegrableOn (fun q : ℝ × ℝ => diskSection P f q.1 q.2) (s ×ˢ s) := by
    apply IntegrableOn.mono_set ((hf.continuousOn.integrableOn_compact
      ((isCompact_uIcc (a := -P) (b := P)).prod isCompact_uIcc)).indicator hd)
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have _hi' (x : ℝ) : Integrable (diskSection P f x) (volume.restrict s) := (hi x).def'
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact intervalIntegrable_iff.mpr (h.integral_prod_left.smul _)

/-- Integrate the point response over the closed physical disk. The bounding
square only cuts out the domain of integration. -/
private def integrateResponse (params : Parameters) (f : ℝ → ℝ → ℂ)
    (hf : Continuous (Function.uncurry f)) : ℂ :=
  have _hi := diskSection_integrable params.momentumCutoff f hf
  have _ho := diskOuter_integrable params.momentumCutoff f hf
  (params.momentumMeasureNormalization : ℂ) *
    ∫ x : ℝ in (-params.momentumCutoff)..params.momentumCutoff,
      ∫ y : ℝ in (-params.momentumCutoff)..params.momentumCutoff,
        diskSection params.momentumCutoff f x y

private theorem integrateResponse_congr (params : Parameters) {f g : ℝ → ℝ → ℂ}
    {hf : Continuous (Function.uncurry f)} {hg : Continuous (Function.uncurry g)}
    (h : ∀ x y, f x y = g x y) : integrateResponse params f hf = integrateResponse params g hg := by
  obtain rfl : f = g := funext fun x => funext (h x)
  rfl

private theorem integrateResponse_neg (params : Parameters) (f : ℝ → ℝ → ℂ)
    (hf : Continuous (Function.uncurry f)) :
    integrateResponse params (fun x y => -f x y) hf.neg = -integrateResponse params f hf := by
  let P := params.momentumCutoff
  have _hi := diskSection_integrable P f hf
  have _ho := diskOuter_integrable P f hf
  have _hi' := diskSection_integrable P (fun x y => -f x y) hf.neg
  have _ho' := diskOuter_integrable P (fun x y => -f x y) hf.neg
  have hn (x y : ℝ) : diskSection P (fun a b => -f a b) x y = -diskSection P f x y := by
    unfold diskSection
    split <;> simp
  dsimp only [P] at hn
  simp only [integrateResponse, hn, intervalIntegral.integral_neg, mul_neg]

/-- Finite-cutoff raw Hall response over the bounding square, with the disk restriction enforced
pointwise. The physical-momentum measure normalization is attached exactly once. -/
noncomputable def finiteCutoffSurfaceHallResponseComponent
    (params : Parameters) (measured source : Fin 2) (hη : 0 < params.broadening) : ℂ :=
  integrateResponse params (fun x y =>
    antisymmetricCleanSurfaceHallPointKernel params measured source x y hη)
    (by
      exact continuous_const.mul ((continuous_surface params measured source hη).sub
        (continuous_surface params source measured hη)))

theorem finiteCutoffSurfaceHallResponseComponent_swap
    (params : Parameters) (measured source : Fin 2) (hη : 0 < params.broadening) :
    finiteCutoffSurfaceHallResponseComponent params source measured hη =
      -finiteCutoffSurfaceHallResponseComponent params measured source hη := by
  unfold finiteCutoffSurfaceHallResponseComponent
  refine Eq.trans ?_ (integrateResponse_neg params _ _)
  apply integrateResponse_congr
  intro px py
  unfold antisymmetricCleanSurfaceHallPointKernel
  rw [← mul_neg, neg_sub]

/-- Finite-cutoff ordered Bastin response component before physical conductivity normalization. -/
noncomputable def finiteCutoffBastinResponseComponent
    (params : Parameters) (measured source : Fin 2)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) : ℂ :=
  integrateResponse params (fun px py =>
    cleanBastinPointResponse params measured source px py lowerEnergy upperEnergy occupation hη hocc)
    (continuous_pointResponse params measured source lowerEnergy upperEnergy occupation hη hocc)

/-- Zero Rashba coupling makes the complete finite-cutoff ordered Bastin response symmetric. -/
theorem finiteCutoffBastinResponseComponent_rashba_zero_swap
    (params : Parameters) (measured source : Fin 2)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy)
    (hAlpha : params.rashbaVelocity = 0) :
    finiteCutoffBastinResponseComponent params source measured
        lowerEnergy upperEnergy occupation hη hocc =
      finiteCutoffBastinResponseComponent params measured source
        lowerEnergy upperEnergy occupation hη hocc := by
  unfold finiteCutoffBastinResponseComponent
  apply integrateResponse_congr
  intro px py
  exact cleanBastinPointResponse_rashba_zero_swap
    params source measured px py lowerEnergy upperEnergy occupation hη hocc hAlpha

/-- Derived finite-cutoff Hall response, defined only after the ordered response components have
been assembled. -/
noncomputable def finiteCutoffBastinHallResponseComponent
    (params : Parameters) (measured source : Fin 2)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) : ℂ :=
  (1 / 2 : ℂ) *
    (finiteCutoffBastinResponseComponent params measured source
        lowerEnergy upperEnergy occupation hη hocc -
      finiteCutoffBastinResponseComponent params source measured
        lowerEnergy upperEnergy occupation hη hocc)

theorem finiteCutoffBastinHallResponseComponent_swap
    (params : Parameters) (measured source : Fin 2)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) :
    finiteCutoffBastinHallResponseComponent params source measured
        lowerEnergy upperEnergy occupation hη hocc =
      -finiteCutoffBastinHallResponseComponent params measured source
        lowerEnergy upperEnergy occupation hη hocc := by
  unfold finiteCutoffBastinHallResponseComponent
  rw [← mul_neg, neg_sub]

/-- The finite-cutoff Hall response vanishes when the Rashba coupling is zero. -/
@[simp] theorem finiteCutoffBastinHallResponseComponent_rashba_zero
    (params : Parameters) (measured source : Fin 2)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy)
    (hAlpha : params.rashbaVelocity = 0) :
    finiteCutoffBastinHallResponseComponent params measured source
        lowerEnergy upperEnergy occupation hη hocc = 0 := by
  unfold finiteCutoffBastinHallResponseComponent
  rw [finiteCutoffBastinResponseComponent_rashba_zero_swap
    params measured source lowerEnergy upperEnergy occupation hη hocc hAlpha]
  ring

/-- Physical finite-cutoff ordered conductivity component obtained only after the full Bastin
energy response and finite momentum integral have both been assembled. -/
noncomputable def finiteCutoffBastinConductivityComponent
    (params : Parameters) (measured source : Fin 2)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) : ℂ :=
  ((bastinStredaTraceConductivityPrefactor params.hbar : ℝ) : ℂ) *
    finiteCutoffBastinResponseComponent params measured source
      lowerEnergy upperEnergy occupation hη hocc

/-- Full finite-cutoff, finite-broadening conductivity tensor. Hall projection remains downstream
through `ConductivityTensor.hallComponent`. -/
noncomputable def finiteCutoffBastinConductivityTensor
    (params : Parameters) (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) :
    ConductivityTensor (Fin 2) where
  component := fun measured source =>
    finiteCutoffBastinConductivityComponent params measured source
      lowerEnergy upperEnergy occupation hη hocc

@[simp] theorem finiteCutoffBastinConductivityTensor_component
    (params : Parameters) (measured source : Fin 2)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) :
    (finiteCutoffBastinConductivityTensor params lowerEnergy upperEnergy occupation hη hocc).component
        measured source =
      finiteCutoffBastinConductivityComponent params measured source
        lowerEnergy upperEnergy occupation hη hocc := rfl

/-- The Hall projection of the completed conductivity tensor is exactly the conductivity prefactor
times the derived finite-cutoff Hall response. -/
theorem finiteCutoffBastinConductivityTensor_hallComponent_eq
    (params : Parameters) (measured source : Fin 2)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy) :
    (finiteCutoffBastinConductivityTensor params lowerEnergy upperEnergy occupation hη hocc).hallComponent
        measured source =
      ((bastinStredaTraceConductivityPrefactor params.hbar : ℝ) : ℂ) *
        finiteCutoffBastinHallResponseComponent params measured source
          lowerEnergy upperEnergy occupation hη hocc := by
  unfold ConductivityTensor.hallComponent finiteCutoffBastinConductivityTensor
    finiteCutoffBastinConductivityComponent finiteCutoffBastinHallResponseComponent
  ring

/-- The physical Hall conductivity vanishes at zero Rashba coupling. -/
@[simp] theorem finiteCutoffBastinConductivityTensor_hallComponent_rashba_zero
    (params : Parameters) (measured source : Fin 2)
    (lowerEnergy upperEnergy : ℝ) (occupation : ℝ → ℂ)
    (hη : 0 < params.broadening) (hocc : IntervalIntegrable occupation volume lowerEnergy upperEnergy)
    (hAlpha : params.rashbaVelocity = 0) :
    (finiteCutoffBastinConductivityTensor params lowerEnergy upperEnergy occupation hη hocc).hallComponent
        measured source = 0 := by
  rw [finiteCutoffBastinConductivityTensor_hallComponent_eq]
  simp [finiteCutoffBastinHallResponseComponent_rashba_zero
    params measured source lowerEnergy upperEnergy occupation hη hocc hAlpha]

/-- Surface-projected normalized diagnostic. The common trace prefactor is useful for comparison,
but this object deliberately remains outside `ConductivityTensor`: the Středa surface primitive
at the chemical potential is not, by itself, the full Bastin Hall conductivity. -/
noncomputable def finiteCutoffSurfaceDiagnosticComponent
    (params : Parameters) (measured source : Fin 2) (hη : 0 < params.broadening) : ℂ :=
  ((bastinStredaTraceConductivityPrefactor params.hbar : ℝ) : ℂ) *
    finiteCutoffSurfaceHallResponseComponent params measured source hη

theorem finiteCutoffSurfaceDiagnosticComponent_swap
    (params : Parameters) (measured source : Fin 2) (hη : 0 < params.broadening) :
    finiteCutoffSurfaceDiagnosticComponent params source measured hη =
      -finiteCutoffSurfaceDiagnosticComponent params measured source hη := by
  rw [finiteCutoffSurfaceDiagnosticComponent, finiteCutoffSurfaceDiagnosticComponent,
    finiteCutoffSurfaceHallResponseComponent_swap]
  ring

end
end QuantumTheory.Models.RashbaExchange
