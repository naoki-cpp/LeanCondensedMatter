import LeanCondensedMatter.Models.MassiveDirac.ManyBody.FiniteGridResponse
import LeanCondensedMatter.Transport.Disorder.SCBA
import LeanCondensedMatter.Transport.Disorder.Streda

set_option linter.style.header false

/-!
# The supplied finite SCBA ladder comparison for massive-Dirac Fock transport

The exact side starts with the same sampled Hamiltonians, normalized weights,
ordered charge-current vertices, and contact as the finite Fock reduction.
On the approximation side a supplied SCBA solution supplies both Green sides,
and the *same* second moment determines the RA source ladder. Only the RA term
is replaced; the cutoff, RR/AA and conventional II contributions remain exact.

The integrated RA error is bounded by occupation-weighted propagator and
vertex residuals, including possible crossed contributions. Convergence of
this bound to zero is a separate hypothesis in the Fock comparison.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.LinearResponse QuantumTheory.Transport ContinuousLinearMap
open MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

variable {Grid Ω Mode : Type*} [Fintype Grid] [Fintype Ω]
variable [Fintype Mode]

local notation "Spinor" => EuclideanSpace ℂ (Fin 2 × Grid)
local notation "Op" => Spinor →L[ℂ] Spinor
local notation "Ensemble" => FiniteDisorderEnsemble (H := Spinor) (Ω := Ω)

/- A sample energy basis changes neither the regulated trace nor the energy integral. -/
private theorem regularizedTracedBastinEnergyIntegral_energyCoordinates
    (b : OrthonormalBasis Mode ℂ Spinor) (H X Y : Op)
    (Γ a d : ℝ) (f : ℝ → ℂ) :
    let U := b.repr.conjStarAlgEquiv
    regularizedTracedBastinEnergyIntegral (U H) (U X) (U Y) Γ a d f =
      regularizedTracedBastinEnergyIntegral H X Y Γ a d f := by
  intro U
  have traceU (T : Op) : finiteDimensionalOperatorTrace (U T) =
      finiteDimensionalOperatorTrace T := by
    have hconj : ((U T : EuclideanSpace ℂ Mode →L[ℂ] EuclideanSpace ℂ Mode) :
        EuclideanSpace ℂ Mode →ₗ[ℂ] EuclideanSpace ℂ Mode) =
        b.repr.toLinearEquiv.conj (T : Spinor →ₗ[ℂ] Spinor) := by
      ext x
      rfl
    rw [finiteDimensionalOperatorTrace_apply, finiteDimensionalOperatorTrace_apply, hconj]
    exact LinearMap.trace_conj' _ _
  have resU (z : ℂ) : resolvent (U H) z = U (resolvent H z) := by
    unfold resolvent
    rw [map_ringInverse, map_sub, AlgHomClass.commutes]
  have kernelU (E : ℝ) : regularizedBastinTraceIntegrand (U H) (U X) (U Y) E Γ =
      regularizedBastinTraceIntegrand H X Y E Γ := by
    unfold regularizedBastinTraceIntegrand regularizedBastinOperatorIntegrand
      retardedResolvent advancedResolvent spectralResolvent
    simp only [resU, bastinOperatorKernelFromPropagators, ← map_pow, ← map_mul,
      ← map_sub, traceU]
  unfold regularizedTracedBastinEnergyIntegral
  simp_rw [kernelU]

/-- A one-particle SCBA solution with an invertible RA ladder at the same energy and width. -/
structure FiniteBornLadderSolution (D : Ensemble) (E Γ : ℝ) where
  /-- The one-particle solution supplying both regulated Green operators. -/
  scba : D.FiniteSCBASolution E Γ
  /-- Invertibility of the RA equation for the dressed source. -/
  ladder_isUnit : IsUnit (1 - D.retardedAdvancedLadderCLM
    (scba.green .retarded) (scba.green .advanced))

/-- The dressed source solves the ladder equation for the same second moment as the SCBA. -/
theorem FiniteBornLadderSolution.source_fixedPoint
    {D : Ensemble} {E Γ : ℝ} (S : FiniteBornLadderSolution D E Γ)
    (e v : ℝ) (source : Fin 2) :
    let J : Op := finiteGridCurrent source e v
    let L := D.retardedAdvancedLadderCLM (S.scba.green .retarded) (S.scba.green .advanced)
    let dressed := Ring.inverse (1 - L) J
    dressed = J + D.secondMoment (S.scba.green .retarded * dressed * S.scba.green .advanced) := by
  intro J L dressed
  rw [← D.retardedAdvancedLadderCLM_apply (S.scba.green .retarded) (S.scba.green .advanced) dressed]
  exact (eq_inverse_one_sub_apply_iff L S.ladder_isUnit J dressed).mp rfl

/-- Trace residual bound with separate retarded, advanced and connected insertion errors. -/
def finiteGridBornLadderRAErrorBound
    (D : Ensemble) (E Γ : ℝ) (e v : ℝ) (measured source : Fin 2)
    (S : D.FiniteSCBASolution E Γ) : ℝ :=
    let X : Op := finiteGridCurrent measured e v
    let Y : Op := finiteGridCurrent source e v
    let R := S.green .retarded
    let A := S.green .advanced
    let dressed := Ring.inverse (1 - D.retardedAdvancedLadderCLM R A) Y
    ((Module.finrank ℂ Spinor : ℝ) * ‖X‖) *
      (‖D.averagedGreenOfRegulator E Γ - R‖ * ‖Y‖ * |Γ|⁻¹ +
        ‖R‖ * ‖Y‖ * ‖D.averagedGreenOfRegulator E (-Γ) - A‖ +
        ‖D.connectedTwoGreenInsertionOfRegulators E Γ E (-Γ) Y - R * (dressed - Y) * A‖)

/-- At fixed positive broadening, the RA defect is bounded by the two
mean Green mismatches and the connected insertion minus the actual ladder
correction. The latter is not discarded or assumed to be noncrossing. -/
theorem norm_finiteGridBornLadderRADefect_le
    (D : Ensemble) (E Γ : ℝ) (e v : ℝ) (measured source : Fin 2)
    (S : D.FiniteSCBASolution E Γ) :
    let X : Op := finiteGridCurrent measured e v
    let Y : Op := finiteGridCurrent source e v
    let R := S.green .retarded
    let A := S.green .advanced
    let dressed := Ring.inverse (1 - D.retardedAdvancedLadderCLM R A) Y
    ‖D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y -
      twoGreenVertexTraceKernel X R dressed A‖ ≤
      finiteGridBornLadderRAErrorBound D E Γ e v measured source S := by
  intro X Y R A dressed
  simpa only [abs_neg, finiteGridBornLadderRAErrorBound] using D.norm_averagedTwoGreenTrace_sub_dressed_le_residuals
    E Γ E (-Γ) (neg_ne_zero.mpr S.broadening_pos.ne') X Y R dressed A

/-- Replacing just the RA term contributes the occupation-weighted difference
of the exact and modeled RA traces. This is a signed correction to the
canonical regulated Bastin integral, not a separate conductivity convention. -/
def finiteGridBornLadderCorrection
    (D : Ensemble) (Γ a d : ℝ) (f' : ℝ → ℂ)
    (e v : ℝ) (measured source : Fin 2) (S : ∀ E, FiniteBornLadderSolution D E Γ) : ℂ :=
  let X : Op := finiteGridCurrent measured e v
  let J : Op := finiteGridCurrent source e v
  ∫ E in a..d, f' E *
    (D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X J -
      twoGreenVertexTraceKernel X ((S E).scba.green .retarded)
        (Ring.inverse (1 - D.retardedAdvancedLadderCLM ((S E).scba.green .retarded)
          ((S E).scba.green .advanced)) J) ((S E).scba.green .advanced))

/-- The occupation-weighted residual controls the signed correction on an ordered window. -/
theorem norm_finiteGridBornLadderCorrection_le
    (D : Ensemble) (Γ a d : ℝ) (had : a ≤ d) (f' : ℝ → ℂ)
    (e v : ℝ) (measured source : Fin 2) (S : ∀ E, FiniteBornLadderSolution D E Γ) :
    let bound := fun E => ‖f' E‖ *
      finiteGridBornLadderRAErrorBound D E Γ e v measured source (S E).scba
    IntervalIntegrable bound volume a d →
      ‖finiteGridBornLadderCorrection D Γ a d f' e v measured source S‖ ≤
        ∫ E in a..d, bound E := by
  intro bound hint
  simp only [finiteGridBornLadderCorrection]
  refine intervalIntegral.norm_integral_le_of_norm_le had (.of_forall ?_) hint
  intro E _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_finiteGridBornLadderRADefect_le D E Γ e v measured source (S E).scba)
    (norm_nonneg _)

set_option maxHeartbeats 600000 in
-- Elaborating the lifted ensemble average and the interval-integral rewrites needs a larger budget.
/-- The finite-window Bastin quantity plus the RA correction consists of
the supplied SCBA ladder trace and the exact averaged RR/AA, sea, and
endpoint terms. Even for a fully resummed RA vertex, no same-side
Bethe–Salpeter equation is assumed here. -/
theorem finiteGrid_bastin_add_BornLadderCorrection
    (D : Ensemble) (Γ a d : ℝ) (f f' : ℝ → ℂ)
    (e v : ℝ) (measured source : Fin 2) (S : ∀ E, FiniteBornLadderSolution D E Γ)
    (facts : ∀ s, TracedStredaKernelFacts (D.configurationHamiltonian s).1 Γ a d f f') :
    let X : Op := finiteGridCurrent measured e v
    let Y : Op := finiteGridCurrent source e v
    let model := fun E => twoGreenVertexTraceKernel X ((S E).scba.green .retarded)
      (Ring.inverse (1 - D.retardedAdvancedLadderCLM ((S E).scba.green .retarded)
        ((S E).scba.green .advanced)) Y) ((S E).scba.green .advanced)
    IntervalIntegrable (fun E => f' E * model E) volume a d →
    D.average (fun s => regularizedTracedBastinEnergyIntegral
      (D.configurationHamiltonian s).1 X Y Γ a d f) +
      finiteGridBornLadderCorrection D Γ a d f' e v measured source S =
    -(∫ E in a..d, f' E * model E) +
      D.average (fun s =>
        let H := (D.configurationHamiltonian s).1
        regularizedTracedStredaBoundaryTerm H X Y Γ a d f +
        (∫ E in a..d, f' E * sameSideVertexTraceRemainder X Y
          (retardedResolvent H E Γ) (advancedResolvent H E Γ)) +
        (∫ E in a..d, f E * regularizedStredaIITraceKernel H X Y E Γ)) := by
  intro X Y model hmodel
  have hnonempty : Nonempty Ω := by
    by_contra h
    letI : IsEmpty Ω := not_nonempty_iff.mp h
    simpa using D.probability_sum
  let s := Classical.choice hnonempty
  have hΓ := (S a).scba.broadening_pos
  have hfi := (facts s).occupationDerivative_intervalIntegrable
  have hra := D.integral_weightedAveragedRetardedAdvanced Γ a d hΓ.ne' f' hfi X Y
  have hc : finiteGridBornLadderCorrection D Γ a d f' e v measured source S =
      (∫ E in a..d, f' E * D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y) -
        ∫ E in a..d, f' E * model E := by
    change (∫ E in a..d, f' E *
      (D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y - model E)) = _
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hra.1 hmodel
  rw [hc, D.average_regularizedTracedBastinEnergyIntegral_eq_RA_add_remainders
    Γ a d hΓ f f' (facts s).occupation_continuous (facts s).occupation_hasDerivAt hfi X Y]
  ring

variable [LinearOrder Mode]

set_option maxHeartbeats 600000 in
-- The sample basis and the two regulator-dependent response families elaborate together.
/-- If the integrated residual vanishes, replacing the RA term preserves the
finite-grid Fock comparison. This requires control of the connected insertion
as well as the two mean Green functions. No thermodynamic limit is taken. -/
theorem tendsto_finiteGridFockConductivity_quenched_sub_BornLadder
    {α : Type*} (L : Filter α) (η Γ : α → ℝ)
    (hη : Tendsto η L (nhdsWithin 0 (Set.Ioi 0)))
    (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
    (vol : PositiveVolume) (D : Ensemble)
    (b : Ω → OrthonormalBasis Mode ℂ Spinor) (ε : Ω → Mode → ℝ)
    (px py : Grid → ℝ) (e v m β μ : ℝ)
    (C : Ω → Op)
    (hbase : D.baseHamiltonian.1 = finiteGridHamiltonian px py v m 0)
    (hε : ∀ s i, (D.configurationHamiltonian s).1 (b s i) = (ε s i : ℂ) • b s i)
    (measured source : Fin 2) (hbar : ℝ) (hhbar : 0 < hbar)
    (a d radius : ℝ) (hr : 0 < radius)
    (hgap : ∀ s i j, ε s i ≠ ε s j → 2 * radius < |ε s i - ε s j|)
    (hl : ∀ s i, a ≤ ε s i - radius) (hu : ∀ s i, ε s i + radius ≤ d)
    (hblock : ∀ s i j, ε s i = ε s j →
      inner ℂ (b s i) (finiteGridCurrent measured e v (b s j)) = 0)
    (hstatic : ∀ s, let T := finiteGridConductivityTable (b s) (ε s) measured source e v β μ (C s)
      finiteLehmannTableResponse hbar 0 0 T.lehmann + T.contact = 0)
    (had : a ≤ d) (S : ∀ (x : α) (E : ℝ), FiniteBornLadderSolution D E (Γ x)) :
    let X : Op := finiteGridCurrent measured e v
    let Y : Op := finiteGridCurrent source e v
    let f := SecondQuantization.Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β
    let f' := fun E : ℝ => Complex.ofReal (deriv f E)
    let bound := fun x E => ‖f' E‖ *
      finiteGridBornLadderRAErrorBound D E (Γ x) e v measured source (S x E).scba
    let correction := fun x => finiteGridBornLadderCorrection D (Γ x) a d f' e v measured source (S x)
    let bastin := fun x => D.average (fun s => regularizedTracedBastinEnergyIntegral
      (D.configurationHamiltonian s).1 X Y (Γ x) a d (fun E => (f E : ℂ)))
    let pref := bastinStredaTraceConductivityPrefactor hbar / vol.volume
    (∀ x, IntervalIntegrable (bound x) volume a d) →
    Tendsto (fun x => ∫ E in a..d, bound x E) L (nhds 0) →
    Tendsto (fun x =>
      (D.average (fun s => finiteGridFockConductivity vol (b s) (ε s) px py e v m β μ
        (D.impurityPotential s).1 (C s) (D.impurityPotential s).2 measured source hbar hhbar 0
        (η x))).re - pref * (bastin x + correction x).re)
      L (nhds 0) := by
  intro X Y f f' bound correction bastin pref hint hsmall
  have hc : Tendsto correction L (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hsmall
    exact .of_forall fun x =>
      norm_finiteGridBornLadderCorrection_le D (Γ x) a d had f' e v measured source
        (S x) (hint x)
  have hs (s : Ω) : (D.configurationHamiltonian s).1 =
      finiteGridHamiltonian px py v m (D.impurityPotential s).1 := by
    change D.baseHamiltonian.1 + (D.impurityPotential s).1 = _
    rw [hbase]
    simp [finiteGridHamiltonian]
  have h := tendsto_finiteGridFockConductivity_quenched_sub_bastin L η Γ hη hΓ vol
    D.probability b ε px py e v m β μ (fun s => (D.impurityPotential s).1) C
    (fun s => (D.impurityPotential s).2) (fun s i => by rw [← hs]; exact hε s i)
    measured source hbar hhbar a d radius hr hgap hl hu hblock hstatic
  have heq : (fun x =>
      (D.average (fun s => finiteGridFockConductivity vol (b s) (ε s) px py e v m β μ
        (D.impurityPotential s).1 (C s) (D.impurityPotential s).2 measured source hbar hhbar 0
        (η x))).re - pref * (bastin x).re) =
      fun x => ∑ s, D.probability s *
        ((finiteGridFockConductivity vol (b s) (ε s) px py e v m β μ
          (D.impurityPotential s).1 (C s) (D.impurityPotential s).2 measured source hbar hhbar 0
          (η x)).re - pref *
          (regularizedTracedBastinEnergyIntegral ((b s).repr.conjStarAlgEquiv
            (finiteGridHamiltonian px py v m (D.impurityPotential s).1))
            ((b s).repr.conjStarAlgEquiv X) ((b s).repr.conjStarAlgEquiv Y)
            (Γ x) a d (fun E => (f E : ℂ))).re) := by
    funext x
    simp_rw [regularizedTracedBastinEnergyIntegral_energyCoordinates, ← hs]
    have reSum (g : Ω → ℂ) : (∑ s, g s).re = ∑ s, (g s).re := by
      simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM g Finset.univ
    simp only [bastin, FiniteDisorderEnsemble.average, LinearMap.finiteWeightedAverage,
      LinearMap.finiteWeightedSum_apply, smul_eq_mul, reSum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro s _
    ring
  have hexact : Tendsto (fun x =>
      (D.average (fun s => finiteGridFockConductivity vol (b s) (ε s) px py e v m β μ
        (D.impurityPotential s).1 (C s) (D.impurityPotential s).2 measured source hbar hhbar 0
        (η x))).re - pref * (bastin x).re) L (nhds 0) := by
    rw [heq]
    exact h
  have hre : Tendsto (fun x => pref * (correction x).re) L (nhds 0) := by
    simpa [Function.comp_def] using ((Complex.continuous_re.tendsto 0).comp hc).const_mul pref
  simpa only [Complex.add_re, mul_add, sub_add_eq_sub_sub, sub_zero] using hexact.sub hre

end

end QuantumTheory.Models.MassiveDirac
