import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Models.MassiveDirac.ManyBody.FiniteGridResponse
import LeanCondensedMatter.Transport.Disorder.SCBA
import LeanCondensedMatter.Transport.Disorder.Streda

set_option linter.style.header false

/-!
# Finite SCBA ladder comparison for massive-Dirac Fock transport

Only the RA trace is replaced. The exact RR/AA, sea and endpoint terms remain.
The Fock limit requires decay of the integrated propagator and connected vertex
residuals, which can include crossed contributions.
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
  ladder_isUnit : IsUnit (1 - retardedAdvancedLadderCLM D.secondMoment
    (scba.green .retarded) (scba.green .advanced))

namespace FiniteBornLadderSolution

/-- RA ladder dressing for a source operator at the SCBA energy and width. -/
def dressed {D : Ensemble} {E Γ : ℝ} (S : FiniteBornLadderSolution D E Γ)
    (J : Op) : Op :=
  Ring.inverse (1 - retardedAdvancedLadderCLM D.secondMoment (S.scba.green .retarded) (S.scba.green .advanced)) J

/-- The source and the one-particle solution use the same disorder second moment. -/
theorem dressed_eq {D : Ensemble} {E Γ : ℝ} (S : FiniteBornLadderSolution D E Γ)
    (J : Op) :
    S.dressed J = J +
      D.secondMoment (S.scba.green .retarded * S.dressed J * S.scba.green .advanced) := by
  rw [← retardedAdvancedLadderCLM_apply D.secondMoment (S.scba.green .retarded) (S.scba.green .advanced)
    (S.dressed J)]
  exact (eq_inverse_one_sub_apply_iff _ S.ladder_isUnit J (S.dressed J)).mp rfl

/-- RA trace with the source dressed by the SCBA ladder. -/
def raTrace {D : Ensemble} {E Γ : ℝ} (S : FiniteBornLadderSolution D E Γ)
    (X Y : Op) : ℂ :=
  twoGreenVertexTraceKernel X (S.scba.green .retarded) (S.dressed Y) (S.scba.green .advanced)

/-- Trace residual bound with separate retarded, advanced and connected insertion errors. -/
def raErrorBound {D : Ensemble} {E Γ : ℝ} (S : FiniteBornLadderSolution D E Γ)
    (X Y : Op) : ℝ :=
  let R := S.scba.green .retarded
  let A := S.scba.green .advanced
  ((Module.finrank ℂ Spinor : ℝ) * ‖X‖) *
    (‖D.averagedGreenOfRegulator E Γ - R‖ * ‖Y‖ * |Γ|⁻¹ +
      ‖R‖ * ‖Y‖ * ‖D.averagedGreenOfRegulator E (-Γ) - A‖ +
      ‖D.connectedTwoGreenInsertionOfRegulators E Γ E (-Γ) Y - R * (S.dressed Y - Y) * A‖)

end FiniteBornLadderSolution

/-- Signed change to the Bastin integral when replacing the averaged RA trace. -/
def finiteGridBornLadderCorrection
    {D : Ensemble} {Γ : ℝ} (S : ∀ E, FiniteBornLadderSolution D E Γ)
    (X Y : Op) (a d : ℝ) (f' : ℝ → ℂ) : ℂ :=
  ∫ E in a..d, f' E *
    (D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y - (S E).raTrace X Y)

/-- The occupation-weighted residual controls the signed correction on an ordered window. -/
theorem norm_finiteGridBornLadderCorrection_le
    {D : Ensemble} {Γ : ℝ} (S : ∀ E, FiniteBornLadderSolution D E Γ)
    (X Y : Op) (a d : ℝ) (had : a ≤ d) (f' : ℝ → ℂ) :
    let bound := fun E => ‖f' E‖ * (S E).raErrorBound X Y
    IntervalIntegrable bound volume a d →
      ‖finiteGridBornLadderCorrection S X Y a d f'‖ ≤ ∫ E in a..d, bound E := by
  intro bound hint
  simp only [finiteGridBornLadderCorrection]
  refine intervalIntegral.norm_integral_le_of_norm_le had (.of_forall ?_) hint
  intro E _
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (f' E))
  simpa only [abs_neg, FiniteBornLadderSolution.raErrorBound, FiniteBornLadderSolution.raTrace]
    using D.norm_averagedTwoGreenTrace_sub_dressed_le_residuals E Γ E (-Γ)
      (neg_ne_zero.mpr (S E).scba.broadening_pos.ne') X Y
      ((S E).scba.green .retarded) ((S E).dressed Y) ((S E).scba.green .advanced)

set_option maxHeartbeats 600000 in
-- Elaborating the lifted ensemble average and the interval-integral rewrites needs a larger budget.
/-- Replacing the RA term leaves the same-side, sea and endpoint terms unchanged. -/
theorem finiteGrid_bastin_add_BornLadderCorrection
    {D : Ensemble} {Γ : ℝ} (S : ∀ E, FiniteBornLadderSolution D E Γ)
    (X Y : Op) (a d : ℝ) (f f' : ℝ → ℂ)
    (hf : ContinuousOn f (Set.uIcc a d))
    (hf' : ∀ E ∈ Set.Ioo (min a d) (max a d), HasDerivAt f (f' E) E)
    (hfi : IntervalIntegrable f' volume a d)
    (hmodel : IntervalIntegrable (fun E => f' E * (S E).raTrace X Y) volume a d) :
    D.average (fun s => regularizedTracedBastinEnergyIntegral
      (D.configurationHamiltonian s).1 X Y Γ a d f) +
      finiteGridBornLadderCorrection S X Y a d f' =
    -(∫ E in a..d, f' E * (S E).raTrace X Y) +
      D.average (fun s =>
        let H := (D.configurationHamiltonian s).1
        regularizedTracedStredaBoundaryTerm H X Y Γ a d f +
        (∫ E in a..d, f' E * sameSideVertexTraceRemainder X Y
          (retardedResolvent H E Γ) (advancedResolvent H E Γ)) +
        (∫ E in a..d, f E * regularizedStredaIITraceKernel H X Y E Γ)) := by
  have hΓ := (S a).scba.broadening_pos
  have hra := D.integral_weightedAveragedRetardedAdvanced Γ a d hΓ.ne' f' hfi X Y
  rw [D.average_regularizedTracedBastinEnergyIntegral_eq_RA_add_remainders Γ a d hΓ f f'
    hf hf' hfi X Y, finiteGridBornLadderCorrection]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hra.1 hmodel]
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
      finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) 0 0 T.lehmann + T.contact = 0)
    (had : a ≤ d) (S : ∀ (x : α) (E : ℝ), FiniteBornLadderSolution D E (Γ x)) :
    let X : Op := finiteGridCurrent measured e v
    let Y : Op := finiteGridCurrent source e v
    let f := SecondQuantization.Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β
    let f' := fun E : ℝ => Complex.ofReal (deriv f E)
    let bound := fun x E => ‖f' E‖ * (S x E).raErrorBound X Y
    let correction := fun x => finiteGridBornLadderCorrection (S x) X Y a d f'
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
    exact .of_forall fun x => norm_finiteGridBornLadderCorrection_le (S x) X Y a d had f' (hint x)
  have hs (s : Ω) : (D.configurationHamiltonian s).1 =
      finiteGridHamiltonian px py v m (D.impurityPotential s).1 := by
    change D.baseHamiltonian.1 + (D.impurityPotential s).1 = _
    rw [hbase]
    simp [finiteGridHamiltonian]
  have h := tendsto_finiteGridFockConductivity_quenched_sub_bastin L η Γ hη hΓ vol
    D.law.weights b ε px py e v m β μ (fun s => (D.impurityPotential s).1) C
    (fun s => (D.impurityPotential s).2) (fun s i => by rw [← hs]; exact hε s i)
    measured source hbar hhbar a d radius hr hgap hl hu hblock hstatic
  have hre : Tendsto (fun x => pref * (correction x).re) L (nhds 0) := by
    simpa [Function.comp_def] using ((Complex.continuous_re.tendsto 0).comp hc).const_mul pref
  have hdiff := h.sub hre
  rw [sub_zero] at hdiff
  refine hdiff.congr' (.of_forall fun x => ?_)
  simp only [Complex.add_re, mul_add, sub_add_eq_sub_sub]
  congr 1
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

end

end QuantumTheory.Models.MassiveDirac
