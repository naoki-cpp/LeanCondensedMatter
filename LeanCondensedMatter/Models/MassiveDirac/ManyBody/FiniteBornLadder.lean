import LeanCondensedMatter.Models.MassiveDirac.ManyBody.FiniteGridResponse
import LeanCondensedMatter.Transport.Disorder.SCBA
import LeanCondensedMatter.Transport.Disorder.TwoGreenTrace

set_option linter.style.header false

/-!
# The supplied finite SCBA ladder comparison for massive-Dirac Fock transport

The exact side starts with the same sampled Hamiltonians, normalized weights,
ordered charge-current vertices, and contact as the finite Fock reduction.
On the approximation side a supplied SCBA solution supplies both Green sides,
and the *same* second moment determines the RA source ladder. Only the RA term
is replaced; the cutoff, RR/AA and conventional II contributions remain exact.

The occupation-weighted RA mismatch remains in the comparison. It need not be
small, and may include crossed contributions. In particular no estimate
uniform in the broadening, or identification with a continuum integral, is made.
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

/-- The ladder source is built from the same second moment as the supplied
SCBA one-particle solution. Invertibility, not just the existence of a total
Lean inverse expression, is required for the fixed-point interpretation. -/
theorem finiteGridSCBALadderSource_fixedPoint
    (D : Ensemble) (E Γ : ℝ) (S : D.FiniteSCBASolution E Γ)
    (e v : ℝ) (source : Fin 2)
    (hunit : IsUnit (1 - D.retardedAdvancedLadderCLM (S.green .retarded) (S.green .advanced))) :
    let J : Op := finiteGridCurrent source e v
    let L := D.retardedAdvancedLadderCLM (S.green .retarded) (S.green .advanced)
    let dressed := Ring.inverse (1 - L) J
    dressed = J + D.secondMoment (S.green .retarded * dressed * S.green .advanced) := by
  intro J L dressed
  rw [← D.retardedAdvancedLadderCLM_apply (S.green .retarded) (S.green .advanced) dressed]
  exact (eq_inverse_one_sub_apply_iff L hunit J dressed).mp rfl

/-- Replacing just the RA term contributes the occupation-weighted difference
of the exact and modeled RA traces. This is a signed correction to the
canonical regulated Bastin integral, not a separate conductivity convention. -/
def finiteGridBornLadderCorrection
    (D : Ensemble) (Γ a d : ℝ) (f' : ℝ → ℂ)
    (e v : ℝ) (measured source : Fin 2) (S : ∀ E, D.FiniteSCBASolution E Γ) : ℂ :=
  let X : Op := finiteGridCurrent measured e v
  let J : Op := finiteGridCurrent source e v
  ∫ E in a..d, f' E *
    (D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X J -
      twoGreenVertexTraceKernel X ((S E).green .retarded)
        (Ring.inverse (1 - D.retardedAdvancedLadderCLM ((S E).green .retarded)
          ((S E).green .advanced)) J) ((S E).green .advanced))

private theorem averagedTwoGreen_eq_sum_grid
    (D : Ensemble) (E Γ : ℝ) (X Y : Op) :
    D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y =
      ∑ s, (D.probability s : ℂ) * twoGreenVertexTraceKernel X
        (retardedResolvent (D.configurationHamiltonian s).1 E Γ) Y
        (advancedResolvent (D.configurationHamiltonian s).1 E Γ) := by
  simp only [FiniteDisorderEnsemble.averagedTwoGreenVertexTraceKernelOfRegulators,
    FiniteDisorderEnsemble.averagedOperatorInsertion, FiniteDisorderEnsemble.average,
    LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply, Finset.mul_sum,
    mul_smul_comm, map_sum, map_smul, smul_eq_mul, twoGreenVertexTraceKernel,
    FiniteDisorderEnsemble.configurationGreenOfRegulator, retardedResolvent, advancedResolvent,
    spectralResolvent_retarded_ofRegulator, spectralResolvent_advanced_ofRegulator, mul_assoc]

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
      ((Module.finrank ℂ Spinor : ℝ) * ‖X‖) *
        (‖D.averagedGreenOfRegulator E Γ - R‖ * ‖Y‖ * |Γ|⁻¹ +
          ‖R‖ * ‖Y‖ * ‖D.averagedGreenOfRegulator E (-Γ) - A‖ +
          ‖D.connectedTwoGreenInsertionOfRegulators E Γ E (-Γ) Y - R * (dressed - Y) * A‖) := by
  intro X Y R A dressed
  simpa only [abs_neg] using D.norm_averagedTwoGreenTrace_sub_dressed_le_residuals
    E Γ E (-Γ) (neg_ne_zero.mpr S.broadening_pos.ne') X Y R dressed A

set_option maxHeartbeats 600000 in
-- Elaborating the lifted ensemble average and the interval-integral rewrites needs a larger budget.
/-- The finite-window Bastin quantity plus the RA correction consists of
the supplied SCBA ladder trace and the exact averaged RR/AA, sea, and
endpoint terms. Even for a fully resummed RA vertex, no same-side
Bethe–Salpeter equation is assumed here. -/
theorem finiteGrid_bastin_add_BornLadderCorrection
    (D : Ensemble) (Γ a d : ℝ) (f f' : ℝ → ℂ)
    (e v : ℝ) (measured source : Fin 2) (S : ∀ E, D.FiniteSCBASolution E Γ)
    (facts : ∀ s, TracedStredaKernelFacts (D.configurationHamiltonian s).1 Γ a d f f') :
    let X : Op := finiteGridCurrent measured e v
    let Y : Op := finiteGridCurrent source e v
    let model := fun E => twoGreenVertexTraceKernel X ((S E).green .retarded)
      (Ring.inverse (1 - D.retardedAdvancedLadderCLM ((S E).green .retarded)
        ((S E).green .advanced)) Y) ((S E).green .advanced)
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
  let ra (s : Ω) (E : ℝ) :=
    f' E * twoGreenVertexTraceKernel X (retardedResolvent (D.configurationHamiltonian s).1 E Γ)
      Y (advancedResolvent (D.configurationHamiltonian s).1 E Γ)
  have hra (s : Ω) : IntervalIntegrable (ra s) volume a d := by
    let hG side := continuous_spectralResolvent_energy side _
      (facts s).hamiltonian_selfAdjoint Γ (facts s).broadening_pos.ne'
    exact (facts s).occupationDerivative_intervalIntegrable.mul_continuousOn
      (continuous_twoGreenVertexTraceKernel X Y (hG .retarded) (hG .advanced)).continuousOn
  let weighted (s : Ω) (E : ℝ) := (D.probability s : ℂ) * ra s E
  have hw : ∀ s ∈ (Finset.univ : Finset Ω), IntervalIntegrable (weighted s) volume a d :=
    fun s _ => (hra s).const_mul _
  have hsum : (fun E => f' E * D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y) =
      fun E => ∑ s, weighted s E := by
    funext E
    rw [averagedTwoGreen_eq_sum_grid, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp only [weighted, ra, mul_left_comm]
  have hc : finiteGridBornLadderCorrection D Γ a d f' e v measured source S =
      D.average (fun s => ∫ E in a..d, ra s E) - ∫ E in a..d, f' E * model E := by
    change (∫ E in a..d, f' E *
      (D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y - model E)) = _
    simp_rw [mul_sub]
    have hsumInt : IntervalIntegrable (fun E => ∑ s, weighted s E) volume a d := by
      have heq : (∑ s, weighted s) = fun E => ∑ s, weighted s E := by
        funext E
        simp only [Finset.sum_apply]
      rw [← heq]
      exact IntervalIntegrable.sum Finset.univ hw
    rw [intervalIntegral.integral_sub (hsum.symm ▸ hsumInt) hmodel]
    rw [hsum, intervalIntegral.integral_finsetSum hw]
    simp only [weighted, intervalIntegral.integral_const_mul, FiniteDisorderEnsemble.average,
      LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply, smul_eq_mul]
  rw [hc, ← add_sub_assoc, ← map_add, add_comm (-(∫ E in a..d, f' E * model E)),
    ← sub_eq_add_neg]
  congr 1
  apply congrArg D.average
  funext s
  change regularizedTracedBastinEnergyIntegral (D.configurationHamiltonian s).1 X Y Γ a d f +
    (∫ E in a..d, ra s E) = _
  rw [(facts s).regularizedTracedBastinEnergyIntegral_eq_RA_add_remainders X Y]
  dsimp only [ra]
  ring

variable [LinearOrder Mode]

set_option maxHeartbeats 600000 in
-- The sample basis and the two regulator-dependent response families elaborate together.
/-- Under the same sample spectral and explicit static/contact premises as
the exact Fock–Bastin comparison, the difference from the model with its
RA term replaced converges to zero *after adding back the signed model
correction*. In this display the replacement is written as exact Bastin
plus the correction. Finite-window endpoint, same-side and sea terms
are not set to zero. No smallness of the correction is asserted. -/
theorem tendsto_finiteGridFockConductivity_quenched_sub_BornLadder_add_correction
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
    (S : ∀ (x : α) (E : ℝ), D.FiniteSCBASolution E (Γ x)) :
    let X : Op := finiteGridCurrent measured e v
    let Y : Op := finiteGridCurrent source e v
    let f := SecondQuantization.Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β
    let f' := fun E : ℝ => Complex.ofReal (deriv f E)
    let correction := fun x => finiteGridBornLadderCorrection D (Γ x) a d f' e v measured source (S x)
    let bastin := fun x => D.average (fun s => regularizedTracedBastinEnergyIntegral
      (D.configurationHamiltonian s).1 X Y (Γ x) a d (fun E => (f E : ℂ)))
    let pref := bastinStredaTraceConductivityPrefactor hbar / vol.volume
    Tendsto (fun x =>
      (D.average (fun s => finiteGridFockConductivity vol (b s) (ε s) px py e v m β μ
        (D.impurityPotential s).1 (C s) (D.impurityPotential s).2 measured source hbar hhbar 0
        (η x))).re - pref * (bastin x + correction x).re + pref * (correction x).re)
      L (nhds 0) := by
  intro X Y f f' correction bastin pref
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
        (η x))).re - pref * (bastin x + correction x).re + pref * (correction x).re) =
      fun x => ∑ s, D.probability s *
        ((finiteGridFockConductivity vol (b s) (ε s) px py e v m β μ
          (D.impurityPotential s).1 (C s) (D.impurityPotential s).2 measured source hbar hhbar 0
          (η x)).re - pref *
          (regularizedTracedBastinEnergyIntegral ((b s).repr.conjStarAlgEquiv
            (finiteGridHamiltonian px py v m (D.impurityPotential s).1))
            ((b s).repr.conjStarAlgEquiv X) ((b s).repr.conjStarAlgEquiv Y)
            (Γ x) a d (fun E => (f E : ℂ))).re) := by
    funext x
    simp only [Complex.add_re, mul_add, sub_add_eq_sub_sub, sub_add_cancel]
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
  rw [heq]
  exact h

end

end QuantumTheory.Models.MassiveDirac
