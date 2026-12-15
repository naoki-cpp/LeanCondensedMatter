import LeanCondensedMatter.Transport.Disorder.Moments
import LeanCondensedMatter.Transport.Analysis.FermiSurface
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.EquationsOfMotion
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Eigenstate
import LeanCondensedMatter.Math.Analysis.Lorentzian.Pole
import LeanCondensedMatter.Math.LinearAlgebra.FiniteCollision
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialConjugation
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Exact disorder-averaged von Neumann dynamics

The normalized configuration average and its fluctuation obey coupled
equations before any Born or Markov approximation. This is the bounded,
finite-ensemble version of the density-matrix decomposition in Culcer,
Sekine and MacDonald, Phys. Rev. B 96, 035106 (2017), Sec. IV,
doi:10.1103/PhysRevB.96.035106.

The impurity mean is assumed zero relative to the supplied base Hamiltonian.
No continuum, kinetic closure, or long-time limit is taken.
-/

namespace QuantumTheory.Transport

open Filter MeasureTheory
open scoped Interval

/-- Lorentzian-broadened Born transition rate for a supplied squared matrix
element (or spectral weight), with energy detuning and inverse-time regulator.
This scalar rate does not assume a discrete or continuous spectrum. -/
noncomputable def regularizedBornRate (hbar η gap weight : ℝ) : ℝ :=
  (2 / hbar ^ 2) * Lorentzian.spectralKernel (gap / hbar) η * weight

/-- The inverse-time regulator corresponds to energy half-width `hbar * η`.
In energy units the scalar prefactor is `2 / hbar`. -/
theorem regularizedBornRate_eq_energyWidth
    (hbar η gap weight : ℝ) (hhbar : 0 < hbar) (hη : 0 < η) :
    regularizedBornRate hbar η gap weight =
      (2 / hbar) * Lorentzian.spectralKernel gap (hbar * η) * weight := by
  have hd : η ^ 2 + (gap / hbar) ^ 2 ≠ 0 := by positivity
  have hd' : (hbar * η) ^ 2 + gap ^ 2 ≠ 0 := by positivity
  unfold regularizedBornRate Lorentzian.spectralKernel
  field_simp [hhbar.ne', hd, hd']

/-- The energy-integrated positive-rate Born kernel converges to the
on-shell weight times the golden-rule prefactor. The weight is supplied
as a continuous energy density on a fixed window around the shell.
This is a distributional test against an energy density, not a
thermodynamic limit of finite ensembles or a kinetic approximation. -/
theorem tendsto_integral_regularizedBornRate
    (hbar radius : ℝ) (hhbar : 0 < hbar) (hradius : 0 < radius)
    (weight : ℝ → ℝ) (hweight : ContinuousOn weight (Set.Icc (-radius) radius)) :
    Tendsto (fun η : ℝ => ∫ gap in -radius..radius,
      regularizedBornRate hbar η gap (weight gap))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * Real.pi / hbar) * weight 0)) := by
  let factor : ℝ × ℝ → ℂ := fun p => (weight p.1 : ℂ)
  have hrect : ∃ etaMax : ℝ, 0 < etaMax ∧ ContinuousOn factor
      (Set.Icc (-radius) radius ×ˢ Set.Icc (0 : ℝ) etaMax) := by
    refine ⟨1, by norm_num, ?_⟩
    exact Complex.continuous_ofReal.continuousOn.comp
      (hweight.comp continuous_fst.continuousOn (fun _ hp => hp.1))
      (fun _ _ => Set.mem_univ _)
  have h := Lorentzian.tendsto_integral_spectralKernel_mul factor radius hradius hrect
  have hwidth : Tendsto (fun η : ℝ => hbar * η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun η : ℝ => hbar * η) := continuous_const.mul continuous_id
      simpa using (hcont.tendsto 0).mono_left
        (show nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0 from inf_le_left)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact mul_pos hhbar hη
  have hreal := (Complex.continuous_re.tendsto (Real.pi • factor (0, 0))).comp (h.comp hwidth)
  have hbase : Tendsto (fun η : ℝ => ∫ gap in -radius..radius,
      Lorentzian.spectralKernel gap (hbar * η) * weight gap)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * weight 0)) := by
    simpa only [Function.comp_def, factor, ← Complex.ofReal_mul,
      intervalIntegral.integral_ofReal, Complex.ofReal_re, Complex.real_smul] using hreal
  have hscaled := hbase.const_mul (2 / hbar)
  rw [show (2 / hbar) * (Real.pi * weight 0) =
    (2 * Real.pi / hbar) * weight 0 by ring] at hscaled
  apply hscaled.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro gap _
  change (2 / hbar) * (Lorentzian.spectralKernel gap (hbar * η) * weight gap) =
    regularizedBornRate hbar η gap (weight gap)
  rw [regularizedBornRate_eq_energyWidth hbar η gap (weight gap) hhbar hη, mul_assoc]

/-- On a regular increasing radial dispersion branch, the golden-rule
limit of the angle-reduced momentum integral is the on-shell angular weight
times the radial density of states. The coefficient is the normalized
unit-ball volume, and the radial measure is its derivative. The supplied
continuous inverse branch identifies the shell at zero detuning.

The endpoints are chosen at symmetric energy offsets. No coarea theorem,
angular integration, or continuum limit of a finite ensemble is asserted. -/
theorem tendsto_radial_integral_regularizedBornRate
    (d : ℕ) (coefficient hbar a b radius : ℝ)
    (hhbar : 0 < hbar) (hab : a ≤ b) (hradius : 0 < radius)
    (gap slope inverse weight : ℝ → ℝ)
    (hderiv : ∀ p ∈ Set.Icc a b, HasDerivAt gap (slope p) p)
    (hslope : ContinuousOn slope (Set.Icc a b))
    (hslopePos : ∀ p ∈ Set.Icc a b, 0 < slope p)
    (hleft : gap a = -radius) (hright : gap b = radius)
    (hgap : Set.MapsTo gap (Set.Icc a b) (Set.Icc (-radius) radius))
    (hinverse : ContinuousOn inverse (Set.Icc (-radius) radius))
    (hinverseMap : Set.MapsTo inverse (Set.Icc (-radius) radius) (Set.Icc a b))
    (hinverseLeft : ∀ p ∈ Set.Icc a b, inverse (gap p) = p)
    (hweight : ContinuousOn weight (Set.Icc a b)) :
    Tendsto (fun η : ℝ => ∫ p in a..b,
      regularizedBornRate hbar η (gap p) (weight p) *
        (coefficient * ((d : ℝ) * p ^ (d - 1))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((2 * Real.pi / hbar) *
        (radialDensityOfStates d coefficient (inverse 0) (slope (inverse 0)) *
          weight (inverse 0)))) := by
  let g : ℝ → ℝ := fun p =>
    coefficient * ((d : ℝ) * p ^ (d - 1) / slope p) * weight p
  let density : ℝ → ℝ := g ∘ inverse
  have hg : ContinuousOn g (Set.Icc a b) := by
    dsimp only [g]
    exact (continuousOn_const.mul
      ((continuousOn_const.mul (continuousOn_id.pow _)).div hslope
        (fun p hp => (hslopePos p hp).ne'))).mul hweight
  have hdensity : ContinuousOn density (Set.Icc (-radius) radius) :=
    hg.comp hinverse hinverseMap
  have hzero : (0 : ℝ) ∈ Set.Icc (-radius) radius :=
    ⟨by linarith, hradius.le⟩
  have hlimit := tendsto_integral_regularizedBornRate hbar radius hhbar hradius
    density hdensity
  have hvalue : density 0 =
      radialDensityOfStates d coefficient (inverse 0) (slope (inverse 0)) *
        weight (inverse 0) := by
    simp only [density, Function.comp_apply, g, radialDensityOfStates,
      abs_of_pos (hslopePos (inverse 0) (hinverseMap hzero))]
  rw [hvalue] at hlimit
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  let F : ℝ → ℝ := fun x => regularizedBornRate hbar η x (density x)
  have hF : ContinuousOn F (Set.Icc (-radius) radius) := by
    dsimp only [F, regularizedBornRate]
    exact (continuousOn_const.mul
      ((Lorentzian.continuous_spectralKernel_fixed_broadening η
        (ne_of_gt hη)).comp (continuous_id.div_const hbar)).continuousOn).mul hdensity
  have himage : Set.MapsTo id (gap '' Set.uIcc a b)
      (Set.Icc (-radius) radius) := by
    rw [Set.uIcc_of_le hab]
    rintro x ⟨p, hp, rfl⟩
    exact hgap hp
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := a) (b := b) (f := gap) (f' := slope) (g := F)
    (fun p hp => hderiv p (by simpa only [Set.uIcc_of_le hab] using hp))
    (by simpa only [Set.uIcc_of_le hab] using hslope)
    (hF.mono fun x hx => himage hx)
  change (∫ x in -radius..radius, F x) = _
  rw [← hleft, ← hright, ← hsub]
  apply intervalIntegral.integral_congr
  intro p hp
  have hp' : p ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hp
  change F (gap p) * slope p =
    regularizedBornRate hbar η (gap p) (weight p) *
      (coefficient * ((d : ℝ) * p ^ (d - 1)))
  simp only [F, density, Function.comp_apply, hinverseLeft p hp', g, regularizedBornRate]
  field_simp [(hslopePos p hp').ne']

end QuantumTheory.Transport

namespace QuantumTheory.Transport.FiniteDisorderEnsemble

open QuantumTheory.LinearResponse MeasureTheory
open scoped Interval
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

local notation "Op" => (H →L[ℂ] H)

/-- The exact average of the configuration commutator is the clean mean
commutator plus the impurity-density fluctuation correlation. -/
theorem average_configuration_lie
    (hcentered : ensemble.IsCentered) (X : Ω → Op) :
    ensemble.average (fun ω => ⁅(ensemble.configurationHamiltonian ω).1, X ω⁆) =
      ⁅ensemble.baseHamiltonian.1, ensemble.average X⁆ +
        ensemble.average (fun ω =>
          ⁅(ensemble.impurityPotential ω).1, X ω - ensemble.average X⁆) := by
  let K : Ω → Op := fun ω => (ensemble.configurationHamiltonian ω).1
  let V : Ω → Op := fun ω => (ensemble.impurityPotential ω).1
  let B : Op →ₗ[ℂ] Op →ₗ[ℂ] Op :=
    LinearMap.mul ℂ Op - (LinearMap.mul ℂ Op).flip
  have hK : ensemble.average K = ensemble.baseHamiltonian.1 := by
    change ensemble.average ((fun _ : Ω => ensemble.baseHamiltonian.1) + V) = _
    rw [map_add, ensemble.average_const, show ensemble.average V = 0 from hcentered,
      add_zero]
  have hfluc (ω : Ω) : K ω - ensemble.baseHamiltonian.1 = V ω := by
    change ensemble.baseHamiltonian.1 + V ω - ensemble.baseHamiltonian.1 = V ω
    abel
  have h := LinearMap.finiteWeightedSum_bilinear_eq_mean_add_centered
    (fun ω => (ensemble.probability ω : ℂ))
    (by exact_mod_cast ensemble.probability_sum) B K X
  change ensemble.average (fun ω => K ω * X ω - X ω * K ω) =
    (ensemble.average K * ensemble.average X - ensemble.average X * ensemble.average K) +
      ensemble.average (fun ω =>
        (K ω - ensemble.average K) * (X ω - ensemble.average X) -
          (X ω - ensemble.average X) * (K ω - ensemble.average K)) at h
  rw [hK] at h
  simp_rw [hfluc] at h
  simpa only [LieRing.of_associative_ring_bracket, K, V] using h

/-- Exact averaged von Neumann equation for a configuration-wise operator
trajectory. The hypothesis is the original microscopic equation, not a
kinetic closure; it is supplied by the canonical bounded von Neumann
theorem for evolved density operators. -/
theorem hasDerivAt_average_of_vonNeumann
    (hcentered : ensemble.IsCentered) (hbar : ℝ)
    (X : Ω → ℝ → Op) (t : ℝ)
    (hX : ∀ ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω t⁆) t) :
    HasDerivAt (fun s => ensemble.average (fun ω => X ω s))
      ((-(Complex.I / (hbar : ℂ))) •
        (⁅ensemble.baseHamiltonian.1, ensemble.average (fun ω => X ω t)⁆ +
          ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1,
            X ω t - ensemble.average (fun ξ => X ξ t)⁆))) t := by
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let F : Ω → Op := fun ω => ⁅(ensemble.configurationHamiltonian ω).1, X ω t⁆
  have hd : HasDerivAt (fun s => ensemble.average (fun ω => X ω s))
      (ensemble.average (fun ω => c • F ω)) t := by
    simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply]
    exact HasDerivAt.fun_sum (fun ω _ => (hX ω).const_smul (ensemble.probability ω : ℂ))
  change HasDerivAt (fun s => ensemble.average (fun ω => X ω s))
    (ensemble.average (c • F)) t at hd
  rw [map_smul] at hd
  dsimp only [F] at hd
  rw [ensemble.average_configuration_lie hcentered] at hd
  exact hd

/-- Subtracting the exact mean equation gives the fluctuation dynamics.
The last two terms form a centered impurity commutator; neither may be
dropped in the exact equation. -/
theorem hasDerivAt_fluctuation_of_vonNeumann
    (hcentered : ensemble.IsCentered) (hbar : ℝ)
    (X : Ω → ℝ → Op) (t : ℝ)
    (hX : ∀ ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω t⁆) t)
    (ω : Ω) :
    HasDerivAt (fun s => X ω s - ensemble.average (fun ξ => X ξ s))
      ((-(Complex.I / (hbar : ℂ))) •
        (⁅ensemble.baseHamiltonian.1, X ω t - ensemble.average (fun ξ => X ξ t)⁆ +
          ⁅(ensemble.impurityPotential ω).1, X ω t⁆ -
          ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1,
            X ξ t - ensemble.average (fun ζ => X ζ t)⁆))) t := by
  have hd := (hX ω).sub (ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar X t hX)
  rw [← smul_sub] at hd
  convert hd using 1
  rw [show (ensemble.configurationHamiltonian ω).1 =
    ensemble.baseHamiltonian.1 + (ensemble.impurityPotential ω).1 from rfl]
  simp only [LieRing.of_associative_ring_bracket, mul_add, add_mul, mul_sub, sub_mul]
  congr 1
  abel

private theorem continuous_average_operators (Y : Ω → ℝ → Op)
    (hY : ∀ ω, Continuous (Y ω)) :
    Continuous (fun s => ensemble.average (fun ω => Y ω s)) := by
  simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply]
  exact continuous_finsetSum _ fun ω _ =>
    (hY ω).const_smul (ensemble.probability ω : ℂ)

private theorem continuous_heisenberg_source (system : BoundedFreeSystem H)
    (F : ℝ → Op) (hF : Continuous F) :
    Continuous (fun s => heisenbergEvolution (freePropagatorGroup system) s (F s)) := by
  simp only [heisenbergEvolution_freePropagatorGroup_apply]
  exact (((continuous_freePropagator system).comp continuous_neg).mul hF).mul
    (continuous_freePropagator system)

private theorem continuous_impurity_lie (ω : Ω) (Y : ℝ → Op)
    (hY : Continuous Y) :
    Continuous (fun s => ⁅(ensemble.impurityPotential ω).1, Y s⁆) := by
  simp only [LieRing.of_associative_ring_bracket]
  exact (continuous_const.mul hY).sub (hY.mul continuous_const)

/-- Exact finite-time interaction-picture fluctuation equation. The source
retains the entire impurity commutator minus its ensemble mean; the initial
fluctuation is not assumed to vanish. This is prior to the Born truncation
in Culcer, Sekine and MacDonald (2017), Sec. IV.

The microscopic differentiability hypothesis guarantees finite-time source
integrability. No infinite-time integral or time-local approximation is asserted. -/
theorem fluctuation_interactionPicture_eq_initial_add_integral
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (ω : Ω) (t₀ t : ℝ) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let g := fun s => X ω s - ensemble.average (fun ξ => X ξ s)
    let F := fun s => (-(Complex.I / (hbar : ℂ))) •
      (⁅(ensemble.impurityPotential ω).1, X ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1,
          X ξ s - ensemble.average (fun ζ => X ζ s)⁆))
    heisenbergEvolution (freePropagatorGroup system) t (g t) =
      heisenbergEvolution (freePropagatorGroup system) t₀ (g t₀) +
        ∫ s in t₀..t, heisenbergEvolution (freePropagatorGroup system) s (F s) := by
  intro system g F
  have hcont (ξ : Ω) : Continuous (X ξ) :=
    continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt
  have hmean := ensemble.continuous_average_operators X hcont
  have hsource : Continuous F := by
    dsimp only [F]
    exact ((ensemble.continuous_impurity_lie ω (X ω) (hcont ω)).sub
        (ensemble.continuous_average_operators
          (fun ξ s => ⁅(ensemble.impurityPotential ξ).1,
            X ξ s - ensemble.average (fun ζ => X ζ s)⁆)
          (fun ξ => ensemble.continuous_impurity_lie ξ _
            ((hcont ξ).sub hmean)))).const_smul (-(Complex.I / (hbar : ℂ)))
  have hF : IntervalIntegrable
      (fun s => heisenbergEvolution (freePropagatorGroup system) s (F s))
      MeasureTheory.volume t₀ t :=
    (continuous_heisenberg_source system F hsource).intervalIntegrable t₀ t
  let a := schrodingerGenerator system
  have hg (s : ℝ) : HasDerivAt g (a * g s - g s * a + F s) s := by
    have hd := ensemble.hasDerivAt_fluctuation_of_vonNeumann hcentered hbar X s (hX s) ω
    convert hd using 1
    dsimp only [a, schrodingerGenerator, system, g, F]
    simp only [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_add]
    abel
  have hevol (s : ℝ) (Y : Op) :
      heisenbergEvolution (freePropagatorGroup system) s Y =
        NormedSpace.exp (s • (-a)) * Y * NormedSpace.exp (s • a) := by
    simp only [heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp,
      a, Complex.coe_smul, neg_smul, smul_neg]
  simp_rw [hevol] at hF ⊢
  exact exp_conjugate_eq_initial_add_integral_of_forced_commutator a g F t₀ t hg hF

/-- Exact separation of the first impurity insertion in the fluctuation
from its initial value and the remaining centered fluctuation source.
This is a finite-time identity preceding the Born approximation of
Culcer, Sekine and MacDonald (2017), Sec. IV. The last integral is retained,
not assumed small. -/
theorem fluctuation_interactionPicture_eq_born_add_remainder
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (ω : Ω) (t₀ t : ℝ) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let m := fun s => ensemble.average (fun ξ => X ξ s)
    let g := fun ξ s => X ξ s - m s
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    heisenbergEvolution (freePropagatorGroup system) t (g ω t) =
      heisenbergEvolution (freePropagatorGroup system) t₀ (g ω t₀) +
        (∫ s in t₀..t, heisenbergEvolution (freePropagatorGroup system) s
          (c • ⁅(ensemble.impurityPotential ω).1, m s⁆)) +
        ∫ s in t₀..t, heisenbergEvolution (freePropagatorGroup system) s
          (c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
            ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))) := by
  intro system m g c
  let A : ℝ → Op := fun s => c • ⁅(ensemble.impurityPotential ω).1, m s⁆
  let B : ℝ → Op := fun s => c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
    ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))
  have hcont (ξ : Ω) : Continuous (X ξ) :=
    continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt
  have hm : Continuous m := ensemble.continuous_average_operators X hcont
  have hg (ξ : Ω) : Continuous (g ξ) := (hcont ξ).sub hm
  have hA : Continuous A :=
    (ensemble.continuous_impurity_lie ω m hm).const_smul c
  have hB : Continuous B :=
    ((ensemble.continuous_impurity_lie ω (g ω) (hg ω)).sub
      (ensemble.continuous_average_operators
        (fun ξ s => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆)
        (fun ξ => ensemble.continuous_impurity_lie ξ (g ξ) (hg ξ)))).const_smul c
  have hsplit (s : ℝ) :
      c • (⁅(ensemble.impurityPotential ω).1, X ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆)) =
        A s + B s := by
    dsimp only [A, B, g]
    simp only [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, smul_sub]
    abel
  have h := ensemble.fluctuation_interactionPicture_eq_initial_add_integral
    hcentered hbar hbar_pos X hX ω t₀ t
  change heisenbergEvolution (freePropagatorGroup system) t (g ω t) =
    heisenbergEvolution (freePropagatorGroup system) t₀ (g ω t₀) +
      ∫ s in t₀..t, heisenbergEvolution (freePropagatorGroup system) s
        (c • (⁅(ensemble.impurityPotential ω).1, X ω s⁆ -
          ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))) at h
  simp_rw [hsplit, map_add] at h
  rw [intervalIntegral.integral_add
    ((continuous_heisenberg_source system A hA).intervalIntegrable t₀ t)
    ((continuous_heisenberg_source system B hB).intervalIntegrable t₀ t)] at h
  rw [← add_assoc] at h
  exact h

/-- Exact finite-time decomposition of the mean equation in the
Schrödinger picture. The initial-fluctuation contribution, the two impurity
commutators (Born scattering term), and the remaining centered source are all
retained. In particular no weak-disorder remainder estimate is claimed. -/
theorem hasDerivAt_average_eq_born_add_remainder
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (t₀ t : ℝ) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let m := fun s => ensemble.average (fun ξ => X ξ s)
    let g := fun ξ s => X ξ s - m s
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    let E := heisenbergEvolution (freePropagatorGroup system)
    let initial := fun ω => E (t₀ - t) (g ω t₀)
    let born := fun ω => E (-t) (∫ s in t₀..t, E s
      ⁅(ensemble.impurityPotential ω).1, m s⁆)
    let remainder := fun ω => E (-t) (∫ s in t₀..t, E s
      (c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))))
    HasDerivAt m
      (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
        c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, initial ω⁆) +
        c • (c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, born ω⁆)) +
        c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, remainder ω⁆)) t := by
  intro system m g c E initial born remainder
  have hsplit (ω : Ω) : g ω t = initial ω + c • born ω + remainder ω := by
    have h := ensemble.fluctuation_interactionPicture_eq_born_add_remainder
      hcentered hbar hbar_pos X hX ω t₀ t
    change E t (g ω t) = E t₀ (g ω t₀) +
      (∫ s in t₀..t, E s (c • ⁅(ensemble.impurityPotential ω).1, m s⁆)) +
      ∫ s in t₀..t, E s (c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))) at h
    simp_rw [map_smul] at h
    rw [intervalIntegral.integral_smul] at h
    have he := congrArg (E (-t)) h
    simp only [map_add, map_smul, E, heisenbergEvolution_heisenbergEvolution,
      add_neg_cancel, heisenbergEvolution_zero] at he
    simpa only [initial, born, remainder, E, sub_eq_add_neg, map_smul] using he
  have hd := ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar X t (hX t)
  change HasDerivAt m (c • (⁅ensemble.baseHamiltonian.1, m t⁆ +
    ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, g ω t⁆))) t at hd
  have hfun : (fun ω => ⁅(ensemble.impurityPotential ω).1, g ω t⁆) =
      (fun ω => ⁅(ensemble.impurityPotential ω).1, initial ω⁆) +
      c • (fun ω => ⁅(ensemble.impurityPotential ω).1, born ω⁆) +
      (fun ω => ⁅(ensemble.impurityPotential ω).1, remainder ω⁆) := by
    funext ω
    rw [hsplit ω]
    simp only [Pi.add_apply, Pi.smul_apply, LieRing.of_associative_ring_bracket,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [hfun, map_add, map_add, map_smul] at hd
  simp only [smul_add] at hd
  convert hd using 1
  abel

private theorem norm_op_lie_le (V Y : Op) (M B : ℝ)
    (hM : ‖V‖ ≤ M) (hB : ‖Y‖ ≤ B) : ‖⁅V, Y⁆‖ ≤ 2 * M * B := by
  change ‖V * Y - Y * V‖ ≤ _
  calc
    _ ≤ ‖V * Y‖ + ‖Y * V‖ := norm_sub_le _ _
    _ ≤ ‖V‖ * ‖Y‖ + ‖Y‖ * ‖V‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ M * B + B * M := by
      exact add_le_add
        (mul_le_mul hM hB (norm_nonneg _) ((norm_nonneg _).trans hM))
        (mul_le_mul hB hM (norm_nonneg _) ((norm_nonneg _).trans hB))
    _ = _ := by ring

/-- For a configuration-independent initial operator, unitary evolution bounds
the microscopic trajectories. The exact disorder fluctuation is first order in
the uniform impurity norm on every fixed finite time interval. -/
theorem norm_fluctuation_le_of_common_initial
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (X₀ : Op) (hinit : ∀ ω, X ω 0 = X₀)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (ω : Ω) (t : ℝ) :
    ‖X ω t - ensemble.average (fun ξ => X ξ t)‖ ≤
      6 * ‖Complex.I / (hbar : ℂ)‖ * M * ‖X₀‖ * |t| := by
  let B := ‖X₀‖
  have htrajectory (s : ℝ) (ω : Ω) : ‖X ω s‖ ≤ B := by
    rw [eq_heisenbergEvolution_neg_of_vonNeumann
      (ensemble.configurationSystem hbar hbar_pos ω) (X ω) (fun u => hX u ω) s,
      norm_heisenbergEvolution, hinit ω]
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let E := heisenbergEvolution (freePropagatorGroup system)
  let g := fun ξ s => X ξ s - ensemble.average (fun ζ => X ζ s)
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let F : ℝ → Op := fun s => c • (⁅(ensemble.impurityPotential ω).1, X ω s⁆ -
    ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))
  have hg₀ (ξ : Ω) : ‖g ξ 0‖ = 0 := by
    dsimp only [g]
    simp only [hinit, ensemble.average_const, sub_self, norm_zero]
  have hg (ξ : Ω) (s : ℝ) : ‖g ξ s‖ ≤ 2 * B := by
    exact LinearMap.norm_sub_finiteWeightedAverage_le_of_forall
      ensemble.probability ensemble.probability_nonneg ensemble.probability_sum
      (fun ζ => X ζ s) 0 B
      (fun ζ => by simpa only [sub_zero] using htrajectory s ζ) ξ
  have hsource (s : ℝ) : ‖E s (F s)‖ ≤ 6 * ‖c‖ * M * B := by
    have havg : ‖ensemble.average (fun ξ =>
        ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆)‖ ≤ 2 * M * (2 * B) :=
      LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
        ensemble.probability_nonneg ensemble.probability_sum _ _
        (fun ξ => norm_op_lie_le _ _ M (2 * B) (hpotential ξ) (hg ξ s))
    rw [show ‖E s (F s)‖ = ‖F s‖ from norm_heisenbergEvolution _ _ _]
    dsimp only [F]
    rw [norm_smul]
    calc
      _ ≤ ‖c‖ * (‖⁅(ensemble.impurityPotential ω).1, X ω s⁆‖ +
          ‖ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖c‖ * (2 * M * B + 2 * M * (2 * B)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_op_lie_le _ _ M B (hpotential ω)
            (htrajectory s ω)) havg) (norm_nonneg _)
      _ = _ := by ring
  have h := ensemble.fluctuation_interactionPicture_eq_initial_add_integral
    hcentered hbar hbar_pos X hX ω 0 t
  change E t (g ω t) = E 0 (g ω 0) + ∫ s in (0 : ℝ)..t, E s (F s) at h
  have hz : g ω 0 = 0 := norm_eq_zero.mp (hg₀ ω)
  rw [hz, map_zero, zero_add] at h
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := 6 * ‖c‖ * M * B)
    (f := fun s => E s (F s)) (fun s _ => hsource s)
  rw [← h, show ‖E t (g ω t)‖ = ‖g ω t‖ from norm_heisenbergEvolution _ _ _,
    sub_zero] at hint
  simpa only [g, c, norm_neg] using hint

/-- The exact residual contribution in the mean equation after the Born
scattering term has been separated is bounded by a cubic power of the
uniform impurity norm. The estimate is at fixed finite time and does not
control the kinetic time scaling or the infinite-time Markov limit. -/
theorem norm_born_remainder_le
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (X₀ : Op) (hinit : ∀ ω, X ω 0 = X₀)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M) (t : ℝ) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let g := fun ξ s => X ξ s - ensemble.average (fun ζ => X ζ s)
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    let E := heisenbergEvolution (freePropagatorGroup system)
    let remainder := fun ω => E (-t) (∫ s in (0 : ℝ)..t, E s
      (c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))))
    ‖c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, remainder ω⁆)‖ ≤
      48 * ‖c‖ ^ 3 * M ^ 3 * ‖X₀‖ * |t| ^ 2 := by
  intro system g c E remainder
  let B := ‖X₀‖
  have hB : 0 ≤ B := norm_nonneg _
  have hM : 0 ≤ M := ensemble.uniformPotentialBound_nonneg M hpotential
  let D : ℝ := 6 * ‖c‖ * M * B * |t|
  have hg (ξ : Ω) (s : ℝ) (hs : s ∈ Set.uIoc 0 t) : ‖g ξ s‖ ≤ D := by
    have hsAbs : |s| ≤ |t| := by
      have hmem := Set.uIoc_subset_uIcc hs
      by_cases ht : 0 ≤ t
      · rw [Set.uIcc_of_le ht] at hmem
        rw [abs_of_nonneg hmem.1, abs_of_nonneg ht]
        exact hmem.2
      · have ht' : t ≤ 0 := le_of_not_ge ht
        rw [Set.uIcc_of_ge ht'] at hmem
        rw [abs_of_nonpos hmem.2, abs_of_nonpos ht']
        exact neg_le_neg hmem.1
    have h := ensemble.norm_fluctuation_le_of_common_initial hcentered hbar hbar_pos
      X hX X₀ hinit M hpotential ξ s
    change ‖g ξ s‖ ≤ _ at h
    dsimp only [D]
    calc
      _ ≤ 6 * ‖c‖ * M * B * |s| := by simpa only [c, norm_neg] using h
      _ ≤ _ := mul_le_mul_of_nonneg_left hsAbs (by positivity)
  have hrem (ω : Ω) : ‖remainder ω‖ ≤ (4 * ‖c‖ * M * D) * |t| := by
    let F : ℝ → Op := fun s => c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
      ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))
    have hsource (s : ℝ) (hs : s ∈ Set.uIoc 0 t) :
        ‖E s (F s)‖ ≤ 4 * ‖c‖ * M * D := by
      have havg : ‖ensemble.average (fun ξ =>
          ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆)‖ ≤ 2 * M * D :=
        LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
          ensemble.probability_nonneg ensemble.probability_sum _ _
          (fun ξ => norm_op_lie_le _ _ M D (hpotential ξ) (hg ξ s hs))
      rw [show ‖E s (F s)‖ = ‖F s‖ from norm_heisenbergEvolution _ _ _]
      dsimp only [F]
      rw [norm_smul]
      calc
        _ ≤ ‖c‖ * (‖⁅(ensemble.impurityPotential ω).1, g ω s⁆‖ +
            ‖ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ ‖c‖ * (2 * M * D + 2 * M * D) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (norm_op_lie_le _ _ M D (hpotential ω)
              (hg ω s hs)) havg) (norm_nonneg _)
        _ = _ := by ring
    change ‖E (-t) (∫ s in (0 : ℝ)..t, E s (F s))‖ ≤ _
    rw [show ‖E (-t) (∫ s in (0 : ℝ)..t, E s (F s))‖ =
      ‖∫ s in (0 : ℝ)..t, E s (F s)‖ from norm_heisenbergEvolution _ _ _]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := 4 * ‖c‖ * M * D)
      (f := fun s => E s (F s)) hsource
  have havg : ‖ensemble.average (fun ω =>
      ⁅(ensemble.impurityPotential ω).1, remainder ω⁆)‖ ≤
        2 * M * ((4 * ‖c‖ * M * D) * |t|) :=
    LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
      ensemble.probability_nonneg ensemble.probability_sum _ _
      (fun ω => norm_op_lie_le _ _ M _ (hpotential ω) (hrem ω))
  rw [norm_smul]
  calc
    _ ≤ ‖c‖ * (2 * M * ((4 * ‖c‖ * M * D) * |t|)) :=
      mul_le_mul_of_nonneg_left havg (norm_nonneg _)
    _ = _ := by dsimp only [D]; ring

/-- Second-order Born scattering contribution to the Schrödinger-picture
mean equation, with the entire earlier operator trajectory retained. -/
noncomputable def bornScatteringTerm (hbar : ℝ) (hbar_pos : 0 < hbar)
    (m : ℝ → Op) (t : ℝ) : Op :=
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let E := heisenbergEvolution (freePropagatorGroup system)
  c • (c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1,
    E (-t) (∫ s in (0 : ℝ)..t, E s ⁅(ensemble.impurityPotential ω).1, m s⁆)⁆))

/-- Configuration-wise double commutator in the Born collision integral,
with the free evolution convention of Culcer, Sekine and MacDonald,
Phys. Rev. B 96, 035106 (2017), Eq. (24). -/
noncomputable def bornCollisionKernel (hbar : ℝ) (hbar_pos : 0 < hbar)
    (ω : Ω) (A : Op) (τ : ℝ) : Op :=
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  ⁅(ensemble.impurityPotential ω).1,
    (⁅heisenbergEvolution (freePropagatorGroup system) (-τ)
      (ensemble.impurityPotential ω).1, A⁆)⁆

private noncomputable def bornCollisionLinearMap (ω : Ω) (A : Op) : Op →L[ℂ] Op :=
  (ContinuousLinearMap.mul ℂ Op (ensemble.impurityPotential ω).1 -
    (ContinuousLinearMap.mul ℂ Op).flip (ensemble.impurityPotential ω).1).comp
      ((ContinuousLinearMap.mul ℂ Op).flip A - ContinuousLinearMap.mul ℂ Op A)

private theorem bornCollisionLinearMap_apply (ω : Ω) (A W : Op) :
    ensemble.bornCollisionLinearMap ω A W =
      ⁅(ensemble.impurityPotential ω).1, (⁅W, A⁆)⁆ := rfl

/-- Finite upper-time-cutoff version of the collision integral in the Born
approximation (Culcer, Sekine and MacDonald, Eq. (24)). The sign convention
is that the collision integral is added to the left-hand side of the
kinetic equation. No convergence of the infinite-time integral is asserted. -/
noncomputable def bornCollisionIntegral (hbar : ℝ) (hbar_pos : 0 < hbar)
    (t : ℝ) (A : Op) : Op :=
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let J : Ω → Op := fun ω =>
    ∫ τ in (0 : ℝ)..t, ensemble.bornCollisionKernel hbar hbar_pos ω A τ
  Neg.neg (c • (c • ensemble.average J))

/-- Exponentially regularized finite-time Born collision integral, with
switching rate `η` in inverse time units. -/
noncomputable def finiteTimeRegularizedBornCollisionIntegral
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η t : ℝ) (A : Op) : Op :=
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let J : Ω → Op := fun ω =>
    ∫ τ in (0 : ℝ)..t, Complex.exp (-(η : ℂ) * (τ : ℂ)) •
      ensemble.bornCollisionKernel hbar hbar_pos ω A τ
  Neg.neg (c • (c • ensemble.average J))

@[simp]
theorem finiteTimeRegularizedBornCollisionIntegral_zero_rate
    (hbar : ℝ) (hbar_pos : 0 < hbar) (t : ℝ) (A : Op) :
    ensemble.finiteTimeRegularizedBornCollisionIntegral hbar hbar_pos 0 t A =
      ensemble.bornCollisionIntegral hbar hbar_pos t A := by
  simp only [finiteTimeRegularizedBornCollisionIntegral, bornCollisionIntegral,
    Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul]

/-- Exponentially regularized half-line collision integral. This is not
a claim of existence of the unregularized Markov limit. -/
noncomputable def regularizedBornCollisionIntegral
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (A : Op) : Op :=
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let J : Ω → Op := fun ω =>
    ∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-(η : ℂ) * (τ : ℂ)) •
      ensemble.bornCollisionKernel hbar hbar_pos ω A τ
  Neg.neg (c • (c • ensemble.average J))

/-- At every positive switching rate the operator-valued integrand is
Bochner integrable, by unitarity of the free evolution and exponential
domination. -/
theorem integrableOn_regularizedBornCollisionKernel
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η)
    (ω : Ω) (A : Op) :
    IntegrableOn (fun τ : ℝ => Complex.exp (-(η : ℂ) * (τ : ℂ)) •
      ensemble.bornCollisionKernel hbar hbar_pos ω A τ)
      (Set.Ioi 0) MeasureTheory.volume := by
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let V := (ensemble.impurityPotential ω).1
  let L := ensemble.bornCollisionLinearMap ω A
  let f : ℝ → Op := fun τ => Complex.exp (-(η : ℂ) * (τ : ℂ)) •
    heisenbergEvolution (freePropagatorGroup system) (-τ) V
  have hi : IntegrableOn f (Set.Ioi 0) MeasureTheory.volume :=
    integrableOn_backwardHeisenbergLaplaceIntegrand system η hη V
  have h := L.integrable_comp hi
  simpa only [IntegrableOn, Function.comp_def, L, f, map_smul, bornCollisionLinearMap_apply,
    bornCollisionKernel, system, V] using h

/-- The regularized Born collision integral is the double commutator
with the backward Heisenberg Laplace transform of each impurity potential.
The scalar energy-gap law for this transform is independent of disorder. -/
theorem regularizedBornCollisionIntegral_eq_laplaceTransform
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η) (A : Op) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A =
      -(c • (c • ensemble.average (fun ω =>
        ⁅(ensemble.impurityPotential ω).1,
          (⁅backwardHeisenbergLaplaceTransform system η
            (ensemble.impurityPotential ω).1, A⁆)⁆))) := by
  intro system c
  have h (ω : Ω) :
      (∫ τ in Set.Ioi (0 : ℝ), Complex.exp (-(η : ℂ) * (τ : ℂ)) •
        ensemble.bornCollisionKernel hbar hbar_pos ω A τ) =
      ⁅(ensemble.impurityPotential ω).1,
        (⁅backwardHeisenbergLaplaceTransform system η (ensemble.impurityPotential ω).1, A⁆)⁆ := by
    let V := (ensemble.impurityPotential ω).1
    let L := ensemble.bornCollisionLinearMap ω A
    let f : ℝ → Op := fun τ => Complex.exp (-(η : ℂ) * (τ : ℂ)) •
      heisenbergEvolution (freePropagatorGroup system) (-τ) V
    have hi : IntegrableOn f (Set.Ioi 0) MeasureTheory.volume :=
      integrableOn_backwardHeisenbergLaplaceIntegrand system η hη V
    have heq := L.integral_comp_comm hi
    simpa only [L, f, map_smul, bornCollisionLinearMap_apply,
      bornCollisionKernel, backwardHeisenbergLaplaceTransform, system, V] using heq
  simp only [regularizedBornCollisionIntegral, h, c]

/-- Positive-rate Born transition kernel in a finite energy basis. The
disorder average of the squared impurity matrix element is real. -/
noncomputable def regularizedBornTransitionRate
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (b : OrthonormalBasis ι ℂ H)
    (energy : ι → ℝ) (m n : ι) : ℝ :=
  regularizedBornRate hbar η (energy m - energy n)
    (∑ ω, ensemble.probability ω *
      ‖inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n))‖ ^ 2)

/-- The regularized Born transition weights are nonnegative. -/
theorem regularizedBornTransitionRate_nonneg
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (hη : 0 ≤ η) (b : OrthonormalBasis ι ℂ H)
    (energy : ι → ℝ) (m n : ι) :
    0 ≤ ensemble.regularizedBornTransitionRate hbar η b energy m n := by
  unfold regularizedBornTransitionRate regularizedBornRate
  exact mul_nonneg (mul_nonneg (by positivity) (Lorentzian.spectralKernel_nonneg _ _ hη))
    (Finset.sum_nonneg fun ω _ => mul_nonneg (ensemble.probability_nonneg ω) (sq_nonneg _))

/-- At positive width the support of the Born kernel is determined by impurity
matrix elements on configurations of positive probability, not energy matching.
Compare the diagonal part of Culcer, Sekine and MacDonald, arXiv:1612.06865,
Eq. (27): their on-shell delta is replaced here by a strictly positive Lorentzian. -/
theorem regularizedBornTransitionRate_pos_iff
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (hhbar : 0 < hbar) (hη : 0 < η)
    (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ) (m n : ι) :
    0 < ensemble.regularizedBornTransitionRate hbar η b energy m n ↔
      ∃ ω, 0 < ensemble.probability ω ∧
        inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n)) ≠ 0 := by
  unfold regularizedBornTransitionRate regularizedBornRate Lorentzian.spectralKernel
  rw [mul_pos_iff_of_pos_left (by positivity), Finset.sum_pos_iff_of_nonneg
    (fun ω _ => mul_nonneg (ensemble.probability_nonneg ω) (sq_nonneg _))]
  simp only [Finset.mem_univ, true_and, mul_pos_iff, not_lt_of_ge
    (sq_nonneg (_ : ℝ)), and_false, or_false, sq_pos_iff, norm_ne_zero_iff]

/-- Self-adjoint impurity potentials and even Lorentzian detuning give
symmetric transition rates, including degenerate energies. -/
theorem regularizedBornTransitionRate_symm
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (b : OrthonormalBasis ι ℂ H)
    (energy : ι → ℝ) (m n : ι) :
    ensemble.regularizedBornTransitionRate hbar η b energy m n =
      ensemble.regularizedBornTransitionRate hbar η b energy n m := by
  have hgap : (energy n - energy m) / hbar = -((energy m - energy n) / hbar) := by ring
  have hnorm (ω : Ω) :
      ‖inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n))‖ =
        ‖inner ℂ (b n) ((ensemble.impurityPotential ω).1 (b m))‖ := by
    have hc : starRingEnd ℂ (inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n))) =
        inner ℂ (b n) ((ensemble.impurityPotential ω).1 (b m)) := by
      rw [inner_conj_symm]
      exact (ensemble.impurityPotential ω).2.isSymmetric.apply_clm _ _
    rw [← hc, starRingEnd_apply, norm_star]
  simp only [regularizedBornTransitionRate, regularizedBornRate, hgap,
    Lorentzian.spectralKernel, neg_sq, hnorm]

/-- Energy-basis matrix elements of the regularized Born collision integral
for arbitrary bounded input. The inner commutator is a matrix product
difference with the Laplace-transformed impurity. No diagonal input,
nondegeneracy, or secular approximation is required. Both intermediate
state sums and both complex detunings are retained. -/
theorem inner_regularizedBornCollisionIntegral
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Op) (m l : ι) :
    let v := fun ω i j => inner ℂ (b i) ((ensemble.impurityPotential ω).1 (b j))
    let a := fun i j => inner ℂ (b i) (A (b j))
    let r := fun i j => ((η : ℂ) + Complex.I * (((energy i - energy j) / hbar : ℝ) : ℂ))⁻¹
    let k := fun ω i j => ∑ n : ι,
      (r i n * v ω i n * a n j - a i n * (r n j * v ω n j))
    inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A (b l)) =
      ((1 / hbar ^ 2 : ℝ) : ℂ) * ensemble.average (fun ω =>
        ∑ n : ι, (v ω m n * k ω n l - k ω m n * v ω n l)) := by
  intro v a r k
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let W : Ω → Op := fun ω =>
    backwardHeisenbergLaplaceTransform system η (ensemble.impurityPotential ω).1
  let F : Ω → Op := fun ω => ⁅(ensemble.impurityPotential ω).1, (⁅W ω, A⁆)⁆
  let L : Op →L[ℂ] ℂ := (innerSL ℂ (b m)).comp (ContinuousLinearMap.apply ℂ H (b l))
  have h := ensemble.regularizedBornCollisionIntegral_eq_laplaceTransform hbar hbar_pos η hη A
  change ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A =
    -(c • (c • ensemble.average F)) at h
  change L (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A) = _
  rw [h, map_neg, map_smul, map_smul]
  have hmean : L (ensemble.average F) = ensemble.average (fun ω => L (F ω)) :=
    LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ)) L.toLinearMap F
  rw [hmean]
  have hprod (S T : Op) (i j : ι) :
      inner ℂ (b i) ((S * T) (b j)) =
        ∑ n : ι, inner ℂ (b i) (S (b n)) * inner ℂ (b n) (T (b j)) := by
    have hs := b.sum_inner_mul_inner (S.adjoint (b i)) (T (b j))
    simpa only [ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp] using hs.symm
  have hW (ω : Ω) (i j : ι) : inner ℂ (b i) (W ω (b j)) = r i j * v ω i j :=
    inner_backwardHeisenbergLaplaceTransform_of_eigenvectors system (b j) (b i)
      (energy j) (energy i) (heigen j) (heigen i) (ensemble.impurityPotential ω).1 η hη
  have hk (ω : Ω) (i j : ι) :
      inner ℂ (b i) ((⁅W ω, A⁆ : Op) (b j)) = k ω i j := by
    change inner ℂ (b i) ((W ω * A - A * W ω) (b j)) = _
    rw [sub_apply, inner_sub_right, hprod, hprod, ← Finset.sum_sub_distrib]
    simp only [hW, k, a]
  have hpoint (ω : Ω) : L (F ω) =
      ∑ n : ι, (v ω m n * k ω n l - k ω m n * v ω n l) := by
    let V := (ensemble.impurityPotential ω).1
    let C : Op := ⁅W ω, A⁆
    change inner ℂ (b m) ((V * C - C * V) (b l)) = _
    rw [sub_apply, inner_sub_right, hprod, hprod, ← Finset.sum_sub_distrib]
    simp only [C, hk, v, V]
  simp_rw [hpoint]
  have hc : -(c * c) = ((1 / hbar ^ 2 : ℝ) : ℂ) := by
    have hh : (hbar : ℂ) ≠ 0 := by exact_mod_cast hbar_pos.ne'
    dsimp only [c]
    push_cast
    field_simp [hh]
    simp
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← neg_mul, hc]

/-- The regularized Born collision integral on a diagonal density matrix,
evaluated at arbitrary output indices. This is the finite-energy-basis form
of the collision-induced coherence source in Culcer, Sekine and MacDonald
(2017), Sec. IV B, Eqs. (24), (27), (28), before removing the regulator.
No momentum-diagonal disorder law or continuum principal-value limit is
assumed. In particular, a diagonal input need not have diagonal output. -/
theorem inner_regularizedBornCollisionIntegral_of_diagonal
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Observable H) (occupation : ι → ℝ)
    (hdiag : ∀ i, A.1 (b i) = (occupation i : ℂ) • b i) (m l : ι) :
    inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A.1 (b l)) =
      ∑ n : ι, ((1 / hbar ^ 2 : ℝ) : ℂ) *
        ensemble.average (fun ω =>
          inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n)) *
            inner ℂ (b n) ((ensemble.impurityPotential ω).1 (b l))) *
        ((((occupation l : ℂ) - (occupation n : ℂ)) *
          ((η : ℂ) + Complex.I * (((energy n - energy l) / hbar : ℝ) : ℂ))⁻¹) -
          (((occupation n : ℂ) - (occupation m : ℂ)) *
          ((η : ℂ) + Complex.I * (((energy m - energy n) / hbar : ℝ) : ℂ))⁻¹)) := by
  classical
  let v := fun (ω : Ω) (i j : ι) => inner ℂ (b i) ((ensemble.impurityPotential ω).1 (b j))
  let a := fun (i j : ι) => inner ℂ (b i) (A.1 (b j))
  let r := fun (i j : ι) => ((η : ℂ) + Complex.I * (((energy i - energy j) / hbar : ℝ) : ℂ))⁻¹
  let k := fun (ω : Ω) (i j : ι) => ∑ n : ι,
    (r i n * v ω i n * a n j - a i n * (r n j * v ω n j))
  have ha (i j : ι) : a i j = if i = j then (occupation j : ℂ) else 0 := by
    change inner ℂ (b i) (A.1 (b j)) = _
    rw [hdiag j, inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) i j]
    split <;> simp
  have hk (ω : Ω) (i j : ι) :
      k ω i j = ((occupation j : ℂ) - (occupation i : ℂ)) * (r i j * v ω i j) := by
    dsimp only [k]
    rw [Finset.sum_sub_distrib]
    have h₁ : (∑ n : ι, r i n * v ω i n * a n j) =
        r i j * v ω i j * (occupation j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp [ha]
      · intro n _ hn
        simp [ha, hn]
      · simp
    have h₂ : (∑ n : ι, a i n * (r n j * v ω n j)) =
        (occupation i : ℂ) * (r i j * v ω i j) := by
      rw [Finset.sum_eq_single i]
      · simp [ha]
      · intro n _ hn
        simp [ha, Ne.symm hn]
      · simp
    rw [h₁, h₂]
    ring
  have h := ensemble.inner_regularizedBornCollisionIntegral hbar hbar_pos η hη
    b energy heigen A.1 m l
  change inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A.1 (b l)) =
    ((1 / hbar ^ 2 : ℝ) : ℂ) * ensemble.average (fun ω =>
      ∑ n : ι, (v ω m n * k ω n l - k ω m n * v ω n l)) at h
  rw [h]
  simp_rw [hk]
  have hpoint (ω : Ω) :
      (∑ n : ι, (v ω m n * (((occupation l : ℂ) - (occupation n : ℂ)) *
          (r n l * v ω n l)) -
        (((occupation n : ℂ) - (occupation m : ℂ)) * (r m n * v ω m n)) * v ω n l)) =
      ∑ n : ι, (v ω m n * v ω n l) *
        ((((occupation l : ℂ) - (occupation n : ℂ)) * r n l) -
          (((occupation n : ℂ) - (occupation m : ℂ)) * r m n)) := by
    apply Finset.sum_congr rfl
    intro n _
    ring
  simp_rw [hpoint]
  simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  dsimp only [v, r]
  ring

/-- The positive-rate Born collision integral on a diagonal operator is
the finite energy-basis gain-loss sum. The Lorentzian is expressed in
frequency units, with switching rate `η` (inverse time). This is the
regularized form of the diagonal collision term in Eq. (27) of Culcer,
Sekine and MacDonald (2017), not the zero-rate continuum limit. -/
theorem inner_regularizedBornCollisionIntegral_diag
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Observable H) (occupation : ι → ℝ)
    (hdiag : ∀ i, A.1 (b i) = (occupation i : ℂ) • b i) (m : ι) :
    inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A.1 (b m)) =
      -((finiteCollision (ensemble.regularizedBornTransitionRate hbar η b energy)
        occupation m : ℝ) : ℂ) := by
  rw [ensemble.inner_regularizedBornCollisionIntegral_of_diagonal hbar hbar_pos η hη
    b energy heigen A occupation hdiag m m]
  simp only [finiteCollision, regularizedBornTransitionRate, regularizedBornRate, average,
    LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  let x : ℝ := (energy m - energy n) / hbar
  have hx : (energy n - energy m) / hbar = -x := by dsimp only [x]; ring
  have hcoeff :
      (((occupation m : ℂ) - (occupation n : ℂ)) *
        ((η : ℂ) + Complex.I * (((energy n - energy m) / hbar : ℝ) : ℂ))⁻¹) -
      (((occupation n : ℂ) - (occupation m : ℂ)) *
        ((η : ℂ) + Complex.I * (x : ℂ))⁻¹) =
      ((2 * Lorentzian.spectralKernel x η : ℝ) : ℂ) *
        ((occupation m : ℂ) - (occupation n : ℂ)) := by
    rw [hx, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg]
    calc
      _ = (((η : ℂ) + Complex.I * (x : ℂ))⁻¹ +
          ((η : ℂ) - Complex.I * (x : ℂ))⁻¹) *
          ((occupation m : ℂ) - (occupation n : ℂ)) := by ring
      _ = _ := by rw [Lorentzian.inv_rate_add_I_add_inv_rate_sub_I_eq_two_spectralKernel]
  rw [hcoeff]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  let V := (ensemble.impurityPotential ω).1
  have hc : starRingEnd ℂ (inner ℂ (b m) (V (b n))) =
      inner ℂ (b n) (V (b m)) := by
    rw [inner_conj_symm]
    exact (ensemble.impurityPotential ω).2.isSymmetric.apply_clm _ _
  have hV : inner ℂ (b m) (V (b n)) * inner ℂ (b n) (V (b m)) =
      ((‖inner ℂ (b m) (V (b n))‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change ((1 / hbar ^ 2 : ℝ) : ℂ) *
      ((ensemble.probability ω : ℂ) * (inner ℂ (b m) (V (b n)) *
        inner ℂ (b n) (V (b m)))) *
      (((2 * Lorentzian.spectralKernel x η : ℝ) : ℂ) *
        ((occupation m : ℂ) - (occupation n : ℂ))) = _
  rw [hV]
  push_cast
  ring

/-- Error in the finite gain–loss equation when replacing an input `X` by a
diagonal observable `A`. For the diagonal part of `X`, the error is controlled
by the coherence norm. This compares the regulated versions of Culcer, Sekine
and MacDonald (2017), Eqs. (24) and (27); it neither assumes small coherences
nor provides uniform control as the switching rate goes to zero. -/
theorem norm_inner_regularizedBornCollisionIntegral_add_finiteCollision_le
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Observable H) (occupation : ι → ℝ)
    (hdiag : ∀ i, A.1 (b i) = (occupation i : ℂ) • b i)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (X : Op) (m : ι) :
    ‖inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η X (b m)) +
      ((finiteCollision (ensemble.regularizedBornTransitionRate hbar η b energy)
        occupation m : ℝ) : ℂ)‖ ≤ 4 * M ^ 2 / (hbar ^ 2 * η) * ‖X - A.1‖ := by
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let V := fun ω => (ensemble.impurityPotential ω).1
  let W := fun ω => backwardHeisenbergLaplaceTransform system η (V ω)
  have hw (ω : Ω) : ‖W ω‖ ≤ (1 / η) * M := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have he : (∫ t : ℝ in Set.Ioi 0, ‖Complex.exp (-(η : ℂ) * (t : ℂ)) •
        heisenbergEvolution (freePropagatorGroup system) (-t) (V ω)‖) =
        (1 / η) * ‖V ω‖ := by
      simp only [norm_smul, norm_heisenbergEvolution]
      simp [Complex.norm_exp, -neg_mul,
        integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hη)]
    exact he.le.trans (mul_le_mul_of_nonneg_left (hpotential ω) (by positivity))
  have havg : ‖ensemble.average (fun ω => ⁅V ω, ⁅W ω, X - A.1⁆⁆)‖ ≤
      2 * M * (2 * ((1 / η) * M) * ‖X - A.1‖) :=
    LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
      ensemble.probability_nonneg ensemble.probability_sum _ _ (fun ω =>
        norm_op_lie_le _ _ _ _ (hpotential ω) (norm_op_lie_le _ _ _ _ (hw ω) le_rfl))
  let K := ensemble.regularizedBornCollisionIntegral hbar hbar_pos η
  rw [← sub_neg_eq_add, ← ensemble.inner_regularizedBornCollisionIntegral_diag
    hbar hbar_pos η hη b energy heigen A occupation hdiag m, ← inner_sub_right]
  change ‖inner ℂ (b m) ((K X - K A.1) (b m))‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.norm_eq_one, one_mul]
  refine ((K X - K A.1).le_opNorm (b m)).trans ?_
  rw [b.orthonormal.norm_eq_one, mul_one]
  simp only [K, ensemble.regularizedBornCollisionIntegral_eq_laplaceTransform
    hbar hbar_pos η hη]
  rw [neg_sub_neg, ← neg_sub, ← smul_sub, ← smul_sub, ← map_sub]
  change ‖-(-(Complex.I / (hbar : ℂ)) • (-(Complex.I / (hbar : ℂ)) •
    ensemble.average (fun ω => ⁅V ω, ⁅W ω, X⁆⁆ - ⁅V ω, ⁅W ω, A.1⁆⁆)))‖ ≤ _
  simp only [← lie_sub, norm_neg, norm_smul, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hbar_pos]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg
    (by positivity : 0 ≤ 1 / hbar)) (by positivity : 0 ≤ 1 / hbar)).trans_eq (by ring)

/-- Total diagonal occupation is conserved by the finite-basis Born
collision operator. The loss-minus-gain sign agrees with Culcer, Sekine
and MacDonald, arXiv:1612.06865, Eq. (27), first line. Symmetry implies
balance; neither diagonal closure nor a continuum kinetic limit follows. -/
theorem sum_inner_regularizedBornCollisionIntegral_diag_eq_zero
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Observable H) (occupation : ι → ℝ)
    (hdiag : ∀ i, A.1 (b i) = (occupation i : ℂ) • b i) :
    ∑ m : ι, inner ℂ (b m)
      (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A.1 (b m)) = 0 := by
  simp_rw [ensemble.inner_regularizedBornCollisionIntegral_diag hbar hbar_pos η hη
    b energy heigen A occupation hdiag]
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum,
    (sum_finiteCollision_eq_zero_iff (ensemble.regularizedBornTransitionRate hbar η b energy)).mpr
      (fun _ => Finset.sum_congr rfl fun _ _ =>
        ensemble.regularizedBornTransitionRate_symm hbar η b energy _ _) occupation]
  simp

/-- At fixed positive switching rate, the finite observation-time
collision integral converges in operator norm to the half-line integral.
Regulator removal and kinetic scaling are separate limits. -/
theorem tendsto_finiteTimeRegularizedBornCollisionIntegral
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η) (A : Op) :
    Filter.Tendsto
      (fun t : ℝ => ensemble.finiteTimeRegularizedBornCollisionIntegral hbar hbar_pos η t A)
      Filter.atTop
      (nhds (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A)) := by
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let f : Ω → ℝ → Op := fun ω τ => Complex.exp (-(η : ℂ) * (τ : ℂ)) •
    ensemble.bornCollisionKernel hbar hbar_pos ω A τ
  have hω (ω : Ω) : Filter.Tendsto
      (fun t : ℝ => ∫ τ in (0 : ℝ)..t, f ω τ)
      Filter.atTop (nhds (∫ τ in Set.Ioi (0 : ℝ), f ω τ)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (μ := MeasureTheory.volume) (f := f ω) (b := fun t : ℝ => t) 0
      (ensemble.integrableOn_regularizedBornCollisionKernel hbar hbar_pos η hη ω A)
      Filter.tendsto_id
  have hmean : Filter.Tendsto
      (fun t : ℝ => ensemble.average (fun ω => ∫ τ in (0 : ℝ)..t, f ω τ))
      Filter.atTop (nhds (ensemble.average (fun ω => ∫ τ in Set.Ioi (0 : ℝ), f ω τ))) := by
    simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply]
    exact tendsto_finsetSum _ fun ω _ =>
      tendsto_const_nhds.smul (hω ω)
  exact ((tendsto_const_nhds (x := c)).smul
    ((tendsto_const_nhds (x := c)).smul hmean)).neg

/-- If the earlier mean operator is reconstructed by free backward
evolution of its present value, the time-nonlocal Born scattering term
is exactly the negative finite-time collision integral. This is an
identity for the specified trajectory, not a claim that the actual
disordered mean follows the clean equation. -/
theorem bornScatteringTerm_free_backward_eq_neg_collisionIntegral
    (hbar : ℝ) (hbar_pos : 0 < hbar) (t : ℝ) (A : Op) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let E := heisenbergEvolution (freePropagatorGroup system)
    ensemble.bornScatteringTerm hbar hbar_pos (fun s => E (t - s) A) t =
      -ensemble.bornCollisionIntegral hbar hbar_pos t A := by
  intro system E
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  change c • (c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1,
      E (-t) (∫ s in (0 : ℝ)..t, E s
        ⁅(ensemble.impurityPotential ω).1, E (t - s) A⁆)⁆)) =
    -(-(c • (c • ensemble.average (fun ω => ∫ τ in (0 : ℝ)..t,
      ⁅(ensemble.impurityPotential ω).1, (⁅E (-τ) (ensemble.impurityPotential ω).1, A⁆)⁆))))
  rw [neg_neg]
  have hpoint (ω : Ω) :
      ⁅(ensemble.impurityPotential ω).1, E (-t) (∫ s in (0 : ℝ)..t,
        E s ⁅(ensemble.impurityPotential ω).1, E (t - s) A⁆)⁆ =
      ∫ τ in (0 : ℝ)..t, ⁅(ensemble.impurityPotential ω).1,
        (⁅E (-τ) (ensemble.impurityPotential ω).1, A⁆)⁆ := by
    let V := (ensemble.impurityPotential ω).1
    let L : Op →L[ℂ] Op :=
      ((ContinuousLinearMap.mul ℂ Op).flip (freePropagator system (-t))).comp
        (ContinuousLinearMap.mul ℂ Op (freePropagator system t))
    let C : Op →L[ℂ] Op :=
      ContinuousLinearMap.mul ℂ Op V - (ContinuousLinearMap.mul ℂ Op).flip V
    have hL (Y : Op) : L Y = E (-t) Y := by
      change freePropagator system t * Y * freePropagator system (-t) = _
      simp only [E, heisenbergEvolution_freePropagatorGroup_apply, neg_neg]
    have hC (Y : Op) : C Y = ⁅V, Y⁆ := rfl
    let f : ℝ → Op := fun s => E s ⁅V, E (t - s) A⁆
    have hf : Continuous f := by
      apply continuous_heisenberg_source
      apply ensemble.continuous_impurity_lie
      exact (continuous_heisenbergEvolution system A).comp
        (continuous_const.sub continuous_id)
    have hi : IntervalIntegrable f MeasureTheory.volume 0 t :=
      hf.intervalIntegrable 0 t
    have hmap := ((C.comp L).intervalIntegral_comp_comm hi).symm
    change C (L (∫ s in (0 : ℝ)..t, f s)) =
      ∫ s in (0 : ℝ)..t, C (L (f s)) at hmap
    simp_rw [hL, hC] at hmap
    change ⁅V, E (-t) (∫ s in (0 : ℝ)..t, f s)⁆ = _
    rw [hmap]
    let k : ℝ → Op := fun τ => ⁅V, (⁅E (-τ) V, A⁆)⁆
    calc
      _ = ∫ s in (0 : ℝ)..t, k (t - s) := by
        apply intervalIntegral.integral_congr
        intro s _
        have hrel (Y : Op) : E (-t) (E s Y) = E (s - t) Y := by
          simpa only [E, sub_eq_add_neg] using
            heisenbergEvolution_heisenbergEvolution (freePropagatorGroup system) Y s (-t)
        have hc : E (s - t) (E (t - s) A) = A := by
          simp only [E, heisenbergEvolution_heisenbergEvolution,
            show t - s + (s - t) = 0 by ring, heisenbergEvolution_zero]
        dsimp only [f, k]
        rw [hrel]
        simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul, hc,
          show -(t - s) = s - t by ring]
      _ = ∫ τ in (0 : ℝ)..t, k τ := by
        simpa using intervalIntegral.integral_comp_sub_left
          (f := k) (a := (0 : ℝ)) (b := t) t
  simp_rw [hpoint]

/-- A uniform bound on the difference between two histories bounds the
difference of their Born scattering contributions. In particular, one may
take the second history to be the free backward evolution of the present
mean operator. This does not assume that the history error is small. -/
theorem norm_bornScatteringTerm_sub_le
    (hbar : ℝ) (hbar_pos : 0 < hbar) (m n : ℝ → Op)
    (hm : Continuous m) (hn : Continuous n)
    (M D : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (t : ℝ) (hD : ∀ s ∈ Set.uIoc 0 t, ‖m s - n s‖ ≤ D) :
    ‖ensemble.bornScatteringTerm hbar hbar_pos m t -
      ensemble.bornScatteringTerm hbar hbar_pos n t‖ ≤
      4 * ‖Complex.I / (hbar : ℂ)‖ ^ 2 * M ^ 2 * D * |t| := by
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let E := heisenbergEvolution (freePropagatorGroup system)
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let F (p : ℝ → Op) (ω : Ω) : Op :=
    ⁅(ensemble.impurityPotential ω).1, E (-t) (∫ s in (0 : ℝ)..t,
      E s ⁅(ensemble.impurityPotential ω).1, p s⁆)⁆
  let d : ℝ → Op := fun s => m s - n s
  have hF (ω : Ω) : F m ω - F n ω = F d ω := by
    have him : IntervalIntegrable (fun s => E s ⁅(ensemble.impurityPotential ω).1, m s⁆)
        MeasureTheory.volume 0 t :=
      (continuous_heisenberg_source system _ (ensemble.continuous_impurity_lie ω m hm)).intervalIntegrable 0 t
    have hin : IntervalIntegrable (fun s => E s ⁅(ensemble.impurityPotential ω).1, n s⁆)
        MeasureTheory.volume 0 t :=
      (continuous_heisenberg_source system _ (ensemble.continuous_impurity_lie ω n hn)).intervalIntegrable 0 t
    have hsplit (s : ℝ) : E s ⁅(ensemble.impurityPotential ω).1, d s⁆ =
        E s ⁅(ensemble.impurityPotential ω).1, m s⁆ -
          E s ⁅(ensemble.impurityPotential ω).1, n s⁆ := by
      dsimp only [d]
      rw [lie_sub, map_sub]
    dsimp only [F]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub him hin, map_sub, lie_sub]
  change ‖c • (c • ensemble.average (F m)) -
    c • (c • ensemble.average (F n))‖ ≤ _
  rw [← smul_sub, ← smul_sub, ← map_sub]
  have heq : F m - F n = F d := funext hF
  rw [heq, norm_smul, norm_smul]
  have hbound (ω : Ω) : ‖F d ω‖ ≤ 2 * M * ((2 * M * D) * |t|) := by
    apply norm_op_lie_le _ _ M _ (hpotential ω)
    rw [show ‖E (-t) (∫ s in (0 : ℝ)..t, E s ⁅(ensemble.impurityPotential ω).1, d s⁆)‖ =
      ‖∫ s in (0 : ℝ)..t, E s ⁅(ensemble.impurityPotential ω).1, d s⁆‖
      from norm_heisenbergEvolution _ _ _]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := 2 * M * D)
      (f := fun s => E s ⁅(ensemble.impurityPotential ω).1, d s⁆) (fun s hs => by
        rw [show ‖E s ⁅(ensemble.impurityPotential ω).1, d s⁆‖ =
          ‖⁅(ensemble.impurityPotential ω).1, d s⁆‖ from norm_heisenbergEvolution _ _ _]
        exact norm_op_lie_le _ _ M D (hpotential ω) (hD s hs))
  have havg := LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
    ensemble.probability_nonneg ensemble.probability_sum (F d)
    (2 * M * ((2 * M * D) * |t|)) hbound
  calc
    _ ≤ ‖c‖ * (‖c‖ * (2 * M * ((2 * M * D) * |t|))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by simp only [c, norm_neg]; ring

/-- The averaged microscopic equation differs from its clean and second-order
Born scattering terms by at most a cubic impurity contribution for a common
initial operator. This is an estimate on the equation itself, at fixed time,
not a bound on the difference between solutions of two evolution equations. -/
theorem norm_deriv_average_sub_born_le
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (X₀ : Op) (hinit : ∀ ω, X ω 0 = X₀)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M) (t : ℝ) :
    let m := fun s => ensemble.average (fun ξ => X ξ s)
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    ‖deriv m t - (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
      ensemble.bornScatteringTerm hbar hbar_pos m t)‖ ≤
      48 * ‖c‖ ^ 3 * M ^ 3 * ‖X₀‖ * |t| ^ 2 := by
  intro m c
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let E := heisenbergEvolution (freePropagatorGroup system)
  let born := fun ω => E (-t) (∫ s in (0 : ℝ)..t, E s
    ⁅(ensemble.impurityPotential ω).1, m s⁆)
  change ‖deriv m t - (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
    c • (c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, born ω⁆)))‖ ≤ _
  let g := fun ξ s => X ξ s - m s
  let remainder := fun ω => E (-t) (∫ s in (0 : ℝ)..t, E s
      (c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))))
  have hd := ensemble.hasDerivAt_average_eq_born_add_remainder
    hcentered hbar hbar_pos X hX 0 t
  change HasDerivAt m
    (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
      c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, E (0 - t) (g ω 0)⁆) +
      c • (c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, born ω⁆)) +
      c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, remainder ω⁆)) t at hd
  have hg (ω : Ω) : g ω 0 = 0 := by
    simp only [g, m, hinit, ensemble.average_const, sub_self]
  simp only [hg, map_zero, lie_zero, ensemble.average_const, smul_zero, add_zero] at hd
  rw [hd.deriv, add_sub_cancel_left]
  exact ensemble.norm_born_remainder_le hcentered hbar hbar_pos X hX X₀ hinit M hpotential t

/-- The exact mean history differs from free backward propagation of its
present value only at second order in the impurity norm. The estimate uses
the first-order fluctuation bound, not a Markov approximation. -/
theorem norm_average_sub_free_backward_le
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (X₀ : Op) (hinit : ∀ ω, X ω 0 = X₀)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let m := fun u => ensemble.average (fun ξ => X ξ u)
    ‖m s - heisenbergEvolution (freePropagatorGroup system) (t - s) (m t)‖ ≤
      12 * ‖Complex.I / (hbar : ℂ)‖ ^ 2 * M ^ 2 * ‖X₀‖ * t * (t - s) := by
  intro system m
  let E := heisenbergEvolution (freePropagatorGroup system)
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let a := schrodingerGenerator system
  let g := fun ξ u => X ξ u - m u
  let F : ℝ → Op := fun u => c • ensemble.average (fun ξ =>
    ⁅(ensemble.impurityPotential ξ).1, g ξ u⁆)
  have hcont (ξ : Ω) : Continuous (X ξ) :=
    continuous_iff_continuousAt.2 fun u => (hX u ξ).continuousAt
  have hm : Continuous m := ensemble.continuous_average_operators X hcont
  have hF : Continuous F :=
    (ensemble.continuous_average_operators
      (fun ξ u => ⁅(ensemble.impurityPotential ξ).1, g ξ u⁆)
      (fun ξ => ensemble.continuous_impurity_lie ξ _ ((hcont ξ).sub hm))).const_smul c
  have hevol (u : ℝ) (Y : Op) :
      E u Y = NormedSpace.exp (u • (-a)) * Y * NormedSpace.exp (u • a) := by
    simp only [E, heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp,
      a, Complex.coe_smul, neg_smul, smul_neg]
  have hx (u : ℝ) : HasDerivAt m (a * m u - m u * a + F u) u := by
    have h := ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar X u (hX u)
    convert h using 1
    dsimp only [a, schrodingerGenerator, system, F, g, m, c]
    simp only [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_add]
  have hi : IntervalIntegrable (fun u => E u (F u)) MeasureTheory.volume s t :=
    (continuous_heisenberg_source system F hF).intervalIntegrable s t
  have hFTC : (∫ u in s..t, E u (F u)) = E t (m t) - E s (m s) := by
    have h : E t (m t) = E s (m s) + ∫ u in s..t, E u (F u) := by
      simpa only [hevol] using
        exp_conjugate_eq_initial_add_integral_of_forced_commutator a m F s t hx
          (by simpa only [hevol] using hi)
    rw [h]
    abel
  have hM : 0 ≤ M := ensemble.uniformPotentialBound_nonneg M hpotential
  let C : ℝ := 12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖ * t
  have hbound (u : ℝ) (hu : u ∈ Set.uIoc s t) : ‖E u (F u)‖ ≤ C := by
    rw [Set.uIoc_of_le hst] at hu
    have hu₀ : 0 ≤ u := hs.trans hu.1.le
    let D : ℝ := 6 * ‖c‖ * M * ‖X₀‖ * u
    have hg (ξ : Ω) : ‖g ξ u‖ ≤ D := by
      simpa only [g, m, D, c, norm_neg, abs_of_nonneg hu₀] using
        ensemble.norm_fluctuation_le_of_common_initial hcentered hbar hbar_pos
          X hX X₀ hinit M hpotential ξ u
    have havg : ‖ensemble.average (fun ξ =>
        ⁅(ensemble.impurityPotential ξ).1, g ξ u⁆)‖ ≤ 2 * M * D :=
      LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
        ensemble.probability_nonneg ensemble.probability_sum _ _
        (fun ξ => norm_op_lie_le _ _ M D (hpotential ξ) (hg ξ))
    rw [show ‖E u (F u)‖ = ‖F u‖ from norm_heisenbergEvolution _ _ _]
    dsimp only [F]
    rw [norm_smul]
    calc
      _ ≤ ‖c‖ * (2 * M * D) := mul_le_mul_of_nonneg_left havg (norm_nonneg _)
      _ = (12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖) * u := by dsimp only [D]; ring
      _ ≤ C := mul_le_mul_of_nonneg_left hu.2 (by positivity)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (C := C) (f := fun u => E u (F u)) hbound
  rw [hFTC, abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
  have heq : E s (E (t - s) (m t)) = E t (m t) := by
    simp only [E, heisenbergEvolution_heisenbergEvolution, sub_add_cancel]
  change ‖m s - E (t - s) (m t)‖ ≤ _
  calc
    _ = ‖E s (m s - E (t - s) (m t))‖ := (norm_heisenbergEvolution _ _ _).symm
    _ = ‖E t (m t) - E s (m s)‖ := by rw [map_sub, heq, norm_sub_rev]
    _ ≤ _ := by simpa only [C, c, norm_neg] using hnorm

/-- Finite-time time-local Born equation: in addition to the cubic Born
remainder, replacing the actual history by the clean backward evolution
costs at most a fourth-order impurity contribution. The estimate is on
the exact derivative, not on a long-time kinetic limit. -/
theorem norm_deriv_average_add_collisionIntegral_le
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (X₀ : Op) (hinit : ∀ ω, X ω 0 = X₀)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (t : ℝ) (ht : 0 ≤ t) :
    let m := fun s => ensemble.average (fun ξ => X ξ s)
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    ‖deriv m t - c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
      ensemble.bornCollisionIntegral hbar hbar_pos t (m t)‖ ≤
      48 * ‖c‖ ^ 3 * M ^ 3 * ‖X₀‖ * t ^ 2 +
        48 * ‖c‖ ^ 4 * M ^ 4 * ‖X₀‖ * t ^ 3 := by
  intro m c
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let E := heisenbergEvolution (freePropagatorGroup system)
  let n : ℝ → Op := fun s => E (t - s) (m t)
  let D : ℝ := 12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖ * t ^ 2
  have hm : Continuous m := ensemble.continuous_average_operators X
    (fun ξ => continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt)
  have hn : Continuous n := (continuous_heisenbergEvolution system (m t)).comp
    (continuous_const.sub continuous_id)
  have hD (s : ℝ) (hs : s ∈ Set.uIoc 0 t) : ‖m s - n s‖ ≤ D := by
    rw [Set.uIoc_of_le ht] at hs
    have h := ensemble.norm_average_sub_free_backward_le hcentered hbar hbar_pos
      X hX X₀ hinit M hpotential s t hs.1.le hs.2
    change ‖m s - n s‖ ≤ _ at h
    calc
      _ ≤ 12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖ * t * (t - s) := by
        simpa only [c, norm_neg] using h
      _ ≤ (12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖ * t) * t :=
        mul_le_mul_of_nonneg_left (sub_le_self t hs.1.le) (by positivity)
      _ = D := by dsimp only [D]; ring
  have hlocal := ensemble.norm_bornScatteringTerm_sub_le hbar hbar_pos m n
    hm hn M D hpotential t hD
  have heq : ensemble.bornScatteringTerm hbar hbar_pos n t =
      -ensemble.bornCollisionIntegral hbar hbar_pos t (m t) :=
    ensemble.bornScatteringTerm_free_backward_eq_neg_collisionIntegral hbar hbar_pos t (m t)
  rw [heq, sub_neg_eq_add, abs_of_nonneg ht] at hlocal
  have hborn := ensemble.norm_deriv_average_sub_born_le hcentered hbar hbar_pos
    X hX X₀ hinit M hpotential t
  change ‖deriv m t - (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
      ensemble.bornScatteringTerm hbar hbar_pos m t)‖ ≤ _ at hborn
  rw [abs_of_nonneg ht] at hborn
  let P := ensemble.bornScatteringTerm hbar hbar_pos m t
  let J := ensemble.bornCollisionIntegral hbar hbar_pos t (m t)
  let Q := c • ⁅ensemble.baseHamiltonian.1, m t⁆
  change ‖deriv m t - Q + J‖ ≤ _
  rw [show deriv m t - Q + J = (deriv m t - (Q + P)) + (P + J) by abel]
  calc
    _ ≤ ‖deriv m t - (Q + P)‖ + ‖P + J‖ := norm_add_le _ _
    _ ≤ 48 * ‖c‖ ^ 3 * M ^ 3 * ‖X₀‖ * t ^ 2 +
        4 * ‖c‖ ^ 2 * M ^ 2 * D * t :=
      add_le_add hborn (by simpa only [P, J, c, norm_neg] using hlocal)
    _ = _ := by dsimp only [D]; ring

/-- The mean equation holds for the actual configuration-wise bounded
density evolution, with arbitrary initial density operators. -/
theorem hasDerivAt_average_evolveDensityOperator
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (ρ : Ω → DensityOperator H) (t : ℝ) :
    let X := fun ω s =>
      (evolveDensityOperator (ensemble.configurationSystem hbar hbar_pos ω) (ρ ω) s).op
    HasDerivAt (fun s => ensemble.average (fun ω => X ω s))
      ((-(Complex.I / (hbar : ℂ))) •
        (⁅ensemble.baseHamiltonian.1, ensemble.average (fun ω => X ω t)⁆ +
          ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1,
            X ω t - ensemble.average (fun ξ => X ξ t)⁆))) t := by
  dsimp only
  apply ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar
  intro ω
  exact vonNeumannEquation (ensemble.configurationSystem hbar hbar_pos ω) (ρ ω) t

end

end QuantumTheory.Transport.FiniteDisorderEnsemble
