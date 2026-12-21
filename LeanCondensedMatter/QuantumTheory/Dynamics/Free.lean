import LeanCondensedMatter.Math.OperatorTheory.Evolution.Bounded
import LeanCondensedMatter.QuantumTheory.Dynamics.Unitary
import LeanCondensedMatter.QuantumTheory.Postulates
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom

set_option linter.style.header false

/-!
# Bounded free quantum dynamics

This module fixes the free-dynamics conventions used by bounded linear response. A free system
consists of a bounded self-adjoint Hamiltonian `H₀` and a strictly positive reduced Planck constant
`ℏ`. Its Schrödinger propagator is

`U₀(t) = exp (-(i t / ℏ) H₀)`,

and the corresponding Heisenberg evolution is

`A_I(t) = U₀(-t) A U₀(t)`.

At fixed time, `heisenbergEvolution (freePropagatorGroup system) t` is the corresponding
star-algebra automorphism.
Consumers use its standard mapping laws; the product formula is an explicit evaluation theorem.

This module constructs the bounded-generator instance of the unitary-group dynamics. The algebraic
Heisenberg laws and stationarity do not require this bounded-generator construction. Norm
continuity and generator differentiation remain specific to the bounded realization.
-/

namespace QuantumTheory
namespace LinearResponse

open MeasureTheory
open scoped Interval

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Data defining bounded free quantum dynamics with the explicit convention `ℏ > 0`.

The Hamiltonian is stored in the canonical physical type `Observable H`; self-adjointness is not
carried as a parallel proof field. -/
structure BoundedFreeSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The bounded self-adjoint free Hamiltonian. -/
  hamiltonian : Observable H
  /-- The reduced Planck constant used to scale time evolution. -/
  hbar : ℝ
  hbar_pos : 0 < hbar

variable (system : BoundedFreeSystem H)

/-- The bounded Schrödinger generator `-(i/ℏ) H₀`. -/
noncomputable def schrodingerGenerator : H →L[ℂ] H :=
  (-(Complex.I / (system.hbar : ℂ))) • system.hamiltonian.1

/-- The free Schrödinger propagator `U₀(t) = exp (-(i t / ℏ) H₀)`. -/
noncomputable def freePropagator (t : ℝ) : H →L[ℂ] H :=
  LinearPMap.boundedEvolution
    (((system.hbar : ℂ)⁻¹) • system.hamiltonian.1) t

/-- The explicit Schrödinger exponential form of the free propagator. -/
theorem freePropagator_eq_exp (t : ℝ) :
    freePropagator system t =
      NormedSpace.exp ((t : ℂ) • schrodingerGenerator system) := by
  rw [freePropagator, LinearPMap.boundedEvolution]
  congr 1
  simp only [schrodingerGenerator, smul_smul, div_eq_mul_inv]
  congr 1
  ring

/-- The Hamiltonian is the physical infinitesimal generator of time translations
on every vector, with the same definition as other continuous transformations. -/
theorem hamiltonian_eq_smul_deriv (x : H) :
    system.hamiltonian.1 x =
      (Complex.I * (system.hbar : ℂ)) • deriv (fun t : ℝ => freePropagator system t x) 0 := by
  symm
  apply smul_deriv_eq_of_schrodingerDerivative system.hbar system.hbar_pos.ne'
  have hd := LinearPMap.boundedEvolution_apply_hasDerivAt
    (((system.hbar : ℂ)⁻¹) • system.hamiltonian.1) 0 x
  simpa [freePropagator, smul_smul, div_eq_mul_inv, neg_mul] using hd

@[simp]
theorem freePropagator_zero : freePropagator system 0 = 1 :=
  LinearPMap.boundedEvolution_zero _

private theorem scaledHamiltonian_isSelfAdjoint :
    IsSelfAdjoint (((system.hbar : ℂ)⁻¹) • system.hamiltonian.1) := by
  apply IsSelfAdjoint.smul
  · rw [isSelfAdjoint_iff, Complex.star_def]
    simp
  · exact system.hamiltonian.2

/-- The adjoint of the free propagator is the negative-time propagator. -/
theorem star_freePropagator (t : ℝ) :
    star (freePropagator system t) = freePropagator system (-t) :=
  LinearPMap.boundedEvolution_star _ (scaledHamiltonian_isSelfAdjoint system) t

/-- The bounded Schrödinger propagators as a one-parameter unitary group. -/
noncomputable def freePropagatorGroup : Multiplicative ℝ →* unitary (H →L[ℂ] H) :=
  LinearPMap.boundedUnitaryEvolutionGroup _ (scaledHamiltonian_isSelfAdjoint system)

@[simp]
theorem freePropagatorGroup_apply (t : ℝ) :
    (freePropagatorGroup system (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      freePropagator system t := rfl

/-- A bounded free propagator preserves vector norms. -/
@[simp]
theorem norm_freePropagator_apply (t : ℝ) (x : H) :
    ‖freePropagator system t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (freePropagatorGroup system (Multiplicative.ofAdd t)).property x

/-- A star-algebra symmetry fixing the bounded Hamiltonian also fixes the
Schrödinger propagator. Continuity follows from the isometry of a complex
C-star algebra equivalence, so no continuity assumption on the symmetry
needs to be supplied. -/
theorem freePropagatorGroup_fixed_of_hamiltonian_fixed
    (Φ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hH : Φ system.hamiltonian.1 = system.hamiltonian.1) (t : ℝ) :
    Φ (freePropagatorGroup system (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (freePropagatorGroup system (Multiplicative.ofAdd t) : H →L[ℂ] H) := by
  letI : NormedAlgebra ℚ (H →L[ℂ] H) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hcontinuous : Continuous Φ :=
    (NonUnitalStarAlgHom.isometry Φ Φ.injective).continuous
  simp only [freePropagatorGroup_apply, freePropagator_eq_exp]
  rw [NormedSpace.map_exp Φ hcontinuous]
  simp only [schrodingerGenerator, map_smul, hH]

/-- Applying Heisenberg evolution uses the convention `U₀(-t) A U₀(t)`. -/
theorem heisenbergEvolution_freePropagatorGroup_apply (t : ℝ) (A : H →L[ℂ] H) :
    heisenbergEvolution (freePropagatorGroup system) t A =
      freePropagator system (-t) * A * freePropagator system t := by
  simp only [Unitary.conjStarAlgAut_star_apply, freePropagatorGroup_apply, star_freePropagator]

/-- The free propagator depends continuously on real time in operator norm. -/
theorem continuous_freePropagator : Continuous (freePropagator system) :=
  LinearPMap.boundedEvolution_continuous _

/-- Free Heisenberg evolution preserves norm continuity of a time-dependent observable. -/
theorem continuous_heisenbergEvolution_of_continuous
    (A : ℝ → H →L[ℂ] H) (hA : Continuous A) :
    Continuous (fun t => heisenbergEvolution (freePropagatorGroup system) t (A t)) := by
  simp_rw [heisenbergEvolution_freePropagatorGroup_apply]
  exact (((continuous_freePropagator system).comp continuous_neg).mul hA).mul
    (continuous_freePropagator system)

/-- Free Heisenberg evolution of a fixed bounded observable is norm-continuous in time. -/
theorem continuous_heisenbergEvolution (A : H →L[ℂ] H) :
    Continuous (fun t : ℝ => heisenbergEvolution (freePropagatorGroup system) t A) :=
  continuous_heisenbergEvolution_of_continuous system (fun _ => A) continuous_const

/-- Backward free Heisenberg orbit with inverse-time switching rate `η`. -/
noncomputable def backwardHeisenbergLaplaceIntegrand
    (η : ℝ) (A : H →L[ℂ] H) (τ : ℝ) : H →L[ℂ] H :=
  Complex.exp (-(η : ℂ) * (τ : ℂ)) • heisenbergEvolution (freePropagatorGroup system) (-τ) A

/-- The half-line Laplace transform of the backward orbit. Positive rates give norm integrability. -/
noncomputable def backwardHeisenbergLaplaceTransform
    (η : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ τ in Set.Ioi (0 : ℝ), backwardHeisenbergLaplaceIntegrand system η A τ

/-- Unitary conjugation is uniformly bounded, so exponential damping at
positive rate makes the backward orbit Bochner integrable. -/
theorem integrableOn_backwardHeisenbergLaplaceIntegrand
    (η : ℝ) (hη : 0 < η) (A : H →L[ℂ] H) :
    MeasureTheory.IntegrableOn (backwardHeisenbergLaplaceIntegrand system η A)
      (Set.Ioi 0) MeasureTheory.volume := by
  let p : ℝ → ℂ := fun τ => Complex.exp (-(η : ℂ) * (τ : ℂ))
  have hp : MeasureTheory.IntegrableOn p (Set.Ioi 0) MeasureTheory.volume :=
    integrableOn_exp_mul_complex_Ioi (a := -(η : ℂ))
      (by simpa using neg_lt_zero.mpr hη) 0
  have hmajor : MeasureTheory.IntegrableOn (fun τ => ‖A‖ * ‖p τ‖)
      (Set.Ioi 0) MeasureTheory.volume := hp.norm.const_mul ‖A‖
  have hc : Continuous (backwardHeisenbergLaplaceIntegrand system η A) :=
    (show Continuous p by dsimp only [p]; fun_prop).smul
      ((continuous_heisenbergEvolution system A).comp continuous_neg)
  apply hmajor.mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun τ => by
    rw [backwardHeisenbergLaplaceIntegrand, norm_smul, norm_heisenbergEvolution, mul_comm]

/-- Heisenberg evolution of an observable, bundled with the preserved self-adjointness proof. -/
noncomputable def heisenbergObservable (A : Observable H) (t : ℝ) : Observable H :=
  ⟨heisenbergEvolution (freePropagatorGroup system) t A.1, by
    rw [isSelfAdjoint_iff, ← map_star, A.2.star_eq]⟩

@[simp]
theorem coe_heisenbergObservable (A : Observable H) (t : ℝ) :
    (heisenbergObservable system A t).1 = heisenbergEvolution (freePropagatorGroup system) t A.1 :=
  rfl

/-- Schrödinger-picture evolution of a density operator by unitary conjugation. -/
noncomputable def evolveDensityOperator (ρ : DensityOperator H) (t : ℝ) :
    DensityOperator H :=
  ρ.unitaryConjugate (freePropagatorGroup system (Multiplicative.ofAdd t))

@[simp]
theorem evolveDensityOperator_op (ρ : DensityOperator H) (t : ℝ) :
    (evolveDensityOperator system ρ t).op =
      ContinuousLinearMap.adjointConjugate (freePropagator system t) ρ.op :=
  rfl

end
end LinearResponse
end QuantumTheory
