import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.DiagonalAnalytic
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.ResolventEvolution
import LeanCondensedMatter.QuantumTheory.InfinitesimalGenerator
import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

/-!
# Phase rotations and their occupation generators

An arbitrary real diagonal weight defines a phase rotation on the entire
completed configuration space. Its strongly differentiable vectors on
the maximal weighted domain recover the existing diagonal operator.
Particle number and charge are statistics-independent instances. The
phase parameter here absorbs ℏ: the convention is `U(t) = exp(-it Q)`,
so the common physical generator is evaluated with ℏ = 1.
-/

namespace SecondQuantization.Common

noncomputable section

variable {Config : Type*}

private theorem diagonalPhase_norm (w t : ℝ) :
    ‖Complex.exp (t • ((-Complex.I : ℂ) * (w : ℂ)))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  simp [Complex.real_smul, Complex.mul_re]

/-- Coordinate phase rotation for real configuration weights, independently
of the generator-domain construction. -/
def completedDiagonalPhase (w : Config → ℝ) (t : ℝ) :
    CompletedFock Config →L[ℂ] CompletedFock Config :=
  completedBoundedDiagonalOperator
    (fun n => Complex.exp (t • ((-Complex.I : ℂ) * (w n : ℂ))))
    zero_le_one (fun n => diagonalPhase_norm (w n) t)

/-- The explicit phase action agrees with Stone evolution of the real
maximal diagonal operator; equality on the dense basis suffices. -/
theorem completedDiagonalPhase_eq_stoneEvolution (w : Config → ℝ) (t : ℝ) :
    completedDiagonalPhase w t =
      LinearPMap.stoneEvolution (completedDiagonalOperator (fun n => (w n : ℂ)))
        (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun n => by simp)) t := by
  apply continuousLinearMap_ext_completedBasis
  intro n
  rw [completedDiagonalPhase, completedBoundedDiagonalOperator_basisState]
  exact (LinearPMap.stoneEvolution_eigenvector
    (completedDiagonalOperator (fun n => (w n : ℂ)))
    (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun n => by simp))
    ⟨completedBasisState n, completedBasisState_mem_completedDiagonalDomain _ n⟩
    (w n) (completedDiagonalOperator_basisState _ n) t).symm

/-- Phase rotations compose on the full completed space. -/
theorem completedDiagonalPhase_add (w : Config → ℝ) (t s : ℝ) :
    completedDiagonalPhase w (t + s) =
      completedDiagonalPhase w t * completedDiagonalPhase w s := by
  simp only [completedDiagonalPhase_eq_stoneEvolution]
  exact LinearPMap.stoneEvolution_add _ _ t s

/-- The phase is unitary for every real weight, including unbounded weights. -/
theorem completedDiagonalPhase_mem_unitary (w : Config → ℝ) (t : ℝ) :
    completedDiagonalPhase w t ∈ unitary (CompletedFock Config →L[ℂ] CompletedFock Config) := by
  rw [completedDiagonalPhase_eq_stoneEvolution]
  exact (LinearPMap.stoneEvolutionUnitaryGroup
    (completedDiagonalOperator (fun n => (w n : ℂ)))
    (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun n => by simp))
    (Multiplicative.ofAdd t)).property

/-- The strong derivative recovers the existing diagonal operator on its
maximal weighted domain, without assuming a bounded weight or finite basis. -/
theorem completedDiagonalPhase_generator (w : Config → ℝ)
    (ψ : (completedDiagonalOperator (fun n => (w n : ℂ))).domain) :
    QuantumTheory.physicalGenerator 1 (fun t : ℝ => completedDiagonalPhase w t ψ) =
      completedDiagonalOperator (fun n => (w n : ℂ)) ψ := by
  apply QuantumTheory.physicalGenerator_eq_of_schrodingerDerivative 1 one_ne_zero
  have h := LinearPMap.stoneEvolution_apply_hasDerivAt_zero
    (completedDiagonalOperator (fun n => (w n : ℂ)))
    (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun n => by simp)) ψ
  simpa only [completedDiagonalPhase_eq_stoneEvolution, Complex.ofReal_one, div_one] using h

variable {Mode : Type*} [OccupationBasis Mode Config]

/-- The total number operator on the completed occupation space. Its
domain is the existing maximal diagonal domain. -/
def completedTotalNumberOperator : CompletedFock Config →ₗ.[ℂ] CompletedFock Config :=
  completedDiagonalOperator (fun n => (particleNumber (Mode := Mode) n : ℂ))

/-- Global particle-number phase, with each configuration acquiring
the phase `exp(-iθ N(n))`. -/
def particleNumberPhase (θ : ℝ) : CompletedFock Config →L[ℂ] CompletedFock Config :=
  completedDiagonalPhase (fun n => (particleNumber (Mode := Mode) n : ℝ)) θ

/-- The integer occupation grade makes the number phase genuinely (2π)-periodic,
rather than merely a representation of real parameter translations. -/
theorem particleNumberPhase_periodic :
    Function.Periodic (particleNumberPhase (Mode := Mode) (Config := Config))
      (2 * Real.pi) := by
  intro θ
  apply ContinuousLinearMap.ext
  intro ψ
  ext n : 1
  simp only [particleNumberPhase, completedDiagonalPhase, completedBoundedDiagonalOperator_apply,
    add_smul, Complex.exp_add]
  have h : Complex.exp ((2 * Real.pi : ℝ) •
      ((-Complex.I : ℂ) * ((particleNumber (Mode := Mode) n : ℝ) : ℂ))) = 1 := by
    rw [Complex.real_smul, Complex.ofReal_natCast]
    have he : ((↑(2 * Real.pi) : ℂ) *
        ((-Complex.I) * (particleNumber (Mode := Mode) n : ℂ))) =
        -((particleNumber (Mode := Mode) n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      push_cast
      ring
    rw [he, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
  rw [h, mul_one]

/-- Particle number is the strong infinitesimal generator of the global
phase on its operator domain. -/
theorem particleNumberPhase_generator
    (ψ : (completedTotalNumberOperator (Mode := Mode) (Config := Config)).domain) :
    QuantumTheory.physicalGenerator 1 (fun θ : ℝ =>
      particleNumberPhase (Mode := Mode) θ ψ) =
      completedTotalNumberOperator (Mode := Mode) ψ := by
  simpa only [particleNumberPhase, completedTotalNumberOperator, Complex.ofReal_natCast] using
    (completedDiagonalPhase_generator
      (fun n : Config => (particleNumber (Mode := Mode) n : ℝ)) ψ)

/-- Total charge for mode-dependent charges. The weight is the existing
occupation-weighted sum (the same sum used for free occupation energy). -/
def completedChargeOperator (q : Mode → ℝ) :
    CompletedFock Config →ₗ.[ℂ] CompletedFock Config :=
  completedDiagonalOperator (fun n => (occupationEnergy q n : ℂ))

/-- The global charge phase with one charge assigned to each mode. -/
def chargePhase (q : Mode → ℝ) (t : ℝ) : CompletedFock Config →L[ℂ] CompletedFock Config :=
  completedDiagonalPhase (occupationEnergy q) t

/-- Total charge is the physical infinitesimal generator of its phase,
on the charge operator's weighted domain. -/
theorem chargePhase_generator (q : Mode → ℝ)
    (ψ : (completedChargeOperator (Config := Config) q).domain) :
    QuantumTheory.physicalGenerator 1 (fun t : ℝ => chargePhase q t ψ) =
      completedChargeOperator q ψ :=
  completedDiagonalPhase_generator (occupationEnergy q) ψ

end

end SecondQuantization.Common
