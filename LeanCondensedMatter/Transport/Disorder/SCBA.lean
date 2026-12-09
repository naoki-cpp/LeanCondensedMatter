import LeanCondensedMatter.Transport.Disorder.Moments
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Resolvent.SelfEnergy
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Bounded self-consistent Born data

This module provides bounded one-particle SCBA data built from the canonical exact finite
second-moment bounded complex-linear map from the finite-disorder moment layer. It records supplied
retarded self-consistent Born approximation (SCBA) data, while advanced data are derived by adjoint
through the common `SpectralSide` interface.

SCBA is not identified with the exact finite disorder average. A solution stores its retarded self-energy fixed-point equation, two-sided inverse identities,
and the retarded Green operator's nonpositive imaginary quadratic form. The latter selects
the physical spectral sign at the supplied energy and regulator; algebraic fixed points alone
do not impose it. See Alt, Erdős and Krüger, *The Dyson Equation with Linear Self-Energy*
(https://arxiv.org/abs/1804.07752), with their convention `m = -G`.
The advanced Green operator and self-energy are derived by adjoint compatibility, while side-indexed
fixed-point and inverse equations are proved from that supplied retarded data. Both spectral sides use
the same canonical second-moment action, whose complex linearity and adjoint compatibility are proved
upstream from the finite ensemble. The module derives

`Σᴿ - Σᴬ = C₂(Ḡᴿ - Ḡᴬ)`

and exposes side-indexed fixed-point, inverse, and unit APIs without separate retarded/advanced
routing definitions. The bounded algebraic foundation is dimension-independent;
finite-dimensionality is added only at ordinary-trace and finite-matrix vertex boundaries.

The SCBA update preserves dissipativity and satisfies a conditional norm Lipschitz bound.
For a centered ensemble the second moment is the covariance action; otherwise the equations
are a supplied linear-self-energy closure, not a derivation of the centered-disorder SCBA.
The sign condition at one spectral parameter does not establish analyticity in that parameter.
No existence theorem for the nonlinear SCBA fixed point, ladder vertex, vertex-corrected
conductivity, crossed diagram, trace per unit volume, thermodynamic limit, or zero-broadening limit
is included here.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

/-- Side-indexed SCBA shift `zˢ I - H₀ - Σˢ`. -/
noncomputable def scbaShift
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (side : SpectralSide) (energy broadening : ℝ) (selfEnergy : H →L[ℂ] H) : H →L[ℂ] H :=
  algebraMap ℂ (H →L[ℂ] H) (spectralParameter side energy broadening) -
    ensemble.baseHamiltonian.1 - selfEnergy

/-- A single SCBA update preserves dissipativity whenever the input self-energy is dissipative
and the supplied Green operator is a right inverse of its shift. -/
theorem scbaStep_dissipative
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (side : SpectralSide) (energy broadening : ℝ) (selfEnergy G : H →L[ℂ] H)
    (hdiss : ∀ ψ : H, side.regulator broadening *
      (inner ℂ ψ (selfEnergy ψ)).im ≤ 0)
    (hG : ensemble.scbaShift side energy broadening selfEnergy * G = 1) (ψ : H) :
    side.regulator broadening * (inner ℂ ψ (ensemble.secondMoment G ψ)).im ≤ 0 := by
  apply ensemble.secondMoment_dissipative
  intro v
  simpa only [spectralParameter_im] using
    (QuantumTheory.signed_im_inner_rightInverse_nonpos
      ensemble.baseHamiltonian.1 selfEnergy G ensemble.baseHamiltonian.2
      (spectralParameter side energy broadening)
      (by simpa only [spectralParameter_im] using hdiss) hG v)

/-- The SCBA update has Lipschitz bound `‖C₂‖ |γ|⁻²` on dissipative inputs with
compatible inverse Green operators. In particular it is strictly contractive when this bound
is less than one. -/
theorem norm_scbaStep_sub_le
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (side : SpectralSide) (energy broadening : ℝ) (hbroadening : broadening ≠ 0)
    (selfEnergy₁ selfEnergy₂ G₁ G₂ : H →L[ℂ] H)
    (hdiss₁ : ∀ ψ : H, side.regulator broadening * (inner ℂ ψ (selfEnergy₁ ψ)).im ≤ 0)
    (hdiss₂ : ∀ ψ : H, side.regulator broadening * (inner ℂ ψ (selfEnergy₂ ψ)).im ≤ 0)
    (h₁ : ensemble.scbaShift side energy broadening selfEnergy₁ * G₁ = 1)
    (h₁left : G₁ * ensemble.scbaShift side energy broadening selfEnergy₁ = 1)
    (h₂ : ensemble.scbaShift side energy broadening selfEnergy₂ * G₂ = 1) :
    ‖ensemble.secondMoment G₁ - ensemble.secondMoment G₂‖ ≤
      ‖ensemble.secondMoment‖ * |side.regulator broadening|⁻¹ ^ 2 *
        ‖selfEnergy₁ - selfEnergy₂‖ := by
  let B := |side.regulator broadening|⁻¹
  have hB (selfEnergy G : H →L[ℂ] H)
      (hdiss : ∀ ψ : H, side.regulator broadening * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0)
      (hG : ensemble.scbaShift side energy broadening selfEnergy * G = 1) : ‖G‖ ≤ B := by
    simpa only [B, spectralParameter_im] using
      (QuantumTheory.norm_le_inv_abs_im_of_dissipativeSpectralShift_mul_eq_one
        ensemble.baseHamiltonian.1 selfEnergy G ensemble.baseHamiltonian.2
        (spectralParameter side energy broadening)
        (by simpa only [spectralParameter_im] using side.regulator_ne_zero hbroadening)
        (by simpa only [spectralParameter_im] using hdiss) hG)
  have hshift : ensemble.scbaShift side energy broadening selfEnergy₂ -
      ensemble.scbaShift side energy broadening selfEnergy₁ = selfEnergy₁ - selfEnergy₂ := by
    unfold scbaShift
    noncomm_ring
  have hdiff : G₁ - G₂ = G₁ * (selfEnergy₁ - selfEnergy₂) * G₂ := by
    rw [← hshift, mul_sub, sub_mul,
      mul_assoc G₁ (ensemble.scbaShift side energy broadening selfEnergy₂) G₂,
      h₂, mul_one, h₁left, one_mul]
  have hnorm : ‖G₁ - G₂‖ ≤ B ^ 2 * ‖selfEnergy₁ - selfEnergy₂‖ := by
    rw [hdiff]
    calc
      ‖G₁ * (selfEnergy₁ - selfEnergy₂) * G₂‖ ≤ ‖G₁‖ * ‖selfEnergy₁ - selfEnergy₂‖ * ‖G₂‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ B * ‖selfEnergy₁ - selfEnergy₂‖ * B := by
        gcongr
        · exact hB selfEnergy₁ G₁ hdiss₁ h₁
        · exact hB selfEnergy₂ G₂ hdiss₂ h₂
      _ = B ^ 2 * ‖selfEnergy₁ - selfEnergy₂‖ := by ring
  rw [← ensemble.secondMoment.map_sub]
  calc
    ‖ensemble.secondMoment (G₁ - G₂)‖ ≤
        ‖ensemble.secondMoment‖ * ‖G₁ - G₂‖ :=
      ensemble.secondMoment.le_opNorm _
    _ ≤ ‖ensemble.secondMoment‖ * (B ^ 2 * ‖selfEnergy₁ - selfEnergy₂‖) :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = _ := by rw [mul_assoc]

private theorem star_scbaShift_retarded
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (energy broadening : ℝ) (selfEnergy : H →L[ℂ] H) :
    star (ensemble.scbaShift .retarded energy broadening selfEnergy) =
      ensemble.scbaShift .advanced energy broadening (star selfEnergy) := by
  unfold scbaShift
  rw [star_sub, star_sub, ensemble.baseHamiltonian.2.star_eq]
  simp [Algebra.algebraMap_eq_smul_one, spectralParameter, spectralParameterOfRegulator,
    SpectralSide.regulator, SpectralSide.sign, sub_eq_add_neg]

/-- Supplied bounded retarded SCBA solution at fixed real energy and positive broadening.
The structure records approximation equations rather than identifying these operators with the
exact ensemble average. The self-energy map is the canonical exact second-moment action `C₂`; no
separate covariance object or compatibility proof is supplied. Advanced Green and self-energy data
are derived by adjoint. The independent retarded data include the spectral sign condition;
no existence or global analyticity of the physical branch is asserted. -/
structure FiniteSCBASolution
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)) (energy broadening : ℝ) where
  /-- The SCBA regulator remains strictly positive. -/
  broadening_pos : 0 < broadening
  /-- Retarded SCBA self-energy. -/
  retardedSelfEnergy : H →L[ℂ] H
  /-- Retarded SCBA Green operator. -/
  retardedGreen : H →L[ℂ] H
  /-- Retarded spectral sign: the imaginary quadratic form is nonpositive. -/
  retardedGreen_im_nonpos : ∀ ψ : H, (inner ℂ ψ (retardedGreen ψ)).im ≤ 0
  /-- Retarded self-energy fixed-point equation `Σᴿ = C₂(Ḡᴿ)`. -/
  retardedSelfEnergy_eq_secondMoment :
    retardedSelfEnergy = ensemble.secondMoment retardedGreen
  /-- The retarded shift is a left inverse of the supplied retarded Green operator. -/
  retardedShift_mul_green :
    ensemble.scbaShift .retarded energy broadening retardedSelfEnergy * retardedGreen = 1
  /-- The retarded shift is a right inverse of the supplied retarded Green operator. -/
  green_mul_retardedShift :
    retardedGreen * ensemble.scbaShift .retarded energy broadening retardedSelfEnergy = 1

namespace FiniteSCBASolution

variable {ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)}
variable {energy broadening : ℝ}
variable (solution : FiniteSCBASolution ensemble energy broadening)

/-- SCBA Green operator on either spectral side. The advanced branch is the adjoint of the supplied
retarded branch. -/
noncomputable def green (side : SpectralSide) : H →L[ℂ] H :=
  match side with
  | .retarded => solution.retardedGreen
  | .advanced => star solution.retardedGreen

/-- SCBA self-energy on either spectral side. The advanced branch is the adjoint of the supplied
retarded branch. -/
noncomputable def selfEnergy (side : SpectralSide) : H →L[ℂ] H :=
  match side with
  | .retarded => solution.retardedSelfEnergy
  | .advanced => star solution.retardedSelfEnergy

/-- The retarded self-energy inherits the physical imaginary sign from the Green operator. -/
theorem retardedSelfEnergy_im_nonpos (ψ : H) :
    (inner ℂ ψ (solution.retardedSelfEnergy ψ)).im ≤ 0 := by
  rw [solution.retardedSelfEnergy_eq_secondMoment]
  simpa only [one_mul] using
    (ensemble.secondMoment_dissipative 1 solution.retardedGreen
      (fun v => by simpa only [one_mul] using solution.retardedGreen_im_nonpos v) ψ)

/-- The SCBA self-energy satisfies the same canonical second-moment fixed-point equation on either
spectral side. The advanced case is derived from retarded data by adjoint compatibility. -/
theorem selfEnergy_eq_secondMoment (side : SpectralSide) :
    solution.selfEnergy side = ensemble.secondMoment (solution.green side) := by
  cases side with
  | retarded =>
      exact solution.retardedSelfEnergy_eq_secondMoment
  | advanced =>
      change star solution.retardedSelfEnergy =
        ensemble.secondMoment (star solution.retardedGreen)
      calc
        star solution.retardedSelfEnergy =
            star (ensemble.secondMoment solution.retardedGreen) :=
          congrArg star solution.retardedSelfEnergy_eq_secondMoment
        _ = ensemble.secondMoment (star solution.retardedGreen) :=
          (ensemble.secondMoment_star solution.retardedGreen).symm

/-- The side-indexed SCBA shift is a left inverse of the side-indexed Green operator. -/
theorem shift_mul_green (side : SpectralSide) :
    ensemble.scbaShift side energy broadening (solution.selfEnergy side) *
        solution.green side = 1 := by
  cases side with
  | retarded =>
      exact solution.retardedShift_mul_green
  | advanced =>
      change ensemble.scbaShift .advanced energy broadening (star solution.retardedSelfEnergy) *
        star solution.retardedGreen = 1
      simpa only [star_mul, star_one, ensemble.star_scbaShift_retarded] using
        congrArg star solution.green_mul_retardedShift

/-- The side-indexed Green operator is a left inverse of its side-indexed SCBA shift. -/
theorem green_mul_shift (side : SpectralSide) :
    solution.green side *
        ensemble.scbaShift side energy broadening (solution.selfEnergy side) = 1 := by
  cases side with
  | retarded =>
      exact solution.green_mul_retardedShift
  | advanced =>
      change star solution.retardedGreen *
        ensemble.scbaShift .advanced energy broadening (star solution.retardedSelfEnergy) = 1
      simpa only [star_mul, star_one, ensemble.star_scbaShift_retarded] using
        congrArg star solution.retardedShift_mul_green

/-- The SCBA self-energy satisfies both abstract Dyson orientations on either spectral side. -/
theorem isSelfEnergy (side : SpectralSide) :
    IsSelfEnergy
      (spectralResolvent side ensemble.baseHamiltonian.1 energy broadening)
      (solution.green side)
      (solution.selfEnergy side) := by
  refine IsSelfEnergy.of_shift
    (freeShift :=
      algebraMap ℂ (H →L[ℂ] H) (spectralParameter side energy broadening) -
        ensemble.baseHamiltonian.1)
    (dressedShift :=
      ensemble.scbaShift side energy broadening (solution.selfEnergy side))
    ?_ ?_ ?_ ?_ ?_
  · exact spectralResolvent_mul_spectralShift
      side ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2
      energy broadening (ne_of_gt solution.broadening_pos)
  · exact spectralShift_mul_spectralResolvent
      side ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2
      energy broadening (ne_of_gt solution.broadening_pos)
  · exact solution.shift_mul_green side
  · exact solution.green_mul_shift side
  · unfold FiniteDisorderEnsemble.scbaShift
    noncomm_ring

/-- Finite SCBA Ward-consistency identity. The retarded and advanced self-energy difference is the
canonical exact second-moment action applied to the Green-operator difference. -/
theorem selfEnergy_sub_eq_secondMoment_green_sub :
    solution.selfEnergy .retarded - solution.selfEnergy .advanced =
      ensemble.secondMoment
        (solution.green .retarded - solution.green .advanced) := by
  rw [solution.selfEnergy_eq_secondMoment .retarded,
    solution.selfEnergy_eq_secondMoment .advanced]
  exact (ensemble.secondMoment.map_sub _ _).symm

/-- The side-indexed SCBA Green operator is a unit whose inverse is its side-indexed shift. -/
theorem green_isUnit (side : SpectralSide) :
    IsUnit (solution.green side) := by
  refine ⟨⟨solution.green side,
    ensemble.scbaShift side energy broadening (solution.selfEnergy side),
    solution.green_mul_shift side,
    solution.shift_mul_green side⟩, rfl⟩

end FiniteSCBASolution

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
