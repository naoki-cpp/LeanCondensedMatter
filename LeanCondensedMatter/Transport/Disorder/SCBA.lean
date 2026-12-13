import LeanCondensedMatter.Transport.Disorder.BornNormBound
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Resolvent.SelfEnergy
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Bounded self-consistent Born data

This module provides bounded one-particle SCBA data built from the canonical exact finite
second-moment bounded complex-linear map from the finite-disorder moment layer. It records supplied
algebraic self-consistent Born approximation (SCBA) data, while the opposite spectral side is derived by adjoint
through the common `SpectralSide` interface.

SCBA is not identified with the exact finite disorder average. The second-moment map is a centered
covariance map only for a centered impurity ensemble. A solution stores only its retarded-side
self-energy fixed-point equation and a two-sided inverse identity for the retarded Green operator.
The advanced Green operator and self-energy are derived by adjoint compatibility, while side-indexed
fixed-point and inverse equations are proved from that supplied retarded data. Both spectral sides use
the same canonical second-moment action, whose complex linearity and adjoint compatibility are proved
upstream from the finite ensemble. The module derives

`Σᴿ - Σᴬ = C₂(Ḡᴿ - Ḡᴬ)`

and exposes side-indexed fixed-point, inverse, and unit APIs without separate retarded/advanced
routing definitions. The bounded algebraic foundation is dimension-independent;
finite-dimensionality is added only at ordinary-trace and finite-matrix vertex boundaries.

The SCBA update preserves dissipativity and satisfies a conditional norm Lipschitz bound.
At a fixed spectral parameter the Green and self-energy dissipativity conditions are equivalent
for algebraic fixed points. Neither is built into the algebraic solution type. In particular, the
positive broadening and inverse identities alone do not select the retarded branch.
Alt, Erdős and Krüger, *The Dyson equation with linear self-energy: spectral bands, edges and
cusps*, Documenta Math. 25 (2020), Eq. (1.1), doi:10.4171/dm/780, use the convention `m = -G` and
select the solution by its imaginary part. Their Stieltjes-transform representation is not proved
here; neither the sign alone nor the fixed-point equation identifies an approximation to the exact
microscopic time evolution.
At fixed positive broadening a sufficiently small second-moment norm gives a unique
dissipative fixed point by contraction from zero self-energy. For centered disorder every dissipative
fixed point differs from the exact averaged resolvent by the cubic Born remainder plus a
fourth-order bound. Neither assertion is uniform as broadening tends to zero; no continuum,
thermodynamic or transport limit is asserted.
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

/-- Supplied bounded algebraic SCBA solution at fixed real energy and positive broadening.
The structure records approximation equations rather than identifying these operators with the
exact ensemble average. The self-energy map is the canonical exact second-moment action `C₂`; no
separate covariance object or compatibility proof is supplied. Advanced Green and self-energy data
are derived by adjoint, so only the independent retarded fixed-point and two-sided inverse identities
are stored. The spectral-side labels specify the regulator and adjoint convention, not a proof
of the retarded spectral sign or a time-domain representation. -/
structure FiniteSCBASolution
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)) (energy broadening : ℝ) where
  /-- The SCBA regulator remains strictly positive. -/
  broadening_pos : 0 < broadening
  /-- Retarded SCBA self-energy. -/
  retardedSelfEnergy : H →L[ℂ] H
  /-- Retarded SCBA Green operator. -/
  retardedGreen : H →L[ℂ] H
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

/-- At an algebraic SCBA fixed point the signed imaginary quadratic-form conditions for the
Green operator and self-energy are equivalent on either spectral side. The equivalence does
not assert existence of a dissipative solution or analyticity in the spectral parameter. -/
theorem green_dissipative_iff_selfEnergy_dissipative (side : SpectralSide) :
    (∀ ψ : H, side.regulator broadening * (inner ℂ ψ (solution.green side ψ)).im ≤ 0) ↔
      (∀ ψ : H, side.regulator broadening *
        (inner ℂ ψ (solution.selfEnergy side ψ)).im ≤ 0) := by
  constructor
  · intro h ψ
    rw [solution.selfEnergy_eq_secondMoment side]
    exact ensemble.secondMoment_dissipative _ _ h ψ
  · intro h ψ
    simpa only [spectralParameter_im] using
      (QuantumTheory.signed_im_inner_rightInverse_nonpos
        ensemble.baseHamiltonian.1 (solution.selfEnergy side) (solution.green side)
        ensemble.baseHamiltonian.2 (spectralParameter side energy broadening)
        (by simpa only [spectralParameter_im] using h) (solution.shift_mul_green side) ψ)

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

/-- A dissipative SCBA fixed point approximates the exact centered finite-disorder Green
operator to second order in the impurity potential at a fixed nonzero regulator.
The cubic exact Born remainder is inherited from the microscopic resolvent expansion;
the difference of the SCBA fixed point from the same Born polynomial is fourth order
in the potential, since the norm of the second-moment map is quadratic.
This estimate is not uniform in the zero-broadening limit. -/
theorem norm_averagedGreen_sub_green_le_of_centered (side : SpectralSide)
    (hcentered : ensemble.IsCentered)
    (hdiss : ∀ ψ : H, side.regulator broadening *
      (inner ℂ ψ (solution.green side ψ)).im ≤ 0) :
    ‖ensemble.averagedGreenOfRegulator energy (side.regulator broadening) -
      solution.green side‖ ≤
      |side.regulator broadening|⁻¹ ^ 4 * ensemble.impurityThirdNormMoment +
        2 * |side.regulator broadening|⁻¹ ^ 5 * ‖ensemble.secondMoment‖ ^ 2 := by
  let γ := side.regulator broadening
  let B : ℝ := |γ|⁻¹
  let G₀ := ensemble.freeGreenOfRegulator energy γ
  let G := solution.green side
  let C := ensemble.secondMoment
  let P := G₀ + G₀ * C G₀ * G₀
  have hγ : γ ≠ 0 := side.regulator_ne_zero (ne_of_gt solution.broadening_pos)
  have hB : 0 ≤ B := inv_nonneg.mpr (abs_nonneg _)
  have hfree : ‖G₀‖ ≤ B :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy γ hγ
  have hG : ‖G‖ ≤ B := by
    simpa only [G, B, γ, spectralParameter_im] using
      (QuantumTheory.norm_le_inv_abs_im_of_dissipativeSpectralShift_mul_eq_one
        ensemble.baseHamiltonian.1 (solution.selfEnergy side) G
        ensemble.baseHamiltonian.2 (spectralParameter side energy broadening)
        (by simpa only [spectralParameter_im] using hγ)
        (by simpa only [spectralParameter_im] using
          (solution.green_dissipative_iff_selfEnergy_dissipative side).mp hdiss)
        (solution.shift_mul_green side))
  have hdyson : G = G₀ + G₀ * C G * G := by
    have h := (solution.isSelfEnergy side).leftDyson
    rw [solution.selfEnergy_eq_secondMoment side] at h
    exact h
  have hdiff : G - G₀ = G₀ * C G * G := by
    nth_rw 1 [hdyson]
    abel
  have hdiffNorm : ‖G - G₀‖ ≤ B ^ 3 * ‖C‖ := by
    rw [hdiff]
    calc
      _ ≤ ‖G₀‖ * (‖C‖ * ‖G‖) * ‖G‖ := by
        exact (norm_mul₃_le).trans (by gcongr; exact C.le_opNorm G)
      _ ≤ B * (‖C‖ * B) * B := by gcongr
      _ = _ := by ring
  have hrem : G - P =
      G₀ * C (G - G₀) * G + G₀ * C G₀ * (G - G₀) := by
    dsimp only [P]
    rw [map_sub]
    calc
      _ = (G - G₀) - G₀ * C G₀ * G₀ := by abel
      _ = G₀ * C G * G - G₀ * C G₀ * G₀ := by rw [hdiff]
      _ = _ := by noncomm_ring
  have hterm₁ : ‖G₀ * C (G - G₀) * G‖ ≤ B ^ 5 * ‖C‖ ^ 2 := by
    calc
      _ ≤ ‖G₀‖ * (‖C‖ * ‖G - G₀‖) * ‖G‖ := by
        exact (norm_mul₃_le).trans (by gcongr; exact C.le_opNorm _)
      _ ≤ B * (‖C‖ * (B ^ 3 * ‖C‖)) * B := by gcongr
      _ = _ := by ring
  have hterm₂ : ‖G₀ * C G₀ * (G - G₀)‖ ≤ B ^ 5 * ‖C‖ ^ 2 := by
    calc
      _ ≤ ‖G₀‖ * (‖C‖ * ‖G₀‖) * ‖G - G₀‖ := by
        exact (norm_mul₃_le).trans (by gcongr; exact C.le_opNorm _)
      _ ≤ B * (‖C‖ * B) * (B ^ 3 * ‖C‖) := by gcongr
      _ = _ := by ring
  have hborn : ‖ensemble.averagedGreenOfRegulator energy γ - P‖ ≤
      B ^ 4 * ensemble.impurityThirdNormMoment :=
    ensemble.norm_averagedGreen_sub_bornSecondOrder_le energy γ hγ hcentered
  have hscba : ‖G - P‖ ≤ 2 * B ^ 5 * ‖C‖ ^ 2 := by
    rw [hrem]
    calc
      _ ≤ B ^ 5 * ‖C‖ ^ 2 + B ^ 5 * ‖C‖ ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hterm₁ hterm₂)
      _ = _ := by ring
  change ‖ensemble.averagedGreenOfRegulator energy γ - G‖ ≤
    B ^ 4 * ensemble.impurityThirdNormMoment + 2 * B ^ 5 * ‖C‖ ^ 2
  calc
    _ = ‖(ensemble.averagedGreenOfRegulator energy γ - P) + (P - G)‖ := by
      congr 1
      abel
    _ ≤ ‖ensemble.averagedGreenOfRegulator energy γ - P‖ + ‖G - P‖ := by
      simpa only [norm_sub_rev P G] using
        (norm_add_le (ensemble.averagedGreenOfRegulator energy γ - P) (P - G))
    _ ≤ _ := add_le_add hborn hscba

end FiniteSCBASolution


/-- Starting with zero self-energy, the SCBA update acts on the closed set of dissipative
self-energies. For a sufficiently small second-moment norm at fixed positive broadening,
the Banach fixed-point theorem selects the unique solution with dissipative retarded Green
operator. Uniqueness does not extend here to algebraic solutions without the sign condition. -/
theorem existsUnique_dissipative_scbaSolution_of_contracting
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (energy broadening : ℝ) (hη : 0 < broadening)
    (hsmall : ‖ensemble.secondMoment‖ *
      |SpectralSide.retarded.regulator broadening|⁻¹ ^ 2 < 1) :
    ∃! solution : FiniteSCBASolution ensemble energy broadening,
      ∀ ψ : H, SpectralSide.retarded.regulator broadening *
        (inner ℂ ψ (solution.retardedGreen ψ)).im ≤ 0 := by
  let γ := SpectralSide.retarded.regulator broadening
  let z := spectralParameter .retarded energy broadening
  let D : Set (H →L[ℂ] H) :=
    {sigma : H →L[ℂ] H | ∀ ψ : H, γ * (inner ℂ ψ (sigma ψ)).im ≤ 0}
  have hzero : (0 : H →L[ℂ] H) ∈ D := by
    change ∀ ψ : H, γ * (inner ℂ ψ ((0 : H →L[ℂ] H) ψ)).im ≤ 0
    simp
  have hclosed : IsClosed D := by
    have hc (ψ : H) : IsClosed {sigma : H →L[ℂ] H |
        γ * (inner ℂ ψ (sigma ψ)).im ≤ 0} := by
      apply isClosed_le _ continuous_const
      fun_prop
    have heq : D = ⋂ ψ : H, {sigma : H →L[ℂ] H |
        γ * (inner ℂ ψ (sigma ψ)).im ≤ 0} := by
      ext sigma
      simp [D]
    rw [heq]
    exact isClosed_iInter hc
  letI : CompleteSpace D := hclosed.isComplete.completeSpace_coe
  have hz : z.im ≠ 0 := by
    simpa only [z, spectralParameter_im] using
      SpectralSide.retarded.regulator_ne_zero (ne_of_gt hη)
  have hu (sigma : D) : IsUnit (ensemble.scbaShift .retarded energy broadening sigma.1) := by
    exact QuantumTheory.dissipativeSpectralShift_isUnit
      ensemble.baseHamiltonian.1 sigma.1 ensemble.baseHamiltonian.2 z hz
      (by
        intro ψ
        rw [show z.im = γ from spectralParameter_im .retarded energy broadening]
        exact sigma.2 ψ)
  let G (sigma : D) : H →L[ℂ] H := ↑((hu sigma).unit⁻¹)
  have hleft (sigma : D) : ensemble.scbaShift .retarded energy broadening sigma.1 * G sigma = 1 :=
    (hu sigma).mul_val_inv
  have hright (sigma : D) : G sigma * ensemble.scbaShift .retarded energy broadening sigma.1 = 1 :=
    (hu sigma).val_inv_mul
  let step (sigma : D) : D := ⟨ensemble.secondMoment (G sigma),
    fun ψ => ensemble.scbaStep_dissipative .retarded energy broadening sigma.1 (G sigma)
      sigma.2 (hleft sigma) ψ⟩
  let q : NNReal := ⟨‖ensemble.secondMoment‖ * |γ|⁻¹ ^ 2, by positivity⟩
  have hc : ContractingWith q step := by
    constructor
    · exact hsmall
    · apply LipschitzWith.of_dist_le_mul
      intro sigma tau
      change dist (ensemble.secondMoment (G sigma)) (ensemble.secondMoment (G tau)) ≤
        (q : ℝ) * dist sigma.1 tau.1
      simp only [dist_eq_norm]
      exact ensemble.norm_scbaStep_sub_le .retarded energy broadening
        (ne_of_gt hη) sigma.1 tau.1 (G sigma) (G tau) sigma.2 tau.2
        (hleft sigma) (hright sigma) (hleft tau)
  let initial : D := ⟨0, hzero⟩
  obtain ⟨sigma, hfixed, _, _⟩ := hc.exists_fixedPoint initial (edist_ne_top _ _)
  have heq : sigma.1 = ensemble.secondMoment (G sigma) := by
    change step sigma = sigma at hfixed
    exact (congrArg Subtype.val hfixed).symm
  let solution : FiniteSCBASolution ensemble energy broadening :=
    ⟨hη, sigma.1, G sigma, heq, hleft sigma, hright sigma⟩
  refine ⟨solution, ?_, ?_⟩
  · exact (solution.green_dissipative_iff_selfEnergy_dissipative .retarded).mpr sigma.2
  intro other hdiss
  let tau : D := ⟨other.retardedSelfEnergy,
    (other.green_dissipative_iff_selfEnergy_dissipative .retarded).mp hdiss⟩
  have hG : other.retardedGreen = G tau :=
    left_inv_eq_right_inv other.green_mul_retardedShift (hleft tau)
  have htau : step tau = tau := by
    apply Subtype.ext
    change ensemble.secondMoment (G tau) = other.retardedSelfEnergy
    rw [← hG, other.retardedSelfEnergy_eq_secondMoment]
  have heqD : tau = sigma := hc.fixedPoint_unique' htau hfixed
  have hself : other.retardedSelfEnergy = sigma.1 := congrArg Subtype.val heqD
  have hgreen : other.retardedGreen = G sigma := hG.trans (congrArg G heqD)
  cases other
  rw [FiniteSCBASolution.mk.injEq]
  exact ⟨hself, hgreen⟩

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
