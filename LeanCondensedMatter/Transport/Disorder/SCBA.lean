import LeanCondensedMatter.Math.OperatorTheory.AffineFixedPoint
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.QuantumTheory.Disorder.Finite
import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.QuantumTheory.Disorder.Resolvent
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import LeanCondensedMatter.QuantumTheory.GreenFunction.SelfEnergy
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Bounded self-consistent Born data and charge-vertex Ward consistency

The self-consistent Born approximation (SCBA) uses a single unknown Green operator:
`(zI - H₀ - C₂(G)) G = 1`. Compare Ajanki, Erdős and Krüger, *Stability of the matrix
Dyson equation and random matrices with correlations*, Eqs. (1.2)–(1.3), with `M = -G`.
Their centered map agrees with `C₂(X) = E[V X V]` when `E[V] = 0`. Here the finite
ensemble need not be centered, and the Hilbert space need not be finite-dimensional.

The self-energy is `C₂(G)` on both spectral sides since the map preserves adjoints.
The algebraic equation alone does not select the retarded sign; compare Alt, Erdős
and Krüger, *The Dyson equation with linear self-energy*, Eq. (1.1). We prove
uniqueness among dissipative solutions by contraction for `‖C₂‖ < η²`.
For centered disorder we bound the difference from the exact average by a cubic Born
remainder and a fourth-order correction at fixed `η > 0`, not uniformly as `η → 0`.

With a charge symmetry of the finite ensemble and an invertible supplied retarded–advanced
ladder built from the same second moment, the exact SCBA inverse relations also imply
the finite homogeneous charge Ward identity at independent spectral points. The
smallness condition for existence is not a hypothesis of the conditional Ward identity.
No finite-momentum diffusion pole or exact disorder-averaged conductivity is asserted.
-/

namespace QuantumTheory
open Transport

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

/-- An algebraic SCBA Green operator at positive broadening. We require both inverse
identities because the space may be infinite-dimensional and dissipativity is not assumed. -/
structure FiniteSCBASolution
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)) (energy broadening : ℝ) where
  /-- The SCBA regulator remains strictly positive. -/
  broadening_pos : 0 < broadening
  /-- Retarded SCBA Green operator. -/
  retardedGreen : H →L[ℂ] H
  /-- The retarded shift is a left inverse of the supplied retarded Green operator. -/
  retardedShift_mul_green :
    inverseGreen ensemble.baseHamiltonian .retarded energy broadening (ensemble.secondMoment retardedGreen) *
      retardedGreen = 1
  /-- The retarded shift is a right inverse of the supplied retarded Green operator. -/
  green_mul_retardedShift :
    retardedGreen *
      inverseGreen ensemble.baseHamiltonian .retarded energy broadening (ensemble.secondMoment retardedGreen) = 1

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

/-- The linear SCBA self-energy evaluated at the Green operator on the chosen side. -/
noncomputable def selfEnergy (side : SpectralSide) : H →L[ℂ] H :=
  ensemble.secondMoment (solution.green side)

/-- The side-indexed SCBA shift and Green operator are two-sided inverses.
Passing to the adjoint side exchanges the two orientations. -/
theorem shift_inverse_pair (side : SpectralSide) :
    let shift := inverseGreen ensemble.baseHamiltonian side energy broadening (solution.selfEnergy side)
    shift * solution.green side = 1 ∧ solution.green side * shift = 1 := by
  cases side with
  | retarded => exact ⟨solution.retardedShift_mul_green, solution.green_mul_retardedShift⟩
  | advanced =>
    simpa only [selfEnergy, green, ensemble.secondMoment_star, star_mul, star_one,
      star_inverseGreen_retarded ensemble.baseHamiltonian] using
      And.intro (congrArg star solution.green_mul_retardedShift)
        (congrArg star solution.retardedShift_mul_green)

/-- At an algebraic SCBA fixed point the signed imaginary quadratic-form conditions for the
Green operator and self-energy are equivalent on either spectral side. The equivalence does
not assert existence of a dissipative solution or analyticity in the spectral parameter. -/
theorem green_dissipative_iff_selfEnergy_dissipative (side : SpectralSide) :
    (∀ ψ : H, side.regulator broadening * (inner ℂ ψ (solution.green side ψ)).im ≤ 0) ↔
      (∀ ψ : H, side.regulator broadening *
        (inner ℂ ψ (solution.selfEnergy side ψ)).im ≤ 0) := by
  constructor
  · intro h ψ
    exact ensemble.secondMoment_dissipative _ _ h ψ
  · intro h
    simpa only [spectralParameter_im] using
      signed_im_inner_rightInverse_nonpos _ (solution.selfEnergy side) (solution.green side)
        ensemble.baseHamiltonian.2 (spectralParameter side energy broadening)
        (by simpa only [spectralParameter_im] using h) (solution.shift_inverse_pair side).1

/-- The SCBA self-energy satisfies both abstract Dyson orientations on either spectral side. -/
theorem isSelfEnergy (side : SpectralSide) :
    IsSelfEnergy
      (spectralResolvent side ensemble.baseHamiltonian.1 energy broadening)
      (solution.green side)
      (solution.selfEnergy side) := by
  have hη := ne_of_gt solution.broadening_pos
  exact IsSelfEnergy.of_shift
    (spectralResolvent_mul_spectralShift side _ ensemble.baseHamiltonian.2 energy broadening hη)
    (spectralShift_mul_spectralResolvent side _ ensemble.baseHamiltonian.2 energy broadening hη)
    (solution.shift_inverse_pair side).1 (solution.shift_inverse_pair side).2
    (sub_add_cancel _ _).symm

/-- With the same ensemble at two spectral points, the self-energy jump is the common
second-moment map applied to the Green jump. This is an SCBA identity. -/
theorem selfEnergy_sub_eq_secondMoment_green_sub
    {eA ηA : ℝ} (sA : FiniteSCBASolution ensemble eA ηA) :
    solution.selfEnergy .retarded - sA.selfEnergy .advanced =
      ensemble.secondMoment (solution.green .retarded - sA.green .advanced) := by
  simp only [selfEnergy, map_sub]

/-- The side-indexed SCBA Green operator is a unit whose inverse is its side-indexed shift. -/
theorem green_isUnit (side : SpectralSide) :
    IsUnit (solution.green side) := by
  refine ⟨⟨solution.green side,
    inverseGreen ensemble.baseHamiltonian side energy broadening (solution.selfEnergy side),
    (solution.shift_inverse_pair side).2,
    (solution.shift_inverse_pair side).1⟩, rfl⟩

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
  have hγ : γ ≠ 0 := side.regulator_ne_zero (ne_of_gt solution.broadening_pos)
  have _hwidth : |side.regulator broadening| ≠ 0 := abs_ne_zero.mpr hγ
  have _habs : |(spectralParameter side energy broadening).im| ≠ 0 := by
    simpa only [spectralParameter_im] using _hwidth
  let B : ℝ := |γ|⁻¹
  let G₀ := ensemble.freeGreenOfRegulator energy γ
  let G := solution.green side
  let C := ensemble.secondMoment
  let P := G₀ + G₀ * C G₀ * G₀
  have hfree : ‖G₀‖ ≤ B :=
    ensemble.norm_freeGreenOfRegulator_le energy γ hγ
  have hG : ‖G‖ ≤ B := by
    simpa only [spectralParameter_im] using
      norm_le_inv_abs_im_of_dissipativeSpectralShift_mul_eq_one _ (solution.selfEnergy side) G
        ensemble.baseHamiltonian.2 (spectralParameter side energy broadening)
        (by simpa only [spectralParameter_im] using hγ)
        (by simpa only [spectralParameter_im] using
          (solution.green_dissipative_iff_selfEnergy_dissipative side).mp hdiss)
        (solution.shift_inverse_pair side).1
  have hdiff : G - G₀ = G₀ * C G * G := (solution.isSelfEnergy side).leftDyson_sub
  have hinsert {X Y : H →L[ℂ] H} {x y : ℝ} (hx : ‖X‖ ≤ x) (hy : ‖Y‖ ≤ y) :
      ‖G₀ * C X * Y‖ ≤ B * (‖C‖ * x) * y :=
    norm_mul_le_of_le (norm_mul_le_of_le hfree (C.le_opNorm_of_le hx)) hy
  have hdiffNorm : ‖G - G₀‖ ≤ B ^ 3 * ‖C‖ := by
    exact ((solution.isSelfEnergy side).norm_sub_le hfree hG
      (C.le_opNorm_of_le hG)).trans_eq (by ring)
  have hrem : G - P =
      G₀ * C (G - G₀) * G + G₀ * C G₀ * (G - G₀) := by
    dsimp only [P]
    rw [sub_add_eq_sub_sub, map_sub, mul_sub, sub_mul, mul_sub, sub_add_sub_cancel, hdiff]
  have hborn : ‖ensemble.averagedGreenOfRegulator energy γ - P‖ ≤
      B ^ 4 * ensemble.impurityThirdNormMoment :=
    ensemble.norm_averagedGreen_sub_secondOrder_le energy γ hγ hcentered
  have hscba : ‖G - P‖ ≤ 2 * B ^ 5 * ‖C‖ ^ 2 := by
    rw [hrem]
    exact ((norm_add_le _ _).trans
      (add_le_add (hinsert hdiffNorm hG) (hinsert hfree hdiffNorm))).trans_eq (by ring)
  refine le_trans ?_ (add_le_add hborn hscba)
  simpa only [dist_eq_norm] using
    dist_triangle_right (ensemble.averagedGreenOfRegulator energy γ) G P

end FiniteSCBASolution


/-- The SCBA update acts on the closed set of dissipative self-energies, which contains
zero. For a sufficiently small second-moment norm at fixed positive broadening,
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
  let D : Set (H →L[ℂ] H) :=
    {sigma : H →L[ℂ] H | ∀ ψ : H, γ * (inner ℂ ψ (sigma ψ)).im ≤ 0}
  letI : Nonempty D := ⟨⟨0, by simp [D]⟩⟩
  have hclosed : IsClosed D := by
    simp only [D, Set.ofPred_forall]
    exact isClosed_iInter fun ψ => isClosed_le (by fun_prop) continuous_const
  let _ : CompleteSpace D := hclosed.isComplete.completeSpace_coe
  let z := spectralParameter .retarded energy broadening
  have him : z.im = γ := spectralParameter_im .retarded energy broadening
  have hz : z.im ≠ 0 := by rw [him]; exact SpectralSide.retarded.regulator_ne_zero hη.ne'
  have hs (σ : D) : ∀ v, z.im * (inner ℂ v (σ.1 v)).im ≤ 0 := by rw [him]; exact σ.2
  have hu (σ : D) := dissipativeSpectralShift_isUnit _ σ.1 ensemble.baseHamiltonian.2 z hz (hs σ)
  let G (sigma : D) : H →L[ℂ] H := ↑((hu sigma).unit⁻¹)
  have hleft (sigma : D) : inverseGreen ensemble.baseHamiltonian .retarded energy broadening sigma.1 * G sigma = 1 :=
    (hu sigma).mul_val_inv
  have hright (sigma : D) : G sigma * inverseGreen ensemble.baseHamiltonian .retarded energy broadening sigma.1 = 1 :=
    (hu sigma).val_inv_mul
  let step (sigma : D) : D := ⟨ensemble.secondMoment (G sigma),
    ensemble.secondMoment_dissipative γ (G sigma)
      (by
        simpa only [him] using signed_im_inner_rightInverse_nonpos _ sigma.1 (G sigma)
          ensemble.baseHamiltonian.2 z (hs sigma) (hleft sigma))⟩
  let q : NNReal := ⟨‖ensemble.secondMoment‖ * |γ|⁻¹ ^ 2, by positivity⟩
  have hc : ContractingWith q step := by
    constructor
    · exact hsmall
    · apply LipschitzWith.of_dist_le_mul
      intro sigma tau
      change dist (ensemble.secondMoment (G sigma)) (ensemble.secondMoment (G tau)) ≤
        (q : ℝ) * dist sigma.1 tau.1
      simp only [dist_eq_norm]
      rw [← ensemble.secondMoment.map_sub]
      have h := norm_sub_le_of_dissipativeSpectralShift_mul_eq_one
        (S₁ := sigma.1) (S₂ := tau.1) (G₁ := G sigma) (G₂ := G tau)
        ensemble.baseHamiltonian.2 z hz (hs sigma) (hs tau) (hleft sigma) (hleft tau)
      rw [him] at h
      exact (ensemble.secondMoment.le_opNorm_of_le h).trans_eq (mul_assoc _ _ _).symm
  let sigma := ContractingWith.fixedPoint step hc
  have heq : sigma.1 = ensemble.secondMoment (G sigma) :=
    (congrArg Subtype.val hc.fixedPoint_isFixedPt.eq).symm
  let solution : FiniteSCBASolution ensemble energy broadening :=
    ⟨hη, G sigma, by rw [← heq]; exact hleft sigma, by rw [← heq]; exact hright sigma⟩
  refine ⟨solution, ?_, ?_⟩
  · exact (solution.green_dissipative_iff_selfEnergy_dissipative .retarded).mpr (step sigma).2
  intro other hdiss
  let tau : D := ⟨other.selfEnergy .retarded,
    (other.green_dissipative_iff_selfEnergy_dissipative .retarded).mp hdiss⟩
  have hG : other.retardedGreen = G tau :=
    left_inv_eq_right_inv other.green_mul_retardedShift (hleft tau)
  have htau : step tau = tau := Subtype.ext (congrArg ensemble.secondMoment hG.symm)
  have hgreen : other.retardedGreen = G sigma :=
    hG.trans (congrArg G (hc.fixedPoint_unique htau))
  cases other
  rw [FiniteSCBASolution.mk.injEq]
  exact hgreen

end FiniteDisorderEnsemble

namespace Transport

/-- A disorder vertex which is equivariant for the second moment need not commute
with the clean Hamiltonian. In that case the bare retarded–advanced Ward insertion
retains the torque `H₀ Q - Q H₀` as well as the spectral separation. The same
canonical second moment occurs in both self-energies and in the ladder. -/
theorem resummedLadderVertex_ward_with_commutator
    {eR ηR eA ηA : ℝ}
    (H₀ : Observable H) (C₂ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (Gret Gadv : H →L[ℂ] H)
    (hret : Gret * inverseGreen H₀ .retarded eR ηR (C₂ Gret) = 1)
    (hadv : inverseGreen H₀ .advanced eA ηA (C₂ Gadv) * Gadv = 1)
    (Q : H →L[ℂ] H)
    (hR : ∀ X, C₂ X * Q = C₂ (X * Q))
    (hL : ∀ X, Q * C₂ X = C₂ (Q * X))
    (hinvertible : IsUnit (1 - retardedAdvancedLadderCLM C₂ Gret Gadv)) :
    Gret *
      Ring.inverse (1 - retardedAdvancedLadderCLM C₂ Gret Gadv)
        ((spectralParameter .advanced eA ηA - spectralParameter .retarded eR ηR) • Q +
          (H₀.1 * Q - Q * H₀.1)) *
      Gadv = Gret * Q - Q * Gadv := by
  let ladder := retardedAdvancedLadderCLM C₂ Gret Gadv
  let scale := spectralParameter .advanced eA ηA - spectralParameter .retarded eR ηR
  let dressed := Q * inverseGreen H₀ .advanced eA ηA (C₂ Gadv) -
    inverseGreen H₀ .retarded eR ηR (C₂ Gret) * Q
  have hinsertion : Gret * dressed * Gadv =
      Gret * Q - Q * Gadv :=
    resolvent_intertwining_defect_eq Q hret hadv
  have hfixed : dressed = (scale • Q + (H₀.1 * Q - Q * H₀.1)) + ladder dressed := by
    dsimp only [ladder, scale]
    rw [retardedAdvancedLadderCLM_apply, hinsertion, map_sub,
      ← hR, ← hL]
    simp only [dressed, inverseGreen, mul_sub, sub_mul,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, sub_smul]
    abel
  rw [(ContinuousLinearMap.eq_inverse_one_sub_apply_iff ladder hinvertible _ _).mpr hfixed] at hinsertion
  exact hinsertion

end Transport

namespace FiniteDisorderEnsemble.FiniteSCBASolution

variable {ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)}

/-- Finite SCBA Ward consistency at independent retarded and advanced spectral points.
For `Q = 1` the sign and energy arguments are those of the Velický identity in Janiš,
arXiv:cond-mat/0010044, Eq. (26a); here the two-particle insertion uses a conditional
SCBA ladder, not the exact disorder average. -/
theorem resummedLadderVertex_charge_ward_consistency
    {eR ηR eA ηA : ℝ}
    (sR : FiniteSCBASolution ensemble eR ηR) (sA : FiniteSCBASolution ensemble eA ηA)
    (charge : H →L[ℂ] H)
    (symmetry : ChargeSymmetry ensemble.baseHamiltonian.1 ensemble.secondMoment charge)
    (hinvertible : IsUnit (1 - retardedAdvancedLadderCLM ensemble.secondMoment
      (sR.green .retarded) (sA.green .advanced))) :
    (spectralParameter .advanced eA ηA - spectralParameter .retarded eR ηR) •
      (sR.green .retarded * Ring.inverse (1 - retardedAdvancedLadderCLM ensemble.secondMoment
        (sR.green .retarded) (sA.green .advanced)) charge * sA.green .advanced) =
      sR.green .retarded * charge - charge * sA.green .advanced := by
  have h := resummedLadderVertex_ward_with_commutator (eR := eR) (ηR := ηR) (eA := eA) (ηA := ηA)
    ensemble.baseHamiltonian ensemble.secondMoment (sR.green .retarded) (sA.green .advanced)
    (sR.shift_inverse_pair .retarded).2 (sA.shift_inverse_pair .advanced).1 charge
    symmetry.secondMoment_mul_charge symmetry.charge_mul_secondMoment hinvertible
  simpa only [symmetry.baseHamiltonian_commute.eq, sub_self, add_zero, map_smul, mul_smul_comm,
    smul_mul_assoc] using h

open Filter Topology in
/-- As the complex spectral separation tends to zero, a charge-weighted Green jump bounded
away from zero forces the homogeneous insertion norm to diverge. No finite limit of the jump
is required. This does not establish the momentum dependence of a diffusion pole; compare
Janiš, arXiv:0901.3057, Eqs. (6)–(7). -/
theorem tendsto_norm_charge_insertion_atTop_of_green_jump
    {ι : Type*} {l : Filter ι} {eR ηR eA ηA : ι → ℝ}
    (sR : ∀ i, FiniteSCBASolution ensemble (eR i) (ηR i))
    (sA : ∀ i, FiniteSCBASolution ensemble (eA i) (ηA i))
    (charge : H →L[ℂ] H) (symmetry : ChargeSymmetry ensemble.baseHamiltonian.1 ensemble.secondMoment charge)
    (hinv : ∀ i, IsUnit (1 - retardedAdvancedLadderCLM ensemble.secondMoment
      ((sR i).green .retarded) ((sA i).green .advanced)))
    (hsep : Tendsto (fun i => spectralParameter .advanced (eA i) (ηA i) -
      spectralParameter .retarded (eR i) (ηR i)) l (𝓝 0))
    {jump : ℝ} (hpos : 0 < jump)
    (hjump : ∀ᶠ i in l, jump ≤ ‖(sR i).green .retarded * charge -
      charge * (sA i).green .advanced‖) :
    Tendsto (fun i => ‖(sR i).green .retarded *
      Ring.inverse (1 - retardedAdvancedLadderCLM ensemble.secondMoment
        ((sR i).green .retarded) ((sA i).green .advanced)) charge *
      (sA i).green .advanced‖) l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hsmall := (hsep.norm.mul_const b).eventually
    (gt_mem_nhds (show ‖(0 : ℂ)‖ * b < jump by simpa using hpos))
  filter_upwards [hsmall, hjump] with i hi h
  rw [← (sR i).resummedLadderVertex_charge_ward_consistency (sA i) charge symmetry (hinv i),
    norm_smul] at h
  exact (lt_of_mul_lt_mul_left (lt_of_lt_of_le hi h) (norm_nonneg _)).le

end FiniteDisorderEnsemble.FiniteSCBASolution

end
end QuantumTheory
