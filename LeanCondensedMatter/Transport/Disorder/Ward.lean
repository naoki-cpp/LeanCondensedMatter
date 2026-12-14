import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Transport.Disorder.SCBA
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Finite SCBA charge-vertex Ward consistency

This module connects the supplied finite SCBA one-particle identities to the generic
retarded-advanced ladder without introducing an SCBA-specific ladder API.

The Ward bridge needs only a bounded charge vertex `Q` that commutes with the clean Hamiltonian
and for which the canonical second moment is equivariant on both sides. Pointwise commutation with
every finite-ensemble impurity potential is provided as a sufficient condition for that equivariance.
With the same `C₂` in the SCBA self-energy and generic RA ladder, the SCBA inverse relations then
give the finite Ward-consistency insertion

```text
(zᴬ - zᴿ) • (Ḡᴿ Γ_Q Ḡᴬ) = Ḡᴿ Q - Q Ḡᴬ,
```

where `Γ_Q = (I - L_RA)⁻¹ Q` is exactly the generic resummed ladder vertex with bare vertex `Q`.

The theorem is conditional on `IsUnit (1 - L_RA)`, exactly as in the generic ladder resummation.
No nonlinear SCBA existence theorem, electromagnetic Ward--Takahashi identity, conductivity
formula or crossed-diagram correction is asserted. The conditional divergence below concerns
only the homogeneous insertion, not the finite-momentum diffusion pole.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

/-- Minimal bounded charge-symmetry interface used by the finite Ward bridge. Besides commuting
with the clean Hamiltonian, the charge must act equivariantly on both sides of the canonical exact
second moment. Pointwise commutation with each impurity potential is a sufficient, but not required,
condition. -/
structure ChargeSymmetry
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (charge : H →L[ℂ] H) : Prop where
  baseHamiltonian_commute : Commute ensemble.baseHamiltonian.1 charge
  secondMoment_mul_charge :
    ∀ kernel,
      ensemble.secondMoment kernel * charge =
        ensemble.secondMoment (kernel * charge)
  charge_mul_secondMoment :
    ∀ kernel,
      charge * ensemble.secondMoment kernel =
        ensemble.secondMoment (charge * kernel)

/-- The identity operator is always a charge symmetry. This does not require scalar disorder:
identity commutes with every clean Hamiltonian, and left/right multiplication by identity leaves
the exact second-moment argument unchanged. -/
theorem ChargeSymmetry.one
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)) :
    ChargeSymmetry ensemble (1 : H →L[ℂ] H) := by
  refine
    { baseHamiltonian_commute := ?_
      secondMoment_mul_charge := ?_
      charge_mul_secondMoment := ?_ }
  · simp [Commute]
  · intro kernel
    simp
  · intro kernel
    simp

/-- Pointwise commutation of every impurity potential with the charge is sufficient for the
second-moment equivariance required by `ChargeSymmetry`. -/
theorem ChargeSymmetry.of_impurityPotential_commute
    {ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)}
    {charge : H →L[ℂ] H}
    (hbase : Commute ensemble.baseHamiltonian.1 charge)
    (himpurity : ∀ ω, Commute (ensemble.impurityPotential ω).1 charge) :
    ChargeSymmetry ensemble charge where
  baseHamiltonian_commute := hbase
  secondMoment_mul_charge := fun kernel =>
    ensemble.secondMoment_mul_of_commutes kernel charge himpurity
  charge_mul_secondMoment := fun kernel =>
    ensemble.mul_secondMoment_of_commutes charge kernel himpurity

namespace FiniteSCBASolution

variable {ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)}
variable {energy broadening : ℝ}
variable (solution : FiniteSCBASolution ensemble energy broadening)

/-- Finite SCBA/RA charge-vertex Ward consistency. Under the minimal charge-symmetry interface and
the same conditional ladder invertibility used by the generic resummation, the generic corrected
charge vertex `Γ_Q = (I - L_RA)⁻¹ Q` obeys

`(zᴬ - zᴿ) • (Ḡᴿ Γ_Q Ḡᴬ) = Ḡᴿ Q - Q Ḡᴬ`.

For `Q = 1`, the right-hand side is `Ḡᴿ - Ḡᴬ`. -/
theorem resummedLadderVertex_charge_ward_consistency
    (charge : H →L[ℂ] H)
    (symmetry : ChargeSymmetry ensemble charge)
    (hinvertible :
      IsUnit
        (1 - ensemble.retardedAdvancedLadderCLM
          (solution.green .retarded) (solution.green .advanced))) :
    (spectralParameter .advanced energy broadening -
        spectralParameter .retarded energy broadening) •
      (solution.green .retarded *
        resummedLadderVertex
          (ensemble.retardedAdvancedLadderCLM
            (solution.green .retarded) (solution.green .advanced))
          hinvertible
          charge *
        solution.green .advanced) =
      solution.green .retarded * charge -
        charge * solution.green .advanced := by
  let ladder : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    ensemble.retardedAdvancedLadderCLM
      (solution.green .retarded) (solution.green .advanced)
  let scale : ℂ :=
    spectralParameter .advanced energy broadening -
      spectralParameter .retarded energy broadening
  let bare : H →L[ℂ] H :=
    charge * algebraMap ℂ (H →L[ℂ] H)
        (spectralParameter .advanced energy broadening) -
      algebraMap ℂ (H →L[ℂ] H)
        (spectralParameter .retarded energy broadening) * charge
  let dressed : H →L[ℂ] H :=
    bare +
      solution.selfEnergy .retarded * charge -
      charge * solution.selfEnergy .advanced
  change scale •
      (solution.green .retarded *
        resummedLadderVertex ladder hinvertible charge *
          solution.green .advanced) =
    solution.green .retarded * charge -
      charge * solution.green .advanced
  have hbare : bare = scale • charge := by
    dsimp [bare, scale]
    rw [sub_smul]
    simp [Algebra.algebraMap_eq_smul_one]
  have hshift :
      charge *
          ensemble.scbaShift .advanced energy broadening
            (solution.selfEnergy .advanced) -
        ensemble.scbaShift .retarded energy broadening
            (solution.selfEnergy .retarded) * charge =
      dressed := by
    dsimp [dressed, bare]
    unfold FiniteDisorderEnsemble.scbaShift
    simp only [mul_sub, sub_mul]
    rw [symmetry.baseHamiltonian_commute.eq]
    noncomm_ring
  have hinsertion :
      solution.green .retarded * dressed * solution.green .advanced =
        solution.green .retarded * charge -
          charge * solution.green .advanced := by
    rw [← hshift]
    calc
      solution.green .retarded *
          (charge *
              ensemble.scbaShift .advanced energy broadening
                (solution.selfEnergy .advanced) -
            ensemble.scbaShift .retarded energy broadening
                (solution.selfEnergy .retarded) * charge) *
          solution.green .advanced =
        solution.green .retarded * charge *
            (ensemble.scbaShift .advanced energy broadening
              (solution.selfEnergy .advanced) * solution.green .advanced) -
          (solution.green .retarded *
            ensemble.scbaShift .retarded energy broadening
              (solution.selfEnergy .retarded)) *
            charge * solution.green .advanced := by
              noncomm_ring
      _ = solution.green .retarded * charge -
          charge * solution.green .advanced := by
            rw [solution.shift_mul_green .advanced,
              solution.green_mul_shift .retarded]
            simp
  have hfixed : dressed = bare + ladder dressed := by
    change dressed = bare +
      ensemble.secondMoment
        (solution.green .retarded * dressed * solution.green .advanced)
    rw [hinsertion, ensemble.secondMoment.map_sub]
    rw [← symmetry.secondMoment_mul_charge (solution.green .retarded)]
    rw [← symmetry.charge_mul_secondMoment (solution.green .advanced)]
    rw [← solution.selfEnergy_eq_secondMoment .retarded,
      ← solution.selfEnergy_eq_secondMoment .advanced]
    dsimp [dressed]
    noncomm_ring
  have hunique :
      dressed = resummedLadderVertex ladder hinvertible bare :=
    eq_resummedLadderVertex_of_fixedPoint
      ladder hinvertible bare dressed hfixed
  have hresummed :
      resummedLadderVertex ladder hinvertible bare =
        scale • resummedLadderVertex ladder hinvertible charge := by
    rw [hbare]
    exact resummedLadderVertex_smul ladder hinvertible scale charge
  rw [hunique, hresummed] at hinsertion
  simpa only [mul_smul_comm, smul_mul_assoc] using hinsertion

open Filter Topology in
/-- Homogeneous Ward singularity along a supplied family of positive widths. The norm
of the charge insertion diverges if the norm of the Green-function jump has a positive
limit. Compare Janiš, arXiv:0901.3057, Eqs. (6)–(7): here the energy separation is
imaginary, not real, and neither a density of states nor a diffusion constant is inferred. -/
theorem tendsto_norm_charge_insertion_atTop_of_green_jump
    {ι : Type*} {l : Filter ι} {η : ι → ℝ}
    (s : ∀ i, FiniteSCBASolution ensemble energy (η i))
    (hinv : ∀ i, IsUnit (1 - ensemble.retardedAdvancedLadderCLM
      ((s i).green .retarded) ((s i).green .advanced)))
    (hη : Tendsto η l (𝓝 0))
    {jump : ℝ} (hpos : 0 < jump)
    (hjump : Tendsto (fun i => ‖(s i).green .retarded - (s i).green .advanced‖)
      l (𝓝 jump)) :
    Tendsto (fun i => ‖(s i).green .retarded *
      resummedLadderVertex (ensemble.retardedAdvancedLadderCLM
        ((s i).green .retarded) ((s i).green .advanced)) (hinv i) 1 *
      (s i).green .advanced‖) l atTop := by
  have hright : Tendsto η l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hη, Eventually.of_forall fun i => (s i).broadening_pos⟩
  refine ((hjump.div_const 2).pos_mul_atTop (half_pos hpos)
    hright.inv_tendsto_nhdsGT_zero).congr' (Eventually.of_forall fun i => ?_)
  have hw := (s i).resummedLadderVertex_charge_ward_consistency
    1 (ChargeSymmetry.one ensemble) (hinv i)
  simp only [mul_one, one_mul] at hw
  have hwidth : spectralParameter .advanced energy (η i) -
      spectralParameter .retarded energy (η i) = -((2 : ℂ) * η i * Complex.I) := by
    simp only [spectralParameter_advanced_ofRegulator, spectralParameter_retarded_ofRegulator,
      spectralParameterOfRegulator, Complex.ofReal_neg]
    ring
  rw [← hw, norm_smul, hwidth, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (s i).broadening_pos,
    Complex.norm_two]
  simp only [Pi.inv_apply]
  have hne := (s i).broadening_pos.ne'
  field_simp

end FiniteSCBASolution

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
