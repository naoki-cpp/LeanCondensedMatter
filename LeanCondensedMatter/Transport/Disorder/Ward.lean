import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Transport.Disorder.SCBA
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Abel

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

at `zᴿ = Eᴿ + iηᴿ` and `zᴬ = Eᴬ - iηᴬ` with independent energies and positive widths.
Here `Γ_Q = (I - L_RA)⁻¹ Q` is exactly the generic resummed ladder vertex with bare vertex `Q`.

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

/-- The identity charge commutes with every clean Hamiltonian and impurity. -/
theorem ChargeSymmetry.one
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)) :
    ChargeSymmetry ensemble (1 : H →L[ℂ] H) :=
  .of_impurityPotential_commute (Commute.one_right _) fun _ => Commute.one_right _

namespace FiniteSCBASolution

variable {ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)}

/-- Finite SCBA Ward consistency at independent retarded and advanced spectral points.
For `Q = 1` the sign and energy arguments are those of the Velický identity in Janiš,
arXiv:cond-mat/0010044, Eq. (26a); here the two-particle insertion uses a conditional
SCBA ladder, not the exact disorder average. -/
theorem resummedLadderVertex_charge_ward_consistency
    {eR ηR eA ηA : ℝ}
    (sR : FiniteSCBASolution ensemble eR ηR) (sA : FiniteSCBASolution ensemble eA ηA)
    (charge : H →L[ℂ] H)
    (symmetry : ChargeSymmetry ensemble charge)
    (hinvertible : IsUnit (1 - ensemble.retardedAdvancedLadderCLM
      (sR.green .retarded) (sA.green .advanced))) :
    (spectralParameter .advanced eA ηA - spectralParameter .retarded eR ηR) •
      (sR.green .retarded * resummedLadderVertex (ensemble.retardedAdvancedLadderCLM
        (sR.green .retarded) (sA.green .advanced)) hinvertible charge * sA.green .advanced) =
      sR.green .retarded * charge - charge * sA.green .advanced := by
  let ladder := ensemble.retardedAdvancedLadderCLM (sR.green .retarded) (sA.green .advanced)
  let scale := spectralParameter .advanced eA ηA - spectralParameter .retarded eR ηR
  let dressed := charge * ensemble.scbaShift .advanced eA ηA (sA.selfEnergy .advanced) -
    ensemble.scbaShift .retarded eR ηR (sR.selfEnergy .retarded) * charge
  have hinsertion : sR.green .retarded * dressed * sA.green .advanced =
      sR.green .retarded * charge - charge * sA.green .advanced := by
    dsimp only [dressed]
    rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc _ _ (sA.green .advanced),
      sA.shift_mul_green .advanced, mul_one, ← mul_assoc, sR.green_mul_shift .retarded, one_mul]
  have hfixed : dressed = scale • charge + ladder dressed := by
    dsimp only [ladder, scale]
    rw [retardedAdvancedLadderCLM_apply, hinsertion, map_sub,
      ← symmetry.secondMoment_mul_charge, ← symmetry.charge_mul_secondMoment,
      ← sR.selfEnergy_eq_secondMoment .retarded, ← sA.selfEnergy_eq_secondMoment .advanced]
    simp only [dressed, scbaShift, mul_sub, sub_mul, symmetry.baseHamiltonian_commute.eq,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, sub_smul]
    abel
  rw [eq_resummedLadderVertex_of_fixedPoint ladder hinvertible _ _ hfixed,
    resummedLadderVertex_smul] at hinsertion
  simpa only [mul_smul_comm, smul_mul_assoc] using hinsertion

open Filter Topology in
/-- As the complex spectral separation tends to zero, a charge-weighted Green jump bounded
away from zero forces the homogeneous insertion norm to diverge. No finite limit of the jump
is required. This does not establish the momentum dependence of a diffusion pole; compare
Janiš, arXiv:0901.3057, Eqs. (6)–(7). -/
theorem tendsto_norm_charge_insertion_atTop_of_green_jump
    {ι : Type*} {l : Filter ι} {eR ηR eA ηA : ι → ℝ}
    (sR : ∀ i, FiniteSCBASolution ensemble (eR i) (ηR i))
    (sA : ∀ i, FiniteSCBASolution ensemble (eA i) (ηA i))
    (charge : H →L[ℂ] H) (symmetry : ChargeSymmetry ensemble charge)
    (hinv : ∀ i, IsUnit (1 - ensemble.retardedAdvancedLadderCLM
      ((sR i).green .retarded) ((sA i).green .advanced)))
    (hsep : Tendsto (fun i => spectralParameter .advanced (eA i) (ηA i) -
      spectralParameter .retarded (eR i) (ηR i)) l (𝓝 0))
    {jump : ℝ} (hpos : 0 < jump)
    (hjump : ∀ᶠ i in l, jump ≤ ‖(sR i).green .retarded * charge -
      charge * (sA i).green .advanced‖) :
    Tendsto (fun i => ‖(sR i).green .retarded *
      resummedLadderVertex (ensemble.retardedAdvancedLadderCLM
        ((sR i).green .retarded) ((sA i).green .advanced)) (hinv i) charge *
      (sA i).green .advanced‖) l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hsmall := (hsep.norm.mul_const b).eventually
    (gt_mem_nhds (show ‖(0 : ℂ)‖ * b < jump by simpa using hpos))
  filter_upwards [hsmall, hjump] with i hi h
  rw [← (sR i).resummedLadderVertex_charge_ward_consistency (sA i) charge symmetry (hinv i),
    norm_smul] at h
  exact (lt_of_mul_lt_mul_left (lt_of_lt_of_le hi h) (norm_nonneg _)).le

end FiniteSCBASolution

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
