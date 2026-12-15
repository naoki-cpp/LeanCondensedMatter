import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.Transport.Disorder.Moments
import LeanCondensedMatter.Transport.Disorder.Resolvent
import LeanCondensedMatter.Transport.Resolvent.Basic
import Mathlib.Tactic.NthRewrite

set_option linter.style.header false

/-!
# Finite-disorder Born self-energy

This module owns the conventional first-Born self-energy for a finite disorder ensemble. The
analytic core is the exact finite second-moment action evaluated on the clean Green operator at an
arbitrary signed regulator `γ`; physical retarded/advanced consumers specialize the regulator
locally through `γ = side.regulator η`.

No equality with the exact disorder-averaged self-energy or self-consistency is asserted here.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- First-Born self-energy `E[V G₀ V]` (Piraud, Pezzé and Sanchez-Palencia,
arXiv:1211.5872, Eq. (38)), with the clean resolvent at signed regulator `γ`.
Centering makes this the leading self-energy term, not a self-consistent closure. -/
noncomputable def bornSelfEnergyOfRegulator
    (energy regulator : ℝ) : H →L[ℂ] H :=
  ensemble.secondMoment (ensemble.freeGreenOfRegulator energy regulator)

/-- For a scalar impurity on the whole state space, the Born term is
`E[u²] G₀`. This uses the raw second moment, not a variance unless centered.
An internal-space identity alone does not specify spatial disorder correlations
(cf. Ado et al., arXiv:1710.09354, Eqs. (1)–(2)). -/
theorem bornSelfEnergyOfRegulator_of_scalar
    (amplitude : Ω → ℝ)
    (hscalar : ∀ ω, (ensemble.impurityPotential ω).1 =
      (amplitude ω : ℂ) • (1 : H →L[ℂ] H))
    (energy regulator : ℝ) :
    ensemble.bornSelfEnergyOfRegulator energy regulator =
      ensemble.scalarSecondMomentStrength amplitude • ensemble.freeGreenOfRegulator energy regulator := by
  rw [bornSelfEnergyOfRegulator,
    ensemble.secondMoment_eq_scalarSecondMomentStrength_smul_id amplitude hscalar,
    smul_apply, ContinuousLinearMap.id_apply]

/-- The first-Born self-energy has the dissipative sign of the clean resolvent. -/
theorem bornSelfEnergyOfRegulator_dissipative
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ψ : H) :
    regulator * (inner ℂ ψ (ensemble.bornSelfEnergyOfRegulator energy regulator ψ)).im ≤ 0 := by
  unfold bornSelfEnergyOfRegulator
  apply ensemble.secondMoment_dissipative
  intro v
  unfold freeGreenOfRegulator
  rw [QuantumTheory.im_inner_self_resolvent_apply _ ensemble.baseHamiltonian.2 _
    (by simpa only [spectralParameterOfRegulator_im] using hregulator),
    spectralParameterOfRegulator_im, ← mul_assoc, mul_neg, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))

/-- Adjointing the first-Born self-energy reverses the signed regulator. -/
theorem star_bornSelfEnergyOfRegulator
    (energy regulator : ℝ) :
    star (ensemble.bornSelfEnergyOfRegulator energy regulator) =
      ensemble.bornSelfEnergyOfRegulator energy (-regulator) := by
  unfold bornSelfEnergyOfRegulator freeGreenOfRegulator
  rw [← ensemble.secondMoment_star,
    star_resolvent_spectralParameterOfRegulator _ ensemble.baseHamiltonian.2]

/-- Exact finite-ensemble third-order remainder of the centered Born expansion.

For any nonzero signed regulator, the averaged resolvent equals the clean Green operator
plus the first nonzero Born contribution `G₀ C₂(G₀) G₀` and a *specified* remainder
containing three impurity potentials and one exact configuration Green operator.

This is an identity, not an asymptotic expansion or an error estimate. A norm bound
requires additional quantitative control of the impurity potentials and resolvents. -/
theorem averagedGreenOfRegulator_eq_born_add_exactRemainder_of_centered
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hcentered : ensemble.IsCentered) :
    ensemble.averagedGreenOfRegulator energy regulator =
      ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          ensemble.bornSelfEnergyOfRegulator energy regulator *
            ensemble.freeGreenOfRegulator energy regulator +
        ensemble.average (fun ω =>
          ensemble.freeGreenOfRegulator energy regulator *
            (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energy regulator *
            (ensemble.impurityPotential ω).1 *
            ensemble.configurationGreenOfRegulator energy regulator ω *
            (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energy regulator) := by
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  let V : Ω → H →L[ℂ] H := fun ω => (ensemble.impurityPotential ω).1
  let G : Ω → H →L[ℂ] H :=
    fun ω => ensemble.configurationGreenOfRegulator energy regulator ω
  let remainder : Ω → H →L[ℂ] H :=
    fun ω => G₀ * V ω * G₀ * V ω * G ω * V ω * G₀
  have hpoint : G = (fun _ => G₀) + (fun ω => G₀ * V ω * G₀) +
      (fun ω => G₀ * (V ω * G₀ * V ω) * G₀) + remainder := by
    funext ω
    have h₂ := ensemble.configurationGreenOfRegulator_eq_secondOrder_add_exactRemainder_left
      energy regulator hregulator ω
    have hr := (ensemble.configurationGreenOfRegulator_isSelfEnergy
      energy regulator hregulator ω).rightDyson
    dsimp only [Pi.add_apply, G, G₀, V, remainder]
    nth_rw 1 [h₂, hr]
    simp only [mul_add, mul_assoc, add_assoc]
  have hfactor (term : Ω → H →L[ℂ] H) :
      ensemble.average (fun ω => G₀ * term ω * G₀) = G₀ * ensemble.average term * G₀ :=
    (LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
      ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) G₀ G₀).toLinearMap term).symm
  have hmean : ensemble.average V = 0 := hcentered
  change ensemble.average G = G₀ +
    G₀ * ensemble.secondMoment G₀ * G₀ + ensemble.average remainder
  rw [hpoint, map_add, map_add, map_add, ensemble.average_const, hfactor V,
    hmean, mul_zero, zero_mul, add_zero, hfactor, ensemble.secondMoment_eq_average]

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
