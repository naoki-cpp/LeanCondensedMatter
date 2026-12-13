module

public import LeanCondensedMatter.Math.OperatorTheory.FunctionSpace.Schwartz1D
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

public section

set_option linter.style.header false

/-!
# One-dimensional Schwartz Schrödinger dynamics

The one-particle Hamiltonian `H = -κ D² + M_V`, velocity `v = -2iκD/ℏ`, and
Heisenberg localization/current identities specialize the generic Schwartz multiplication
and differential algebra. These are linear endomorphism identities on Schwartz space,
not claims about unbounded operators on `L²`. The potential is a smooth function whose
derivatives have polynomial growth (`Function.HasTemperateGrowth`), the usual
Schwartz multiplier class; it need not decay. Position is multiplication by the
coordinate, and the velocity agrees with its Heisenberg derivative. See Teschl,
*Mathematical Methods in Quantum Mechanics*, §8.1, for position and momentum operators.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum
namespace SchwartzSchrodinger1D

open SchwartzKinetic1D
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-- Kinetic Schrödinger operator `-κ D²` on Schwartz space. -/
@[expose] noncomputable def kineticOperator (κ : ℝ) : Space →ₗ[ℂ] Space :=
  (-(κ : ℂ)) • (SchwartzMap.derivCLM ℂ ℂ).toLinearMap.comp (SchwartzMap.derivCLM ℂ ℂ).toLinearMap

/-- Schrödinger operator with a temperate-growth multiplication potential.
The explicit growth hypothesis ensures multiplication preserves Schwartz space. -/
@[expose] noncomputable def schrodingerOperator (κ : ℝ) (potential : ℝ → ℂ)
    (hpotential : potential.HasTemperateGrowth) : Space →ₗ[ℂ] Space :=
  kineticOperator κ +
    (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ).flip hpotential).toLinearMap

/-- Position on the common invariant Schwartz domain: multiplication by the coordinate. -/
@[expose] noncomputable def positionOperator : Space →ₗ[ℂ] Space :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ).flip
    (g := fun x : ℝ => (x : ℂ)) (by fun_prop)).toLinearMap

/-- The position operator acts pointwise by coordinate multiplication. -/
theorem positionOperator_apply (ψ : Space) (x : ℝ) :
    positionOperator ψ x = (x : ℂ) * ψ x := rfl

/-- Velocity associated with `H = -κ D² + V`, namely `v = -2 i κ D / ℏ`. -/
@[expose] noncomputable def velocityOperator (ℏ κ : ℝ) : Space →ₗ[ℂ] Space :=
  ((2 : ℂ) * (Complex.I / (ℏ : ℂ)) * (-(κ : ℂ))) • (SchwartzMap.derivCLM ℂ ℂ).toLinearMap


/-- A local multiplication potential commutes with every other multiplication operator.
Only the kinetic term contributes to the localization commutator. -/
theorem lie_schrodinger_localization_eq_kinetic
    (κ : ℝ) (potential : ℝ → ℂ) (hpotential : potential.HasTemperateGrowth)
    (M : Space →ₗ[ℂ] Space) (f : ℝ → ℂ)
    (hM : ∀ ψ x, M ψ x = f x * ψ x) :
    ⁅schrodingerOperator κ potential hpotential, M⁆ = ⁅kineticOperator κ, M⁆ := by
  rw [schrodingerOperator, add_lie]
  have hz :
      ⁅(SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ).flip hpotential).toLinearMap,
        M⁆ = 0 := by
    simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp]
    apply LinearMap.ext
    intro ψ
    ext x
    change potential x * M ψ x -
      M ((SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ).flip hpotential) ψ) x = 0
    simp only [hM]
    change potential x * (f x * ψ x) - f x * (potential x * ψ x) = 0
    ring
  rw [hz, add_zero]

/-- A first-order product rule for a local multiplier determines its Heisenberg derivative. -/
private theorem heisenberg_localization_of_product_rule
    (ℏ κ : ℝ) (potential : ℝ → ℂ) (hpotential : potential.HasTemperateGrowth)
    (M N : Space →ₗ[ℂ] Space) (f : ℝ → ℂ)
    (hM : ∀ ψ x, M ψ x = f x * ψ x)
    (hD : ∀ ψ, SchwartzMap.derivCLM ℂ ℂ (M ψ) = N ψ + M (SchwartzMap.derivCLM ℂ ℂ ψ)) :
    (Complex.I / (ℏ : ℂ)) • ⁅schrodingerOperator κ potential hpotential, M⁆ =
      (1 / 2 : ℂ) • (N.comp (velocityOperator ℏ κ) + (velocityOperator ℏ κ).comp N) := by
  rw [lie_schrodinger_localization_eq_kinetic κ potential hpotential M f hM]
  apply LinearMap.ext
  intro ψ
  simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.add_apply, kineticOperator, velocityOperator]
  change ∀ ψ, (SchwartzMap.derivCLM ℂ ℂ).toLinearMap (M ψ) =
    N ψ + M ((SchwartzMap.derivCLM ℂ ℂ).toLinearMap ψ) at hD
  rw [hD, map_add, hD]
  simp only [map_smul]
  module

private theorem derivative_position_apply (ψ : Space) :
    SchwartzMap.derivCLM ℂ ℂ (positionOperator ψ) = ψ + positionOperator (SchwartzMap.derivCLM ℂ ℂ ψ) := by
  ext x
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  change deriv (fun y : ℝ => (y : ℂ) * ψ y) x =
    ψ x + (x : ℂ) * deriv ψ x
  have hmul : ((fun y : ℝ => (y : ℂ)) * (ψ : ℝ → ℂ)) =
      (fun y : ℝ => (y : ℂ) * ψ y) := by
    funext y
    exact Pi.mul_apply _ _ y
  rw [← hmul]
  simpa only [one_mul] using (hc.mul (SchwartzMap.hasDerivAt ψ x)).deriv

/-- Velocity is the Heisenberg derivative of position on the common invariant domain. -/
theorem heisenberg_position_eq_velocity (ℏ κ : ℝ) (potential : ℝ → ℂ)
    (hpotential : potential.HasTemperateGrowth) :
    (Complex.I / (ℏ : ℂ)) • ⁅schrodingerOperator κ potential hpotential,
      positionOperator⁆ = velocityOperator ℏ κ := by
  rw [heisenberg_localization_of_product_rule ℏ κ potential hpotential positionOperator
    LinearMap.id (fun x : ℝ => (x : ℂ)) positionOperator_apply derivative_position_apply]
  apply LinearMap.ext
  intro ψ
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.id_apply]
  module

/-- Schrödinger localization has the standard first-order Heisenberg current form
`(i/ℏ)[H,M_f] = 1/2 {M_(D f),v}` on complex Schwartz space. -/
theorem heisenberg_localization_eq_symmetrized_velocity
    (ℏ κ : ℝ) (potential : ℝ → ℂ) (hpotential : potential.HasTemperateGrowth)
    (f : Space) :
    (Complex.I / (ℏ : ℂ)) •
        ⁅schrodingerOperator κ potential hpotential, multiplicationLinear f⁆ =
      (1 / 2 : ℂ) •
        ((multiplicationLinear (SchwartzMap.derivCLM ℂ ℂ f)).comp (velocityOperator ℏ κ) +
          (velocityOperator ℏ κ).comp (multiplicationLinear (SchwartzMap.derivCLM ℂ ℂ f))) :=
  heisenberg_localization_of_product_rule ℏ κ potential hpotential
    (multiplicationLinear f) (multiplicationLinear (SchwartzMap.derivCLM ℂ ℂ f)) f
    (fun _ _ => rfl) (derivative_multiplication_apply f)
end
end SchwartzSchrodinger1D
end Continuum
end SingleParticle
end QuantumMechanics
