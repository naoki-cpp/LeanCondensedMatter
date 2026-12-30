import LeanCondensedMatter.Math.Algebra.SymmetrizedProduct
import LeanCondensedMatter.Math.Geometry.PlanarRotation
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.Orbital
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Orbital angular momentum in the Cartesian plane

Position and momentum act on a shared domain. Their pointwise Cartesian actions
identify the orbital generator with the derivative of the pullback, including
the Jacobian weight for a spatially varying angle. These identities at angle
zero require neither global invertibility nor a unitary action on a Hilbert space.
-/

namespace QuantumMechanics.SingleParticle.Continuum

variable {E V : Type*}
variable [AddCommGroup E] [Module ℂ E]
variable [AddCommGroup V] [Module ℂ V]

open QuantumTheory
open scoped Matrix

/-- Differentiability at the evaluation point suffices for the rotation orbit. -/
theorem differentiableAt_inverseRotation {ψ : (ℝ × ℝ) → ℂ} {x : ℝ × ℝ}
    {D : (ℝ × ℝ) →L[ℝ] ℂ} (hψ : HasFDerivAt ψ D x) :
    DifferentiableAt ℝ (fun t : ℝ => ψ (PlanarRotation.inverse t x)) 0 := by
  simpa using (PlanarRotation.hasDerivAt_pullback_zero ψ x D hψ 1).differentiableAt

/-- The physical angular momentum obtained from the pullback derivative is the Cartesian
position-momentum expression. The representation assumptions concern only the individual
position and momentum actions, not angular momentum or its rotation law. -/
theorem orbitalAngularMomentum_eq_positionMomentumWedge
    (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (evaluate : V →ₗ[ℂ] ((ℝ × ℝ) → ℂ)) (ψ : V) (x : ℝ × ℝ)
    (D : (ℝ × ℝ) →L[ℝ] ℂ) (ℏ : ℝ)
    (hψ : HasFDerivAt (evaluate ψ) D x)
    (hXu : ∀ χ : V, evaluate (X u χ) x = (x.1 : ℂ) * evaluate χ x)
    (hXv : ∀ χ : V, evaluate (X v χ) x = (x.2 : ℂ) * evaluate χ x)
    (hPu : evaluate (P u ψ) x = -Complex.I * (ℏ : ℂ) * D (1, 0))
    (hPv : evaluate (P v ψ) x = -Complex.I * (ℏ : ℂ) * D (0, 1)) :
    physicalGenerator ℏ PlanarRotation.inverseAction (evaluate ψ) x
        (differentiableAt_inverseRotation hψ) =
      evaluate (positionMomentumWedge X P ![u, v] ψ) x := by
  change (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => evaluate ψ (PlanarRotation.inverse t x)) 0 = _
  have hd : HasDerivAt (fun t : ℝ => evaluate ψ (PlanarRotation.inverse t x))
      (D (x.2, -x.1)) 0 := by
    simpa using PlanarRotation.hasDerivAt_pullback_zero (evaluate ψ) x D hψ 1
  rw [hd.deriv]
  simp only [smul_eq_mul, positionMomentumWedge_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    map_sub, Pi.sub_apply, hXu, hXv, hPu, hPv]
  rw [PlanarRotation.map_tangent D x]
  simp only [Complex.real_smul]
  ring

/-- The geometric local rotation generator is the existing symmetrically localized orbital
observable in any supplied Cartesian differential representation on a common domain.
Position, momentum, and multiplication actions are the representation assumptions;
the localized state's derivative follows from the product rule, and operator ordering
follows from the Jacobian-weighted pullback derivative. -/
theorem symmetrizedPositionMomentumWedge_eq_rotationDerivative
    (M : V →ₗ[ℂ] V) (X P : E →ₗ[ℂ] (V →ₗ[ℂ] V)) (u v : E)
    (evaluate : V →ₗ[ℂ] ((ℝ × ℝ) → ℂ)) (ψ : V) (x : ℝ × ℝ) (ℏ : ℝ)
    (f : (ℝ × ℝ) → ℝ) (Dψ : (ℝ × ℝ) →L[ℝ] ℂ)
    (Df : (ℝ × ℝ) →L[ℝ] ℝ)
    (hψ : HasFDerivAt (evaluate ψ) Dψ x)
    (hf : HasFDerivAt f Df x)
    (hM : ∀ χ : V, ∀ y, evaluate (M χ) y = (f y : ℂ) * evaluate χ y)
    (hXu : ∀ χ : V, evaluate (X u χ) x = (x.1 : ℂ) * evaluate χ x)
    (hXv : ∀ χ : V, evaluate (X v χ) x = (x.2 : ℂ) * evaluate χ x)
    (hP : ∀ (χ : V) (D : (ℝ × ℝ) →L[ℝ] ℂ), HasFDerivAt (evaluate χ) D x →
      evaluate (P u χ) x = -Complex.I * (ℏ : ℂ) * D (1, 0) ∧
      evaluate (P v χ) x = -Complex.I * (ℏ : ℂ) * D (0, 1)) :
    evaluate (LinearMap.symmetrizedProduct (K := ℂ) M
      (positionMomentumWedge X P ![u, v]) ψ) x =
      (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ =>
        (Real.sqrt |PlanarRotation.localJacobian f x hf.differentiableAt t| : ℂ) *
          evaluate ψ (PlanarRotation.inverse (t * f x) x)) 0 := by
  have hmul : evaluate (M ψ) = f • evaluate ψ := by
    funext y
    change evaluate (M ψ) y = f y • evaluate ψ y
    rw [Complex.real_smul, hM]
  have hMψ := hf.smul hψ
  rw [← hmul] at hMψ
  have hp := hP ψ Dψ hψ
  have hmp := hP (M ψ) _ hMψ
  have hL := orbitalAngularMomentum_eq_positionMomentumWedge
    X P u v evaluate ψ x Dψ ℏ hψ hXu hXv hp.1 hp.2
  have hLM := orbitalAngularMomentum_eq_positionMomentumWedge
    X P u v evaluate (M ψ) x _ ℏ hMψ hXu hXv hmp.1 hmp.2
  have _hrot := differentiableAt_inverseRotation hψ
  have _hMrot := differentiableAt_inverseRotation hMψ
  have _hproduct : DifferentiableAt ℝ
      (fun t => f (PlanarRotation.inverse t x) • evaluate ψ (PlanarRotation.inverse t x)) 0 :=
    differentiableAt_inverseRotation (hf.smul hψ)
  unfold physicalGenerator at hL hLM
  change (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => evaluate ψ (PlanarRotation.inverse t x)) 0 = _ at hL
  change (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => evaluate (M ψ) (PlanarRotation.inverse t x)) 0 = _ at hLM
  simp only [smul_eq_mul] at hL hLM
  simp_rw [hM ψ] at hLM
  have hd := (PlanarRotation.hasDerivAt_halfDensityPullback_zero (evaluate ψ) f x Dψ Df hψ hf).deriv
  simp only [Complex.real_smul] at hd
  rw [hd]
  simp only [smul_eq_mul, LinearMap.symmetrizedProduct_apply, map_smul, map_add, Pi.smul_apply,
    Pi.add_apply, hM, ← hL, ← hLM]
  push_cast
  ring

end QuantumMechanics.SingleParticle.Continuum
