import LeanCondensedMatter.QuantumTheory.GroupVelocity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic

set_option linter.style.header false

/-!
# Finite parabolic two-dimensional electron gas

This module owns the clean Hamiltonian and velocity of an isotropic parabolic two-dimensional
electron gas,

```text
ε(p) = |p|² / (2 m_eff).
```

The band, Hamiltonian and velocity depend only on `HamiltonianParameters`, carrying the
effective mass. The finite-response parameter bundle and cutoff domain live in
`Green`, together with model-specific Green functions; charge-current
vertices and conductivity calculations live in `Response`. No infinite-volume,
cutoff-removal, or zero-broadening limit is assumed in this clean model.
-/

namespace QuantumTheory.Models.Parabolic2DEG

noncomputable section

/-- Effective mass determining the clean parabolic band, Hamiltonian and group velocity. -/
structure HamiltonianParameters where
  /-- Effective mass `m_eff` in the parabolic dispersion. -/
  effectiveMass : ℝ

/-- The one-band Hilbert space used by the scalar parabolic benchmark. -/
abbrev BandHilbert := ℂ

/-- Cartesian momentum component selected by a coordinate in `Fin 2`. -/
def momentumComponent (direction : Fin 2) (px py : ℝ) : ℝ :=
  if direction = 0 then px else py

/-- Parabolic band energy `ε(p) = |p|² / (2 m_eff)`. -/
def bandEnergy (params : HamiltonianParameters) (px py : ℝ) : ℝ :=
  (px ^ 2 + py ^ 2) / (2 * params.effectiveMass)

/-- Cartesian group-velocity component `v_i = p_i / m_eff`. -/
def velocityComponent
    (params : HamiltonianParameters) (direction : Fin 2) (px py : ℝ) : ℝ :=
  momentumComponent direction px py / params.effectiveMass

/-- The explicit Cartesian group velocity agrees with the directional derivative
of the parabolic dispersion in physical momentum coordinates. -/
theorem velocityComponent_eq_groupVelocityAlong
    (params : HamiltonianParameters) (direction : Fin 2) (px py : ℝ)
    (hmass : params.effectiveMass ≠ 0) :
    velocityComponent params direction px py =
      groupVelocityAlong (fun p : ℝ × ℝ => bandEnergy params p.1 p.2)
        (px, py) (if direction = 0 then (1, 0) else (0, 1)) := by
  have hshift (p : ℝ) : HasDerivAt (fun t : ℝ => p + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add p
  have hsq (p : ℝ) : HasDerivAt (fun t : ℝ => (p + t) ^ 2) (2 * p) 0 := by
    simpa using (hshift p).pow 2
  have hx : HasDerivAt (fun t : ℝ => bandEnergy params (px + t) py)
      (px / params.effectiveMass) 0 := by
    have h := ((hsq px).add_const (py ^ 2)).div_const (2 * params.effectiveMass)
    convert h using 1
    field_simp [hmass]
  have hy : HasDerivAt (fun t : ℝ => bandEnergy params px (py + t))
      (py / params.effectiveMass) 0 := by
    have h := ((hsq py).const_add (px ^ 2)).div_const (2 * params.effectiveMass)
    convert h using 1
    field_simp [hmass]
  by_cases hd : direction = 0
  · simp only [velocityComponent, momentumComponent, hd, if_true, groupVelocityAlong]
    change px / params.effectiveMass =
      deriv (fun t : ℝ => bandEnergy params (px + t * 1) (py + t * 0)) 0
    simpa only [mul_one, mul_zero, add_zero] using hx.deriv.symm
  · simp only [velocityComponent, momentumComponent, hd, if_false, groupVelocityAlong]
    change py / params.effectiveMass =
      deriv (fun t : ℝ => bandEnergy params (px + t * 0) (py + t * 1)) 0
    simpa only [mul_one, mul_zero, add_zero] using hy.deriv.symm

/-- One-band Hamiltonian operator, represented as scalar multiplication on `ℂ`. -/
noncomputable def hamiltonianOperator
    (params : HamiltonianParameters) (px py : ℝ) : BandHilbert →L[ℂ] BandHilbert :=
  (((bandEnergy params px py : ℝ) : ℂ)) •
    (1 : BandHilbert →L[ℂ] BandHilbert)

/-- One-band velocity operator represented by the named velocity component. -/
noncomputable def velocityOperator
    (params : HamiltonianParameters) (direction : Fin 2) (px py : ℝ) :
    BandHilbert →L[ℂ] BandHilbert :=
  (((velocityComponent params direction px py : ℝ) : ℂ)) •
    (1 : BandHilbert →L[ℂ] BandHilbert)

/-- The Hamiltonian operator is self-adjoint because its scalar coefficient is real. -/
theorem hamiltonianOperator_isSelfAdjoint
    (params : HamiltonianParameters) (px py : ℝ) :
    IsSelfAdjoint (hamiltonianOperator params px py) := by
  simp [hamiltonianOperator, isSelfAdjoint_iff]

/-- The velocity operator is self-adjoint because its scalar coefficient is real. -/
theorem velocityOperator_isSelfAdjoint
    (params : HamiltonianParameters) (direction : Fin 2) (px py : ℝ) :
    IsSelfAdjoint (velocityOperator params direction px py) := by
  simp [velocityOperator, isSelfAdjoint_iff]

end

end QuantumTheory.Models.Parabolic2DEG
