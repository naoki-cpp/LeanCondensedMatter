import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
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

/-- The derivative along a physical momentum path is the velocity contracted with
the tangent vector. No factor of ℏ is needed for momentum rather than wave vector. -/
theorem hasDerivAt_hamiltonianOperator_momentum
    (params : HamiltonianParameters) {x y : ℝ → ℝ} {dx dy t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun u => hamiltonianOperator params (x u) (y u))
      ((dx : ℂ) • velocityOperator params 0 (x t) (y t) +
       (dy : ℂ) • velocityOperator params 1 (x t) (y t)) t := by
  have h : HasDerivAt (fun u => bandEnergy params (x u) (y u))
      (dx * velocityComponent params 0 (x t) (y t) +
       dy * velocityComponent params 1 (x t) (y t)) t := by
    convert ((hx.pow 2).add (hy.pow 2)).div_const (2 * params.effectiveMass) using 1
    · rfl
    simp [velocityComponent, momentumComponent]
    ring
  simpa only [hamiltonianOperator, velocityOperator, Complex.ofReal_add,
    Complex.ofReal_mul, add_smul, mul_smul] using
      h.ofReal_comp.smul_const (1 : BandHilbert →L[ℂ] BandHilbert)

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
