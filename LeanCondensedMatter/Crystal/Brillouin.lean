/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.Lattice
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Bloch phase and reciprocal-lattice periodicity

For a full reciprocal lattice in finite-dimensional real momentum space, the additive
quotient is the Brillouin torus. An arbitrary integer submodule need not give a torus.
The first Brillouin zone, in contrast, is the Wigner–Seitz (Voronoi) cell of the
reciprocal lattice about zero; boundary representatives may be identified in the
quotient. An arbitrary fundamental domain is not necessarily that cell. See
[Open Solid State Notes, reciprocal-space exercises](https://solidstate.quantumtinkerer.tudelft.nl/10_xray_solutions/).
Use Mathlib's additive quotient directly; no Voronoi-cell construction is asserted here. Integrals over chosen fundamental domains use
ordinary set integrals and `MeasureTheory.IsAddFundamentalDomain.setIntegral_eq` from
`Mathlib.MeasureTheory.Group.FundamentalDomain`; no additional wrappers are needed.

This file provides the Bloch-phase bridge implied by the `2π` reciprocal-lattice convention
from `Crystal.Lattice`.
-/

namespace LeanCondensedMatter.Crystal

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The Bloch phase for a fixed wave vector is the additive character of
real-space translations, with the physical convention `exp (i k · R)`. -/
noncomputable def blochPhase (k : K) : AddChar K ℂ where
  toFun R := Complex.exp ((inner ℝ k R : ℂ) * Complex.I)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp [inner_add_right, add_mul, Complex.exp_add]

theorem blochPhase_apply (k R : K) :
    blochPhase k R = Complex.exp ((inner ℝ k R : ℂ) * Complex.I) := rfl

/-- The canonical Bloch phase and its inverse sum to twice the cosine of the phase angle. This is
the real-discriminant bridge used by periodic-potential models. -/
theorem blochPhase_add_inv_eq_two_cos (k R : K) :
    blochPhase k R + (blochPhase k R)⁻¹ =
      ((2 * Real.cos (inner ℝ k R) : ℝ) : ℂ) := by
  rw [blochPhase_apply, ← Complex.exp_neg]
  rw [show -((inner ℝ k R : ℂ) * Complex.I) = (-(inner ℝ k R : ℂ)) * Complex.I by ring]
  rw [← Complex.two_cos]
  norm_cast

/-- A reciprocal-lattice vector has trivial Bloch phase on every real-space lattice vector. -/
theorem blochPhase_eq_one_of_mem_reciprocalLattice
    {L : Submodule ℤ K} {G R : K}
    (hG : G ∈ reciprocalLattice L) (hR : R ∈ L) :
    blochPhase G R = 1 := by
  obtain ⟨n, hn⟩ := (mem_reciprocalLattice.mp hG) R hR
  rw [blochPhase_apply, hn]
  convert Complex.exp_int_mul_two_pi_mul_I n using 1
  push_cast
  ring_nf

/-- Shifting a wave vector by a reciprocal-lattice vector leaves every lattice Bloch phase
unchanged. -/
theorem blochPhase_add_eq_of_mem_reciprocalLattice
    {L : Submodule ℤ K} (k : K) {G R : K}
    (hG : G ∈ reciprocalLattice L) (hR : R ∈ L) :
    blochPhase (k + G) R = blochPhase k R := by
  calc
    blochPhase (k + G) R = blochPhase k R * blochPhase G R := by
      simp [blochPhase_apply, inner_add_left, add_mul, Complex.exp_add]
    _ = blochPhase k R := by
      rw [blochPhase_eq_one_of_mem_reciprocalLattice hG hR, mul_one]

end LeanCondensedMatter.Crystal
