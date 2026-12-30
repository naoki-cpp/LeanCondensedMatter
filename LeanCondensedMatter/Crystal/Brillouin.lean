/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.Lattice
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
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

The positive translation phase and reciprocal shifts follow the first factor in
[Queiroz and Stern, Eq. (5)](https://arxiv.org/pdf/1712.09316#page=2).
-/

namespace LeanCondensedMatter.Crystal

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The Bloch character `exp (i k · R)` is multiplicative under addition in either argument.
The angular wave vector already includes the `2π` normalization of the reciprocal lattice. -/
noncomputable def blochPhase : K →+ AddChar K ℂ :=
  let χ := Circle.coeHom.compAddChar Real.probChar
  AddMonoidHom.mk' (fun k => χ.compAddMonoidHom (innerₗ K k).toAddMonoidHom) fun k q =>
    AddChar.ext _ _ fun R => by simp [AddChar.map_add_eq_mul]

theorem blochPhase_apply (k R : K) :
    blochPhase k R = Complex.exp ((inner ℝ k R : ℂ) * Complex.I) := rfl

theorem blochPhase_ne_zero (k R : K) : blochPhase k R ≠ 0 :=
  ((blochPhase k).val_isUnit R).ne_zero

theorem star_blochPhase (k R : K) : star (blochPhase k R) = blochPhase k (-R) := by
  simp [blochPhase_apply, ← Complex.exp_conj]

/-- The canonical Bloch phase and its inverse sum to twice the cosine of the phase angle. This is
the real-discriminant bridge used by periodic-potential models. -/
theorem blochPhase_add_inv_eq_two_cos (k R : K) :
    blochPhase k R + (blochPhase k R)⁻¹ =
      ((2 * Real.cos (inner ℝ k R) : ℝ) : ℂ) := by
  have _hne := blochPhase_ne_zero k R
  rw [blochPhase_apply, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos]
  norm_cast

/-- The reciprocal lattice consists exactly of wave vectors whose Bloch character
is trivial on all direct-lattice translations (Ashcroft and Mermin, *Solid State
Physics*, Ch. 5, Eq. (5.2)). The equivalence also holds for any integer submodule. -/
theorem mem_reciprocalLattice_iff_blochPhase_eq_one
    {L : Submodule ℤ K} {G : K} :
    G ∈ reciprocalLattice L ↔ ∀ R ∈ L, blochPhase G R = 1 := by
  simp only [mem_reciprocalLattice, blochPhase_apply, Complex.exp_eq_one_iff]
  refine forall_congr' fun R => forall_congr' fun _ => exists_congr fun n => ?_
  rw [← mul_assoc, mul_left_inj' Complex.I_ne_zero, mul_comm (n : ℂ)]
  norm_cast

/-- Shifting a wave vector by a reciprocal-lattice vector leaves every lattice Bloch phase
unchanged. -/
theorem blochPhase_add_eq_of_mem_reciprocalLattice
    {L : Submodule ℤ K} (k : K) {G R : K}
    (hG : G ∈ reciprocalLattice L) (hR : R ∈ L) :
    blochPhase (k + G) R = blochPhase k R := by
  rw [map_add, AddChar.add_apply, mem_reciprocalLattice_iff_blochPhase_eq_one.mp hG R hR, mul_one]

end LeanCondensedMatter.Crystal
