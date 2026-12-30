import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orbital angular position in the Cartesian p shell

The imaginary symmetric trace-free directions of 𝔰𝔲(3) generate orbital
quadrupoles. In the real Cartesian basis their expectations measure the
orientation of the orbital density. We use the dimensionless traceless
part of orbital angular position (OAP) with ℏ = 1.

See Han et al., Phys. Rev. Lett. 134, 036305 (2025), and the spin-1
dipole/quadrupole SU(3) representation in Nat. Commun. 14, 3626 (2023),
doi:10.1038/s41467-023-39232-8. The Hermitian quadrupole agrees with
Chen, Zhang and Pu, arXiv:2005.08498, Eq. (S14).
-/

namespace QuantumTheory

open Matrix
open scoped Matrix

/-- Symmetric trace-free Cartesian tensor direction, multiplied by i
to give a candidate infinitesimal special-unitary action. -/
noncomputable def cartesianQuadrupoleDirection (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun a b => Complex.I * ((1 / 2 : ℂ) *
    ((if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)) -
      (if i = j ∧ a = b then 1 / 3 else 0))

/-- The quadrupolar direction is skew-Hermitian. -/
theorem cartesianQuadrupoleDirection_conjTranspose (i j : Fin 3) :
    (cartesianQuadrupoleDirection i j).conjTranspose =
      -cartesianQuadrupoleDirection i j := by
  ext a b
  simp [cartesianQuadrupoleDirection, Matrix.conjTranspose_apply,
    apply_ite (starRingEnd ℂ), map_ofNat, and_comm, eq_comm, add_comm]

/-- The scalar phase direction has been removed. -/
theorem cartesianQuadrupoleDirection_trace (i j : Fin 3) :
    Matrix.trace (cartesianQuadrupoleDirection i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [cartesianQuadrupoleDirection, Matrix.trace, Fin.sum_univ_three] <;> ring

/-- Dimensionless orbital quadrupole, defined from the internal Lie direction
rather than from products of angular momentum. -/
noncomputable def cartesianOrbitalQuadrupole (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I * ((1 : ℝ) : ℂ)) • cartesianQuadrupoleDirection i j

open scoped Matrix.Norms.L2Operator in
/-- The quadrupole is the physical infinitesimal generator of the
exponential of its internal direction. -/
theorem cartesianOrbitalQuadrupole_eq_generator (i j a b : Fin 3) :
    cartesianOrbitalQuadrupole i j a b =
      (Complex.I * ((1 : ℝ) : ℂ)) • deriv (fun t : ℝ =>
        (NormedSpace.exp ((t : ℂ) • cartesianQuadrupoleDirection i j)) a b) 0 := by
  have hd : HasDerivAt (fun t : ℝ =>
      (NormedSpace.exp ((t : ℂ) • cartesianQuadrupoleDirection i j)) a b)
      (cartesianQuadrupoleDirection i j a b) 0 :=
    ((Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 (hasDerivAt_exp_orbit_zero (cartesianQuadrupoleDirection i j))
  rw [hd.deriv]
  rfl

/-- Five independent OAP directions in the order of the real entries
`xx, yy, yz, zx, xy`. Tracelessness fixes the remaining diagonal entry. -/
noncomputable def cartesianOrbitalPositionBasis : Fin 5 → Matrix (Fin 3) (Fin 3) ℂ :=
  let Q := cartesianOrbitalQuadrupole
  ![Q 2 2 - Q 0 0, Q 2 2 - Q 1 1, (-2 : ℂ) • Q 1 2, (-2 : ℂ) • Q 2 0, (-2 : ℂ) • Q 0 1]

/-- A quadrupole measures the real part of the orbital density matrix.
For a normalized real orbital along n this gives δᵢⱼ/3 − nᵢ nⱼ.
Positivity is unnecessary for the trace identity. -/
theorem trace_mul_cartesianOrbitalQuadrupole {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) (i j : Fin 3) :
    (ρ * cartesianOrbitalQuadrupole i j).trace =
      ↑((if i = j then (1 : ℝ) / 3 else 0) - (ρ i j).re) := by
  have hQ : cartesianOrbitalQuadrupole i j =
      (if i = j then (1 : ℂ) / 3 else 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
      (1 / 2 : ℂ) • (single i j 1 + single j i 1) := by
    ext a b
    simp only [cartesianOrbitalQuadrupole, cartesianQuadrupoleDirection,
      Complex.ofReal_one, mul_one, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Complex.I_mul_I, Matrix.sub_apply, Matrix.add_apply, single_apply, Matrix.one_apply]
    by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab, eq_comm]
  have hc : (starRingEnd ℂ) (ρ i j) = ρ j i := hρ.apply j i
  rw [trace_mul_comm, hQ, sub_mul, Matrix.smul_mul, Matrix.smul_mul, add_mul,
    one_mul, trace_sub, trace_smul, trace_smul, ht, trace_add, trace_single_mul, trace_single_mul]
  split <;> simp [Complex.re_eq_add_conj, hc] <;> ring

end QuantumTheory
