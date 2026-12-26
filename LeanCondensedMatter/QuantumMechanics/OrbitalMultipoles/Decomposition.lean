import LeanCondensedMatter.Math.LinearAlgebra.Matrix.SymmetricTraceFree
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.CartesianOrbital
import LeanCondensedMatter.QuantumMechanics.OrbitalMultipoles.Quadrupole
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Dipole and quadrupole sectors of the Cartesian p shell

In Hermitian conventions the adjoint space of SU(3) consists of traceless
Hermitian matrices. Physical rotations act by conjugation in the real
Cartesian basis. Orbital angular momentum and orbital angular position
form the vector and symmetric trace-free tensor summands, respectively.
The decomposition does not assume an SU(3)-invariant Hamiltonian.
-/

namespace QuantumTheory

open Matrix
open scoped Matrix

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The conventional traceless anticommutator is a realization of the
internal generator, not its defining equation. The angular momenta
are dimensionless; the Cartesian Casimir is 2. -/
theorem cartesianOrbitalQuadrupole_eq_angularMomentum (i j : Fin 3) :
    cartesianOrbitalQuadrupole i j =
      (1 / 2 : ℂ) • (cartesianAngularMomentum 1 i * cartesianAngularMomentum 1 j +
        cartesianAngularMomentum 1 j * cartesianAngularMomentum 1 i) -
      (if i = j then (2 / 3 : ℂ) else 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hδ (p q r s : Fin 3) :
      (if p = q then (1 : ℂ) else 0) * (if r = s then 1 else 0) =
        (if p = q ∧ r = s then 1 else 0) := by
    split_ifs <;> simp_all
  ext a b
  simp only [cartesianOrbitalQuadrupole, cartesianQuadrupoleDirection, cartesianAngularMomentum_eq,
    Complex.ofReal_one, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul, Matrix.neg_apply, cartesianRotationGenerator, crossProduct_matrix_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    vecMulVec_apply, dotProduct_single_one, Pi.single_apply, hδ, ← mul_assoc, neg_one_mul]
  have hji : j = i ↔ i = j := eq_comm
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [hji, hij, hab]
  all_goals ring

/-- Real linear synthesis of the dipole and quadrupole in units of ℏ = 1. -/
def cartesianOrbitalMultipoles :
    (Fin 3 → ℝ) × (Fin 5 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
  (Fintype.linearCombination ℝ (cartesianAngularMomentum 1)).coprod
    (Fintype.linearCombination ℝ cartesianOrbitalPositionBasis)

theorem cartesianOrbitalMultipoles_eq_matrix (l : Fin 3 → ℝ) (q : Fin 5 → ℝ) :
    cartesianOrbitalMultipoles (l, q) =
      !![(q 0 : ℂ), q 4 - l 2 * Complex.I, q 3 + l 1 * Complex.I;
         q 4 + l 2 * Complex.I, q 1, q 2 - l 0 * Complex.I;
         q 3 - l 1 * Complex.I, q 2 + l 0 * Complex.I, -(q 0 : ℂ) - q 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartesianOrbitalMultipoles, Fintype.linearCombination_apply, Fin.sum_univ_succ,
      cartesianOrbitalPositionBasis, cartesianOrbitalQuadrupole, cartesianQuadrupoleDirection,
      cartesianAngularMomentum_eq, cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
      Complex.real_smul, ← mul_assoc] <;> ring

/-- The pure quadrupole is the real form of the symmetric trace-free tensor. -/
theorem cartesianOrbitalMultipoles_quadrupole (q : Fin 5 → ℝ) :
    cartesianOrbitalMultipoles (0, q) =
      ((symmetricTraceFreeCoords ℂ).symm (fun i => (q i : ℂ))).val := by
  rw [cartesianOrbitalMultipoles_eq_matrix]
  simp
  rfl

/-- In the real orbital basis, transposition reverses the dipole and fixes
the quadrupole. On Hermitian operators this is spinless time reversal. -/
theorem transpose_cartesianOrbitalMultipoles (l : Fin 3 → ℝ) (q : Fin 5 → ℝ) :
    (cartesianOrbitalMultipoles (l, q))ᵀ = cartesianOrbitalMultipoles (-l, q) := by
  rw [cartesianOrbitalMultipoles_eq_matrix, cartesianOrbitalMultipoles_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

theorem trace_cartesianOrbitalMultipoles (x : (Fin 3 → ℝ) × (Fin 5 → ℝ)) :
    (cartesianOrbitalMultipoles x).trace = 0 := by
  obtain ⟨l, q⟩ := x
  simp [cartesianOrbitalMultipoles_eq_matrix, Matrix.trace, Fin.sum_univ_three]

private def orbitalCoordinates (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (Fin 3 → ℝ) × (Fin 5 → ℝ) :=
  (![(A 2 1).im, (A 0 2).im, (A 1 0).im],
   fun i => (cartesianTensorEntries A i).re)

private theorem orbitalCoordinates_leftInverse :
    Function.LeftInverse orbitalCoordinates cartesianOrbitalMultipoles := by
  rintro ⟨l, q⟩
  rw [cartesianOrbitalMultipoles_eq_matrix]
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [orbitalCoordinates, cartesianTensorEntries]

/-- The Cartesian 3 + 5 decomposition of the Hermitian realization of 𝔰𝔲(3).
Both existence and uniqueness are over the reals. -/
theorem isHermitian_trace_zero_iff_existsUnique_cartesianOrbitalMultipoles
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A.IsHermitian ∧ A.trace = 0 ↔ ∃! x, cartesianOrbitalMultipoles x = A := by
  constructor
  · rintro ⟨hA, ht⟩
    suffices h : cartesianOrbitalMultipoles (orbitalCoordinates A) = A from
      ⟨_, h, fun _ hx => orbitalCoordinates_leftInverse.injective (hx.trans h.symm)⟩
    have hdiag (i : Fin 3) : ((A i i).re : ℂ) = A i i :=
      Complex.conj_eq_iff_re.mp (hA.apply i i)
    have hconj (i j : Fin 3) : ((A j i).re : ℂ) - (A j i).im * Complex.I = A i j := by
      rw [← hA.apply i j]
      apply Complex.ext <;> simp
    simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply] at ht
    unfold orbitalCoordinates cartesianTensorEntries
    rw [cartesianOrbitalMultipoles_eq_matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.re_add_im, hconj, hdiag]
    linear_combination -ht
  · rintro ⟨⟨l, q⟩, rfl, _⟩
    refine ⟨?_, trace_cartesianOrbitalMultipoles _⟩
    rw [cartesianOrbitalMultipoles_eq_matrix]
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

/-- The adjoint rotation Casimir acts by ℓ(ℓ+1) with ℓ = 1 on the three
OAM coordinates and ℓ = 2 on the five OAP coordinates. -/
theorem cartesianOrbitalMultipoles_casimir (l : Fin 3 → ℝ) (q : Fin 5 → ℝ) :
    (∑ i, ⁅cartesianAngularMomentum 1 i,
      ⁅cartesianAngularMomentum 1 i, cartesianOrbitalMultipoles (l, q)⁆⁆) =
      (2 : ℂ) • cartesianOrbitalMultipoles (l, 0) +
      (6 : ℂ) • cartesianOrbitalMultipoles (0, q) := by
  simp only [cartesianAngularMomentum_eq, Complex.ofReal_one, mul_one, smul_lie, lie_smul,
    smul_smul, Complex.I_mul_I, neg_smul, one_smul, Finset.sum_neg_distrib,
    cartesianRotationGenerator_casimir, trace_cartesianOrbitalMultipoles,
    transpose_cartesianOrbitalMultipoles, mul_zero, zero_smul]
  simp only [cartesianOrbitalMultipoles, LinearMap.coprod_apply, map_zero, map_neg]
  module

/-! ## Irreducibility under infinitesimal physical rotations -/

/-- Infinitesimal rotation of a symmetric trace-free tensor in the five
independent Cartesian entries used by `cartesianOrbitalPositionBasis`. -/
def cartesianOrbitalPositionRotation (axis : Fin 3) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![![0, -2 * q 2, q 0 + 2 * q 1, q 4, -q 3],
    ![2 * q 3, 0, -q 4, -2 * q 0 - q 1, q 2],
    ![-2 * q 4, 2 * q 4, q 3, -q 2, q 0 - q 1]] axis

/-- The adjoint rotation intertwines the physical dipole and tensor
actions with conjugation in the three-orbital space. -/
theorem cartesianRotationGenerator_lie_orbitalMultipoles (axis : Fin 3)
    (l : Fin 3 → ℝ) (q : Fin 5 → ℝ) :
    ⁅cartesianRotationGenerator (R := ℂ) axis, cartesianOrbitalMultipoles (l, q)⁆ =
      cartesianOrbitalMultipoles
        (crossProduct (Pi.single axis 1) l, cartesianOrbitalPositionRotation axis q) := by
  rw [cartesianOrbitalMultipoles_eq_matrix, cartesianOrbitalMultipoles_eq_matrix, Ring.lie_def]
  ext i j
  fin_cases axis <;> fin_cases i <;> fin_cases j <;>
    simp [cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      cartesianOrbitalPositionRotation] <;> ring

/-- A real subspace stable under infinitesimal rotations contains every
sector on which it has a nonzero projection. In particular, both the
three- and five-dimensional summands are irreducible over ℝ. -/
theorem cartesianOrbitalMultipoles_sectors_irreducible
    (S : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ))
    (hS : ∀ i A, A ∈ S → ⁅cartesianRotationGenerator (R := ℂ) i, A⁆ ∈ S)
    {l : Fin 3 → ℝ} {q : Fin 5 → ℝ} (h : cartesianOrbitalMultipoles (l, q) ∈ S) :
    (l ≠ 0 → ∀ v, cartesianOrbitalMultipoles (v, 0) ∈ S) ∧
    (q ≠ 0 → ∀ w, cartesianOrbitalMultipoles (0, w) ∈ S) := by
  let T := S.comap cartesianOrbitalMultipoles
  let D (i : Fin 3) (x : (Fin 3 → ℝ) × (Fin 5 → ℝ)) :=
    (crossProduct (Pi.single i 1) x.1, cartesianOrbitalPositionRotation i x.2)
  have rot (i : Fin 3) {x} (hx : x ∈ T) : D i x ∈ T := by
    have hy := hS i _ (Submodule.mem_comap.mp hx)
    obtain ⟨l', q'⟩ := x
    rw [cartesianRotationGenerator_lie_orbitalMultipoles] at hy
    exact hy
  -- For X = D 0 and Y = D 1, the product X (1 + Y²) X kills all but the z dipole
  -- and xy quadrupole. Its eigenvalues −1 and 3 let us isolate each by a polynomial.
  let P (x : (Fin 3 → ℝ) × (Fin 5 → ℝ)) :=
    (![0, 0, -x.1 2], ![0, 0, 0, 0, 3 * x.2 4])
  have project {x} (hx : x ∈ T) : P x ∈ T := by
    have eq : P x = D 0 (D 0 x + D 1 (D 1 (D 0 x))) := by
      ext i <;> fin_cases i <;> simp [P, D, cross_apply, cartesianOrbitalPositionRotation]
      ring
    rw [eq]
    exact rot 0 (T.add_mem (rot 0 hx) (rot 1 (rot 1 (rot 0 hx))))
  have hT : (l, q) ∈ T := h
  constructor
  · intro hl v
    obtain ⟨x, hx, hz⟩ : ∃ x ∈ T, x.1 2 ≠ 0 := by
      by_contra! hz
      apply hl
      have hx := hz _ (rot 1 hT)
      have hy := hz _ (rot 0 hT)
      have hz' : l 2 = 0 := hz _ hT
      simp [D, cross_apply] at hx hy
      funext i
      fin_cases i <;> simp [hx, hy, hz']
    let z : (Fin 3 → ℝ) × (Fin 5 → ℝ) := (![0, 0, 1], 0)
    have hZ : z ∈ T := by
      apply (T.smul_mem_iff (show 4 * x.1 2 ≠ 0 by simp [hz])).mp
      have eq : (4 * x.1 2) • z = P (P x) - (3 : ℝ) • P x := by
        ext i <;> fin_cases i <;> simp [z, P]
        ring
      rw [eq]
      exact T.sub_mem (project (project hx)) (T.smul_mem _ (project hx))
    have eq : (v, (0 : Fin 5 → ℝ)) = v 0 • D 1 z - v 1 • D 0 z + v 2 • z := by
      ext i <;> fin_cases i <;> simp [z, D, cross_apply, cartesianOrbitalPositionRotation]
    change (v, 0) ∈ T
    rw [eq]
    exact T.add_mem (T.sub_mem (T.smul_mem _ (rot 1 hZ)) (T.smul_mem _ (rot 0 hZ)))
      (T.smul_mem _ hZ)
  · intro hq w
    obtain ⟨x, hx, he⟩ : ∃ x ∈ T, x.2 4 ≠ 0 := by
      by_contra! he
      apply hq
      have ha := he _ (rot 1 (rot 0 hT))
      have hb := he _ (rot 0 (rot 1 hT))
      have hc := he _ (rot 1 hT)
      have hd := he _ (rot 0 hT)
      have he' : q 4 = 0 := he _ hT
      simp [D, cartesianOrbitalPositionRotation] at ha hb hc hd
      funext i
      fin_cases i <;> simp [hc, hd, he'] <;> linarith
    let e : (Fin 3 → ℝ) × (Fin 5 → ℝ) := (0, ![0, 0, 0, 0, 1])
    have hE : e ∈ T := by
      apply (T.smul_mem_iff (show 12 * x.2 4 ≠ 0 by simp [he])).mp
      have eq : (12 * x.2 4) • e = P (P x) + P x := by
        ext i <;> fin_cases i <;> simp [e, P]
        ring
      rw [eq]
      exact T.add_mem (project (project hx)) (project hx)
    have eq : ((0 : Fin 3 → ℝ), w) =
        (w 0 / 2) • D 1 (D 0 e) + (w 1 / 2) • D 0 (D 1 e) -
        w 2 • D 1 e + w 3 • D 0 e + w 4 • e := by
      ext i <;> fin_cases i <;> simp [e, D, cross_apply, cartesianOrbitalPositionRotation]
    change (0, w) ∈ T
    rw [eq]
    have hzx := rot 0 hE
    have hyz := rot 1 hE
    have hdiag := T.add_mem (T.smul_mem (w 0 / 2) (rot 1 hzx)) (T.smul_mem (w 1 / 2) (rot 0 hyz))
    exact T.add_mem (T.add_mem (T.sub_mem hdiag (T.smul_mem _ hyz)) (T.smul_mem _ hzx))
      (T.smul_mem _ hE)

end

end QuantumTheory
