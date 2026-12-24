import LeanCondensedMatter.QuantumMechanics.AngularMomentum.CartesianOrbital
import LeanCondensedMatter.QuantumTheory.Dynamics.HeisenbergDerivation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.SkewAdjoint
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
# Orbital angular position in the Cartesian p shell

In Hermitian conventions the adjoint space of SU(3) consists of traceless
Hermitian matrices. Physical rotations act by conjugation in the real
Cartesian basis. The vector and symmetric trace-free tensor parts are
orbital angular momentum (OAM) and orbital angular position (OAP).
The scalar in the unshifted anticommutator is excluded throughout.

For the spinless p-shell model and its coherent dynamics see Han, Lee and
Kim, Phys. Rev. Lett. 128, 176601 (2022), Eqs. (1)–(2). The decomposition
does not assume an SU(3)-invariant Hamiltonian.
-/

namespace QuantumTheory

open Matrix
open scoped Matrix

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Five independent OAP directions in the order of the real entries
`xx, yy, yz, zx, xy`. Tracelessness fixes the remaining diagonal entry. -/
def cartesianOrbitalPositionBasis : Fin 5 → Matrix (Fin 3) (Fin 3) ℂ :=
  let Q := cartesianOrbitalQuadrupole
  ![Q 2 2 - Q 0 0, Q 2 2 - Q 1 1, (-2 : ℂ) • Q 1 2, (-2 : ℂ) • Q 2 0, (-2 : ℂ) • Q 0 1]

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
      cartesianAngularMomentum, cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply,
      Complex.real_smul, ← mul_assoc] <;> ring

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
   ![(A 0 0).re, (A 1 1).re, (A 2 1).re, (A 0 2).re, (A 1 0).re])

private theorem orbitalCoordinates_leftInverse :
    Function.LeftInverse orbitalCoordinates cartesianOrbitalMultipoles := by
  rintro ⟨l, q⟩
  rw [cartesianOrbitalMultipoles_eq_matrix]
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [orbitalCoordinates]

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
    unfold orbitalCoordinates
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
  simp only [cartesianAngularMomentum, Complex.ofReal_one, mul_one, smul_lie, lie_smul,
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

/-! ## Density matrix and coherent dynamics -/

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

/-- The dipole measures the imaginary part of the transverse coherence.
In particular, every real orbital density matrix has zero OAM. -/
theorem trace_mul_cartesianAngularMomentum {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hρ : ρ.IsHermitian) (ℏ : ℝ) (axis : Fin 3) :
    (ρ * cartesianAngularMomentum ℏ axis).trace =
      ↑(2 * ℏ * (ρ (axis + 2) (axis + 1)).im) := by
  have hc := hρ.apply (axis + 1) (axis + 2)
  rw [Complex.star_def] at hc
  have hs := Complex.sub_conj (ρ (axis + 2) (axis + 1))
  rw [hc] at hs
  have hG : cartesianRotationGenerator (R := ℂ) axis =
      single (axis + 2) (axis + 1) 1 - single (axis + 1) (axis + 2) 1 := by
    ext i j
    fin_cases axis <;> fin_cases i <;> fin_cases j <;>
      simp [cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply]
  rw [trace_mul_comm, cartesianAngularMomentum, hG, Matrix.smul_mul, sub_mul, trace_smul,
    trace_sub, trace_single_mul, trace_single_mul, one_smul, one_smul, ← neg_sub, hs]
  apply Complex.ext <;> simp
  ring

open ConservationLaw

/-- The Cartan bracket in Hermitian conventions. Transposing both inputs
fixes the dipole output and reverses the quadrupole output. Thus inputs
of like parity produce a dipole, and mixed parity produces a quadrupole. -/
theorem heisenbergDerivation_cartesianOrbitalMultipoles (ℏ : ℝ)
    {H A : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian) :
    ∃! x, heisenbergDerivation ℏ H A = cartesianOrbitalMultipoles x ∧
      heisenbergDerivation ℏ Hᵀ Aᵀ = cartesianOrbitalMultipoles (x.1, -x.2) := by
  have h : (heisenbergDerivation ℏ H A).IsHermitian ∧
      (heisenbergDerivation ℏ H A).trace = 0 := by
    rw [heisenbergDerivation_apply, Ring.lie_def]
    constructor
    · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
        conjTranspose_mul, hH.eq, hA.eq]
      simp [heisenbergScale, neg_div, neg_smul, ← smul_neg]
    · rw [trace_smul, trace_sub, trace_mul_comm, sub_self, smul_zero]
  obtain ⟨⟨l, q⟩, hx, hu⟩ := (isHermitian_trace_zero_iff_existsUnique_cartesianOrbitalMultipoles _).mp h
  refine ⟨(l, q), ⟨hx.symm, ?_⟩, fun y hy => hu y hy.1.symm⟩
  have ht : heisenbergDerivation ℏ Hᵀ Aᵀ = -(heisenbergDerivation ℏ H A)ᵀ := by
    rw [heisenbergDerivation_apply, heisenbergDerivation_apply, transpose_smul,
      Matrix.lie_transpose, ← smul_neg, lie_skew]
  rw [ht, ← hx, transpose_cartesianOrbitalMultipoles, ← map_neg]
  simp

/-- In a principal-axis basis, the dipole and the transverse OAP obey
the two coupled Heisenberg equations of Han et al. The frequency is the
signed energy splitting divided by ℏ (physically ℏ > 0). The factor of two
comes from the half-anticommutator in the definition of the quadrupole. -/
theorem heisenbergDerivation_diagonal_cartesianOrbital (ℏ : ℝ) (E : Fin 3 → ℝ)
    (axis : Fin 3) :
    let D := heisenbergDerivation ℏ (diagonal fun i => (E i : ℂ))
    let ω := (E (axis + 1) - E (axis + 2)) / ℏ
    let L := cartesianAngularMomentum 1 axis
    let Q := cartesianOrbitalQuadrupole (axis + 1) (axis + 2)
    D L = (-2 * ω) • Q ∧ D Q = (ω / 2) • L := by
  dsimp only
  constructor <;> ext i j <;> fin_cases axis <;> fin_cases i <;> fin_cases j <;>
    simp [heisenbergScale, Ring.lie_def, diagonal_mul, mul_diagonal,
      cartesianOrbitalQuadrupole, cartesianQuadrupoleDirection, cartesianAngularMomentum,
      cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply, Complex.real_smul,
      div_eq_mul_inv, ← mul_assoc] <;> ring

end

end QuantumTheory
