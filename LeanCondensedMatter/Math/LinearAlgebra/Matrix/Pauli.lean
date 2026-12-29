import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Pauli matrix algebra

This module owns the model-independent `2 × 2` complex Pauli matrices and their axis-indexed
trace-dual coordinate functionals and bilinear algebra for internal two-level degrees of freedom. Physical interpretations such as spin
or pseudospin belong to downstream models.

-/

namespace InternalSpace

/-- Complex `2 × 2` matrices acting on a two-dimensional internal space. -/
abbrev PauliMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Axes of the model-independent Pauli basis. -/
inductive PauliAxis where
  | x
  | y
  | z
  deriving DecidableEq

instance : Fintype PauliAxis where
  elems := {.x, .y, .z}
  complete := by
    intro axis
    cases axis <;> simp

/-- Select one semantic Pauli-axis component from explicit `x`, `y`, and `z` values. -/
def pauliAxisComponent {α : Type*} (axis : PauliAxis) (x y z : α) : α :=
  match axis with
  | .x => x
  | .y => y
  | .z => z

/-- Expand a sum over the three Cartesian Pauli axes. -/
theorem sum_pauliAxis {M : Type*} [AddCommMonoid M] (f : PauliAxis → M) :
    ∑ axis : PauliAxis, f axis = f .x + f .y + f .z := by
  change ∑ axis ∈ ({.x, .y, .z} : Finset PauliAxis), f axis = _
  simp [add_assoc]

/-- Pauli matrix `σₓ`. -/
def pauliX : PauliMatrix :=
  !![0, 1; 1, 0]

/-- Pauli matrix `σᵧ`. -/
def pauliY : PauliMatrix :=
  !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix `σ_z`. -/
def pauliZ : PauliMatrix :=
  !![1, 0; 0, -1]

/-- The Pauli matrix associated with a semantic axis. -/
def pauliBasis : PauliAxis → PauliMatrix
  | .x => pauliX
  | .y => pauliY
  | .z => pauliZ

/-- Embed an in-plane Cartesian direction into the model-independent Pauli axes. -/
def inPlanePauliAxis : Fin 2 → PauliAxis := ![.x, .y]

/-- Pauli matrix associated with an in-plane Cartesian direction. -/
def inPlanePauli (direction : Fin 2) : PauliMatrix :=
  pauliBasis (inPlanePauliAxis direction)

/-- Every matrix in the Pauli basis is Hermitian. -/
theorem pauliBasis_isHermitian (axis : PauliAxis) :
    (pauliBasis axis).IsHermitian := by
  cases axis <;>
    apply Matrix.IsHermitian.ext <;>
    intro i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [pauliBasis, pauliX, pauliY, pauliZ]

/-- Pauli synthesis as the linear combination of the three basis matrices. -/
abbrev pauliCombination : (PauliAxis → ℂ) →ₗ[ℂ] PauliMatrix :=
  Fintype.linearCombination ℂ pauliBasis

/-- Coordinate expansion of the canonical axis-indexed Pauli synthesis. Use this only when a
consumer genuinely needs explicit x/y/z components. -/
theorem pauliCombination_eq_components (u : PauliAxis → ℂ) :
    pauliCombination u =
      u .x • pauliX + u .y • pauliY + u .z • pauliZ := by
  simp [pauliCombination, Fintype.linearCombination_apply, sum_pauliAxis, pauliBasis]

/-- Synthesizing a single unit coefficient recovers its Cartesian Pauli matrix. -/
theorem pauliCombination_single (a : PauliAxis) :
    pauliCombination (Pi.single a (1 : ℂ)) = pauliBasis a := by
  simp [pauliCombination]

/-- A Pauli synthesis with real axis coefficients is Hermitian. -/
theorem pauliCombination_ofReal_isHermitian (u : PauliAxis → ℝ) :
    (pauliCombination (fun axis => (u axis : ℂ))).IsHermitian := by
  apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
  rw [pauliCombination, Fintype.linearCombination_apply]
  apply isSelfAdjoint_sum
  intro axis _
  exact ((pauliBasis_isHermitian axis).smul (by simp [isSelfAdjoint_iff])).isSelfAdjoint

/-- Ordinary bilinear cross product on semantic Pauli-axis coefficient families, obtained by
transporting Mathlib's three-dimensional cross product to the semantic axes. -/
def pauliCross (u v : PauliAxis → ℂ) : PauliAxis → ℂ :=
  let w : Fin 3 → ℂ :=
    crossProduct ![u .x, u .y, u .z] ![v .x, v .y, v .z]
  fun axis => pauliAxisComponent axis (w 0) (w 1) (w 2)

private theorem pauliCross_swap (u v : PauliAxis → ℂ) : pauliCross v u = -pauliCross u v := by
  unfold pauliCross
  rw [← cross_anticomm ![u .x, u .y, u .z] ![v .x, v .y, v .z]]
  funext a
  cases a <;> rfl

/-- The ordinary bilinear dot product on Pauli coefficients is the sum of the three semantic
components. No complex conjugation is introduced. -/
theorem dotProduct_pauliAxis (u v : PauliAxis → ℂ) :
    dotProduct u v = u .x * v .x + u .y * v .y + u .z * v .z := by
  simp [dotProduct, sum_pauliAxis]

/-- Product of two synthesized Pauli vectors:
`(u·σ)(v·σ) = (u·v) I + i (u×v)·σ`. -/
theorem pauliCombination_mul_pauliCombination (u v : PauliAxis → ℂ) :
    pauliCombination u * pauliCombination v =
      dotProduct u v • (1 : PauliMatrix) +
        Complex.I • pauliCombination (pauliCross u v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliCombination_eq_components, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul,
      dotProduct_pauliAxis, pauliCross, cross_apply, pauliAxisComponent]
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

/-- The ordered commutator of two Pauli syntheses is `2i (u×v)·σ`.
The cross product is complex-bilinear and uses the order `u×v`, without conjugation. -/
theorem pauliCombination_commutator (u v : PauliAxis → ℂ) :
    pauliCombination u * pauliCombination v - pauliCombination v * pauliCombination u =
      (2 * Complex.I) • pauliCombination (pauliCross u v) := by
  rw [pauliCombination_mul_pauliCombination u v, pauliCombination_mul_pauliCombination v u,
    dotProduct_comm v u, pauliCross_swap u v, map_neg, smul_neg, add_sub_add_left_eq_sub,
    sub_neg_eq_add, ← add_smul, ← two_mul]

/-- For complex Pauli coefficients the anticommutator uses the bilinear, not Hermitian,
dot product. The two ordered cross products cancel. -/
theorem pauliCombination_anticommutator (u v : PauliAxis → ℂ) :
    pauliCombination u * pauliCombination v + pauliCombination v * pauliCombination u =
      (2 * dotProduct u v) • (1 : PauliMatrix) := by
  rw [pauliCombination_mul_pauliCombination u v, pauliCombination_mul_pauliCombination v u,
    dotProduct_comm v u, pauliCross_swap u v, map_neg, smul_neg, add_add_add_comm,
    add_neg_cancel, add_zero, ← add_smul, two_mul]

/-- Anticommuting a Pauli basis matrix with a synthesis selects the matching coefficient. -/
theorem pauliBasis_anticommutator_pauliCombination (a : PauliAxis) (u : PauliAxis → ℂ) :
    pauliBasis a * pauliCombination u + pauliCombination u * pauliBasis a =
      (2 * u a) • (1 : PauliMatrix) := by
  rw [← pauliCombination_single a, pauliCombination_anticommutator]
  rw [single_dotProduct, one_mul]

/-- Product of two scalar-plus-Pauli forms. -/
theorem pauliAffine_mul_pauliAffine (a b : ℂ) (u v : PauliAxis → ℂ) :
    (a • (1 : PauliMatrix) + pauliCombination u) *
        (b • (1 : PauliMatrix) + pauliCombination v) =
      (a * b + dotProduct u v) • (1 : PauliMatrix) +
        pauliCombination (a • v + b • u + Complex.I • pauliCross u v) := by
  rw [add_mul, mul_add, mul_add, pauliCombination_mul_pauliCombination]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  simp only [map_add, map_smul]
  module

/-- Every matrix in the Pauli basis is traceless. -/
@[simp] theorem trace_pauliBasis (axis : PauliAxis) :
    Matrix.trace (pauliBasis axis) = 0 := by
  cases axis <;>
    simp [Matrix.trace, pauliBasis, pauliX, pauliY, pauliZ]

/-- Every Pauli synthesis is traceless. -/
@[simp] theorem trace_pauliCombination (u : PauliAxis → ℂ) :
    Matrix.trace (pauliCombination u) = 0 := by
  simp [pauliCombination, Fintype.linearCombination_apply]

/-- A half-sum of the identity and any Pauli synthesis has trace one. -/
theorem trace_half_one_add_pauliCombination (u : PauliAxis → ℂ) :
    Matrix.trace ((1 / 2 : ℂ) • ((1 : PauliMatrix) + pauliCombination u)) = 1 := by
  rw [Matrix.trace_smul, Matrix.trace_add, trace_pauliCombination]
  norm_num [Matrix.trace]

/-- Trace of two Pauli-affine matrices in scalar/vector coefficient form. -/
theorem trace_pauliAffine_mul_pauliAffine
    (a b : ℂ) (u v : PauliAxis → ℂ) :
    Matrix.trace
        ((a • (1 : PauliMatrix) + pauliCombination u) *
          (b • (1 : PauliMatrix) + pauliCombination v)) =
      2 * (a * b + dotProduct u v) := by
  rw [pauliAffine_mul_pauliAffine, Matrix.trace_add, Matrix.trace_smul,
    trace_pauliCombination]
  simp [Matrix.trace]
  ring

/-- The trace pairing of two Pauli syntheses is twice the bilinear dot product. -/
theorem trace_pauliCombination_mul_pauliCombination (u v : PauliAxis → ℂ) :
    Matrix.trace (pauliCombination u * pauliCombination v) = 2 * dotProduct u v := by
  simpa using trace_pauliAffine_mul_pauliAffine 0 0 u v

/-- Tracing one Pauli basis matrix against a synthesized Pauli vector selects that coefficient. -/
theorem trace_pauliBasis_mul_pauliCombination (axis : PauliAxis) (u : PauliAxis → ℂ) :
    Matrix.trace (pauliBasis axis * pauliCombination u) = 2 * u axis := by
  rw [← pauliCombination_single axis, trace_pauliCombination_mul_pauliCombination]
  rw [single_dotProduct, one_mul]

/-- The three Pauli matrices form a linearly independent family over `ℂ`. -/
theorem pauliBasis_linearIndependent : LinearIndependent ℂ pauliBasis := by
  rw [Fintype.linearIndependent_iff]
  intro coefficients hzero axis
  change pauliCombination coefficients = 0 at hzero
  have htrace := trace_pauliBasis_mul_pauliCombination axis coefficients
  rw [hzero, mul_zero, Matrix.trace_zero] at htrace
  exact (mul_eq_zero.mp htrace.symm).resolve_left (by norm_num)

/-- Scalar coordinate: half the matrix trace. -/
noncomputable def pauliScalarCoefficient : PauliMatrix →ₗ[ℂ] ℂ :=
  (1 / 2 : ℂ) • Matrix.traceLinearMap (Fin 2) ℂ ℂ

/-- Vector coordinates: the trace pairing with the Pauli basis. -/
noncomputable def pauliVectorCoefficient : PauliMatrix →ₗ[ℂ] (PauliAxis → ℂ) :=
  LinearMap.pi fun axis => pauliScalarCoefficient.comp (LinearMap.mulLeft ℂ (pauliBasis axis))

theorem pauliScalarCoefficient_eq_half_trace (M : PauliMatrix) :
    pauliScalarCoefficient M = M.trace / 2 := by
  change (1 / 2 : ℂ) * M.trace = _
  ring

theorem pauliVectorCoefficient_eq_half_trace (M : PauliMatrix) (axis : PauliAxis) :
    pauliVectorCoefficient M axis = (pauliBasis axis * M).trace / 2 :=
  pauliScalarCoefficient_eq_half_trace (pauliBasis axis * M)

/-- The vector coordinate functional vanishes on the scalar basis matrix. -/
theorem pauliVectorCoefficient_one (axis : PauliAxis) :
    pauliVectorCoefficient (1 : PauliMatrix) axis = 0 := by
  rw [pauliVectorCoefficient_eq_half_trace, mul_one, trace_pauliBasis, zero_div]

/-- The vector coordinate functionals are dual to the Pauli basis. -/
theorem pauliVectorCoefficient_pauliBasis (basis axis : PauliAxis) :
    pauliVectorCoefficient (pauliBasis basis) axis = if axis = basis then 1 else 0 := by
  rw [pauliVectorCoefficient_eq_half_trace, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm]
  simpa [pauliCombination, Pi.single_apply] using
    trace_pauliBasis_mul_pauliCombination axis (Pi.single basis 1)

/-- Scalar coordinate in matrix entries. -/
theorem pauliScalarCoefficient_eq_entries (M : PauliMatrix) :
    pauliScalarCoefficient M = (M 0 0 + M 1 1) / 2 := by
  rw [pauliScalarCoefficient_eq_half_trace, Matrix.trace_fin_two]

/-- Vector coordinates in matrix entries. -/
theorem pauliVectorCoefficient_eq_entries (M : PauliMatrix) (axis : PauliAxis) :
    pauliVectorCoefficient M axis = match axis with
    | .x => (M 0 1 + M 1 0) / 2
    | .y => Complex.I * (M 0 1 - M 1 0) / 2
    | .z => (M 0 0 - M 1 1) / 2 := by
  rw [pauliVectorCoefficient_eq_half_trace]
  cases axis <;>
    simp [pauliBasis, pauliX, pauliY, pauliZ, Matrix.trace_fin_two,
      Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] <;> ring

/-- The Pauli-affine coordinates identify the full matrix space with the direct product
of the scalar and vector coordinate spaces. -/
noncomputable def pauliAffineCoordinates : PauliMatrix ≃ₗ[ℂ] ℂ × (PauliAxis → ℂ) := by
  let L := pauliScalarCoefficient.prod pauliVectorCoefficient
  let S : ℂ × (PauliAxis → ℂ) → PauliMatrix :=
    fun p => p.1 • (1 : PauliMatrix) + pauliCombination p.2
  have h : Function.RightInverse S L := by
    rintro ⟨a, u⟩
    apply Prod.ext
    · change pauliScalarCoefficient (S (a, u)) = a
      dsimp only [S]
      rw [pauliScalarCoefficient_eq_half_trace, Matrix.trace_add, Matrix.trace_smul,
        trace_pauliCombination, add_zero]
      norm_num [Matrix.trace_fin_two, smul_eq_mul]
    · funext axis
      change pauliVectorCoefficient (S (a, u)) axis = u axis
      rw [pauliVectorCoefficient_eq_half_trace]
      simp only [S, mul_add, mul_smul_comm, mul_one, Matrix.trace_add, Matrix.trace_smul,
        trace_pauliBasis, trace_pauliBasis_mul_pauliCombination, smul_zero, zero_add]
      ring
  have hdim : Module.finrank ℂ PauliMatrix = Module.finrank ℂ (ℂ × (PauliAxis → ℂ)) := by
    norm_num [Module.finrank_matrix, Module.finrank_prod, Module.finrank_pi_fintype,
      sum_pauliAxis, show Fintype.card PauliAxis = 3 by decide]
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr h.surjective
  exact { __ := L, invFun := S, left_inv := fun M => hi (h (L M)), right_inv := h }

/-- Reconstruction in the Pauli-affine basis. -/
theorem eq_pauliAffine_coefficients (M : PauliMatrix) :
    M = pauliScalarCoefficient M • (1 : PauliMatrix) +
      pauliCombination (pauliVectorCoefficient M) :=
  (pauliAffineCoordinates.left_inv M).symm

/-- Pauli completeness (Fierz identity). The `(k, l)` entry of the reconstruction of
the matrix unit `E_{ji}` gives `2 δ_{jk} δ_{il} - δ_{ij} δ_{kl}` for the contraction. -/
theorem sum_pauliBasis_mul_pauliBasis (i j k l : Fin 2) :
    (∑ a, pauliBasis a i j * pauliBasis a k l) =
      2 * Matrix.single j i (1 : ℂ) k l - (1 : PauliMatrix) i j * (1 : PauliMatrix) k l := by
  have htr : (Matrix.single j i (1 : ℂ)).trace = (1 : PauliMatrix) i j := by
    simpa only [mul_one, one_smul] using Matrix.trace_single_mul j i (1 : ℂ) (1 : PauliMatrix)
  have h := congrArg (fun M : PauliMatrix => M k l)
    (eq_pauliAffine_coefficients (Matrix.single j i 1))
  simp only [pauliCombination, Fintype.linearCombination_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliScalarCoefficient_eq_half_trace,
    pauliVectorCoefficient_eq_half_trace, Matrix.trace_mul_single, MulOpposite.op_one,
    one_smul, div_mul_eq_mul_div₀, ← Finset.sum_div, htr] at h
  linear_combination -2 * h

/-- Conjugation by `σ_z` leaves the scalar Pauli coefficient unchanged. -/
@[simp] theorem pauliScalarCoefficient_pauliZ_conjugate (M : PauliMatrix) :
    pauliScalarCoefficient (pauliZ * M * pauliZ) = pauliScalarCoefficient M := by
  simp [pauliScalarCoefficient_eq_entries, pauliZ, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
    Fin.sum_univ_two]

/-- Axis action induced by conjugation with `σ_z`: the in-plane components change sign while the
`z` component is unchanged. -/
def pauliZConjugateVector (u : PauliAxis → ℂ) : PauliAxis → ℂ
  | .x => -u .x
  | .y => -u .y
  | .z => u .z

/-- Conjugation by `σ_z` acts on Pauli coefficients by `(uₓ,uᵧ,u_z) ↦ (-uₓ,-uᵧ,u_z)`. -/
@[simp] theorem pauliVectorCoefficient_pauliZ_conjugate (M : PauliMatrix) :
    pauliVectorCoefficient (pauliZ * M * pauliZ) =
      pauliZConjugateVector (pauliVectorCoefficient M) := by
  funext axis
  cases axis <;> simp [pauliVectorCoefficient_eq_entries, pauliZConjugateVector, pauliZ,
    Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two] <;> ring

/-- Trace of four Pauli-affine matrices as one scalar expression. Pairing the first two and last
two factors keeps the result compact and exposes only dot and cross products of Pauli coefficients. -/
theorem trace_four_pauliAffine
    (a b c d : ℂ) (u v w x : PauliAxis → ℂ) :
    Matrix.trace
        ((a • (1 : PauliMatrix) + pauliCombination u) *
          (b • (1 : PauliMatrix) + pauliCombination v) *
          (c • (1 : PauliMatrix) + pauliCombination w) *
          (d • (1 : PauliMatrix) + pauliCombination x)) =
      2 *
        ((a * b + dotProduct u v) * (c * d + dotProduct w x) +
          dotProduct
            (a • v + b • u + Complex.I • pauliCross u v)
            (c • x + d • w + Complex.I • pauliCross w x)) := by
  rw [mul_assoc
    ((a • (1 : PauliMatrix) + pauliCombination u) *
      (b • (1 : PauliMatrix) + pauliCombination v))
    (c • (1 : PauliMatrix) + pauliCombination w)
    (d • (1 : PauliMatrix) + pauliCombination x)]
  rw [pauliAffine_mul_pauliAffine, pauliAffine_mul_pauliAffine,
    trace_pauliAffine_mul_pauliAffine]

/-- Transverse four-Pauli trace for two propagators diagonal along a common
unit axis `m`, a source vector `v` transverse to that axis, and an arbitrary
measured vector `u`. The result separates the direct transverse projection
from the oriented cross product, as in the SOC-free spin-pumping trace of
Chen and Zhang, Phys. Rev. Lett. 114, 126602 (2015), supplement (S10)–(S11).
The four scalar coefficients are independent; no Green-function approximation,
reality condition, or transport normalization is built into this identity. -/
theorem trace_pauliAffine_transverse
    (u m v : PauliAxis → ℂ) (r0 r1 a0 a1 : ℂ)
    (hm : dotProduct m m = 1) (hv : dotProduct m v = 0) :
    Matrix.trace
        (pauliCombination u *
          (r0 • (1 : PauliMatrix) + pauliCombination (r1 • m)) *
          pauliCombination v *
          (a0 • (1 : PauliMatrix) + pauliCombination (a1 • m))) =
      2 * ((r0 * a0 - r1 * a1) * dotProduct u v +
        Complex.I * (r1 * a0 - r0 * a1) * dotProduct u (pauliCross m v)) := by
  have htrace := trace_four_pauliAffine 0 r0 0 a0 u (r1 • m) v (a1 • m)
  simp only [zero_smul, zero_add] at htrace
  rw [htrace]
  calc
    _ = 2 * ((r0 * a0 - r1 * a1 * dotProduct m m) * dotProduct u v +
        2 * r1 * a1 * dotProduct u m * dotProduct m v +
        Complex.I * (r1 * a0 - r0 * a1) * dotProduct u (pauliCross m v)) := by
      simp [dotProduct_pauliAxis, pauliCross, cross_apply, pauliAxisComponent, smul_eq_mul]
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = _ := by rw [hm, hv]; ring

/-- The antisymmetric four-factor trace of arbitrary complex two-level
matrices is controlled only by oriented triple products of their canonical
Pauli coefficients. Symmetric terms cancel before specializing any model. -/
theorem trace_four_antisymmetric_eq_pauliCoefficients
    (A B C D : PauliMatrix) :
    Matrix.trace (A * B * C * D) - Matrix.trace (C * B * A * D) =
      4 * Complex.I *
        (pauliScalarCoefficient A *
            dotProduct (pauliVectorCoefficient B)
              (pauliCross (pauliVectorCoefficient C) (pauliVectorCoefficient D)) +
          pauliScalarCoefficient B *
            dotProduct (pauliVectorCoefficient A)
              (pauliCross (pauliVectorCoefficient C) (pauliVectorCoefficient D)) +
          pauliScalarCoefficient C *
            dotProduct
              (pauliCross (pauliVectorCoefficient A) (pauliVectorCoefficient B))
              (pauliVectorCoefficient D) +
          pauliScalarCoefficient D *
            dotProduct
              (pauliCross (pauliVectorCoefficient A) (pauliVectorCoefficient B))
              (pauliVectorCoefficient C)) := by
  conv_lhs =>
    congr
    · rw [eq_pauliAffine_coefficients A, eq_pauliAffine_coefficients B,
        eq_pauliAffine_coefficients C, eq_pauliAffine_coefficients D]
    · rw [eq_pauliAffine_coefficients C, eq_pauliAffine_coefficients B,
        eq_pauliAffine_coefficients A, eq_pauliAffine_coefficients D]
  rw [trace_four_pauliAffine, trace_four_pauliAffine]
  simp [dotProduct_pauliAxis, pauliCross, cross_apply, pauliAxisComponent, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Antisymmetrized Pauli traces with xz-plane middle/final vectors and
transversely related current vectors factor into three bilinear minors.
The relation `w.x = -u.y` is explicit; no Hermiticity is needed. -/
theorem trace_four_antisymmetric_eq_xz_plane_transverse_minors
    (A B C D : PauliMatrix)
    (hB : pauliVectorCoefficient B .y = 0)
    (hD : pauliVectorCoefficient D .y = 0)
    (htrans : pauliVectorCoefficient C .x = -pauliVectorCoefficient A .y) :
    let a := pauliScalarCoefficient A
    let b := pauliScalarCoefficient B
    let c := pauliScalarCoefficient C
    let d := pauliScalarCoefficient D
    let u := pauliVectorCoefficient A
    let v := pauliVectorCoefficient B
    let w := pauliVectorCoefficient C
    let x := pauliVectorCoefficient D
    Matrix.trace (A * B * C * D) - Matrix.trace (C * B * A * D) =
      4 * Complex.I *
        ((a * w .y - c * u .y) * (v .x * x .z - v .z * x .x) +
          (b * x .z - d * v .z) * (w .y * u .x + (u .y) ^ 2) +
          (d * v .x - b * x .x) * (w .y * u .z - u .y * w .z)) := by
  dsimp only
  rw [trace_four_antisymmetric_eq_pauliCoefficients]
  simp [dotProduct_pauliAxis, pauliCross, cross_apply, pauliAxisComponent,
    hB, hD, htrans]
  ring

/-- Parity-antisymmetric trace for a symmetric middle matrix and the transverse
relation between the two current coefficients. All coefficients are extracted
from the supplied matrices; no Hermiticity or model-specific hypotheses enter. -/
theorem trace_parity_antisymmetric_xz_eq_transverse_minors
    (A B C : PauliMatrix) (hsym : B 0 1 = B 1 0)
    (htrans : pauliVectorCoefficient C .x = -pauliVectorCoefficient A .y) :
    let a := pauliScalarCoefficient A
    let b := pauliScalarCoefficient B
    let c := pauliScalarCoefficient C
    let gx := pauliVectorCoefficient B .x
    let gz := pauliVectorCoefficient B .z
    let u := pauliVectorCoefficient A
    let w := pauliVectorCoefficient C
    Matrix.trace
        (A * (pauliZ * B * pauliZ) * B * (-(pauliZ * C * pauliZ))) -
      Matrix.trace
        (C * (pauliZ * B * pauliZ) * B * (-(pauliZ * A * pauliZ))) =
      8 * Complex.I * gz *
        (gx * (a * w .y - c * u .y) -
          b * ((u .y) ^ 2 + u .x * w .y)) := by
  dsimp only
  let M := pauliZ * B * pauliZ * B * pauliZ
  calc
    _ = -(Matrix.trace (A * M * C * pauliZ) - Matrix.trace (C * M * A * pauliZ)) := by
      simp only [M, mul_neg, Matrix.trace_neg, mul_assoc]
      ring
    _ = _ := by
      rw [trace_four_antisymmetric_eq_pauliCoefficients]
      simp only [dotProduct_pauliAxis, pauliCross, cross_apply, pauliAxisComponent]
      rw [htrans]
      simp [M, pauliZ, pauliScalarCoefficient_eq_entries, pauliVectorCoefficient_eq_entries,
        Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, hsym]
      ring_nf

/-- Trace between opposite signed Pauli half-sums and arbitrary affine insertions.
The bilinear Bloch-vector norm need not equal one. In the normalized case the
scalar insertions drop out, leaving only the transverse pairing and oriented triple product. -/
theorem trace_oppositePauliProjectors
    (u v w : PauliAxis → ℂ) (c d : ℂ) :
    Matrix.trace
        (((1 / 2 : ℂ) • ((1 : PauliMatrix) - pauliCombination u)) *
          (c • (1 : PauliMatrix) + pauliCombination v) *
          ((1 / 2 : ℂ) • ((1 : PauliMatrix) + pauliCombination u)) *
          (d • (1 : PauliMatrix) + pauliCombination w)) =
      (1 - dotProduct u u) / 2 * c * d +
        (1 + dotProduct u u) / 2 * dotProduct v w -
        dotProduct u v * dotProduct u w -
        Complex.I * dotProduct u (pauliCross v w) := by
  have hminus : (1 : PauliMatrix) - pauliCombination u =
      (1 : ℂ) • (1 : PauliMatrix) + pauliCombination ((-1 : ℂ) • u) := by
    rw [map_smul, neg_one_smul, one_smul, sub_eq_add_neg]
  have hplus : (1 : PauliMatrix) + pauliCombination u =
      (1 : ℂ) • (1 : PauliMatrix) + pauliCombination u := by
    simp
  rw [hminus, hplus]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [trace_four_pauliAffine]
  simp [dotProduct_pauliAxis, pauliCross, cross_apply, pauliAxisComponent, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The square of a Pauli synthesis is its bilinear coefficient square times the identity. -/
theorem pauliCombination_mul_self (u : PauliAxis → ℂ) :
    pauliCombination u * pauliCombination u =
      dotProduct u u • (1 : PauliMatrix) := by
  apply smul_right_injective PauliMatrix (show (2 : ℂ) ≠ 0 by norm_num)
  simpa only [two_smul, two_mul, add_smul] using pauliCombination_anticommutator u u

/-- The determinant of a complex Pauli shift is its bilinear quadratic denominator. -/
theorem pauliShiftMatrix_det (a x y z : ℂ) :
    (a • (1 : PauliMatrix) - (x • pauliX + y • pauliY + z • pauliZ)).det =
      a ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 := by
  simp [Matrix.det_fin_two, pauliX, pauliY, pauliZ, smul_eq_mul]
  linear_combination y ^ 2 * Complex.I_sq

/-- A coordinate Pauli shift `a I - (x σₓ + y σᵧ + z σ_z)` has the inverse-scaled companion as a
right inverse whenever its quadratic denominator is nonzero. -/
theorem pauliShiftMatrix_mul_closedInverse
    (a x y z : ℂ) (hden : a ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 ≠ 0) :
    (a • (1 : PauliMatrix) - (x • pauliX + y • pauliY + z • pauliZ)) *
      ((a ^ 2 - x ^ 2 - y ^ 2 - z ^ 2)⁻¹ •
        (a • (1 : PauliMatrix) + (x • pauliX + y • pauliY + z • pauliZ))) = 1 := by
  let A : PauliMatrix := a • (1 : PauliMatrix) - (x • pauliX + y • pauliY + z • pauliZ)
  have hadj : A.adjugate = a • (1 : PauliMatrix) + (x • pauliX + y • pauliY + z • pauliZ) := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, pauliX, pauliY, pauliZ, smul_eq_mul, sub_eq_add_neg]
  have hdet : A.det = a ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 := pauliShiftMatrix_det a x y z
  change A * ((a ^ 2 - x ^ 2 - y ^ 2 - z ^ 2)⁻¹ • _) = 1
  rw [← hadj, mul_smul_comm, Matrix.mul_adjugate, hdet, smul_smul]
  simp [hden]


end InternalSpace
