import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.LinearCombination
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import LeanCondensedMatter.Math.OperatorTheory.DiagonalExpectation
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Complex.BigOperators

set_option linter.style.header false

/-!
# Pointwise Berry geometry and differentiated eigenpair identities

This module provides the finite-dimensional, pointwise spectral data needed by Berry-geometry
consumers without choosing a global gauge of eigenvectors over parameter space.

At one parameter point we store an orthonormal eigenbasis of a self-adjoint Hamiltonian together
with directional derivatives of the Hamiltonian, eigenvectors, and eigenvalues indexed by a type
`κ` of parameter directions. The differentiated eigenpair and orthonormality identities are
explicit fields. A differentiable eigenbasis family is not required for the pointwise algebra;
`ofSimpleSpectrum` constructs compatible derivative data for a simple spectrum.

The convention in direction `μ` is

```text
A_mn^μ = i ⟪φ_m, ∂_μ φ_n⟫,
F_mn^μ = ⟪φ_m, (∂_μ H) φ_n⟫.
```

The full band-index Berry-connection matrix is Hermitian for each direction; only its diagonal
entries are asserted to be real. The off-diagonal derivative formula follows from first-order
nondegenerate perturbation theory, not an adiabatic evolution theorem. The zero diagonal
choice in `ofSimpleSpectrum` is only a pointwise gauge convention, not a simultaneous
parallel-transport gauge on a neighborhood with nonzero curvature. The projector trace formula and its rank-one identification are also pointwise identities.
This module does not define Berry phase along paths, global topology, transport response, or disorder.
-/

namespace BerryGeometry

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*}

/-- Pointwise data for differentiating a finite orthonormal eigenbasis in indexed parameter
directions.

All directions share the same Hamiltonian, eigenbasis, and spectrum. The differentiated eigenpair
and orthonormality identities imply Hermiticity of the force matrix; no independent assumption on
Hamiltonian derivatives is stored. -/
structure PointwiseEigenbasisData (κ ι H : Type*) [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Hamiltonian at the chosen parameter point. -/
  hamiltonian : H →L[ℂ] H
  /-- Self-adjointness of the Hamiltonian. -/
  hamiltonian_selfAdjoint : IsSelfAdjoint hamiltonian
  /-- Complete finite orthonormal eigenbasis. -/
  eigenbasis : OrthonormalBasis ι ℂ H
  /-- Real eigenenergy of each band. -/
  energy : ι → ℝ
  /-- Eigenpair equation at the chosen parameter point. -/
  hamiltonian_eigenvector :
    ∀ n, hamiltonian (eigenbasis n) = ((energy n : ℝ) : ℂ) • eigenbasis n
  /-- Directional derivatives of the Hamiltonian. -/
  hamiltonianDerivative : κ → H →L[ℂ] H
  /-- Directional derivatives of the eigenvectors in the chosen local gauge. -/
  eigenvectorDerivative : κ → ι → H
  /-- Directional derivatives of the real eigenenergies. -/
  energyDerivative : κ → ι → ℝ
  /-- Differentiated eigenpair equation in every parameter direction. -/
  differentiatedEigenpair :
    ∀ μ n,
      hamiltonianDerivative μ (eigenbasis n) + hamiltonian (eigenvectorDerivative μ n) =
        ((energyDerivative μ n : ℝ) : ℂ) • eigenbasis n +
          ((energy n : ℝ) : ℂ) • eigenvectorDerivative μ n
  /-- Differentiated orthonormality relation in every parameter direction. -/
  differentiatedOrthonormality :
    ∀ μ m n,
      inner ℂ (eigenvectorDerivative μ m) (eigenbasis n) +
        inner ℂ (eigenbasis m) (eigenvectorDerivative μ n) = 0

namespace PointwiseEigenbasisData

/-- Parallel-transport-gauge eigenvector derivative determined by a simple spectrum and a
Hamiltonian derivative. The diagonal basis component is fixed to zero; every off-diagonal
component is the first-order nondegenerate perturbation quotient. -/
private noncomputable def simpleSpectrumEigenvectorDerivative [DecidableEq ι]
    (eigenbasis : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (energy_injective : Function.Injective energy)
    (hamiltonianDerivative : κ → H →L[ℂ] H) (μ : κ) (n : ι) : H :=
  have _hgap (m : ι) (h : m ≠ n) : energy n ≠ energy m := energy_injective.ne h.symm
  ∑ m : ι,
    (if m = n then 0 else
      inner ℂ (eigenbasis m) (hamiltonianDerivative μ (eigenbasis n)) /
        (((energy n - energy m : ℝ) : ℂ))) • eigenbasis m

omit [CompleteSpace H] in
private theorem inner_simpleSpectrumEigenvectorDerivative [DecidableEq ι]
    (eigenbasis : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (energy_injective : Function.Injective energy)
    (hamiltonianDerivative : κ → H →L[ℂ] H) (μ : κ) (n k : ι) :
    have _hgap (m : ι) (h : m ≠ n) : energy n ≠ energy m := energy_injective.ne h.symm
    inner ℂ (eigenbasis k)
        (simpleSpectrumEigenvectorDerivative eigenbasis energy energy_injective hamiltonianDerivative μ n) =
      if k = n then 0 else
        inner ℂ (eigenbasis k) (hamiltonianDerivative μ (eigenbasis n)) /
          (((energy n - energy k : ℝ) : ℂ)) := by
  intro hgap
  rw [simpleSpectrumEigenvectorDerivative]
  exact eigenbasis.orthonormal.inner_right_fintype
    (fun m : ι =>
      if m = n then 0 else
        inner ℂ (eigenbasis m) (hamiltonianDerivative μ (eigenbasis n)) /
          (((energy n - energy m : ℝ) : ℂ))) k

/-- Construct pointwise differentiated eigenbasis data from a simple finite spectrum.

The simple-spectrum hypothesis is expressed by injectivity of the band-energy map.
Energy derivatives are the lossless diagonal expectations of the self-adjoint Hamiltonian
derivatives. Eigenvector derivatives are constructed algebraically in the parallel-transport gauge
`⟪φ_n, ∂_μ φ_n⟫ = 0`, so a concrete model need not differentiate an explicit eigenvector gauge. -/
noncomputable def ofSimpleSpectrum
    (hamiltonian : H →L[ℂ] H)
    (hamiltonian_selfAdjoint : IsSelfAdjoint hamiltonian)
    (eigenbasis : OrthonormalBasis ι ℂ H)
    (energy : ι → ℝ)
    (hamiltonian_eigenvector :
      ∀ n, hamiltonian (eigenbasis n) = ((energy n : ℝ) : ℂ) • eigenbasis n)
    (hamiltonianDerivative : κ → H →L[ℂ] H)
    (hamiltonianDerivative_selfAdjoint :
      ∀ μ, IsSelfAdjoint (hamiltonianDerivative μ))
    (energy_injective : Function.Injective energy) :
    PointwiseEigenbasisData κ ι H := by
  classical
  let eigenvectorDerivative : κ → ι → H :=
    simpleSpectrumEigenvectorDerivative eigenbasis energy energy_injective hamiltonianDerivative
  let energyDerivative : κ → ι → ℝ := fun μ n =>
    ContinuousLinearMap.diagonalExpectationValue
      (hamiltonianDerivative μ) (hamiltonianDerivative_selfAdjoint μ) (eigenbasis n)
  refine
    { hamiltonian := hamiltonian
      hamiltonian_selfAdjoint := hamiltonian_selfAdjoint
      eigenbasis := eigenbasis
      energy := energy
      hamiltonian_eigenvector := hamiltonian_eigenvector
      hamiltonianDerivative := hamiltonianDerivative
      eigenvectorDerivative := eigenvectorDerivative
      energyDerivative := energyDerivative
      differentiatedEigenpair := ?_
      differentiatedOrthonormality := ?_ }
  · intro μ n
    apply eigenbasis.repr.injective
    ext k
    rw [eigenbasis.repr_apply_apply, eigenbasis.repr_apply_apply]
    simp only [inner_add_right, inner_smul_right]
    rw [← hamiltonian_selfAdjoint.isSymmetric.apply_clm (eigenbasis k),
      hamiltonian_eigenvector, inner_smul_left, Complex.conj_ofReal]
    change
      inner ℂ (eigenbasis k) (hamiltonianDerivative μ (eigenbasis n)) +
          ((energy k : ℝ) : ℂ) *
            inner ℂ (eigenbasis k) (eigenvectorDerivative μ n) =
        ((energyDerivative μ n : ℝ) : ℂ) *
            inner ℂ (eigenbasis k) (eigenbasis n) +
          ((energy n : ℝ) : ℂ) *
            inner ℂ (eigenbasis k) (eigenvectorDerivative μ n)
    simp only [eigenvectorDerivative, inner_simpleSpectrumEigenvectorDerivative]
    by_cases hkn : k = n
    · subst k
      simp [energyDerivative,
        ContinuousLinearMap.coe_diagonalExpectationValue_right]
    · have henergy : energy k ≠ energy n := fun h => hkn (energy_injective h)
      have hgap : ((energy n : ℂ) - (energy k : ℂ)) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr henergy.symm
      simp only [ite_eq_right hkn, eigenbasis.inner_eq_zero hkn]
      push_cast
      field_simp [hgap]
      ring
  · intro μ m n
    change
      inner ℂ (eigenvectorDerivative μ m) (eigenbasis n) +
        inner ℂ (eigenbasis m) (eigenvectorDerivative μ n) = 0
    rw [show inner ℂ (eigenvectorDerivative μ m) (eigenbasis n) =
      (starRingEnd ℂ) (inner ℂ (eigenbasis n) (eigenvectorDerivative μ m)) by
        simp [inner_conj_symm]]
    simp only [eigenvectorDerivative, inner_simpleSpectrumEigenvectorDerivative]
    by_cases hmn : m = n
    · subst m
      simp
    · rw [ite_eq_right (fun h => hmn h.symm), ite_eq_right hmn, map_div₀, inner_conj_symm,
        (hamiltonianDerivative_selfAdjoint μ).isSymmetric.apply_clm, Complex.conj_ofReal,
        ← neg_sub (energy n), Complex.ofReal_neg, div_neg_eq_neg_div, neg_add_cancel]

variable (data : PointwiseEigenbasisData κ ι H)

/-- Berry-connection matrix element in parameter direction `μ`,
`A_mn^μ = i ⟪φ_m, ∂_μ φ_n⟫`. -/
noncomputable def berryConnection (μ : κ) (m n : ι) : ℂ :=
  Complex.I * inner ℂ (data.eigenbasis m) (data.eigenvectorDerivative μ n)

/-- Matrix element of the Hamiltonian derivative in parameter direction `μ`,
`F_mn^μ = ⟪φ_m, (∂_μ H) φ_n⟫`. -/
noncomputable def hamiltonianDerivativeMatrixElement (μ : κ) (m n : ι) : ℂ :=
  inner ℂ (data.eigenbasis m) (data.hamiltonianDerivative μ (data.eigenbasis n))

/-- Moving a self-adjoint Hamiltonian from the right slot of the inner product to the left and
using the eigenpair equation multiplies by the corresponding real eigenenergy. -/
theorem inner_hamiltonian_right (m : ι) (x : H) :
    inner ℂ (data.eigenbasis m) (data.hamiltonian x) =
      ((data.energy m : ℝ) : ℂ) * inner ℂ (data.eigenbasis m) x := by
  rw [← data.hamiltonian_selfAdjoint.isSymmetric.apply_clm, data.hamiltonian_eigenvector,
    inner_smul_left, Complex.conj_ofReal]

/-- The Berry-connection matrix is Hermitian in band indices for every parameter direction:
`(A_mn^μ)⁎ = A_nm^μ`. In particular, off-diagonal entries are not asserted to be real. -/
theorem star_berryConnection (μ : κ) (m n : ι) :
    (starRingEnd ℂ) (data.berryConnection μ m n) = data.berryConnection μ n m := by
  calc
    (starRingEnd ℂ) (data.berryConnection μ m n) =
        -Complex.I * inner ℂ (data.eigenvectorDerivative μ n) (data.eigenbasis m) := by
      simp [berryConnection, inner_conj_symm]
    _ = Complex.I * inner ℂ (data.eigenbasis n) (data.eigenvectorDerivative μ m) := by
      have horth := data.differentiatedOrthonormality μ n m
      linear_combination (-Complex.I) * horth
    _ = data.berryConnection μ n m := rfl

/-- A diagonal Berry connection is real, expressed as vanishing imaginary part. -/
theorem berryConnection_diagonal_im_eq_zero (μ : κ) (n : ι) :
    (data.berryConnection μ n n).im = 0 := by
  have h := congrArg Complex.im (data.star_berryConnection μ n n)
  simp at h
  linarith

/-- Hellmann--Feynman theorem in parameter direction `μ`:
`∂_μ E_n = ⟪φ_n, (∂_μ H) φ_n⟫`. -/
theorem hellmannFeynman (μ : κ) (n : ι) :
    ((data.energyDerivative μ n : ℝ) : ℂ) =
      data.hamiltonianDerivativeMatrixElement μ n n := by
  have h := congrArg (fun x : H => inner ℂ (data.eigenbasis n) x)
    (data.differentiatedEigenpair μ n)
  simp only [inner_add_right, inner_smul_right] at h
  rw [data.inner_hamiltonian_right n, data.eigenbasis.inner_eq_one] at h
  simp only [mul_one] at h
  unfold hamiltonianDerivativeMatrixElement
  linear_combination -h

/-- Project the differentiated eigenpair before dividing by a gap. This identity
also holds for distinct labels in a degenerate eigenspace, provided the given
derivatives satisfy the pointwise equations. -/
private theorem hamiltonianDerivativeMatrixElement_eq_mul_gap (μ : κ) {m n : ι} (hmn : m ≠ n) :
    data.hamiltonianDerivativeMatrixElement μ m n =
      inner ℂ (data.eigenbasis m) (data.eigenvectorDerivative μ n) *
        ((data.energy n - data.energy m : ℝ) : ℂ) := by
  have h := congrArg (fun x : H => inner ℂ (data.eigenbasis m) x)
    (data.differentiatedEigenpair μ n)
  simp only [inner_add_right, inner_smul_right] at h
  rw [data.inner_hamiltonian_right m, data.eigenbasis.inner_eq_zero hmn] at h
  simp only [mul_zero, zero_add] at h
  unfold hamiltonianDerivativeMatrixElement
  push_cast
  linear_combination h

/-- First-order nondegenerate perturbation formula for the off-diagonal eigenvector derivative in parameter direction `μ`.

The nondegeneracy needed for division by the level spacing is an explicit theorem hypothesis rather
than a global restriction on `PointwiseEigenbasisData`. -/
theorem inner_eigenvectorDerivative_eq_div (μ : κ) {m n : ι}
    (henergy : data.energy m ≠ data.energy n) :
    inner ℂ (data.eigenbasis m) (data.eigenvectorDerivative μ n) =
      data.hamiltonianDerivativeMatrixElement μ m n /
        (((data.energy n - data.energy m : ℝ) : ℂ)) := by
  have hgap : ((data.energy n - data.energy m : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr henergy.symm
  have hmn : m ≠ n := fun h => henergy (congrArg data.energy h)
  exact (eq_div_iff hgap).mpr (data.hamiltonianDerivativeMatrixElement_eq_mul_gap μ hmn).symm

/-- Off-diagonal Berry connection from the differentiated eigenpair equation. -/
theorem berryConnection_offDiagonal_eq (μ : κ) {m n : ι}
    (henergy : data.energy m ≠ data.energy n) :
    data.berryConnection μ m n =
      Complex.I * data.hamiltonianDerivativeMatrixElement μ m n /
        (((data.energy n - data.energy m : ℝ) : ℂ)) := by
  have _hne := henergy.symm
  rw [berryConnection, data.inner_eigenvectorDerivative_eq_div μ henergy]
  ring

end PointwiseEigenbasisData

/-- Ordered Berry curvature contribution for intermediate projector P, selected projector Q,
and Hamiltonian derivatives X and Y. The signed energy gap must be nonzero. -/
noncomputable def interbandBerryWeight {A : Type*} [Mul A] (tr : A → ℂ)
    (P X Q Y : A) (gap : ℝ) (_hgap : gap ≠ 0) : ℝ :=
  2 * (Algebra.projectorBlockTrace tr P X Q Y).im / gap ^ 2

/-- The real part of an interband numerator does not contribute to Berry
curvature; the signed gap reduces using `s² = 1`. -/
theorem signedInterbandBerryWeight_eq
    (r s E t : ℝ) (hs : s ^ 2 = 1) (hE : E ≠ 0) :
    2 * ((r : ℂ) - ((s * t / E : ℝ) : ℂ) * Complex.I).im / (2 * s * E) ^ 2 =
      -(s * t) / (2 * E ^ 3) := by
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_sub]
  rw [mul_pow, mul_pow, hs]
  field_simp [hE]

/-- Pointwise two-level Berry weight for real Pauli coefficients. The scalar
derivative terms drop out. The spectral specialization has `E = |h|` and `s = ±1`. -/
theorem pauliInterbandBerryWeight_eq
    (h v w : InternalSpace.PauliAxis → ℝ) (s E c d : ℝ)
    (hs : s ^ 2 = 1) (hE : E ≠ 0) :
    let u := InternalSpace.pauliCombination (fun a => ((s / E * h a : ℝ) : ℂ))
    let V := (c : ℂ) • (1 : InternalSpace.PauliMatrix) +
      InternalSpace.pauliCombination (fun a => (v a : ℂ))
    let W := (d : ℂ) • (1 : InternalSpace.PauliMatrix) +
      InternalSpace.pauliCombination (fun a => (w a : ℂ))
    2 * (Matrix.trace
        (((1 / 2 : ℂ) • ((1 : InternalSpace.PauliMatrix) - u)) * V *
          ((1 / 2 : ℂ) • ((1 : InternalSpace.PauliMatrix) + u)) * W)).im /
      (2 * s * E) ^ 2 =
      -(s * (h .x * (v .y * w .z - v .z * w .y) +
        h .y * (v .z * w .x - v .x * w .z) +
        h .z * (v .x * w .y - v .y * w .x))) / (2 * E ^ 3) := by
  dsimp only
  rw [InternalSpace.trace_oppositePauliProjectors,
    ← signedInterbandBerryWeight_eq 0 s E _ hs hE]
  simp [InternalSpace.dotProduct_pauliAxis, InternalSpace.pauliCross, cross_apply,
    InternalSpace.pauliAxisComponent, Complex.mul_im, Complex.mul_re,
    Complex.div_im, Complex.normSq]
  ring

end
end BerryGeometry

/-!
## Pointwise Berry curvature and force-matrix representation

This module uses the direction-indexed pointwise spectral data defined above. Berry
connection, Hellmann--Feynman, and first-order eigenvector perturbation identities are already stated directionwise on the
same `PointwiseEigenbasisData`, so curvature proofs specialize them directly without constructing a
second one-direction record.

For the standard Berry-curvature and force-matrix framework used here, see Xiao, Chang, and Niu,
*Rev. Mod. Phys.* **82**, 1959–2007 (2010),
[doi:10.1103/RevModPhys.82.1959](https://doi.org/10.1103/RevModPhys.82.1959). The sign is fixed by
the displayed convention, and no global-gauge or topology claim is imported.

The pointwise Berry curvature convention is

```text
Ω_n^{μν} = -2 Im ⟪∂_μ φ_n, ∂_ν φ_n⟫.
```

For a nondegenerate band, completeness and the first-order perturbation formula give
the finite-band force-matrix representation (Xiao, Chang and Niu, §I.B.2, Eq. (1.13)).
In the pointwise model the Hermiticity needed to reverse band indices already follows
from the differentiated eigenpair and orthonormality identities.
-/

namespace BerryGeometry

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*}

namespace PointwiseEigenbasisData

variable (data : PointwiseEigenbasisData κ ι H)

/-- The force matrix is Hermitian: diagonal entries are real energy derivatives,
while off the diagonal the gap and eigenvector overlap both change sign under
conjugate transposition. No gap or separate derivative symmetry is needed. -/
theorem star_hamiltonianDerivativeMatrixElement (μ : κ) (m n : ι) :
    (starRingEnd ℂ) (data.hamiltonianDerivativeMatrixElement μ m n) =
      data.hamiltonianDerivativeMatrixElement μ n m := by
  by_cases hmn : m = n
  · subst m
    rw [← data.hellmannFeynman, Complex.conj_ofReal]
  rw [data.hamiltonianDerivativeMatrixElement_eq_mul_gap μ hmn,
    data.hamiltonianDerivativeMatrixElement_eq_mul_gap μ (fun h => hmn h.symm),
    map_mul, inner_conj_symm, Complex.conj_ofReal,
    eq_neg_of_add_eq_zero_left (data.differentiatedOrthonormality μ n m),
    ← neg_sub (data.energy m), Complex.ofReal_neg, neg_mul_neg]

/-- Pointwise Berry curvature from two eigenvector derivatives. -/
noncomputable def berryCurvature (μ ν : κ) (n : ι) : ℝ :=
  -2 * (inner ℂ (data.eigenvectorDerivative μ n) (data.eigenvectorDerivative ν n)).im

/-- Berry curvature is antisymmetric in its two parameter directions. -/
theorem berryCurvature_swap (μ ν : κ) (n : ι) :
    data.berryCurvature ν μ n = -data.berryCurvature μ ν n := by
  unfold berryCurvature
  have him := inner_im_symm (𝕜 := ℂ)
    (data.eigenvectorDerivative ν n) (data.eigenvectorDerivative μ n)
  change (inner ℂ (data.eigenvectorDerivative ν n) (data.eigenvectorDerivative μ n)).im =
    -(inner ℂ (data.eigenvectorDerivative μ n) (data.eigenvectorDerivative ν n)).im at him
  rw [him]
  ring

/-- Exchanging the two bands conjugates the completeness term, so its imaginary
part changes sign. This uses differentiated orthonormality, not energy denominators. -/
private theorem curvatureInnerTerm_swap (μ ν : κ) (n m : ι) :
    (inner ℂ (data.eigenvectorDerivative μ n) (data.eigenbasis m) *
      inner ℂ (data.eigenbasis m) (data.eigenvectorDerivative ν n)).im =
    -(inner ℂ (data.eigenvectorDerivative μ m) (data.eigenbasis n) *
      inner ℂ (data.eigenbasis n) (data.eigenvectorDerivative ν m)).im := by
  rw [← Complex.conj_im, map_mul, inner_conj_symm, inner_conj_symm,
    eq_neg_of_add_eq_zero_left (data.differentiatedOrthonormality μ n m),
    eq_neg_of_add_eq_zero_right (data.differentiatedOrthonormality ν m n), neg_mul_neg]

/-- Local Berry-curvature sum rule (Xiao, Chang and Niu, arXiv:0907.2021, Eq. (1.14)).
The sum is over the complete frame, not just occupied bands. No gap is needed
once compatible pointwise derivative data are given. -/
theorem sum_berryCurvature_eq_zero (μ ν : κ) :
    ∑ n : ι, data.berryCurvature μ ν n = 0 := by
  have expand (n : ι) := data.eigenbasis.sum_inner_mul_inner
    (data.eigenvectorDerivative μ n) (data.eigenvectorDerivative ν n)
  simp_rw [berryCurvature, ← expand, Complex.im_sum]
  rw [← Finset.mul_sum, Combinatorics.sum_antisymmetric_eq_zero _
    (data.curvatureInnerTerm_swap μ ν)
    (fun n => eq_zero_of_neg_eq (data.curvatureInnerTerm_swap μ ν n n).symm), mul_zero]

/-- Force/Hamiltonian-derivative matrix-element representation of Berry curvature for a
nondegenerate band.

This is the finite-dimensional pointwise formula needed by the clean anomalous-Hall consumer.
In Berry (1984), doi:10.1098/rspa.1984.0023, Eqs. (8)–(10), the phase is the negative flux
of the field in Eq. (10). Reversing the band indices conjugates the numerator, so the
oriented curvature component here has a positive prefactor. -/
theorem berryCurvature_eq_sum_hamiltonianDerivativeMatrixElements [DecidableEq ι]
    (μ ν : κ) (n : ι)
    (hnondegenerate : ∀ m, m ≠ n → data.energy m ≠ data.energy n) :
    data.berryCurvature μ ν n =
      ∑ m : ι, if m = n then 0 else
        2 * (data.hamiltonianDerivativeMatrixElement μ m n *
          data.hamiltonianDerivativeMatrixElement ν n m).im /
          (data.energy n - data.energy m) ^ 2 := by
  have hsum := data.eigenbasis.sum_inner_mul_inner
    (data.eigenvectorDerivative μ n) (data.eigenvectorDerivative ν n)
  unfold berryCurvature
  rw [← hsum, Complex.im_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hmn : m = n
  · subst m
    rw [ite_eq_left rfl]
    linarith [data.curvatureInnerTerm_swap μ ν n n]
  · rw [ite_eq_right hmn]
    rw [neg_mul, ← mul_neg, ← Complex.conj_im, map_mul, inner_conj_symm,
      data.inner_eigenvectorDerivative_eq_div μ (hnondegenerate m hmn),
      data.inner_eigenvectorDerivative_eq_div ν (hnondegenerate m hmn),
      map_div₀, Complex.conj_ofReal, data.star_hamiltonianDerivativeMatrixElement ν,
      div_mul_div_comm, ← Complex.ofReal_mul, Complex.div_ofReal_im, ← pow_two,
      ← mul_div_assoc]

end PointwiseEigenbasisData

section Projector

variable [FiniteDimensional ℂ H]

/-- The scalar trace of the projector curvature in the convention
`A = i ⟨φ,dφ⟩`: `i Tr(P [X,Y])`. The arguments X and Y represent the
directional derivatives of P; no periodicity, Hamiltonian or global frame
is needed for the pointwise expression. See Mitscherling, Avdoshkin and Moore,
Phys. Rev. B 112, 085104 (2025), doi:10.1103/qscv-qxqt. -/
noncomputable def projectorCurvatureComplex (P X Y : H →L[ℂ] H) : ℂ :=
  Complex.I * ContinuousLinearMap.finiteDimensionalOperatorTrace (P * (X * Y - Y * X))

omit [CompleteSpace H] in
/-- The projector curvature expression is antisymmetric in the derivative arguments. -/
theorem projectorCurvatureComplex_swap (P X Y : H →L[ℂ] H) :
    projectorCurvatureComplex P Y X = -projectorCurvatureComplex P X Y := by
  rw [projectorCurvatureComplex, projectorCurvatureComplex, ← neg_sub, mul_neg, map_neg, mul_neg]

omit [CompleteSpace H] in
/-- The complement reverses the traced curvature: both derivative signs cancel
and the trace of the unweighted commutator vanishes. -/
theorem projectorCurvatureComplex_one_sub (P X Y : H →L[ℂ] H) :
    projectorCurvatureComplex (1 - P) (-X) (-Y) = -projectorCurvatureComplex P X Y := by
  simp only [projectorCurvatureComplex, neg_mul_neg, sub_mul, one_mul, map_sub]
  rw [ContinuousLinearMap.finiteDimensionalOperatorTrace_mul_comm X Y, sub_self, zero_sub, mul_neg]

/-- The trace expression is real for self-adjoint arguments. Idempotence is not
required for this algebraic identity. -/
theorem projectorCurvatureComplex_isSelfAdjoint (P X Y : H →L[ℂ] H)
    (hP : IsSelfAdjoint P) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    IsSelfAdjoint (projectorCurvatureComplex P X Y) := by
  unfold IsSelfAdjoint projectorCurvatureComplex
  rw [star_mul, ← ContinuousLinearMap.finiteDimensionalOperatorTrace_star, star_mul, hP,
    star_sub, star_mul, star_mul, hX, hY, ← neg_sub, neg_mul, map_neg,
    ContinuousLinearMap.finiteDimensionalOperatorTrace_mul_comm _ P]
  simp [mul_comm]

/-- The projector expression on a rank-one orthogonal projector and its differentiated
vectors agrees with the eigenvector curvature, without choosing a global gauge. -/
theorem rankOneProjectorCurvature_eq
    (φ du dv : H)
    (hnorm : ‖φ‖ = 1)
    (hu : inner ℂ du φ + inner ℂ φ du = 0)
    (hv : inner ℂ dv φ + inner ℂ φ dv = 0) :
    projectorCurvatureComplex (InnerProductSpace.rankOne ℂ φ φ)
      (InnerProductSpace.rankOne ℂ du φ + InnerProductSpace.rankOne ℂ φ du)
      (InnerProductSpace.rankOne ℂ dv φ + InnerProductSpace.rankOne ℂ φ dv) =
      ((-2 * (inner ℂ du dv).im : ℝ) : ℂ) := by
  unfold projectorCurvatureComplex
  have hinner : inner ℂ φ φ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  have hu' : inner ℂ φ du = -inner ℂ du φ := by
    linear_combination hu
  have hv' : inner ℂ φ dv = -inner ℂ dv φ := by
    linear_combination hv
  let U :=
    InnerProductSpace.rankOne ℂ du φ + InnerProductSpace.rankOne ℂ φ du
  let V :=
    InnerProductSpace.rankOne ℂ dv φ + InnerProductSpace.rankOne ℂ φ dv
  have htrace (T : H →L[ℂ] H) :
      ContinuousLinearMap.finiteDimensionalOperatorTrace
          (InnerProductSpace.rankOne ℂ φ φ * T) =
        inner ℂ φ (T φ) := by
    simp only [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp,
      ContinuousLinearMap.finiteDimensionalOperatorTrace_apply,
      InnerProductSpace.trace_rankOne, ContinuousLinearMap.adjoint_inner_left]
  have hcommApply :
      (U * V - V * U) φ =
        (inner ℂ du dv - inner ℂ dv du) • φ := by
    dsimp [U, V]
    simp [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_apply,
      hnorm, hu', hv']
    module
  change Complex.I * ContinuousLinearMap.finiteDimensionalOperatorTrace
      (InnerProductSpace.rankOne ℂ φ φ * (U * V - V * U)) =
    ((-2 * (inner ℂ du dv).im : ℝ) : ℂ)
  rw [htrace, hcommApply, inner_smul_right, hinner, mul_one]
  rw [← inner_conj_symm (𝕜 := ℂ) dv du, Complex.sub_conj, mul_left_comm,
    Complex.I_mul_I, mul_neg_one, neg_mul, Complex.ofReal_neg]


open ContinuousLinearMap

/-- Antisymmetric matrix-element sum across a spectral partition.
Only pairs on opposite sides need distinct energies. -/
noncomputable def interbandSum (b : OrthonormalBasis ι ℂ H) (E : ι → ℝ)
    (occ : ι → Prop) [DecidablePred occ]
    (gap : ∀ {i j}, occ i → ¬ occ j → (E i : ℂ) - (E j : ℂ) ≠ 0)
    (X Y : H →L[ℂ] H) : ℂ :=
  ∑ i, if hi : occ i then
    ∑ j, if hj : occ j then 0 else
      have _hgap := gap hi hj
      (inner ℂ (b i) (X (b j)) *
        inner ℂ (b j) (Y (b i)) -
      inner ℂ (b i) (Y (b j)) *
        inner ℂ (b j) (X (b i))) /
        ((E i : ℂ) - (E j : ℂ)) ^ 2
    else 0

omit [FiniteDimensional ℂ H] in
private theorem inner_apply_of_eigenvector (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {x y : H} {E : ℝ} (hx : T x = (E : ℂ) • x) :
    inner ℂ x (T y) = (E : ℂ) * inner ℂ x y := by
  have hadj : T.adjoint = T := hT.star_eq
  rw [← adjoint_inner_left, hadj, hx, inner_smul_left, Complex.conj_ofReal]

/-- Differentiated commutation identifies the interband sum with the
curvature of the selected subspace. The index of directions is arbitrary.
No smooth eigenbasis or periodic parameter space is required. -/
theorem interbandSum_eq_projectorCurvature (b : OrthonormalBasis ι ℂ H)
    (E : ι → ℝ) (occ : ι → Prop) [DecidablePred occ]
    (gap : ∀ {i j}, occ i → ¬ occ j → (E i : ℂ) - (E j : ℂ) ≠ 0)
    (T P : H →L[ℂ] H) (D V : κ → H →L[ℂ] H) (u v : κ)
    (hTstar : IsSelfAdjoint T) (hPstar : IsSelfAdjoint P)
    (he : ∀ i, T (b i) = (E i : ℂ) • b i)
    (hP : ∀ i, P (b i) = ((if occ i then 1 else 0 : ℝ) : ℂ) • b i)
    (hdComm : ∀ w, V w * P + T * D w = D w * T + P * V w) :
    Complex.I * interbandSum b E occ gap (V u) (V v) =
      projectorCurvatureComplex P (D u) (D v) := by
  let c (A : H →L[ℂ] H) (i j : ι) := inner ℂ (b i) (A (b j))
  let p (i : ι) : ℝ := if occ i then 1 else 0
  have clP (A : H →L[ℂ] H) (i j : ι) : c (P * A) i j = (p i : ℂ) * c A i j :=
    inner_apply_of_eigenvector P hPstar (hP i)
  have crP (A : H →L[ℂ] H) (i j : ι) : c (A * P) i j = (p j : ℂ) * c A i j := by
    change inner ℂ (b i) (A (P (b j))) = _
    rw [hP, map_smul, inner_smul_right]
  have clT (A : H →L[ℂ] H) (i j : ι) : c (T * A) i j = (E i : ℂ) * c A i j :=
    inner_apply_of_eigenvector T hTstar (he i)
  have crT (A : H →L[ℂ] H) (i j : ι) : c (A * T) i j = (E j : ℂ) * c A i j := by
    change inner ℂ (b i) (A (T (b j))) = _
    rw [he j, map_smul, inner_smul_right]
  have cadd (A B : H →L[ℂ] H) (i j : ι) : c (A + B) i j = c A i j + c B i j := by
    simp only [c, add_apply, inner_add_right]
  have csub (A B : H →L[ℂ] H) (i j : ι) : c (A - B) i j = c A i j - c B i j := by
    simp only [c, sub_apply, inner_sub_right]
  have cmul (A B : H →L[ℂ] H) (i : ι) : c (A * B) i i = ∑ j, c A i j * c B j i :=
    b.inner_clm_mul_eq_sum A B i i
  have hdDiff (w : κ) {i j : ι} (hi : occ i) (hj : ¬ occ j) :
      c (D w) i j = c (V w) i j / ((E i : ℂ) - (E j : ℂ)) ∧
      c (D w) j i = c (V w) j i / ((E i : ℂ) - (E j : ℂ)) := by
    have hij := gap hi hj
    have h₁ := congrArg (fun X => c X i j) (hdComm w)
    have h₂ := congrArg (fun X => c X j i) (hdComm w)
    rw [cadd, cadd, crP, clT, crT, clP] at h₁ h₂
    simp [p, hi, hj] at h₁ h₂
    constructor
    · apply (eq_div_iff hij).2
      linear_combination h₁
    · apply (eq_div_iff hij).2
      linear_combination -h₂
  rw [interbandSum, projectorCurvatureComplex,
    ← finiteDimensionalOperatorTrace_insert_one_sub P (D u) (D v),
    finiteDimensionalOperatorTrace_apply, LinearMap.trace_eq_sum_inner _ b]
  change Complex.I * _ = Complex.I * ∑ i,
    c (P * D u * (1 - P) * D v - P * D v * (1 - P) * D u) i i
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [csub, cmul, cmul, ← Finset.sum_sub_distrib]
  simp only [mul_sub, mul_one, csub, crP, clP]
  by_cases hi : occ i
  · rw [dite_eq_left hi]
    simp only [ite_eq_left hi, p, Complex.ofReal_one, one_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : occ j
    · rw [dite_eq_left hj]
      simp [hj]
    · rw [dite_eq_right hj]
      simp only [ite_eq_right hj, Complex.ofReal_zero, zero_mul, sub_zero,
        (hdDiff u hi hj).1, (hdDiff u hi hj).2,
        (hdDiff v hi hj).1, (hdDiff v hi hj).2]
      rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← pow_two]
  · rw [dite_eq_right hi]
    simp [p, hi]

end Projector

end
end BerryGeometry
