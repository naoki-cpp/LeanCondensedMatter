import LeanCondensedMatter.Crystal.Brillouin
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup

set_option linter.style.header false

/-!
# Finite-range orbital hopping and the periodic Bloch matrix

Each term moves a ket from cell x to x - R. The Fourier coefficient at x
uses exp(-i k · x), hence the matrix symbol uses exp(+i k · R).
The orbital index may include sites within a cell. Their intracell positions do not
enter the cell Fourier phase. This is the periodic Bloch matrix (basis I),
not the position-embedded canonical Bloch matrix (basis II), in the terminology of
[Cayssol and Fuchs, J. Phys. Mater. 4, 034007 (2021)](https://doi.org/10.1088/2515-7639/abf0b5).
For r = x + δ, Eq. (60) and the change of basis before Eq. (61) give the
basis-II entry phase exp(i k · (δ_b - δ_a)). No Berry connection is inferred.
States have finite support; no completed-space unitarity is asserted.
-/

namespace LeanCondensedMatter.Crystal

noncomputable section

variable {V D A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {L : Submodule ℤ V} [Fintype D]

/-- The periodic Bloch matrix in the cell Fourier convention, for finite hopping data. -/
def periodicBlochMatrix (R : D → L) (T : D → Matrix A A ℂ) (k : V) : Matrix A A ℂ :=
  ∑ d, blochPhase k (R d) • T d

theorem periodicBlochMatrix_periodic (R : D → L) (T : D → Matrix A A ℂ)
    (k : V) {G : V} (hG : G ∈ reciprocalLattice L) :
    periodicBlochMatrix R T (k + G) = periodicBlochMatrix R T k := by
  simp only [periodicBlochMatrix, blochPhase_add_eq_of_mem_reciprocalLattice k hG (Subtype.prop _)]

theorem periodicBlochMatrix_isHermitian (R : D → L) (T : D → Matrix A A ℂ)
    (rev : Equiv.Perm D) (hR : ∀ d, R (rev d) = -R d)
    (hT : ∀ d, T (rev d) = (T d).conjTranspose) (k : V) :
    (periodicBlochMatrix R T k).IsHermitian := by
  unfold Matrix.IsHermitian periodicBlochMatrix
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv rev _ _ fun d => ?_
  simp [Matrix.conjTranspose_smul, hR, hT, star_blochPhase]

/-- Basis II uses the orbital positions in the Fourier phase. Here `H` is the cell matrix;
it need not come from a finite-range model. See Fuchs and Piéchon,
[Appendix A](https://arxiv.org/pdf/2106.03595#page=8). -/
def embeddedBlochMatrix (δ : A → V) (H : V → Matrix A A ℂ) (k : V) : Matrix A A ℂ :=
  Matrix.of fun a b => blochPhase k (δ b - δ a) * H k a b

/-- The diagonal unitary for the intra-cell offsets. The embedded matrix uses its
adjoint on the left because the cell Fourier coefficient uses the negative phase. -/
def orbitalEmbeddingUnitary [Fintype A] [DecidableEq A] (δ : A → V) (k : V) :
    unitary (Matrix A A ℂ) :=
  ⟨Matrix.diagonal fun a => blochPhase k (δ a), by
    apply Matrix.diagonal_mem_unitary.mpr
    apply Pi.mem_unitary_iff.mpr
    intro a
    apply ((blochPhase k).val_isUnit (δ a)).mem_unitary_of_star_mul_self
    rw [star_blochPhase, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩

/-- The embedding acts by unitary conjugation on any finite orbital matrix. -/
theorem embeddedBlochMatrix_eq_conjTranspose_mul_mul [Fintype A] [DecidableEq A]
    (δ : A → V) (H : V → Matrix A A ℂ) (k : V) :
    let U := (orbitalEmbeddingUnitary δ k : Matrix A A ℂ)
    embeddedBlochMatrix δ H k = U.conjTranspose * H k * U := by
  intro U
  ext a b
  simp [U, orbitalEmbeddingUnitary, embeddedBlochMatrix, sub_eq_add_neg, AddChar.map_add_eq_mul,
    star_blochPhase, mul_comm, mul_left_comm]

/-- A period of the cell matrix need only give covariance after embedding. -/
theorem embeddedBlochEntry_add (δ : A → V) {H : V → Matrix A A ℂ} {k G : V}
    (hG : H (k + G) = H k) (a b : A) :
    embeddedBlochMatrix δ H (k + G) a b =
      blochPhase G (δ b - δ a) * embeddedBlochMatrix δ H k a b := by
  simp only [embeddedBlochMatrix, Matrix.of_apply, hG, map_add, AddChar.add_apply]
  rw [mul_comm (blochPhase k _), mul_assoc]

/-- At a fixed momentum only nonzero matrix entries constrain strict periodicity.
For a full discrete lattice in finite dimension, double reciprocity reduces the
condition to `δ b - δ a ∈ L`. No Hermiticity or nondegeneracy is needed. -/
theorem embeddedBlochMatrix_periodic_iff (δ : A → V) {H : V → Matrix A A ℂ} {k : V}
    (hH : ∀ G ∈ reciprocalLattice L, H (k + G) = H k) :
    (∀ G ∈ reciprocalLattice L, embeddedBlochMatrix δ H (k + G) = embeddedBlochMatrix δ H k) ↔
      ∀ a b, H k a b ≠ 0 → δ b - δ a ∈ reciprocalLattice (reciprocalLattice L) := by
  have hphase (v : V) : v ∈ reciprocalLattice (reciprocalLattice L) ↔
      ∀ G ∈ reciprocalLattice L, blochPhase G v = 1 := by
    rw [mem_reciprocalLattice_iff_blochPhase_eq_one]
    exact forall_congr' fun G => by simp only [blochPhase_apply, real_inner_comm v G]
  have hentry (G : V) (hG : G ∈ reciprocalLattice L) (a b : A) :
      embeddedBlochMatrix δ H (k + G) a b = embeddedBlochMatrix δ H k a b ↔
        (H k a b ≠ 0 → blochPhase G (δ b - δ a) = 1) := by
    rw [embeddedBlochEntry_add δ (hH G hG), ← sub_eq_zero, ← sub_one_mul, mul_eq_zero,
      sub_eq_zero, embeddedBlochMatrix, Matrix.of_apply,
      mul_eq_zero_iff_left ((blochPhase k).val_isUnit _).ne_zero, or_iff_not_imp_right]
  simp only [hphase]
  exact ⟨fun h a b hab G hG =>
    (hentry G hG a b).mp (congrArg (fun M : Matrix A A ℂ => M a b) (h G hG)) hab,
    fun h G hG => Matrix.ext fun a b => (hentry G hG a b).mpr (fun hab => h a b hab G hG)⟩

variable [Fintype A]

/-- Translation-invariant hopping on cell and orbital kets. -/
def orbitalHopping (R : D → L) (T : D → Matrix A A ℂ) :
    (L × A →₀ ℂ) →ₗ[ℂ] (L × A →₀ ℂ) :=
  (Finsupp.lift (L × A →₀ ℂ) ℂ (L × A)) fun p =>
    ∑ d, ∑ a, Finsupp.single (p.1 - R d, a) (T d a p.2)

/-- Fourier evaluation on finitely supported states, in the cell convention. -/
def cellFourier (L : Submodule ℤ V) (A : Type*) [DecidableEq A]
    (k : V) : (L × A →₀ ℂ) →ₗ[ℂ] (A → ℂ) :=
  (Finsupp.lift (A → ℂ) ℂ (L × A)) fun p a =>
    if a = p.2 then blochPhase k (-(p.1 : V)) else 0

/-- Fourier evaluation intertwines the real-space hopping with the periodic Bloch matrix. -/
theorem cellFourier_comp_orbitalHopping [DecidableEq A] (R : D → L)
    (T : D → Matrix A A ℂ) (k : V) :
    (cellFourier L A k).comp (orbitalHopping R T) =
      (periodicBlochMatrix R T k).mulVecLin.comp (cellFourier L A k) := by
  apply Finsupp.basisSingleOne.ext
  rintro ⟨x, b⟩
  funext a
  simp [orbitalHopping, cellFourier, Finsupp.lift_apply, Finset.sum_apply,
    Matrix.mulVecLin, Matrix.mulVec, dotProduct, periodicBlochMatrix,
    mul_ite, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_left_comm]

end

end LeanCondensedMatter.Crystal
