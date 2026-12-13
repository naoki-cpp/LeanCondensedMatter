import LeanCondensedMatter.Crystal.Brillouin
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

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
  exact Finset.sum_congr rfl fun d _ => congrArg (fun z : ℂ => z • T d)
    (blochPhase_add_eq_of_mem_reciprocalLattice k hG (R d).property)

theorem periodicBlochMatrix_isHermitian (R : D → L) (T : D → Matrix A A ℂ)
    (rev : Equiv.Perm D) (hR : ∀ d, R (rev d) = -R d)
    (hT : ∀ d, T (rev d) = (T d).conjTranspose) (k : V) :
    (periodicBlochMatrix R T k).IsHermitian := by
  change (∑ d, blochPhase k (R d) • T d).conjTranspose =
    ∑ d, blochPhase k (R d) • T d
  rw [Matrix.conjTranspose_sum]
  refine Eq.trans ?_ (Equiv.sum_comp rev (fun d => blochPhase k (R d) • T d))
  apply Finset.sum_congr rfl
  intro d _
  rw [Matrix.conjTranspose_smul, hT, hR]
  congr 1
  simp [blochPhase_apply, ← Complex.exp_conj, mul_comm]

/-- The embedded (basis II) entry picks up the intracell phase under a reciprocal shift. -/
theorem embeddedBlochEntry_add (R : D → L) (T : D → Matrix A A ℂ) (δ : A → V)
    (k : V) {G : V} (hG : G ∈ reciprocalLattice L) (a b : A) :
    blochPhase (k + G) (δ b - δ a) * periodicBlochMatrix R T (k + G) a b =
      blochPhase G (δ b - δ a) * (blochPhase k (δ b - δ a) * periodicBlochMatrix R T k a b) := by
  rw [periodicBlochMatrix_periodic R T k hG, add_comm k G]
  simp [blochPhase_apply, inner_add_left, add_mul, Complex.exp_add, mul_assoc]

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
