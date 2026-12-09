import LeanCondensedMatter.Crystal.Brillouin
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Finite-range orbital hopping in the cell-periodic basis

Each term moves a ket from cell x to x - R. The Fourier coefficient at x
uses exp(-i k · x), hence the matrix symbol uses exp(+i k · R).
Orbitals include any sites within a cell. Their intracell positions do not
enter this phase convention. All real-space states have finite support.
-/

namespace LeanCondensedMatter.Crystal

noncomputable section

variable {V D A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {L : Submodule ℤ V} [Fintype D]

/-- The orbital matrix at k for a finite list of cell offsets and hopping blocks. -/
def blochMatrix (R : D → L) (T : D → Matrix A A ℂ) (k : V) : Matrix A A ℂ :=
  fun a b => ∑ d, blochPhase k (R d) * T d a b

theorem blochMatrix_periodic (R : D → L) (T : D → Matrix A A ℂ)
    (k : V) {G : V} (hG : G ∈ reciprocalLattice L) :
    blochMatrix R T (k + G) = blochMatrix R T k := by
  ext a b
  exact Finset.sum_congr rfl fun d _ => congrArg (· * T d a b)
    (blochPhase_add_eq_of_mem_reciprocalLattice k hG (R d).property)

theorem blochMatrix_isHermitian (R : D → L) (T : D → Matrix A A ℂ)
    (rev : Equiv.Perm D) (hR : ∀ d, R (rev d) = -R d)
    (hT : ∀ d a b, T (rev d) a b = star (T d b a)) (k : V) :
    (blochMatrix R T k).IsHermitian := by
  change (blochMatrix R T k).conjTranspose = blochMatrix R T k
  ext a b
  rw [Matrix.conjTranspose_apply, blochMatrix, star_sum]
  refine Eq.trans ?_ (Equiv.sum_comp rev (fun d => blochPhase k (R d) * T d a b))
  apply Finset.sum_congr rfl
  intro d _
  simp [hR, hT, blochPhase, ← Complex.exp_conj, mul_comm]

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

private theorem phase_shift (k x y : V) :
    blochPhase k (y - x) = blochPhase k y * blochPhase k (-x) := by
  rw [sub_eq_add_neg]
  simp [blochPhase, inner_add_right, add_mul, Complex.exp_add]

theorem cellFourier_orbitalHopping [DecidableEq A] (R : D → L)
    (T : D → Matrix A A ℂ) (k : V) (ψ : L × A →₀ ℂ) :
    cellFourier L A k (orbitalHopping R T ψ) =
      (blochMatrix R T k).mulVec (cellFourier L A k ψ) := by
  suffices h : (cellFourier L A k).comp (orbitalHopping R T) =
      (blochMatrix R T k).mulVecLin.comp (cellFourier L A k) from
    DFunLike.congr_fun h ψ
  apply Finsupp.lhom_ext
  rintro ⟨x, b⟩ c
  funext a
  suffices hsum : (∑ d, c * (T d a b * blochPhase k ((R d : V) - x))) =
      ∑ d, blochPhase k (R d) * T d a b * (c * blochPhase k (-(x : V))) by
    simpa [LinearMap.comp_apply, orbitalHopping, cellFourier, Finsupp.lift_apply,
    map_sum, Finset.sum_apply, Matrix.mulVecLin, Matrix.mulVec, dotProduct,
      blochMatrix, mul_ite, Finset.mul_sum, Finset.sum_mul, mul_assoc,
      mul_left_comm, mul_comm] using hsum
  apply Finset.sum_congr rfl
  intro d _
  rw [phase_shift]
  ring

end

end LeanCondensedMatter.Crystal
