import LeanCondensedMatter.Math.RingTheory.HarmonicPolynomial
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Infinitesimal rotations of solid harmonics

The sign corresponds to inverse substitution. The sum of squares identity
follows from the Euler operator before restriction to harmonic polynomials.
-/

namespace MvPolynomial

noncomputable section

variable {K : Type*} [CommRing K] {l : ℕ}

private theorem homogeneous_X_pderiv {p : MvPolynomial (Fin 3) K} (hp : p.IsHomogeneous l)
    (i j : Fin 3) : (X i * pderiv j p).IsHomogeneous l := by
  cases l with
  | zero =>
    have h : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by rw [totalDegree_zero_iff_isHomogeneous]; exact hp)
    rw [h, pderiv_C, mul_zero]
    exact (homogeneousSubmodule _ _ _).zero_mem
  | succ n =>
    simpa [Nat.add_comm] using (isHomogeneous_X K i).mul (hp.pderiv (i := j))

private theorem laplace_X_pderiv (p : MvPolynomial (Fin 3) K) (i j : Fin 3) :
    (∑ k, pderiv k (pderiv k (X i * pderiv j p))) =
      X i * pderiv j (∑ k, pderiv k (pderiv k p)) + 2 * pderiv i (pderiv j p) := by
  have h (k : Fin 3) :
      pderiv k (pderiv k (X i * pderiv j p)) =
        X i * pderiv j (pderiv k (pderiv k p)) +
          if i = k then 2 * pderiv i (pderiv j p) else 0 := by
    by_cases e : i = k
    · subst k
      simp [pderiv_comm, two_mul, add_assoc, add_comm]
    · simp [pderiv_X_of_ne e, e, pderiv_comm]
  simp only [h, Finset.sum_add_distrib, map_sum, Finset.mul_sum]
  simp

private def rotationOp (i : Fin 3) : Module.End K (MvPolynomial (Fin 3) K) where
  toFun p := X (i + 2) * pderiv (i + 1) p - X (i + 1) * pderiv (i + 2) p
  map_add' p q := by simp [mul_add, add_sub_add_comm]
  map_smul' c p := by simp [smul_sub]

private theorem rotationOp_mem (i : Fin 3) (p : MvPolynomial (Fin 3) K)
    (hp : p ∈ harmonicHomogeneous (Fin 3) K l) :
    rotationOp i p ∈ harmonicHomogeneous (Fin 3) K l := by
  obtain ⟨hd, hz⟩ := mem_harmonicHomogeneous.mp hp
  rw [mem_harmonicHomogeneous]
  change IsHomogeneous (X (i + 2) * pderiv (i + 1) p - X (i + 1) * pderiv (i + 2) p) l ∧ _
  refine ⟨(homogeneous_X_pderiv hd (i + 2) (i + 1)).sub (homogeneous_X_pderiv hd (i + 1) (i + 2)), ?_⟩
  simp only [rotationOp, LinearMap.coe_mk, AddHom.coe_mk, map_sub, Finset.sum_sub_distrib,
    laplace_X_pderiv, hz, map_zero, mul_zero, zero_add, pderiv_comm, sub_self]

/-- Infinitesimal inverse rotation about a Cartesian axis on degree-l harmonics. -/
def harmonicRotationGenerator (l : ℕ) (i : Fin 3) :
    Module.End K (harmonicHomogeneous (Fin 3) K l) :=
  (rotationOp i).restrict (rotationOp_mem i)

theorem harmonicRotationGenerator_apply (i : Fin 3) (p : harmonicHomogeneous (Fin 3) K l) :
    (harmonicRotationGenerator l i p).val =
      X (i + 2) * pderiv (i + 1) p.val - X (i + 1) * pderiv (i + 2) p.val := rfl

theorem harmonicRotationGenerator_lie (l : ℕ) (i : Fin 3) :
    ⁅harmonicRotationGenerator (K := K) l i, harmonicRotationGenerator (K := K) l (i + 1)⁆ =
      harmonicRotationGenerator l (i + 2) := by
  refine LinearMap.ext fun p => Subtype.ext ?_
  let D := harmonicRotationGenerator (K := K) l
  change (D i (D (i + 1) p)).val - (D (i + 1) (D i p)).val = (D (i + 2) p).val
  fin_cases i <;>
    simp [D, harmonicRotationGenerator_apply, pderiv_X,
      pderiv_comm] <;> ring

private def eulerOp (p : MvPolynomial (Fin 3) K) := ∑ i, X i * pderiv i p

/-- The rotation sum of squares is r²Δ − E² − E, with E the Euler operator. -/
private theorem rotation_squares (p : MvPolynomial (Fin 3) K) :
    (∑ i, rotationOp i (rotationOp i p)) =
      (∑ i, X i ^ 2) * (∑ i, pderiv i (pderiv i p)) - eulerOp (eulerOp p) - eulerOp p := by
  simp [rotationOp, eulerOp, Fin.sum_univ_three, pderiv_X, Pi.single_apply, pderiv_comm]
  ring

theorem harmonicRotationGenerator_casimir (p : harmonicHomogeneous (Fin 3) K l) :
    (∑ i, harmonicRotationGenerator l i (harmonicRotationGenerator l i p)) =
      -((l * (l + 1)) • p) := by
  obtain ⟨hd, hz⟩ := mem_harmonicHomogeneous.mp p.property
  have he : eulerOp p.val = l • p.val := hd.sum_X_mul_pderiv
  have he' : eulerOp (l • p.val) = l • eulerOp p.val := by
    simp [eulerOp, Finset.smul_sum, mul_left_comm]
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change (∑ i, rotationOp i (rotationOp i p.val)) = _
  simp only [Submodule.coe_neg, rotation_squares, hz, mul_zero, he, he']
  simp [mul_assoc, Nat.mul_add, add_smul, sub_eq_add_neg, add_comm]

end

end MvPolynomial
