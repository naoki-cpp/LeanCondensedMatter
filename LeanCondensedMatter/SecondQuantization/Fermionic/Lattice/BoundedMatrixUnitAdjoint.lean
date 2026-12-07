import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.Bounded
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.FiniteHilbertCreationAnnihilation
import Mathlib.Analysis.Matrix.Hermitian

set_option linter.style.header false

/-!
# Adjoint reversal for second-quantized lattice matrix units

The basis-independent identity

```text
AlgebraicFock.dGamma (|x><y|) = a†(x) a(y)
```

is transported through the canonical occupation equivalence and then to the finite-dimensional
Hilbert Fock space. Since bounded occupation creation and annihilation are mutual adjoints, the
resulting matrix-unit operator has the expected adjoint:

```text
(AlgebraicFock.dGamma (|x><y|))† = AlgebraicFock.dGamma (|y><x|).
```

This module supplies the structural input for deriving self-adjoint hopping Hamiltonians and bond
currents from coefficient-level Hermiticity.
-/

namespace SecondQuantization
namespace Fermionic
namespace Lattice

noncomputable section

variable {Site : Type*}

variable [LinearOrder Site]

section Finite

variable [Fintype Site]

/-- Bounded finite-Hilbert realization of a second-quantized one-particle matrix unit. -/
noncomputable def boundedDgammaMatrixUnit (x y : Site) :
    FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site :=
  boundedLatticeOperator (AlgebraicFock.dGamma ((Site →₀ ℂ)) (Finsupp.matrixUnit x y))

/-- The bounded matrix-unit realization is the finite-Hilbert creation-annihilation bilinear. -/
theorem boundedDgammaMatrixUnit_eq_create_comp_annihilate (x y : Site) :
    boundedDgammaMatrixUnit x y =
      finiteHilbertCreate x * finiteHilbertAnnihilate y := by
  change Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate (Finsupp.basisSingleOne : Module.Basis Site ℂ (Site →₀ ℂ))
        (AlgebraicFock.dGamma ((Site →₀ ℂ)) (Finsupp.matrixUnit x y))) = _
  rw [AlgebraicFock.occupationConjugate_dGamma_matrixUnit,
    finiteHilbertCreate, finiteHilbertAnnihilate]
  simpa only [← Module.End.mul_eq_comp] using
    map_mul (Common.finiteHilbertOperatorAlgEquiv (Config := Occupation Site))
      (create x) (annihilate y)

/-- On the one-particle occupation basis, the bounded second-quantized matrix unit sends the
singleton state at `y` to the singleton state at `x`. -/
@[simp]
theorem boundedDgammaMatrixUnit_apply_singleton (x y : Site) :
    boundedDgammaMatrixUnit x y
        (Common.finiteHilbertBasisState ({y} : Occupation Site)) =
      Common.finiteHilbertBasisState ({x} : Occupation Site) := by
  rw [boundedDgammaMatrixUnit_eq_create_comp_annihilate]
  change finiteHilbertCreate x
      (finiteHilbertAnnihilate y
        (Common.finiteHilbertBasisState ({y} : Occupation Site))) = _
  have hy : fermionSign y ({y} : Occupation Site) = 1 := by
    calc
      fermionSign y ({y} : Occupation Site) =
          fermionSign y (insertOccupation y (vacuum : Occupation Site)) := by
        simp [insertOccupation, vacuum]
      _ = fermionSign y (vacuum : Occupation Site) :=
        fermionSign_insertOccupation_of_not_lt (lt_irrefl y)
      _ = 1 := fermionSign_vacuum y
  rw [finiteHilbertAnnihilate_basisState_of_mem (by simp), hy]
  simp only [Int.cast_one, one_smul]
  rw [finiteHilbertCreate_basisState_of_not_mem (by simp [removeOccupation])]
  simp [fermionSign, removeOccupation, insertOccupation]

/-- A bounded second-quantized matrix unit kills a one-particle singleton state whose occupied site
is not its source site. -/
@[simp]
theorem boundedDgammaMatrixUnit_apply_singleton_of_ne (x y z : Site) (h : z ≠ y) :
    boundedDgammaMatrixUnit x y
        (Common.finiteHilbertBasisState ({z} : Occupation Site)) = 0 := by
  rw [boundedDgammaMatrixUnit_eq_create_comp_annihilate]
  change finiteHilbertCreate x
      (finiteHilbertAnnihilate y
        (Common.finiteHilbertBasisState ({z} : Occupation Site))) = 0
  rw [finiteHilbertAnnihilate_basisState_of_not_mem]
  · exact map_zero _
  · simpa [eq_comm] using h

/-- Taking the Hilbert-space adjoint reverses the oriented one-particle matrix unit. -/
@[simp]
theorem star_boundedDgammaMatrixUnit (x y : Site) :
    star (boundedDgammaMatrixUnit x y) = boundedDgammaMatrixUnit y x := by
  rw [boundedDgammaMatrixUnit_eq_create_comp_annihilate,
    boundedDgammaMatrixUnit_eq_create_comp_annihilate]
  rw [star_mul, star_finiteHilbertAnnihilate, star_finiteHilbertCreate]

/-- A Hermitian coefficient matrix yields a self-adjoint Fock observable for any
assignment of its labels to modes. No injectivity of the assignment is needed. -/
theorem isSelfAdjoint_sum_boundedDgammaMatrixUnit
    {Label : Type*} [Fintype Label] (site : Label → Site)
    (A : Matrix Label Label ℂ) (hA : A.IsHermitian) :
    IsSelfAdjoint
      (∑ i : Label, ∑ j : Label, A i j • boundedDgammaMatrixUnit (site i) (site j)) := by
  have hentry (i j : Label) : star (A j i) = A i j := by
    have h := congrArg (fun B : Matrix Label Label ℂ => B i j) hA.star_eq
    simpa [Matrix.conjTranspose_apply] using h
  rw [isSelfAdjoint_iff]
  simp only [star_sum, star_smul, star_boundedDgammaMatrixUnit]
  rw [Finset.sum_comm]
  simp_rw [hentry]

/-- The existing finite-lattice hopping Hamiltonian is self-adjoint whenever
its one-particle hopping amplitudes are Hermitian. -/
theorem isSelfAdjoint_boundedHoppingHamiltonian
    (K : LocallyFiniteOperator ℂ Site) (hK : K.HasHermitianAmplitudes) :
    IsSelfAdjoint (boundedHoppingHamiltonian K) := by
  rw [isSelfAdjoint_iff]
  apply AlgebraicFock.star_finiteHilbertOperator_dGamma_of_matrix
  intro i j
  change star (K.operator (Finsupp.single j 1) i) =
    K.operator (Finsupp.single i 1) j
  simp only [LocallyFiniteOperator.operator_single, one_smul, LocallyFiniteOperator.amplitude]
  exact hK i j

end Finite

end
end Lattice
end Fermionic
end SecondQuantization
