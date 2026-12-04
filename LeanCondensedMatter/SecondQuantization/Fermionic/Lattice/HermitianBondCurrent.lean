import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.MatrixUnit
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.BoundedMatrixUnitAdjoint
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.PeierlsContact

set_option linter.style.header false

/-!
# Self-adjoint finite-lattice bond currents from Hermitian hopping

A physical one-particle hopping model has conjugate-transpose matrix elements,

```text
star h_xy = h_yx.
```

For such a model, the oriented hopping difference

```text
h_xy |x><y| - h_yx |y><x|
```

is skew-adjoint after second quantization and finite-Hilbert transport. Multiplication by the pure
imaginary physical factor `i q / ℏ`, with real `q` and `ℏ`, therefore produces a self-adjoint bond
current.

Response theorems consuming these self-adjoint currents live downstream in `Fermionic.Transport`.
-/

noncomputable section

namespace LocallyFiniteOperator

open QuantumTheory.PeierlsPhase
open SecondQuantization.Fermionic
open SecondQuantization.Fermionic.Lattice
variable {Site : Type*} [LinearOrder Site] [Fintype Site]



/-- Bounded realization of the second-quantized oriented hopping difference before multiplication
by `i q / ℏ`. -/
noncomputable def boundedBondOperator (K : LocallyFiniteOperator ℂ Site) (x y : Site) :
    FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site :=
  boundedLatticeOperator (AlgebraicFock.dGamma ((Site →₀ ℂ)) (K.bondOperator x y))

/-- Expand the bounded oriented hopping difference into bounded matrix units. -/
theorem boundedBondOperator_eq (K : LocallyFiniteOperator ℂ Site) (x y : Site) :
    K.boundedBondOperator x y =
      K.amplitude x y • boundedDgammaMatrixUnit x y -
        K.amplitude y x • boundedDgammaMatrixUnit y x := by
  unfold boundedBondOperator LocallyFiniteOperator.bondOperator
  have hdGamma :
      AlgebraicFock.dGamma ((Site →₀ ℂ))
          (K.amplitude x y • Finsupp.matrixUnit x y -
            K.amplitude y x • Finsupp.matrixUnit y x) =
        K.amplitude x y •
            AlgebraicFock.dGamma ((Site →₀ ℂ)) (Finsupp.matrixUnit x y) -
          K.amplitude y x •
            AlgebraicFock.dGamma ((Site →₀ ℂ)) (Finsupp.matrixUnit y x) := by
    change
      AlgebraicFock.dGammaLinear ((Site →₀ ℂ))
          (K.amplitude x y • Finsupp.matrixUnit x y -
            K.amplitude y x • Finsupp.matrixUnit y x) = _
    rw [map_sub, map_smul, map_smul]
    rfl
  rw [hdGamma]
  change (AlgebraicFock.finiteHilbertOperatorAlgEquiv (Mode := Site) Finsupp.basisSingleOne) (_ - _) = _
  rw [map_sub, map_smul, map_smul]
  rfl

/-- Under Hermitian hopping amplitudes, the oriented hopping difference is skew-adjoint. -/
theorem star_boundedBondOperator
    (K : LocallyFiniteOperator ℂ Site) (hK : K.HasHermitianAmplitudes)
    (x y : Site) :
    star (K.boundedBondOperator x y) = -K.boundedBondOperator x y := by
  rw [K.boundedBondOperator_eq]
  simp only [star_sub, star_smul, star_boundedDgammaMatrixUnit, hK x y, hK y x]
  abel

end LocallyFiniteOperator

end
namespace SecondQuantization
namespace Fermionic
namespace Lattice

open QuantumTheory.PeierlsPhase
variable {Site : Type*} [LinearOrder Site] [Fintype Site]

/-- The bounded current is the pure-imaginary Peierls coefficient times the bounded oriented
hopping difference. -/
theorem boundedBondCurrent_eq_peierlsCoupling_smul
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) (x y : Site) :
    boundedBondCurrent ℏ q K x y =
      peierlsCoupling ℏ q • K.boundedBondOperator x y := by
  unfold boundedBondCurrent bondCurrent LocallyFiniteOperator.boundedBondOperator peierlsCoupling
  change (AlgebraicFock.finiteHilbertOperatorAlgEquiv (Mode := Site) Finsupp.basisSingleOne) (_ • _) = _
  rw [map_smul]
  rfl

/-- Physical real parameters automatically give a self-adjoint bounded bond current. -/
theorem isSelfAdjoint_boundedBondCurrent_ofReal
    (K : LocallyFiniteOperator ℂ Site) (hK : K.HasHermitianAmplitudes)
    (ℏ q : ℝ) (x y : Site) :
    IsSelfAdjoint (boundedBondCurrent (ℏ : ℂ) (q : ℂ) K x y) := by
  rw [isSelfAdjoint_iff, boundedBondCurrent_eq_peierlsCoupling_smul]
  rw [star_smul, K.star_boundedBondOperator hK]
  have hc : star (peierlsCoupling (ℏ : ℂ) (q : ℂ)) =
      -peierlsCoupling (ℏ : ℂ) (q : ℂ) := by
    simp [peierlsCoupling]
    ring
  rw [hc]
  simp

end Lattice
end Fermionic
end SecondQuantization

