import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.Bounded

set_option linter.style.header false

/-!
# Bounded Peierls bond currents, contacts, and adjoints

For one oriented link, the Peierls Hamiltonian satisfies

```text
H(A) = H(0) - A J₀ + O(A²).
```

The measured current must therefore be treated as the source-dependent family

```text
J(A) = -∂ₐ H(A) = J₀ + A J₁ + O(A²),
```

where `J₁ = -∂ₐ² H(0)`. The one-particle operators and their algebraic derivatives are provided by
`QuantumTheory.PeierlsLattice`. This module transports them through the canonical finite-lattice
bounded one-body realization. Hermitian hopping amplitudes and real physical parameters
make the zero-source current self-adjoint.

The sign agrees with Nourafkan and Tremblay, arXiv:1807.03852, Eqs. (12), (14).
These are bare, complexified derivatives, not dressed vertices or conductivities.
A physical independent link has distinct endpoints. An exact-difference source
leaves onsite entries unchanged, even if the algebraic formula at x = y has
nonzero contact for an independently varied parameter.
-/

noncomputable section

namespace SecondQuantization
namespace Fermionic
namespace Lattice

attribute [local instance 100] LieRing.ofAssociativeRing

open QuantumTheory.PeierlsPhase

section Bounded

variable {Site : Type*} [LinearOrder Site] [Fintype Site]

/-- Bounded Peierls-dependent current family on the finite-lattice Hilbert Fock space. -/
noncomputable def boundedPeierlsBondCurrent (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) [NeZero ℏ] (x y : Site) (A : ℂ) :
    Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site) :=
  boundedOneBodyOperator (K.peierlsBondCurrentOperator ℏ q x y A)

/-- Bounded contact operator on the finite-lattice Hilbert Fock space. -/
noncomputable def boundedBondContact (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) [NeZero ℏ] (x y : Site) :
    Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site) :=
  boundedOneBodyOperator (K.oneParticleBondContact ℏ q x y)

/-- The bond-level diamagnetic identity survives the canonical bounded one-body realization. -/
theorem boundedBondContact_eq_neg_sq_smul_peierlsBondHamiltonian_zero
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) [NeZero ℏ] (x y : Site) :
    boundedBondContact K ℏ q x y =
      (-((peierlsCoupling ℏ q) ^ 2)) •
        boundedPeierlsBondHamiltonian K ℏ q x y 0 := by
  simp only [boundedBondContact, LinearMap.oneParticleBondContact,
    boundedPeierlsBondHamiltonian, map_smul]

/-- At zero source, the bounded Peierls current is the bounded continuity-derived current. -/
@[simp]
theorem boundedPeierlsBondCurrent_zero (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) [NeZero ℏ] (x y : Site) :
    boundedPeierlsBondCurrent K ℏ q x y 0 =
      boundedBondCurrent ℏ q K x y := by
  simp only [boundedPeierlsBondCurrent, K.peierlsBondCurrentOperator_zero, boundedBondCurrent]

/-- The bounded transport preserves the weak algebraic derivative of the Peierls current family. -/
theorem hasAlgebraicDerivAt_boundedPeierlsBondCurrent_zero
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) [NeZero ℏ] (x y : Site) :
    HasAlgebraicDerivAt (boundedPeierlsBondCurrent K ℏ q x y)
      (boundedBondContact K ℏ q x y) 0 := by
  exact (K.hasAlgebraicDerivAt_peierlsBondCurrentOperator_zero ℏ q x y).map
    (boundedOneBodyOperator (Site := Site)).toLinearMap

/-- A complex-linear implementation of site relabeling on bounded one-body matrix
units carries the oriented bond current to the relabeled bond, provided the hopping
amplitudes are invariant. No independent bond-current covariance is assumed. -/
theorem boundedBondCurrent_siteCovariance
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) [NeZero ℏ] (e : Equiv.Perm Site)
    (Φ : (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)) →ₗ[ℂ]
      (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)))
    (hK : ∀ x y, K.toFinsuppMatrix (e x) (e y) = K.toFinsuppMatrix x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (e x) (e y)))
    (x y : Site) :
    Φ (boundedBondCurrent ℏ q K x y) = boundedBondCurrent ℏ q K (e x) (e y) := by
  simp only [boundedBondCurrent, LinearMap.oneParticleBondCurrent_eq_smul_bondOperator,
    LinearMap.bondOperator, map_smul, map_sub, hUnit, hK]

/-- The same matrix-unit relabeling transports the Peierls contact, including both
hopping orientations, without assuming the contact transformation separately. -/
theorem boundedBondContact_siteCovariance
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) [NeZero ℏ] (e : Equiv.Perm Site)
    (Φ : (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)) →ₗ[ℂ]
      (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)))
    (hK : ∀ x y, K.toFinsuppMatrix (e x) (e y) = K.toFinsuppMatrix x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (e x) (e y)))
    (x y : Site) :
    Φ (boundedBondContact K ℏ q x y) = boundedBondContact K ℏ q (e x) (e y) := by
  simp only [boundedBondContact, LinearMap.oneParticleBondContact,
    LinearMap.peierlsBondHamiltonian_zero, map_add, map_smul, hUnit, hK]

/-- Expand the bounded bond current directly by linearity of second quantization. -/
theorem boundedBondCurrent_eq_matrixUnit
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) [NeZero ℏ] (x y : Site) :
    boundedBondCurrent ℏ q K x y =
      peierlsCoupling ℏ q •
        (K.toFinsuppMatrix x y • boundedOneBodyOperator (Finsupp.matrixUnit x y) -
          K.toFinsuppMatrix y x • boundedOneBodyOperator (Finsupp.matrixUnit y x)) := by
  simp only [boundedBondCurrent, LinearMap.oneParticleBondCurrent_eq_smul_bondOperator, LinearMap.bondOperator,
    map_smul, map_sub]

/-- Physical real parameters automatically give a self-adjoint bounded bond current. -/
theorem isSelfAdjoint_boundedBondCurrent_ofReal
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (hK : K.toFinsuppMatrix.IsHermitian)
    (ℏ q : ℝ) [NeZero ℏ] (x y : Site) :
    IsSelfAdjoint (boundedBondCurrent (ℏ : ℂ) (q : ℂ) K x y) := by
  rw [isSelfAdjoint_iff, boundedBondCurrent_eq_matrixUnit]
  simp only [star_smul, star_sub, star_boundedOneBodyMatrixUnit, hK.apply y x, hK.apply x y]
  have hc : star (peierlsCoupling (ℏ : ℂ) (q : ℂ)) =
      -peierlsCoupling (ℏ : ℂ) (q : ℂ) := by
    simp [peierlsCoupling]
    ring
  rw [hc, neg_smul, ← smul_neg, neg_sub]

end Bounded

end Lattice
end Fermionic
end SecondQuantization

end
