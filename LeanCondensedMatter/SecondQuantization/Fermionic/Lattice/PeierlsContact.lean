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

The source derivative remains complexified and algebraic. Observable-variation response
theorems consuming the resulting current and contact operators live downstream in
`Fermionic.Transport`.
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
noncomputable def boundedPeierlsBondCurrent (K : LocallyFiniteOperator ℂ Site)
    (ℏ q : ℂ) (x y : Site) (A : ℂ) :
    FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site :=
  boundedOneBodyOperator (K.peierlsBondCurrentOperator ℏ q x y A)

/-- Bounded contact operator on the finite-lattice Hilbert Fock space. -/
noncomputable def boundedBondContact (K : LocallyFiniteOperator ℂ Site)
    (ℏ q : ℂ) (x y : Site) :
    FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site :=
  boundedOneBodyOperator (K.oneParticleBondContact ℏ q x y)

/-- The bond-level diamagnetic identity survives the canonical bounded one-body realization. -/
theorem boundedBondContact_eq_neg_sq_smul_peierlsBondHamiltonian_zero
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) (x y : Site) :
    boundedBondContact K ℏ q x y =
      (-((peierlsCoupling ℏ q) ^ 2)) •
        boundedPeierlsBondHamiltonian K ℏ q x y 0 := by
  rw [boundedBondContact,
    K.oneParticleBondContact_eq_neg_sq_smul_peierlsBondHamiltonian_zero]
  unfold boundedPeierlsBondHamiltonian
  exact map_smul (boundedOneBodyOperator (Site := Site))
    (-((peierlsCoupling ℏ q) ^ 2)) (K.peierlsBondHamiltonian ℏ q x y 0)

/-- At zero source, the bounded Peierls current is the bounded continuity-derived current. -/
@[simp]
theorem boundedPeierlsBondCurrent_zero (K : LocallyFiniteOperator ℂ Site)
    (ℏ q : ℂ) (x y : Site) :
    boundedPeierlsBondCurrent K ℏ q x y 0 =
      boundedBondCurrent ℏ q K x y := by
  rw [boundedPeierlsBondCurrent, K.peierlsBondCurrentOperator_zero]
  exact boundedOneBodyOperator_oneParticleBondCurrent K ℏ q x y

/-- The bounded transport preserves the weak algebraic derivative of the Peierls current family. -/
theorem hasAlgebraicDerivAt_boundedPeierlsBondCurrent_zero
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) (x y : Site) :
    HasAlgebraicDerivAt (boundedPeierlsBondCurrent K ℏ q x y)
      (boundedBondContact K ℏ q x y) 0 := by
  exact (K.hasAlgebraicDerivAt_peierlsBondCurrentOperator_zero ℏ q x y).map
    (boundedOneBodyOperator (Site := Site)).toLinearMap

/-- A complex-linear implementation of site relabeling on bounded one-body matrix
units carries the oriented bond current to the relabeled bond, provided the hopping
amplitudes are invariant. No independent bond-current covariance is assumed. -/
theorem boundedBondCurrent_siteCovariance
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) (e : Equiv.Perm Site)
    (Φ : (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) →ₗ[ℂ]
      (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site))
    (hK : ∀ x y, K.amplitude (e x) (e y) = K.amplitude x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (e x) (e y)))
    (x y : Site) :
    Φ (boundedBondCurrent ℏ q K x y) = boundedBondCurrent ℏ q K (e x) (e y) := by
  rw [← boundedOneBodyOperator_oneParticleBondCurrent K ℏ q x y,
    ← boundedOneBodyOperator_oneParticleBondCurrent K ℏ q (e x) (e y)]
  simp only [LocallyFiniteOperator.oneParticleBondCurrent,
    LocallyFiniteOperator.bondOperator, map_smul, map_sub, hUnit, hK]

/-- The same matrix-unit relabeling transports the Peierls contact, including both
hopping orientations, without assuming the contact transformation separately. -/
theorem boundedBondContact_siteCovariance
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) (e : Equiv.Perm Site)
    (Φ : (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) →ₗ[ℂ]
      (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site))
    (hK : ∀ x y, K.amplitude (e x) (e y) = K.amplitude x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (e x) (e y)))
    (x y : Site) :
    Φ (boundedBondContact K ℏ q x y) = boundedBondContact K ℏ q (e x) (e y) := by
  simp only [boundedBondContact, LocallyFiniteOperator.oneParticleBondContact,
    map_add, map_smul, hUnit, hK]

/-- Expand the bounded bond current directly by linearity of second quantization. -/
theorem boundedBondCurrent_eq_matrixUnit
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) (x y : Site) :
    boundedBondCurrent ℏ q K x y =
      peierlsCoupling ℏ q •
        (K.amplitude x y • boundedDgammaMatrixUnit x y -
          K.amplitude y x • boundedDgammaMatrixUnit y x) := by
  rw [← boundedOneBodyOperator_oneParticleBondCurrent K ℏ q x y]
  change boundedOneBodyOperator
    (peierlsCoupling ℏ q •
      (K.amplitude x y • Finsupp.matrixUnit x y -
        K.amplitude y x • Finsupp.matrixUnit y x)) =
      peierlsCoupling ℏ q •
        (K.amplitude x y • boundedOneBodyOperator (Finsupp.matrixUnit x y) -
          K.amplitude y x • boundedOneBodyOperator (Finsupp.matrixUnit y x))
  rw [map_smul, map_sub, map_smul, map_smul]

/-- Physical real parameters automatically give a self-adjoint bounded bond current. -/
theorem isSelfAdjoint_boundedBondCurrent_ofReal
    (K : LocallyFiniteOperator ℂ Site) (hK : K.HasHermitianAmplitudes)
    (ℏ q : ℝ) (x y : Site) :
    IsSelfAdjoint (boundedBondCurrent (ℏ : ℂ) (q : ℂ) K x y) := by
  rw [isSelfAdjoint_iff, boundedBondCurrent_eq_matrixUnit]
  simp only [star_smul, star_sub, star_boundedDgammaMatrixUnit, hK x y, hK y x]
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
