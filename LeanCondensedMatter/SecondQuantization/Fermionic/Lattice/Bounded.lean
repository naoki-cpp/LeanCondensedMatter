import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.QuantumTheory.Dynamics.Peierls
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator

set_option linter.style.header false

/-!
# Bounded finite-lattice bridge for fermionic current response

`QuantumTheory.Dynamics.Peierls` supplies the one-particle currents. The finite-Hilbert
`boundedOneBodyOperator` lifts them to the full occupation Fock space
without a fixed particle-number sector. Site relabeling uses the exterior
unitary, including the sign of occupied modes crossing one another.
There is no thermodynamic or conductivity limit.
-/

namespace SecondQuantization
namespace Fermionic
namespace Lattice

open QuantumTheory.PeierlsPhase

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped BigOperators

noncomputable section

variable {Site : Type*} [LinearOrder Site]

section FiniteLattice

variable [Fintype Site]

/-- Bounded oriented bond-current observable on the finite-lattice Hilbert Fock space. -/
noncomputable def boundedBondCurrent (ℏ q : ℂ) [NeZero ℏ] (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (x y : Site) :
    Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site) :=
  boundedOneBodyOperator (K.oneParticleBondCurrent ℏ q x y)

/-- Bounded Peierls-coupled link Hamiltonian on the finite-lattice Hilbert Fock space. -/
noncomputable def boundedPeierlsBondHamiltonian (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) [NeZero ℏ] (x y : Site) (A : ℂ) :
    Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site) :=
  boundedOneBodyOperator (K.peierlsBondHamiltonian ℏ q x y A)

/-- The Peierls derivative/current equivalence survives the finite-dimensional bounded transport. -/
theorem hasAlgebraicDerivAt_boundedPeierlsBondHamiltonian_zero
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) [NeZero ℏ] (x y : Site) :
    HasAlgebraicDerivAt (boundedPeierlsBondHamiltonian K ℏ q x y)
      (-boundedBondCurrent ℏ q K x y) 0 := by
  change HasAlgebraicDerivAt
    (fun A => boundedOneBodyOperator (Site := Site) (K.peierlsBondHamiltonian ℏ q x y A))
    (-boundedOneBodyOperator (K.oneParticleBondCurrent ℏ q x y)) 0
  rw [← map_neg, ← K.peierlsBondCurrentOperator_zero ℏ q x y]
  exact (K.hasAlgebraicDerivAt_peierlsBondHamiltonian ℏ q x y 0).map
    (boundedOneBodyOperator (Site := Site)).toLinearMap

/-- Reversing a bond negates its bounded current observable. -/
theorem boundedBondCurrent_swap (ℏ q : ℂ) [NeZero ℏ] (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (x y : Site) :
    boundedBondCurrent ℏ q K y x = -boundedBondCurrent ℏ q K x y := by
  simp only [boundedBondCurrent, LinearMap.oneParticleBondCurrent_eq_smul_bondOperator,
    K.bondOperator_swap x y, smul_neg, map_neg]

/-- A site relabeling that preserves the hopping amplitudes fixes the full
finite fermionic hopping Hamiltonian, not only its one-particle matrix. -/
theorem boundedOneBodyOperator_siteCovariance
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (p : Equiv.Perm Site)
    (Φ : (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)) →ₗ[ℂ]
      (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)))
    (hK : ∀ x y, K.toFinsuppMatrix (p x) (p y) = K.toFinsuppMatrix x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (p x) (p y))) :
    Φ (boundedOneBodyOperator K) = boundedOneBodyOperator K := by
  have expand : boundedOneBodyOperator K =
      ∑ x : Site, ∑ y : Site, K.toFinsuppMatrix x y • boundedOneBodyOperator (Finsupp.matrixUnit x y) := by
    simpa only [LinearMap.toFinsuppMatrix, Matrix.of_apply, map_sum, map_smul] using
      congrArg (fun A => boundedOneBodyOperator (Site := Site) A) (Finsupp.eq_sum_matrixUnit K)
  rw [expand]
  simp only [map_sum, map_smul, hUnit]
  refine Fintype.sum_equiv p _ _ ?_
  intro x
  refine Fintype.sum_equiv p _ _ ?_
  intro y
  rw [hK x y]

/-- Every finite site permutation has a unitary implementation on the full
fermionic occupation Hilbert space, conjugating the bounded second quantization
of each one-particle matrix unit to the relabeled unit. The implementation is
the existing exterior lift of the coordinate-basis isometry, so fermionic
ordering signs are included rather than replaced by a bare occupation permutation. -/
theorem exists_unitary_sitePermutation
    (p : Equiv.Perm Site) :
    ∃ W : Common.FiniteHilbertFock (Occupation Site) ≃ₗᵢ[ℂ] Common.FiniteHilbertFock (Occupation Site),
      ∀ x y : Site, W.conjStarAlgEquiv (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
        boundedOneBodyOperator (Finsupp.matrixUnit (p x) (p y)) := by
  let b₀ : Module.Basis Site ℂ (Site →₀ ℂ) := Finsupp.basisSingleOne
  let b := EuclideanSpace.basisFun Site ℂ
  let j : (Site →₀ ℂ) ≃ₗ[ℂ] Common.FiniteHilbertFock Site :=
    Common.finiteHilbertFockEquiv
  let e := b.equiv b p
  let f : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
    (Finsupp.domLCongr p : (Site →₀ ℂ) ≃ₗ[ℂ] (Site →₀ ℂ)).toLinearMap
  have hj (i : Site) : j (b₀ i) = b i := by
    change Common.finiteHilbertFockEquiv (Common.basisState i) =
      Common.finiteHilbertBasisState i
    exact Common.finiteHilbertFockEquiv_basisState i
  have hket (i : Site) : f (Finsupp.single i (1 : ℂ)) = Finsupp.single (p i) (1 : ℂ) :=
    Finsupp.domLCongr_single p i (1 : ℂ)
  have hf : e.toLinearEquiv.toLinearMap.comp j.toLinearMap = j.toLinearMap.comp f := by
    apply b₀.ext
    intro i
    change e (j (b₀ i)) = j (f (b₀ i))
    have hi : f (b₀ i) = b₀ (p i) := hket i
    rw [hj i, hi, hj (p i)]
    exact b.equiv_apply_basis b p i
  refine ⟨AlgebraicFock.finiteHilbertMap b b e, ?_⟩
  intro x y
  apply AlgebraicFock.finiteHilbertMap_conj_dGamma_of_basis b₀ b j.toLinearMap hj e f hf
  intro w
  change Finsupp.domLCongr (R := ℂ) p (Finsupp.single x (w y)) =
    Finsupp.single (p x) (Finsupp.domLCongr (R := ℂ) p w (p y))
  have hy : Finsupp.domLCongr (R := ℂ) p w (p y) = w y := by
    change w (p.symm (p y)) = w y
    rw [Equiv.symm_apply_apply]
  rw [Finsupp.domLCongr_single, hy]

end FiniteLattice

end
end Lattice
end Fermionic
end SecondQuantization
