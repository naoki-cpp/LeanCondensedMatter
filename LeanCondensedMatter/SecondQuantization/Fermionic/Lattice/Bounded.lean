import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.QuantumTheory.PeierlsLattice
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator

set_option linter.style.header false

/-!
# Bounded finite-lattice bridge for fermionic current response

The foundational current is defined on the basis-independent algebraic exterior Fock space over an
arbitrary locally finite lattice. Here the site type is explicitly finite. The canonical site basis
identifies that exterior Fock representation with the occupation-subset representation, and the
finite-Hilbert transport turns every algebraic endomorphism into a bounded operator.

The one-body Lie homomorphism and matrix-unit identities are supplied by the
algebraic Fock finite-Hilbert realization. This module specializes that realization
to hopping Hamiltonians, bond currents, Peierls coupling and site relabeling.

The resulting Hilbert space contains all occupation sectors of the finite site cutoff. No fixed
particle-number sector is required for boundedness because the complete finite-lattice fermionic
Fock space is finite-dimensional. This layer does not take a thermodynamic limit and does not claim
that a current-current susceptibility alone is a complete conductivity formula; observable
variation/contact terms belong to the conductivity-response layer.
-/

namespace SecondQuantization
namespace Fermionic
namespace Lattice

open QuantumTheory.PeierlsPhase

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped BigOperators

noncomputable section

/-- The finite-dimensional Hilbert realization of the full fermionic Fock space on a site type. The
finiteness assumption is introduced by the bounded transport, not by this type abbreviation. -/
abbrev FiniteLatticeHilbertFock (Site : Type*) :=
  Common.FiniteHilbertFock (Occupation Site)

variable {Site : Type*} [LinearOrder Site]

section FiniteLattice

variable [Fintype Site]

/-- Bounded many-particle hopping Hamiltonian on the finite-lattice Hilbert Fock space. -/
noncomputable def boundedHoppingHamiltonian (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site :=
  boundedOneBodyOperator K

/-- Bounded oriented bond-current observable on the finite-lattice Hilbert Fock space. -/
noncomputable def boundedBondCurrent (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (x y : Site) :
    FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site :=
  boundedOneBodyOperator (K.oneParticleBondCurrent ℏ q x y)

/-- Bounded Peierls-coupled link Hamiltonian on the finite-lattice Hilbert Fock space. -/
noncomputable def boundedPeierlsBondHamiltonian (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) (x y : Site) (A : ℂ) :
    FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site :=
  boundedOneBodyOperator (K.peierlsBondHamiltonian ℏ q x y A)

/-- The Peierls derivative/current equivalence survives the finite-dimensional bounded transport. -/
theorem hasAlgebraicDerivAt_boundedPeierlsBondHamiltonian_zero
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) (x y : Site) :
    HasAlgebraicDerivAt (boundedPeierlsBondHamiltonian K ℏ q x y)
      (-boundedBondCurrent ℏ q K x y) 0 := by
  change HasAlgebraicDerivAt
    (fun A => boundedOneBodyOperator (Site := Site) (K.peierlsBondHamiltonian ℏ q x y A))
    (-boundedOneBodyOperator (K.oneParticleBondCurrent ℏ q x y)) 0
  simpa only [LieHom.coe_toLinearMap, map_neg, peierlsBondCurrentOperator_zero] using
    (K.hasAlgebraicDerivAt_peierlsBondHamiltonian ℏ q x y 0).map
      (boundedOneBodyOperator (Site := Site)).toLinearMap

/-- Reversing a bond negates its bounded current observable. -/
theorem boundedBondCurrent_swap (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (x y : Site) :
    boundedBondCurrent ℏ q K y x = -boundedBondCurrent ℏ q K x y := by
  change boundedOneBodyOperator (peierlsCoupling ℏ q • K.bondOperator y x) =
    -boundedOneBodyOperator (peierlsCoupling ℏ q • K.bondOperator x y)
  rw [K.bondOperator_swap x y, smul_neg, map_neg]

/-- The existing finite-lattice hopping Hamiltonian is self-adjoint whenever
its one-particle hopping amplitudes are Hermitian. -/
theorem isSelfAdjoint_boundedHoppingHamiltonian
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (hK : K.HasHermitianAmplitudes) :
    IsSelfAdjoint (boundedHoppingHamiltonian K) := by
  rw [isSelfAdjoint_iff]
  apply AlgebraicFock.star_finiteHilbertOperator_dGamma_of_matrix
  intro i j
  change star (K (Finsupp.single j 1) i) =
    K (Finsupp.single i 1) j
  exact hK i j

/-- The finite hopping Hamiltonian is the amplitude-weighted sum of bounded
second-quantized matrix units. -/
theorem boundedHoppingHamiltonian_eq_sum_matrixUnit (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    boundedHoppingHamiltonian K =
      ∑ x : Site, ∑ y : Site, K.amplitude x y • boundedOneBodyOperator (Finsupp.matrixUnit x y) := by
  change boundedOneBodyOperator K = _
  calc
    boundedOneBodyOperator K =
        boundedOneBodyOperator (∑ x : Site, ∑ y : Site,
          K (Finsupp.single y 1) x • Finsupp.matrixUnit x y) :=
      congrArg (fun A => boundedOneBodyOperator (Site := Site) A) (Finsupp.eq_sum_matrixUnit K)
    _ = _ := by
      simp only [LinearMap.amplitude, map_sum, map_smul]

/-- A site relabeling that preserves the hopping amplitudes fixes the full
finite fermionic hopping Hamiltonian, not only its one-particle matrix. -/
theorem boundedHoppingHamiltonian_siteCovariance
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (p : Equiv.Perm Site)
    (Φ : (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) →ₗ[ℂ]
      (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site))
    (hK : ∀ x y, K.amplitude (p x) (p y) = K.amplitude x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (p x) (p y))) :
    Φ (boundedHoppingHamiltonian K) = boundedHoppingHamiltonian K := by
  rw [boundedHoppingHamiltonian_eq_sum_matrixUnit]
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
    ∃ W : FiniteLatticeHilbertFock Site ≃ₗᵢ[ℂ] FiniteLatticeHilbertFock Site,
      ∀ x y : Site, W.conjStarAlgEquiv (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
        boundedOneBodyOperator (Finsupp.matrixUnit (p x) (p y)) := by
  let b₀ : Module.Basis Site ℂ (Site →₀ ℂ) := Finsupp.basisSingleOne
  let b := Common.finiteHilbertOrthonormalBasis (Config := Site)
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
  have hmatrix (x y : Site) :
      f.comp (Finsupp.matrixUnit x y) = (Finsupp.matrixUnit (p x) (p y)).comp f := by
    apply b₀.ext
    intro z
    change f (Finsupp.matrixUnit x y (Finsupp.single z (1 : ℂ))) =
      Finsupp.matrixUnit (p x) (p y) (f (Finsupp.single z (1 : ℂ)))
    change f (Finsupp.single x ((Finsupp.single z (1 : ℂ)) y)) =
      Finsupp.single (p x) (f (Finsupp.single z (1 : ℂ)) (p y))
    rw [hket z]
    by_cases h : z = y
    · subst z
      simp only [Finsupp.single_eq_same]
      exact hket x
    · have hyz : y ≠ z := Ne.symm h
      have hp : p y ≠ p z := fun heq => hyz (p.injective heq)
      simp [Finsupp.single_eq_of_ne hyz,
        Finsupp.single_eq_of_ne hp]
  refine ⟨AlgebraicFock.finiteHilbertMap b b e, ?_⟩
  intro x y
  exact AlgebraicFock.finiteHilbertMap_conj_dGamma_of_basis b₀ b j.toLinearMap hj
    e f hf (Finsupp.matrixUnit x y) (Finsupp.matrixUnit (p x) (p y))
    (fun w => DFunLike.congr_fun (hmatrix x y) w)


end FiniteLattice

end
end Lattice
end Fermionic
end SecondQuantization
