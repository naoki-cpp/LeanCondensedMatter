import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra

set_option linter.style.header false

/-!
# The canonical anticommutation relations

This module transports the exterior canonical anticommutation relations (CAR) to the fermionic
occupation creation and annihilation operators defined in `CreationAnnihilation.lean` through
the existing algebra equivalence. The occupation ordering supplies coordinates, not a second
proof of the CAR:

* `{aᵢ, aⱼ} = 0` (`anticomm_annihilate_annihilate`)
* `{aᵢ†, aⱼ†} = 0` (`anticomm_create_create`)
* `{aᵢ, aⱼ†} = δᵢⱼ` (`anticomm_annihilate_create`)

The endpoint theorems state these relations directly through the canonical `ζ = -1`
`ScalarExchange.qCommutator`; this module does not define a second raw anticommutator operator.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode]

/-! ## Transport of the exterior CAR -/

theorem anticomm_create_create (i j : Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (create i) (create j) = 0 := by
  let b : Module.Basis Mode ℂ (Mode →₀ ℂ) := Finsupp.basisSingleOne
  have h := congrArg (AlgebraicFock.occupationConjugate b)
    (AlgebraicFock.create_comp_add_swap (Mode →₀ ℂ) (b i) (b j))
  simpa only [map_add, map_mul, map_zero, AlgebraicFock.occupationConjugate_create,
    ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add] using h

/-- Creating twice in a mode is zero. -/
theorem create_comp_self (i : Mode) : create i * create i = 0 := by
  let b : Module.Basis Mode ℂ (Mode →₀ ℂ) := Finsupp.basisSingleOne
  simpa only [map_mul, map_zero, AlgebraicFock.occupationConjugate_create] using
    congrArg (AlgebraicFock.occupationConjugate b)
      (AlgebraicFock.create_comp_self (Mode →₀ ℂ) (b i))

theorem anticomm_annihilate_annihilate (i j : Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (annihilate i) (annihilate j) = 0 := by
  let b : Module.Basis Mode ℂ (Mode →₀ ℂ) := Finsupp.basisSingleOne
  have h := congrArg (AlgebraicFock.occupationConjugate b)
    (AlgebraicFock.annihilateDual_comp_add_swap (Mode →₀ ℂ) (b.coord i) (b.coord j))
  simpa only [map_add, map_mul, map_zero, AlgebraicFock.occupationConjugate_annihilateDual,
    ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add] using h

/-- Annihilating twice in a mode is zero. -/
theorem annihilate_comp_self (i : Mode) : annihilate i * annihilate i = 0 := by
  let b : Module.Basis Mode ℂ (Mode →₀ ℂ) := Finsupp.basisSingleOne
  simpa only [map_mul, map_zero, AlgebraicFock.occupationConjugate_annihilateDual] using
    congrArg (AlgebraicFock.occupationConjugate b)
      (AlgebraicFock.annihilateDual_comp_self (Mode →₀ ℂ) (b.coord i))

theorem anticomm_annihilate_create (i j : Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (annihilate i) (create j) =
      if i = j then LinearMap.id else 0 := by
  let b : Module.Basis Mode ℂ (Mode →₀ ℂ) := Finsupp.basisSingleOne
  have h := congrArg (AlgebraicFock.occupationConjugate b)
    (AlgebraicFock.annihilateDual_comp_create_add_swap (Mode →₀ ℂ) (b.coord i) (b j))
  simp only [map_add, map_mul, map_smul, map_one,
    AlgebraicFock.occupationConjugate_create, AlgebraicFock.occupationConjugate_annihilateDual] at h
  rw [ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add]
  by_cases hij : i = j
  · subst j
    simpa [Module.Basis.coord_apply, Module.Basis.repr_self, Module.End.one_eq_id] using h
  · simpa [hij, Ne.symm hij, Module.Basis.coord_apply, Module.Basis.repr_self] using h

/-- **`{cᵢ†, cⱼ} = δᵢⱼ`**: the creation-first mirror of `anticomm_annihilate_create`. -/
theorem anticomm_create_annihilate (i j : Mode) :
    ScalarExchange.qCommutator (-1 : ℂ) (create i) (annihilate j) =
      if i = j then LinearMap.id else 0 := by
  simpa only [ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add,
    add_comm, eq_comm] using anticomm_annihilate_create j i

/-! ## Exchange-algebra instance and occupation projector -/

/-- The fermionic exchange algebra. -/
noncomputable instance exchangeAlgebra :
    Common.ExchangeAlgebra Common.Statistics.fermion Mode (Occupation Mode) where
  annihilate := annihilate
  create := create
  annihilate_create i j := by
    simpa [Common.exchangeCommutator, Common.Statistics.zetaInt_fermion] using
      anticomm_annihilate_create i j
  annihilate_annihilate i j := by
    simpa [Common.exchangeCommutator, Common.Statistics.zetaInt_fermion] using
      anticomm_annihilate_annihilate i j
  create_create i j := by
    simpa [Common.exchangeCommutator, Common.Statistics.zetaInt_fermion] using
      anticomm_create_create i j

/-- The signed fermionic ladder representation recovers the order-independent occupation
projector: `cᵢ† cᵢ = Nᵢ`. -/
theorem create_comp_annihilate_eq_numberOperator (i : Mode) :
    create i * annihilate i = numberOperator i := by
  apply Common.linearMap_ext_basisState
  intro n
  change create i (annihilate i (basisState n)) = numberOperator i (basisState n)
  rw [numberOperator_basisState]
  by_cases hi : i ∈ n
  · rw [ite_eq_left hi]
    have hnotmem : i ∉ removeOccupation i n := Finset.notMem_erase i n
    have heq : insertOccupation i (removeOccupation i n) = n := by
      rw [insertOccupation, removeOccupation, Finset.insert_erase hi]
    rw [annihilate_basisState_of_mem hi, map_smul, create_basisState_of_not_mem hnotmem,
      fermionSign_removeOccupation_of_not_lt (lt_irrefl i), heq, smul_smul,
      fermionSign_sq_complex, one_smul]
  · rw [ite_eq_right hi, annihilate_basisState_of_not_mem hi, map_zero]

/-! ## Total particle number -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Creation increases total particle number by one: `[N, aᵢ†] = aᵢ†`.
This is the commutator form of the existing support selection rule. -/
theorem lie_totalNumberOperator_create (i : Mode) :
    ⁅totalNumberOperator (Mode := Mode), create i⁆ = create i := by
  have hs : Finsupp.CarriesShift
      (fun n : Occupation Mode => (particleNumber n : ℂ)) (create i) 1 := by
    simpa [Function.comp_def] using
      (carriesParticleNumberCharge_create i).map (Int.castAddHom ℂ)
  simpa [totalNumberOperator] using
    (Finsupp.carriesShift_iff_lie_diagonalOperator _ _ _).mp hs

/-- Annihilation decreases total particle number by one: `[N, aᵢ] = -aᵢ`. -/
theorem lie_totalNumberOperator_annihilate (i : Mode) :
    ⁅totalNumberOperator (Mode := Mode), annihilate i⁆ = -annihilate i := by
  have hs : Finsupp.CarriesShift
      (fun n : Occupation Mode => (particleNumber n : ℂ)) (annihilate i) (-1) := by
    simpa [Function.comp_def] using
      (carriesParticleNumberCharge_annihilate i).map (Int.castAddHom ℂ)
  simpa [totalNumberOperator] using
    (Finsupp.carriesShift_iff_lie_diagonalOperator _ _ _).mp hs

end Fermionic
end SecondQuantization
