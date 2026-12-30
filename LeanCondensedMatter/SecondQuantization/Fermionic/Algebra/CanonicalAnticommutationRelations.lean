import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel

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

/-! ## Exchange-algebra instance and occupation projector -/

/-- The fermionic exchange algebra. -/
noncomputable def exchangeAlgebra :
    Common.ExchangeAlgebra Common.Statistics.fermion Mode (Module.End ℂ (OccupationFock Mode)) where
  annihilate := annihilate
  create := create
  annihilate_create i j := by
    simpa [Module.End.one_eq_id] using anticomm_annihilate_create i j
  annihilate_annihilate i j := by
    simpa using anticomm_annihilate_annihilate i j
  create_create i j := by
    simpa using anticomm_create_create i j

/-- The signed fermionic ladder representation recovers the order-independent occupation
projector: `cᵢ† cᵢ = Nᵢ`. -/
theorem create_comp_annihilate_eq_numberOperator (i : Mode) :
    create i * annihilate i = numberOperator i := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  change create i (annihilate i (basisState n)) = numberOperator i (basisState n)
  rw [numberOperator_basisState]
  by_cases hi : i ∈ n
  · have h := LinearMap.congr_fun (anticomm_annihilate_create i i) (basisState n)
    simpa only [ScalarExchange.qCommutator_apply, create_basisState_of_mem hi,
      map_zero, neg_one_smul, sub_neg_eq_add, zero_add, ↓reduceIte, LinearMap.id_apply, hi] using h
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

open Common in
/-- An interaction with equally many creation and annihilation operators at each
vertex preserves particle number, for any finite support and arbitrary coefficients. -/
theorem totalNumberOperator_commutes_ladderInteractionOn {r : ℕ}
    (s : Finset (NumberConservingVertexLabel Mode r))
    (g : NumberConservingVertexLabel Mode r → ℂ) :
    Commute (totalNumberOperator (Mode := Mode))
      (ladderInteractionOn s create annihilate NumberConservingVertexLabel.localLeg g) := by
  let N := totalNumberOperator (Mode := Mode)
  have hleg (l : LadderLabel Mode) :
      ⁅N, l.ladderOperator create annihilate⁆ =
        (l.energyShift (fun _ => 1) : ℂ) • l.ladderOperator create annihilate := by
    cases l <;> simp [N, lie_totalNumberOperator_create, lie_totalNumberOperator_annihilate]
  have hword {n : ℕ} (f : Fin n → LadderLabel Mode) :
      ⁅N, ladderProduct create annihilate (List.ofFn f)⁆ =
        (LadderLabel.totalEnergyShift (fun _ => 1) f : ℂ) •
          ladderProduct create annihilate (List.ofFn f) := by
    induction n with
    | zero => simp [ladderProduct, LadderLabel.totalEnergyShift, Ring.lie_def]
    | succ n ih =>
      have hmul (x y : Module.End ℂ (OccupationFock Mode)) :
          ⁅N, x * y⁆ = ⁅N, x⁆ * y + x * ⁅N, y⁆ := by
        simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel]
      simp only [ladderProduct, List.ofFn_succ, List.map_cons, List.prod_cons] at ih ⊢
      rw [hmul, hleg, ih, smul_mul_assoc, mul_smul_comm, ← add_smul, ← Complex.ofReal_add]
      simp only [LadderLabel.totalEnergyShift, Fin.sum_univ_succ]
  unfold ladderInteractionOn
  apply Commute.sum_right
  intro q _
  apply Commute.smul_right
  rw [commute_iff_lie_eq, hword, q.totalEnergyShift_const, Complex.ofReal_zero, zero_smul]

end Fermionic
end SecondQuantization
