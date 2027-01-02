import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian

set_option linter.style.header false

/-!
# One-body vertices in the fermionic Dyson expansion

A vertex with one creation and one annihilation operator lifts a one-particle matrix
to Fock space. The commutator with an annihilation operator recovers a row of that matrix.
-/

namespace SecondQuantization.Fermionic

open Common

variable {Mode : Type*}

/-- Matrix element of a one-body vertex in creation-annihilation order. -/
def oneBodyVertex (V : Matrix Mode Mode ℂ) (q : NumberConservingVertexLabel Mode 1) : ℂ :=
  V (q.creationModes 0) (q.annihilationModes 0)

variable [LinearOrder Mode] [Fintype Mode]

/-- Summing the one-body vertex over the two mode labels gives additive second quantization. -/
theorem ladderInteractionOn_oneBodyVertex (V : Matrix Mode Mode ℂ) :
    ladderInteractionOn Finset.univ create annihilate NumberConservingVertexLabel.localLeg
      (oneBodyVertex V) = AlgebraicFock.occupationDgamma (fun i j => V i j) := by
  let e : NumberConservingVertexLabel Mode 1 ≃ Mode × Mode :=
    ⟨fun q => (q.creationModes 0, q.annihilationModes 0),
      fun p => ⟨fun _ => p.1, fun _ => p.2⟩,
      fun q => by
        cases q
        dsimp only
        congr 1 <;> funext i <;> rw [Fin.eq_zero i],
      fun _ => rfl⟩
  rw [ladderInteractionOn, AlgebraicFock.occupationDgamma_eq_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun q => ?_
  change oneBodyVertex V q • (create (q.creationModes 0) * (annihilate (q.annihilationModes 0) * 1)) = _
  rw [mul_one]
  rfl

/-- The annihilation commutator of a perturbed quadratic Hamiltonian is linear in the fields.
The identity holds for complex coupling without a self-adjointness assumption. -/
theorem annihilate_commutator_oneBody (ε : Mode → ℝ) (V : Matrix Mode Mode ℂ) (lam : ℂ) (i : Mode) :
    let H := freeHamiltonian ε + lam • ladderInteractionOn Finset.univ create annihilate
      NumberConservingVertexLabel.localLeg (oneBodyVertex V)
    annihilate i * H - H * annihilate i =
      ∑ k, (Matrix.diagonal (fun l => (ε l : ℂ)) + lam • V) i k • annihilate k := by
  intro H
  let K := Matrix.diagonal (fun l => (ε l : ℂ)) + lam • V
  have hfree : freeHamiltonian ε = ∑ j, (ε j : ℂ) • numberOperator j := by
    refine Finsupp.basisSingleOne.ext fun n => ?_
    change freeHamiltonian ε (basisState n) = (∑ j, (ε j : ℂ) • numberOperator j) (basisState n)
    simp only [freeHamiltonian_basisState, fermionEnergy_eq_sum, Complex.ofReal_sum,
      Finset.sum_smul, LinearMap.sum_apply, LinearMap.smul_apply, numberOperator_basisState,
      smul_ite, smul_zero, Finset.sum_ite_mem_eq]
  have hH : H = ∑ j, ∑ k, K j k • (create j * annihilate k) := by
    simp only [H, K, hfree, ladderInteractionOn_oneBodyVertex, AlgebraicFock.occupationDgamma_eq_sum,
      Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, add_smul, ite_smul, zero_smul,
      smul_eq_mul, mul_smul, Finset.sum_add_distrib, Fintype.sum_ite_eq,
      create_comp_annihilate_eq_numberOperator, Finset.smul_sum]
  have h (j k : Mode) :
      annihilate i * (create j * annihilate k) - create j * annihilate k * annihilate i =
        if i = j then annihilate k else 0 := exchangeAlgebra.annihilate_bilinear i j k
  rw [hH]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, h, smul_ite, smul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Fintype.sum_ite_eq]
  rfl

end SecondQuantization.Fermionic
