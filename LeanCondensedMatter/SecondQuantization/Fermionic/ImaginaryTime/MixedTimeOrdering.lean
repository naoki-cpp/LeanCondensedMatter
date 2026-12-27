import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents
import LeanCondensedMatter.Math.Combinatorics.Order.LegOrder
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField

set_option linter.style.header false

/-!
# Fermionic realization of mixed event order

`Combinatorics.stableEventOrder` orders two finite families. The event product
allows arbitrary fixed particle-number-conserving vertex arity. Only external
inversions contribute to the sign, since every interaction has even parity;
`sourceOrderSign` therefore uses only the external order.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open Combinatorics (legOrderPerm legOrderPerm_sign legOrderPerm_sign_of_even_blocks stableEventOrder_two_zero)

variable {Mode : Type*} [LinearOrder Mode]

/-- Fermionic sign of the stable permutation of the external fields. Even-width
interaction vertices do not contribute to this sign, by `legOrderPerm_sign`. -/
noncomputable def sourceOrderSign {E : ℕ} (externalTime : Fin (2 * E) → ℝ) : ℂ :=
  ((Equiv.Perm.sign
    (legOrderPerm (r := 0) externalTime (Fin.elim0 : Fin 0 → ℝ)) : ℤ) : ℂ)

/-- Signed mixed-time-ordered interaction-picture vertex product, with the fermionic sign from
restoring the fixed external/interaction atomic order. -/
noncomputable def sourceVertexProduct {E n k : ℕ}
    (ε : Mode → ℝ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  sourceOrderSign externalTime •
    ((Combinatorics.stableEventOrder externalTime σ).map
      (vertexEventOperator ε externalLabel externalTime q σ)).prod

/-- The signed elementary product of contiguous even source blocks equals the
stable product of whole blocks and interaction vertices. Each block is a
noncommutative word in its original slots; there is no operator-commutation
assumption, including at equal times. -/
theorem sourceVertexProduct_eq_evenBlockProduct {E n k r : ℕ}
    (ε : Mode → ℝ) (labels : Fin (2 * E) → FieldLabel Mode)
    (owner : Fin (2 * E) → Fin k) (hmono : Monotone owner)
    (heven : ∀ v, 2 ∣ Fintype.card {i // owner i = v})
    (time : Fin k → ℝ) (q : Fin n → NumberConservingVertexLabel Mode r) (σ : Fin n → ℝ) :
    sourceVertexProduct ε labels (time ∘ owner) q σ =
      ((Combinatorics.stableEventOrder time σ).map fun e =>
        ((Combinatorics.sourceEventBlock owner e).map
          (vertexEventOperator ε labels (time ∘ owner) q σ)).prod).prod := by
  have hs : sourceOrderSign (time ∘ owner) = 1 := by
    unfold sourceOrderSign
    rw [legOrderPerm_sign_of_even_blocks (r := 0) owner hmono heven time (Fin.elim0 : Fin 0 → ℝ)]
    simp
  rw [sourceVertexProduct, hs, one_smul, Combinatorics.stableEventOrder_expandSourceEvent owner hmono,
    List.map_flatMap]
  simp only [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def]

/-- A uniform energy shift contributes exactly the product of the external field
factors. The number-conserving interaction vertices and the ordering sign are unchanged. -/
theorem sourceVertexProduct_eq_shiftedDispersion {E n k : ℕ}
    (ε : Mode → ℝ) (μ : ℝ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    sourceVertexProduct ε externalLabel externalTime q σ =
      externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime •
        sourceVertexProduct
          (fun k => ε k - μ) externalLabel externalTime q σ := by
  let a : (Fin (2 * E) ⊕ Fin n) → ℂ
    | .inl e => externalFieldChemicalPotentialFactor μ (externalTime e) (externalLabel e)
    | .inr _ => 1
  have hevent (e : (Fin (2 * E) ⊕ Fin n)) :
      vertexEventOperator ε externalLabel externalTime q σ e =
        a e • vertexEventOperator
          (fun k => ε k - μ) externalLabel externalTime q σ e := by
    cases e with
    | inl e =>
        exact externalFieldOperator_eq_shiftedDispersion ε μ
          (externalTime e) (externalLabel e)
    | inr v =>
        change Common.interactionPicture (fermionEnergy ε) (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg (q v))
          (σ v) = (1 : ℂ) • Common.interactionPicture
            (fermionEnergy (fun k => ε k - μ)) (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg (q v)) (σ v)
        rw [one_smul]
        exact Common.interactionPicture_numberConservingVertex_sub_chemicalPotential
          (fun η => Common.heisenbergEvolve (Common.diagonalEvolutionEquiv (fermionEnergy η)) (σ v))
          create annihilate ε μ (σ v) (q v)
          (fun η => imaginaryTimeEvolve_create η (σ v))
          (fun η => imaginaryTimeEvolve_annihilate η (σ v))
  have hscalar :
      ((Combinatorics.stableEventOrder externalTime σ).map a).prod =
        externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime := by
    rw [Combinatorics.prod_stableEventOrder, Fintype.prod_sum_type]
    simp [a, externalFieldFamilyChemicalPotentialFactor]
  unfold sourceVertexProduct
  rw [funext hevent]
  rw [List.prod_hom₂ _ (fun (c : ℂ) (T : Module.End ℂ (OccupationFock Mode)) => c • T)
    mul_smul_mul_comm (one_smul _ _) a _, hscalar,
    smul_comm (sourceOrderSign externalTime)]

/-- Exchange prefactor from reversing the two odd fermionic external fields in stable order. -/
noncomputable def twoPointExternalOrderSign (τ τ' : ℝ) : ℂ :=
  @ite ℂ (τ < τ') (Classical.propDecidable _)
    (Common.Statistics.fermion.zetaInt : ℂ) 1

/-- Fermionic mixed time-ordered operator product: compose operators in stable event order
and multiply by the external-field exchange sign. -/
noncomputable def mixedTimeOrderedVertexComp {n k : ℕ} (ε : Mode → ℝ) (i j : Mode)
    (τ τ' : ℝ) (q : Fin n → NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  sourceVertexProduct (E := 1) ε
    (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') q σ

/-- The general atomic-order sign specializes to the two-point external-field
exchange sign, independently of the interaction times. -/
theorem sourceOrderSign_twoPoint
    (τ τ' : ℝ) :
    sourceOrderSign (E := 1) (twoPointExternalTimes τ τ') =
      twoPointExternalOrderSign τ τ' := by
  classical
  rw [sourceOrderSign, legOrderPerm_sign]
  change ((((-1 : ℤˣ) ^ (∑ a : Fin 2, ∑ b : Fin 2,
    if a.val < b.val ∧ twoPointExternalTimes τ τ' a < twoPointExternalTimes τ τ' b
    then 1 else 0)) : ℤ) : ℂ) = _
  simp only [Fin.sum_univ_two]
  by_cases h : τ < τ' <;> simp [h, twoPointExternalOrderSign, Common.Statistics.zetaInt]

/-- The external-field factor relating physical-H evolution to evolution at the
effective grand-canonical dispersion ε − μ. -/
noncomputable def twoPointChemicalPotentialFactor (μ τ τ' : ℝ) : ℂ :=
  Complex.exp ((μ : ℂ) * ((τ' : ℂ) - (τ : ℂ)))

/-- The two-point chemical potential factor is exactly the product of the
two physical external-field factors. -/
theorem externalFieldFamilyChemicalPotentialFactor_twoPoint {M : Type*}
    (μ τ τ' : ℝ) (i j : M) :
    externalFieldFamilyChemicalPotentialFactor μ
      (Common.twoPointExternalLabels i j) (twoPointExternalTimes τ τ') =
        twoPointChemicalPotentialFactor μ τ τ' := by
  rw [externalFieldFamilyChemicalPotentialFactor, Fin.prod_univ_two,
    Common.twoPointExternalLabels_zero, Common.twoPointExternalLabels_one,
    twoPointExternalTimes_zero, twoPointExternalTimes_one]
  change Complex.exp (-(τ : ℂ) * (μ : ℂ)) * Complex.exp ((τ' : ℂ) * (μ : ℂ)) = _
  rw [← Complex.exp_add, twoPointChemicalPotentialFactor]
  congr 1
  ring

/-- Shifting the free dispersion by μ changes the complete mixed-event operator
product only by the two external field factors. In particular, interaction times
and equal-time conventions are unchanged. -/
theorem mixedTimeOrderedVertexComp_eq_shiftedDispersion
    {n k : ℕ} (ε : Mode → ℝ) (μ : ℝ) (i j : Mode) (τ τ' : ℝ)
    (q : Fin n → NumberConservingVertexLabel Mode k) (σ : Fin n → ℝ) :
    mixedTimeOrderedVertexComp ε i j τ τ' q σ =
      twoPointChemicalPotentialFactor μ τ τ' •
        mixedTimeOrderedVertexComp (fun k => ε k - μ) i j τ τ' q σ := by
  unfold mixedTimeOrderedVertexComp
  rw [sourceVertexProduct_eq_shiftedDispersion,
    externalFieldFamilyChemicalPotentialFactor_twoPoint]

/-- With no interaction vertices, the mixed event product is the stable two-field product,
including at ties. The symmetric convention instead subtracts half the exchange bracket. -/
theorem mixedTimeOrderedVertexComp_zero {k : ℕ} (ε : Mode → ℝ) (i j : Mode)
    (q : Fin 0 → NumberConservingVertexLabel Mode k) (σ : Fin 0 → ℝ) (τ τ' : ℝ) :
    mixedTimeOrderedVertexComp ε i j τ τ' q σ =
      stableTimeOrderedProduct (-1) τ τ'
        (externalFieldOperator ε τ (.annihilation i)) (externalFieldOperator ε τ' (.creation j)) := by
  rw [mixedTimeOrderedVertexComp, sourceVertexProduct,
    sourceOrderSign_twoPoint, stableEventOrder_two_zero]
  by_cases h : τ < τ' <;>
    simp [stableTimeOrderedProduct, twoPointExternalOrderSign, h,
      vertexEventOperator]

/-- The stable two-point ordering retains half the CAR contact term at a tie in the same
mode. There is no correction at distinct times or between distinct modes. -/
theorem mixedTimeOrderedVertexComp_zero_eq_symmetric_add_contact {k : ℕ} (ε : Mode → ℝ) (i j : Mode) (τ τ' : ℝ)
    (q : Fin 0 → NumberConservingVertexLabel Mode k) (σ : Fin 0 → ℝ) :
    mixedTimeOrderedVertexComp ε i j τ τ' q σ =
      symmetricTimeOrderedExternalFields ε (.annihilation i) (.creation j) τ τ' +
        if τ = τ' ∧ i = j then (2⁻¹ : ℂ) • LinearMap.id else 0 := by
  rw [mixedTimeOrderedVertexComp_zero, stableTimeOrderedProduct_eq_symmetric_add,
    symmetricTimeOrderedExternalFields]
  congr 1
  by_cases h : τ = τ'
  · subst τ'
    have hc := qCommutator_timedFieldOperator ε ⟨τ, .annihilation i⟩ ⟨τ, .creation j⟩
    simp only [Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, timedFieldOperator] at hc
    simp only [ite_true, hc, true_and]
    by_cases hij : i = j
    · subst j
      simp [timedFieldCommutatorCoeff, FieldLabel.exchangeValue,
        FieldLabel.energyShift, mul_neg, ← Complex.exp_add]
    · simp [timedFieldCommutatorCoeff, FieldLabel.exchangeValue, hij]
  · simp [h]

end Fermionic
end SecondQuantization
