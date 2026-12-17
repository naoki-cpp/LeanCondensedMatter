import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.DysonSeries
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

set_option linter.style.header false

/-!
# Free-Gibbs Wick expansion and its ordered integrals

## Free-Gibbs Wick expansion for fixed external insertions

The mixed-time atomic product of free fermionic field operators has the same
finite-temperature Gibbs expectation as the full pairing sum entering the
fixed-external Wick diagrams. The mixed-order fermionic sign and the quartic
vertex weights are kept explicit; the Dyson sign and time integration are
separate downstream operations.

The expectation uses the generic normalized free finite Gibbs functional at μ = 0.
The pointwise identity concerns the mixed-time atomic operator product, rather than
an interacting Gibbs state or a time-ordered product of composite quartic operators.

## Integrated free-Gibbs mixed-atomic Dyson coefficient

The pointwise free-Gibbs Wick-pairing identity is integrated over the ordered
interaction-time simplex. Chamberwise measurable local boundedness of each
Dyson-signed diagram integrand allows the finite diagram sum to be exchanged
with the integral, without incorrectly assuming global continuity across
external/interaction time crossings.

The operator-side coefficient is defined using the existing mixed-time atomic
field family. The equality with the time-ordered product of full
interaction-picture quartic vertices and external fields is established in
`InteractionPictureVertexDyson`, downstream of this module. The physical vertex
product is owned by the imaginary-time layer; its integrated coefficient
is defined here independently of the vacuum Cauchy decomposition.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Fixed-time Wick expansion for a stable mixed sequence of one-legged external
events and arbitrary interaction leg families. The parity witness concerns the
total number of atomic legs, not a uniform interaction width. The global
ordering sign can be supplied by the relative event shuffle. -/
theorem finiteGibbsExpectation_mixedEventSequence_eq_sum_pairingOn
    {E n m : ℕ} (size : (Fin (2 * E) ⊕ Fin n) → ℕ)
    (legs : ∀ e, Fin (size e) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (h : (∑ e, size e) = 2 * m) :
    let order := externalInsertionMixedEventOrder externalTime σ
    let t := Sum.elim externalTime σ ∘ order
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (Common.sequenceInteractionPicture (fermionEnergy ε)
        (Common.fieldVertexOperator create annihilate legs) order t) =
      ∑ p : PairingOn (Lex (Σ i : Fin (2 * E + n), Fin (size (order i)))),
        p.evaluation (p.weight .fermion)
          (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
            ⟨t (ofLex a).1, legs (order (ofLex a).1) (ofLex a).2⟩
            ⟨t (ofLex b).1, legs (order (ofLex b).1) (ofLex b).2⟩) := by
  intro order t
  exact finiteGibbsExpectation_sequenceInteractionPicture_eq_sum_pairingOn
    legs ε β μ order
    (FiniteIndex.dependentBlockOrderIso (fun i => size (order i))
      ((Equiv.sum_comp order size).trans h)) t

/-- Reindex a fixed-external diagram by its interaction-label sequence and its
pairing in the actual mixed-time atomic field order. -/
private noncomputable def fixedExternalInsertionWickDiagramEquivMixedData
    {E n : ℕ} (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    FixedExternalInsertionWickDiagram Mode E n externalLabel ≃
      (Fin n → QuarticVertexLabel Mode) × Pairing (2 * n + E) := by
  let coords : ExternalInsertionWickDiagram Mode E n ≃ _ :=
    ExternalInsertionDiagram.equivData.trans (Equiv.prodAssoc _ _ _)
  -- Restrict the canonical data equivalence to the specified external labels.
  exact (coords.subtypeEquivOfSubtype (p := fun x => x.1 = externalLabel)).trans <|
    (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = externalLabel)).trans <|
    (Equiv.uniqueProd _ {a // a = externalLabel}).trans <|
      Equiv.prodCongr
        (Equiv.arrowCongr (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i))
          (Equiv.refl (QuarticVertexLabel Mode)))
        (PairingOn.transportEquiv (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ))

/-- The fixed-external Wick-diagram sum is the vertex-weighted zero-μ finite Gibbs
expectation of the mixed-time atomic operator product, with the fermionic
permutation sign restoring the canonical external/interaction leg order. -/
theorem sum_fixedExternalInsertionWickDiagram_fixedTimeAmplitude_eq_mixedAtomicExpectation
    {E n : ℕ} (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    (∑ d : FixedExternalInsertionWickDiagram Mode E n externalLabel,
      d.1.fixedTimeAmplitude ε β g externalTime σ) =
      externalInsertionMixedAtomicOrderSign externalTime σ *
        ∑ q : Fin n → QuarticVertexLabel Mode,
          (∏ i : Fin n, g (q i)) *
            Common.finiteGibbsExpectation (fermionEnergy ε) β
              (List.prod (List.ofFn (fun p : Fin (2 * (2 * n + E)) =>
                timedFieldOperator ε
                  (externalInsertionMixedTimeOrderedAtomicFieldFamily
                    externalLabel externalTime q σ p)))) := by
  classical
  let sign := externalInsertionMixedAtomicOrderSign externalTime σ
  let F : ((Fin n → QuarticVertexLabel Mode) × Pairing (2 * n + E)) → ℂ :=
    fun x => sign * (∏ i : Fin n, g (x.1 i)) *
      x.2.evaluation (x.2.weight Common.Statistics.fermion)
        (externalInsertionMixedTimeOrderedAtomicPairValue ε β
          externalLabel externalTime x.1 σ)
  refine (Fintype.sum_equiv
    (fixedExternalInsertionWickDiagramEquivMixedData externalLabel externalTime σ)
    _ F ?_).trans ?_
  · intro d
    have hweight : d.1.vertexWeight g = ∏ i : Fin n, g (d.1.vertexLabelSequence i) :=
      (Equiv.prod_comp (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i)).symm
        (fun v => g (d.1.vertexLabel v))).symm
    simp only [ExternalInsertionWickDiagram.fixedTimeAmplitude,
      ExternalInsertionWickDiagram.mixedPairingValue, hweight, d.2]
    rfl
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hwick := grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairingOn
    ε β 0 (OrderIso.refl (Fin (2 * (2 * n + E))))
    (externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime q σ)
  simp only [sub_zero] at hwick
  dsimp only [F]
  rw [← mul_assoc, ← Finset.mul_sum]
  exact congrArg (fun z : ℂ => sign * (∏ i, g (q i)) * z) hwick.symm

/-- Order-n Dyson coefficient of full interaction-picture quartic
vertices inserted among a fixed family of external fermionic fields.

The Gibbs state is the normalized grand-canonical finite Gibbs expectation
with explicit μ; physical imaginary-time evolution remains at ε. The Dyson (-1)^n
factor is distinct from the fermionic mixed-time ordering sign. -/
noncomputable def externalInsertionVertexDysonCoefficient {E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (fun σ => (-1 : ℂ) ^ n *
      ∑ q : Fin n → QuarticVertexLabel Mode,
        (∏ i : Fin n, g (q i)) *
          Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            (externalInsertionMixedTimeOrderedVertexComp
              ε externalLabel externalTime q σ))

/-- Physical-H Dyson coefficients at explicit μ are transported to the effective
dispersion with a scalar independent of the integration coordinates and order. -/
theorem externalInsertionVertexDysonCoefficient_eq_shiftedDispersion {E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    externalInsertionVertexDysonCoefficient ε β μ g externalLabel externalTime n =
      externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime *
        externalInsertionVertexDysonCoefficient
          (fun k => ε k - μ) β 0 g externalLabel externalTime n := by
  unfold externalInsertionVertexDysonCoefficient
  simp only [sub_zero]
  rw [← intervalIntegral.orderedSimplexIntegral_smul]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro σ
  rw [mul_left_comm (externalFieldFamilyChemicalPotentialFactor μ externalLabel externalTime)
    ((-1 : ℂ) ^ n)]
  apply congrArg (fun z : ℂ => (-1 : ℂ) ^ n * z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [externalInsertionMixedTimeOrderedVertexComp_eq_shiftedDispersion ε μ]
  simp only [map_smul, smul_eq_mul]
  ring

/-- Order-n Dyson coefficient of the explicitly mixed-time-ordered atomic
grand-canonical Gibbs operator product, including the fermionic atomic-order sign and
the vertex couplings. The Dyson (-1)^n factor is independent of the
mixed-time reordering sign. Its physical time evolution uses ε, and its
thermal occupation weight uses ε - μ. -/
noncomputable def externalInsertionMixedAtomicDysonCoefficient {E : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (fun σ =>
      (-1 : ℂ) ^ n *
        (externalInsertionMixedAtomicOrderSign externalTime σ *
          ∑ q : Fin n → QuarticVertexLabel Mode,
            (∏ i : Fin n, g (q i)) *
              Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
                (List.prod (List.ofFn
                    (fun p : Fin (2 * (2 * n + E)) =>
                      timedFieldOperator ε
                        (externalInsertionMixedTimeOrderedAtomicFieldFamily
                          externalLabel externalTime q σ p))))))

/-- At μ = 0, the mixed-atomic grand-canonical Dyson coefficient equals the existing
integrated fixed-external Wick-diagram coefficient at every perturbative
order. The finite-sum/integral interchange follows from the proved
chamberwise regularity of each diagram's Dyson integrand. -/
theorem externalInsertionMixedAtomicDysonCoefficient_eq_externalInsertionDysonCoefficient
    {E : ℕ} (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (n : ℕ) :
    externalInsertionMixedAtomicDysonCoefficient
        ε β 0 g externalLabel externalTime n =
      externalInsertionDysonCoefficient
        ε β g externalLabel externalTime n := by
  classical
  refine (intervalIntegral.orderedSimplexIntegral_congr ?_).trans
    (intervalIntegral.orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded
      Finset.univ n β
      (fun d : FixedExternalInsertionWickDiagram Mode E n externalLabel =>
        d.1.dysonFixedTimeAmplitude ε β g externalTime)
      (fun d _ => d.1.measurableLocallyBounded_dysonFixedTimeAmplitude ε β g externalTime))
  intro σ
  simp only [sub_zero, ExternalInsertionWickDiagram.dysonFixedTimeAmplitude,
    ← Finset.mul_sum, sum_fixedExternalInsertionWickDiagram_fixedTimeAmplitude_eq_mixedAtomicExpectation]

end Fermionic
end SecondQuantization
