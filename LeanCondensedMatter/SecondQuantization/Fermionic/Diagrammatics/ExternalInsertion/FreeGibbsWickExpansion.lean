import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.DysonSeries
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude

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

/-- Reindex a fixed-external diagram by its interaction-label sequence and its
pairing in the actual mixed-time atomic field order. -/
private noncomputable def fixedExternalInsertionWickDiagramEquivMixedData
    {E n : ℕ} (externalLabel : Fin (2 * E) → Common.FieldLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    FixedExternalInsertionWickDiagram Mode E n externalLabel ≃
      (Fin n → QuarticVertexLabel Mode) × Pairing (2 * n + E) where
  toFun d := (d.1.vertexLabelSequence, d.1.pairingInMixedOrder externalTime σ)
  invFun x :=
    ⟨{
      externalLabel := externalLabel
      vertexLabel := fun v => x.1 v.1
      pairing := x.2.transport
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm
    }, rfl⟩
  left_inv d := by
    apply Subtype.ext
    apply ExternalInsertionDiagram.ext
    · exact d.2.symm
    · funext _
      rfl
    · change (d.1.pairing.transport
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ)).transport
          (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm =
            d.1.pairing
      exact PairingOn.transport_symm_transport _ _
  right_inv x := by
    obtain ⟨labels, pairing⟩ := x
    apply Prod.ext
    · funext _
      rfl
    · change (pairing.transport
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ).symm).transport
          (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ) = pairing
      exact (PairingOn.transportEquiv
        (externalInsertionMixedTimeAmbientPositionEquiv externalTime σ)).apply_symm_apply pairing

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
  let e := fixedExternalInsertionWickDiagramEquivMixedData
    (Mode := Mode) externalLabel externalTime σ
  let sign := externalInsertionMixedAtomicOrderSign externalTime σ
  let F : ((Fin n → QuarticVertexLabel Mode) × Pairing (2 * n + E)) → ℂ :=
    fun x => sign * (∏ i : Fin n, g (x.1 i)) *
      x.2.evaluation (x.2.weight Common.Statistics.fermion)
        (externalInsertionMixedTimeOrderedAtomicPairValue ε β
          externalLabel externalTime x.1 σ)
  have hreindex :
      (∑ d : FixedExternalInsertionWickDiagram Mode E n externalLabel,
        d.1.fixedTimeAmplitude ε β g externalTime σ) =
        ∑ x : (Fin n → QuarticVertexLabel Mode) × Pairing (2 * n + E), F x := by
    calc
      _ = ∑ d : FixedExternalInsertionWickDiagram Mode E n externalLabel,
          F (e d) := by
        apply Finset.sum_congr rfl
        intro d _
        change
          sign * d.1.vertexWeight g *
            (d.1.pairingInMixedOrder externalTime σ).evaluation
              ((d.1.pairingInMixedOrder externalTime σ).weight Common.Statistics.fermion)
              (externalInsertionMixedTimeOrderedAtomicPairValue ε β
                d.1.externalLabel externalTime d.1.vertexLabelSequence σ) =
          sign * (∏ i : Fin n, g (d.1.vertexLabelSequence i)) *
            (d.1.pairingInMixedOrder externalTime σ).evaluation
              ((d.1.pairingInMixedOrder externalTime σ).weight Common.Statistics.fermion)
              (externalInsertionMixedTimeOrderedAtomicPairValue ε β
                externalLabel externalTime d.1.vertexLabelSequence σ)
        have hweight :
            d.1.vertexWeight g = ∏ i : Fin n, g (d.1.vertexLabelSequence i) := by
          change
            (∏ v : ↥(Finset.univ : Finset (Fin n)), g (d.1.vertexLabel v)) =
              ∏ i : Fin n, g (d.1.vertexLabel ⟨i, Finset.mem_univ i⟩)
          let e : Fin n ≃ ↥(Finset.univ : Finset (Fin n)) :=
            (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i)).symm
          exact (Equiv.prod_comp e (fun v => g (d.1.vertexLabel v))).symm
        rw [hweight, d.2]
      _ = _ := Equiv.sum_comp e F
  have hwick (q : Fin n → QuarticVertexLabel Mode) :
      Common.finiteGibbsExpectation (fermionEnergy ε) β
        (List.prod (List.ofFn (fun p : Fin (2 * (2 * n + E)) =>
          timedFieldOperator ε
            (externalInsertionMixedTimeOrderedAtomicFieldFamily
              externalLabel externalTime q σ p)))) =
        ∑ pairing : Pairing (2 * n + E),
          pairing.evaluation (pairing.weight Common.Statistics.fermion)
            (externalInsertionMixedTimeOrderedAtomicPairValue ε β
              externalLabel externalTime q σ) := by
    have henergy : (fun i : Mode => ε i - (0 : ℝ)) = ε := by
      funext i
      simp
    have hgen := grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairing
      ε β 0 (2 * n + E)
      (externalInsertionMixedTimeOrderedAtomicFieldFamily externalLabel externalTime q σ)
    rw [henergy] at hgen
    have hpair (A B : TimedField Mode) :
        Common.finiteGibbsExpectation (fermionEnergy ε) β
          ((timedFieldOperator ε A).comp (timedFieldOperator ε B)) =
        grandCanonicalTimedFieldPairContraction ε β 0 A B := by
      simp only [grandCanonicalTimedFieldPairContraction]
      rw [henergy]
    simp_rw [hpair] at hgen
    exact hgen
  calc
    _ = ∑ x : (Fin n → QuarticVertexLabel Mode) × Pairing (2 * n + E), F x :=
      hreindex
    _ = ∑ q : Fin n → QuarticVertexLabel Mode,
        ∑ pairing : Pairing (2 * n + E), F (q, pairing) :=
      Fintype.sum_prod_type _
    _ = sign * ∑ q : Fin n → QuarticVertexLabel Mode,
          (∏ i : Fin n, g (q i)) *
            ∑ pairing : Pairing (2 * n + E),
              pairing.evaluation (pairing.weight Common.Statistics.fermion)
                (externalInsertionMixedTimeOrderedAtomicPairValue ε β
                  externalLabel externalTime q σ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]
      simp only [F]
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    _ = _ := by
      apply congrArg (fun z : ℂ => sign * z)
      apply Finset.sum_congr rfl
      intro q _
      rw [hwick q]

end Fermionic
end SecondQuantization

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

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
  simp only [Common.finiteGibbsExpectation, map_smul, smul_eq_mul]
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
  have hpoint (σ : Fin n → ℝ) :
      (-1 : ℂ) ^ n *
        (externalInsertionMixedAtomicOrderSign externalTime σ *
          ∑ q : Fin n → QuarticVertexLabel Mode,
            (∏ i : Fin n, g (q i)) *
              Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - (0 : ℝ))) β
                (List.prod (List.ofFn
                    (fun p : Fin (2 * (2 * n + E)) =>
                      timedFieldOperator ε
                        (externalInsertionMixedTimeOrderedAtomicFieldFamily
                          externalLabel externalTime q σ p))))) =
        ∑ d : FixedExternalInsertionWickDiagram Mode E n externalLabel,
          d.1.dysonFixedTimeAmplitude ε β g externalTime σ := by
    simp only [sub_zero]
    rw [← sum_fixedExternalInsertionWickDiagram_fixedTimeAmplitude_eq_mixedAtomicExpectation
      ε β g externalLabel externalTime σ]
    rw [Finset.mul_sum]
    rfl
  unfold externalInsertionMixedAtomicDysonCoefficient
  rw [intervalIntegral.orderedSimplexIntegral_congr hpoint]
  rw [intervalIntegral.orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded
    Finset.univ n β
    (fun d : FixedExternalInsertionWickDiagram Mode E n externalLabel =>
      fun σ => d.1.dysonFixedTimeAmplitude ε β g externalTime σ)
    (by
      intro d _
      exact d.1.measurableLocallyBounded_dysonFixedTimeAmplitude
        ε β g externalTime)]
  unfold externalInsertionDysonCoefficient
  apply Finset.sum_congr rfl
  intro d _
  exact d.1.orderedSimplexIntegral_dysonFixedTimeAmplitude
    ε β g externalTime

end Fermionic
end SecondQuantization
