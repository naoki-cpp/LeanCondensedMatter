import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.VertexDysonAmplitude

set_option linter.style.header false

/-!
# Fermionic vacuum Dyson diagram expansion

Ordered vacuum diagrams are field-vertex label sequences with dependent pairings.
Their integrated sum is the normalized Dyson partition coefficient. Summing over
all labelled vertex orders instead gives the factorial-normalized moment of the
same multiplicatively weighted diagrams, as used in the replica and inversion
proofs of the linked-cluster theorem.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {N : ℕ}

/-- Contraction of a pairing in dependent ordered vacuum coordinates. -/
noncomputable def orderedVacuumPairingEvaluation
    {Label : Type*} {Leg : Label → Type*} [∀ q, Fintype (Leg q)] [∀ q, LinearOrder (Leg q)]
    (legs : ∀ q, Leg q → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) {k : ℕ}
    (x : VertexDiagram.OrderedData Leg k) (σ : Fin k → ℝ) : ℂ :=
  x.2.evaluation (x.2.weight .fermion)
    (fun a b => grandCanonicalTimedFieldPairContraction ε β 0
      ⟨σ a.1, legs (x.1 a.1) a.2⟩ ⟨σ b.1, legs (x.1 b.1) b.2⟩)

/-- The Dyson-signed vacuum integrand in dependent ordered data. -/
noncomputable def orderedVacuumDysonIntegrand
    {Label : Type*} {Leg : Label → Type*} [∀ q, Fintype (Leg q)] [∀ q, LinearOrder (Leg q)]
    (legs : ∀ q, Leg q → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) {k : ℕ}
    (x : VertexDiagram.OrderedData Leg k) (σ : Fin k → ℝ) : ℂ :=
  (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
    orderedVacuumPairingEvaluation legs ε β x σ

/-- The ordered vacuum sum is the normalized partition coefficient for even local widths. -/
theorem sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ q, 2 ∣ width q)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) (k : ℕ) :
    (∑ x : VertexDiagram.OrderedData (fun q => Fin (width q)) k,
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (orderedVacuumPairingEvaluation legs ε β x)) =
      PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy ε) β
          (Common.fieldInteractionOn Finset.univ create annihilate legs g))) := by
  rw [Common.coeff_normalizeByConstantCoeff_dysonTraceSeries_eq_finiteGibbsExpectation]
  have h := finiteGibbsExpectation_dysonCoeff_fieldInteraction_eq_sum_pairing_explicitMu
    heven legs ε β 0 g k
  simp only [sub_zero] at h
  exact h.symm

/-! ## Labelled vacuum diagrams and connected components -/

/-- The field-vertex Wick-diagram amplitude, including the Dyson sign and all vertex orders. -/
noncomputable def wickDiagramAmplitude
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode) (ε : Mode → ℝ) (β : ℝ)
    (g : Label → ℂ) {S : Finset (Fin N)} (d : VertexDiagram (fun q => Fin (width q)) S) : ℂ :=
  Common.vertexDysonAmplitude g (fun _ _ => 1)
    .fermion (fun q l τ => (⟨τ, legs q l⟩ : TimedField Mode))
    (grandCanonicalTimedFieldPairContraction ε β 0) d β

/-- Continuity of a fixed ordered vacuum datum in the vertex times. -/
theorem continuous_orderedVacuumPairingEvaluation
    {Label : Type*} {Leg : Label → Type*} [∀ q, Fintype (Leg q)] [∀ q, LinearOrder (Leg q)]
    (legs : ∀ q, Leg q → Common.FieldLabel Mode) (ε : Mode → ℝ) (β : ℝ)
    {k : ℕ} (x : VertexDiagram.OrderedData Leg k) :
    Continuous (orderedVacuumPairingEvaluation legs ε β x) := by
  unfold orderedVacuumPairingEvaluation
  exact continuous_grandCanonicalTimedFieldPairingEvaluation
    (X := Fin k → ℝ) (α := Lex (Σ i : Fin k, Leg (x.1 i)))
    ε β 0 x.2 (x.2.weight .fermion) (fun a => legs (x.1 a.1) a.2)
    (fun a τ => τ a.1) (fun a => continuous_apply a.1)

/-- The fermionic field-vertex Wick amplitude as a multiplicative weight on the shared connected
vertex-diagram decomposition. -/
noncomputable def wickDiagramMultiplicativeWeight
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) :
    Combinatorics.MultiplicativeWeight
      (VertexDiagram.connectedDecomposition (α := Fin N)
        (fun q => Fin (width q))) ℂ :=
  Common.dysonAmplitudeMultiplicativeWeight
    (Leg := fun q => Fin (width q)) g (fun _ _ => 1) (fun _ => continuous_const)
    .fermion (fun _ q => by simpa only [Fintype.card_fin] using heven q)
    (fun q l τ => (⟨τ, legs q l⟩ : TimedField Mode))
    (grandCanonicalTimedFieldPairContraction ε β 0)
    (fun {_} d order => by
      exact intervalIntegral.Continuous.measurableLocallyBounded
        (continuous_orderedVacuumPairingEvaluation legs ε β (VertexDiagram.orderedDataEquiv order d))) β

/-- The normalized fermionic Dyson partition-series moments are precisely the
object moments of the field-vertex Wick-diagram connected decomposition. -/
theorem dysonPartitionSeriesMoment_eq_wickDiagramObjectMoment
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) {N : ℕ}
    (S : Finset (Fin N)) :
    PowerSeries.egfCoeff
      (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g)))
      S.card =
      (wickDiagramMultiplicativeWeight (N := N) heven legs ε β g).objectMoment S := by
  rw [PowerSeries.egfCoeff,
    ← sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff heven legs ε β g]
  symm
  unfold MultiplicativeWeight.objectMoment
  calc
    _ = ∑ d : VertexDiagram (fun q => Fin (width q)) S, wickDiagramAmplitude legs ε β g d :=
      Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl
    _ = _ := by
      unfold wickDiagramAmplitude
      rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData]
      simp only [Common.sequenceTimeFactor, Finset.prod_const_one, mul_one]
      rfl

end Fermionic
end SecondQuantization
