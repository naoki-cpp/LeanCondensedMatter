import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.VertexDysonAmplitude

set_option linter.style.header false

/-!
# Fermionic vacuum Dyson diagram expansion

Ordered vacuum diagrams are interaction-vertex label sequences with dependent pairings.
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
    (legs : ∀ q, Leg q → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) {k : ℕ}
    (x : VertexDiagram.OrderedData Leg k) (σ : Fin k → ℝ) : ℂ :=
  Combinatorics.VertexDiagram.orderedDataPairingEvaluation (Statistics.fermion.zetaInt : ℂ)
    (fun q l τ => (⟨τ, legs q l⟩ : ℝ × Common.LadderLabel Mode))
    (grandCanonicalContraction ε β 0) x σ

/-- The ordered vacuum sum is the normalized partition coefficient for even local widths. -/
theorem sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ q, 2 ∣ width q)
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) (k : ℕ) :
    (∑ x : VertexDiagram.OrderedData (fun q => Fin (width q)) k,
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (orderedVacuumPairingEvaluation legs ε β x)) =
      PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff
        (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy ε) β
          (Common.ladderInteractionOn Finset.univ create annihilate legs g))) := by
  rw [Common.coeff_normalizeByConstantCoeff_dysonTraceSeries_eq_finiteGibbsExpectation]
  have h := finiteGibbsExpectation_dysonCoeff_ladderInteraction_eq_sum_pairing_explicitMu
    heven legs ε β 0 g k
  simp only [sub_zero] at h
  exact h.symm

/-! ## Labelled vacuum diagrams and connected components -/

/-- The interaction-vertex Wick-diagram amplitude, including the Dyson sign and all vertex orders. -/
noncomputable def wickDiagramAmplitude
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode) (ε : Mode → ℝ) (β : ℝ)
    (g : Label → ℂ) {S : Finset (Fin N)} (d : VertexDiagram (fun q => Fin (width q)) S) : ℂ :=
  Common.vertexDysonAmplitude g (fun _ _ => 1)
    .fermion (fun q l τ => (⟨τ, legs q l⟩ : ℝ × Common.LadderLabel Mode))
    (grandCanonicalContraction ε β 0) d β

/-- Continuity of a fixed ordered vacuum datum in the vertex times. -/
theorem continuous_orderedVacuumPairingEvaluation
    {Label : Type*} {Leg : Label → Type*} [∀ q, Fintype (Leg q)] [∀ q, LinearOrder (Leg q)]
    (legs : ∀ q, Leg q → Common.LadderLabel Mode) (ε : Mode → ℝ) (β : ℝ)
    {k : ℕ} (x : VertexDiagram.OrderedData Leg k) :
    Continuous (orderedVacuumPairingEvaluation legs ε β x) := by
  unfold orderedVacuumPairingEvaluation Combinatorics.VertexDiagram.orderedDataPairingEvaluation
  exact continuous_grandCanonicalPairingEvaluation
    (X := Fin k → ℝ) (α := Lex (Σ i : Fin k, Leg (x.1 i)))
    ε β 0 x.2 (x.2.weight .fermion) (fun a => legs (x.1 a.1) a.2)
    (fun a τ => τ a.1) (fun a => continuous_apply a.1)

/-- The Wick amplitude factors over connected components for even vertex arities. -/
theorem wickDiagramAmplitude_eq_prod_components
    {Label : Type*} {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) :
    ∀ {S : Finset (Fin N)} (d : VertexDiagram (fun q => Fin (width q)) S),
      wickDiagramAmplitude legs ε β g d =
        ∏ B : d.vertexGraph.componentPartitionOn.parts,
          wickDiagramAmplitude legs ε β g (d.restrictComponent B.2) := by
  intro S d
  exact Common.vertexDysonAmplitude_eq_prod_components
    (Leg := fun q => Fin (width q)) g (fun _ _ => 1) (fun _ => continuous_const)
    .fermion (fun _ q => by simpa only [Fintype.card_fin] using heven q)
    (fun q l τ => (⟨τ, legs q l⟩ : ℝ × Common.LadderLabel Mode))
    (grandCanonicalContraction ε β 0)
    (fun {_} d order => intervalIntegral.Continuous.measurableLocallyBounded
        (continuous_orderedVacuumPairingEvaluation legs ε β (VertexDiagram.orderedDataEquiv order d))) d β

/-- The normalized Dyson coefficients are the moments of the connected Wick sums. -/
theorem dysonPartitionSeriesMoment_eq_momentFromCumulant
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.LadderLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) {N : ℕ}
    (S : Finset (Fin N)) :
    PowerSeries.egfCoeff
      (PowerSeries.normalizeByConstantCoeff
        (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy ε) β
          (Common.ladderInteractionOn Finset.univ create annihilate legs g)))
      S.card =
      Finpartition.momentFromCumulant
        ((VertexDiagram.connectedDecomposition (α := Fin N) (fun q => Fin (width q))).connectedSum
          (fun d => wickDiagramAmplitude legs ε β g d.1)) S := by
  rw [PowerSeries.egfCoeff,
    ← sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff heven legs ε β g]
  let D := VertexDiagram.connectedDecomposition (α := Fin N) (fun q => Fin (width q))
  rw [← @ConnectedDecomposition.sum_eq_momentFromCumulant _ _ _ _ D S
    (inferInstance : Fintype (VertexDiagram (fun q => Fin (width q)) S))
    (fun d => wickDiagramAmplitude legs ε β g d)
    (fun d => wickDiagramAmplitude legs ε β g d.1)
    (fun d => wickDiagramAmplitude_eq_prod_components heven legs ε β g d)]
  change _ = ∑ d : VertexDiagram (fun q => Fin (width q)) S, wickDiagramAmplitude legs ε β g d
  unfold wickDiagramAmplitude
  rw [Common.sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData]
  simp only [Common.sequenceTimeFactor, Finset.prod_const_one, mul_one]
  rfl

end Fermionic
end SecondQuantization
