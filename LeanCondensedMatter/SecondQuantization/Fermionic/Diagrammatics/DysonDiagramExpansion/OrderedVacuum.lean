import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonTraceSeries
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram

import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.VertexDysonAmplitude

set_option linter.style.header false

/-!
# Ordered field-vertex vacuum contributions

A vacuum diagram in fixed ordered coordinates consists of a field-vertex label sequence
and a pairing. Its Dyson integrand and the sum of its integrated contributions
use no external insertion data. The sum agrees with the normalized Dyson
partition coefficient and is shared by two-point and arbitrary-external fibers.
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

/-- Continuity of the ordered fermionic evaluation for arbitrary finite local leg types. -/
private theorem continuous_orderedFermionPairingEvaluation
    {Label : Type*} {Leg : Label → Type*}
    [∀ q, Fintype (Leg q)] [∀ q, LinearOrder (Leg q)]
    (legs : ∀ q, Leg q → Common.FieldLabel Mode) (ε : Mode → ℝ) (β : ℝ)
    {S : Finset (Fin N)} (d : VertexDiagram Leg S) {k : ℕ} (order : Fin k ≃ ↥S) :
    Continuous (Common.orderedVertexPairingEvaluation .fermion
      (fun q l τ => (⟨τ, legs q l⟩ : TimedField Mode))
      (grandCanonicalTimedFieldPairContraction ε β 0) d order) := by
  let x := VertexDiagram.orderedDataEquiv order d
  let p : PairingOn (Lex (Σ i : Fin k, Leg (x.1 i))) := x.2
  change Continuous (fun τ : Fin k → ℝ =>
    p.evaluation (p.weight .fermion)
      (fun a b => grandCanonicalTimedFieldPairContraction ε β 0
        ⟨τ a.1, legs (x.1 a.1) a.2⟩ ⟨τ b.1, legs (x.1 b.1) b.2⟩))
  exact continuous_grandCanonicalTimedFieldPairingEvaluation
    (X := Fin k → ℝ) (α := Lex (Σ i : Fin k, Leg (x.1 i)))
    ε β 0 p (p.weight .fermion) (fun a => legs (x.1 a.1) a.2)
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
    (Leg := fun q => Fin (width q)) (fun q => by simpa only [Fintype.card_fin] using heven q)
    g (fun _ _ => 1) (fun _ => continuous_const)
    .fermion (fun q l τ => (⟨τ, legs q l⟩ : TimedField Mode))
    (grandCanonicalTimedFieldPairContraction ε β 0)
    (fun {_} d order => continuous_orderedFermionPairingEvaluation legs ε β d order) β

end Fermionic
end SecondQuantization
