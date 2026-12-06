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

/-- The Dyson-signed vacuum integrand written only in fixed ordered even-width data. -/
noncomputable def orderedVacuumDysonIntegrand
    {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) {k : ℕ}
    (x : Combinatorics.VertexDiagram.FlatOrderedData r Label k)
    (σ : Fin k → ℝ) : ℂ :=
  (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
    flatVertexLegPairingEvaluation r legs ε β x.1 σ x.2

/-- Summing the fixed-order Dyson contribution over ordered vacuum data gives the normalized vacuum
Dyson coefficient, independently of any ambient interaction vertex set. -/
theorem sum_orderedVacuumDysonContribution_eq_normalizedDysonPartitionCoeff
    {Label : Type*} [Fintype Label] (r : ℕ)
    (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) (k : ℕ) :
    (∑ x : Combinatorics.VertexDiagram.FlatOrderedData r Label k,
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (fun σ => flatVertexLegPairingEvaluation r legs ε β x.1 σ x.2)) =
      PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) := by
  classical
  have hkey :=
    dysonVertexMoment_fieldInteraction_eq_sum_vertexLabel_pairingEvaluation
      r legs ε β g (Finset.univ : Finset (Fin k))
  rw [Finset.card_univ, Fintype.card_fin] at hkey
  calc
    (∑ x : Combinatorics.VertexDiagram.FlatOrderedData r Label k,
      (-1 : ℂ) ^ k * (∏ q : Fin k, g (x.1 q)) *
        intervalIntegral.orderedSimplexIntegral k β
          (fun σ => flatVertexLegPairingEvaluation r legs ε β x.1 σ x.2)) =
        (-1 : ℂ) ^ k *
          ∑ q : Fin k → Label,
            (∏ i, g (q i)) *
              ∑ pairing : Combinatorics.Pairing (r * k),
                intervalIntegral.orderedSimplexIntegral k β
                  (fun σ => flatVertexLegPairingEvaluation r legs ε β q σ pairing) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]
    _ = PowerSeries.coeff k (PowerSeries.normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.fieldInteractionOn Finset.univ create annihilate legs g))) := by
      have hfac : ((k.factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero k
      apply mul_left_cancel₀ hfac
      simpa only [PowerSeries.egfCoeff, mul_assoc, mul_comm,
        mul_left_comm] using hkey.symm

/-! ## Labelled vacuum diagrams and connected components -/

/-- The field-vertex Wick-diagram amplitude, including the Dyson sign and all vertex orders. -/
noncomputable def wickDiagramAmplitude
    {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) (ε : Mode → ℝ) (β : ℝ)
    (g : Label → ℂ) {S : Finset (Fin N)} (d : Combinatorics.VertexDiagram (fun _ : Label => Fin (2 * r)) S) : ℂ :=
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
    {Label : Type*} [Fintype Label] (r : ℕ)
    (legs : Label → Fin (2 * r) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β : ℝ) (g : Label → ℂ) :
    Combinatorics.MultiplicativeWeight
      (Combinatorics.VertexDiagram.connectedDecomposition (α := Fin N)
        (fun _ : Label => Fin (2 * r))) ℂ :=
  Common.dysonAmplitudeMultiplicativeWeight
    (Leg := fun _ : Label => Fin (2 * r)) (fun _ => by exact ⟨r, Fintype.card_fin _⟩)
    g (fun _ _ => 1) (fun _ => continuous_const)
    .fermion (fun q l τ => (⟨τ, legs q l⟩ : TimedField Mode))
    (grandCanonicalTimedFieldPairContraction ε β 0)
    (fun {_} d order => continuous_orderedFermionPairingEvaluation
      (Leg := fun _ : Label => Fin (2 * r)) legs ε β d order) β

end Fermionic
end SecondQuantization
