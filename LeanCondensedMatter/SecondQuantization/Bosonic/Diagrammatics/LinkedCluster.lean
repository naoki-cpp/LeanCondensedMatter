import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Cumulant
import LeanCondensedMatter.SecondQuantization.Bosonic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.DysonGibbsSeries

set_option linter.style.header false

/-!
# Bosonic field-vertex Dyson linked-cluster theorem

The physical convergence-aware bosonic Dyson coefficients were identified with the object moments
of the multiplicative time-integrated field-vertex-diagram weight. Packaging those coefficients as the
unit-constant `grandCanonicalGibbsDysonSeries` lets the generic formal-log/connected-decomposition theorem
identify its logarithm coefficient with the connected physical Dyson diagrams.

This is a formal, coefficientwise theorem. No analyticity of an interacting bosonic partition
function is assumed or asserted.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*} [Finite Mode]

/-- Bosonic field-vertex Dyson Linked Cluster Theorem for the physical convergence-aware Gibbs
coefficients. -/
theorem factorial_mul_coeff_logOf_grandCanonicalGibbsDysonSeries_eq_sum_connectedDysonThermalAmplitude
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : Label → ℂ) (n : ℕ) (hn : n ≠ 0) :
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (grandCanonicalGibbsDysonSeries ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g))) =
      ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin n)) // d.IsConnected},
        dysonThermalAmplitude legs ε β μ g d.1 β := by
  letI := Fintype.ofFinite Mode
  letI : DecidableEq Mode := Classical.decEq Mode
  let W := Common.dysonAmplitudeMultiplicativeWeight
    (α := Fin n) (Leg := fun q => Fin (width q)) (fun q => by simpa only [Fintype.card_fin] using heven q) g
    (Common.vertexTimeFactor ε legs)
    (Common.continuous_vertexTimeFactor ε legs)
    .boson (fun q l (_ : ℝ) => legs q l)
    (freeThermalPairValue (fun i => ε i - μ) β)
    (fun {_} d order => by
      unfold Common.orderedVertexPairingEvaluation
      exact intervalIntegral.Continuous.measurableLocallyBounded continuous_const) β
  have hZ :
      PowerSeries.constantCoeff
          (grandCanonicalGibbsDysonSeries ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g)) = 1 :=
    constantCoeff_grandCanonicalGibbsDysonSeries ε β μ hpos (Common.fieldInteractionOn Finset.univ create annihilate legs g)
  have hMoment :
      Combinatorics.powerSeriesMomentSetFunction (α := Fin n)
          (grandCanonicalGibbsDysonSeries ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g)) hZ =
        W.normalizedObjectMoment := by
    apply Combinatorics.NormalizedSetFunction.ext
    intro S
    change PowerSeries.egfCoeff _ S.card = _
    simp only [PowerSeries.egfCoeff, coeff_grandCanonicalGibbsDysonSeries]
    change
      (S.card.factorial : ℂ) *
          grandCanonicalGibbsDysonCoeff ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g) S.card β =
        ∑ d : Combinatorics.VertexDiagram (fun q => Fin (width q)) S,
          dysonThermalAmplitude legs ε β μ g d β
    exact factorial_mul_grandCanonicalGibbsDysonCoeff_fieldInteraction_eq_sum_dysonThermalAmplitude
      heven legs ε β μ hpos g S β
  have huniv : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩).ne_empty
  change _ = W.connectedContribution (Finset.univ : Finset (Fin n))
  simpa using
    (Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution
      hZ W hMoment huniv)

end
end Bosonic
end SecondQuantization
