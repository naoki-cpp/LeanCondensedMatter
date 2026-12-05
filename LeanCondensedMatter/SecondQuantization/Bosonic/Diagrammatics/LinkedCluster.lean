import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Cumulant
import LeanCondensedMatter.SecondQuantization.Bosonic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.DysonGibbsSeries

set_option linter.style.header false

/-!
# Bosonic quartic Dyson linked-cluster theorem

The physical convergence-aware bosonic Dyson coefficients were identified with the object moments
of the multiplicative time-integrated quartic-diagram weight. Packaging those coefficients as the
unit-constant `grandCanonicalGibbsDysonSeries` lets the generic formal-log/connected-decomposition theorem
identify its logarithm coefficient with the connected physical Dyson diagrams.

This is a formal, coefficientwise theorem. No analyticity of an interacting bosonic partition
function is assumed or asserted.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*} [Fintype Mode]

/-- Bosonic quartic Dyson Linked Cluster Theorem for the physical convergence-aware Gibbs
coefficients. -/
theorem factorial_mul_coeff_logOf_grandCanonicalGibbsDysonSeries_eq_sum_connectedDysonThermalAmplitude
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (g : QuarticVertexLabel Mode → ℂ) (n : ℕ) (hn : n ≠ 0) :
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (grandCanonicalGibbsDysonSeries ε β μ (quarticInteraction g))) =
      ∑ d : {d : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4)
        (Finset.univ : Finset (Fin n)) // d.IsConnected},
        quarticDysonThermalAmplitude ε β μ g d.1 β := by
  letI : DecidableEq Mode := Classical.decEq Mode
  let W := Common.dysonAmplitudeMultiplicativeWeight
    (α := Fin n) (Leg := fun _ : QuarticVertexLabel Mode => Fin 4) (fun _ => by decide) g
    (Common.vertexTimeFactor ε Common.quarticLocalLeg)
    (Common.continuous_vertexTimeFactor ε Common.quarticLocalLeg)
    .boson (fun q l (_ : ℝ) => Common.quarticLocalLeg q l)
    (freeThermalPairValue (fun i => ε i - μ) β)
    (fun {_} d order => by
      change Continuous (fun τ => Common.orderedVertexPairingEvaluation .boson
        (fun q l (_ : ℝ) => Common.quarticLocalLeg q l)
        (freeThermalPairValue (fun i => ε i - μ) β) d order τ)
      simp_rw [Common.orderedVertexPairingEvaluation_eq_quartic]
      exact continuous_const) β
  have hZ :
      PowerSeries.constantCoeff
          (grandCanonicalGibbsDysonSeries ε β μ (quarticInteraction g)) = 1 :=
    constantCoeff_grandCanonicalGibbsDysonSeries ε β μ hpos (quarticInteraction g)
  have hMoment :
      Combinatorics.powerSeriesMomentSetFunction (α := Fin n)
          (grandCanonicalGibbsDysonSeries ε β μ (quarticInteraction g)) hZ =
        W.normalizedObjectMoment := by
    rw [Combinatorics.powerSeriesMomentSetFunction_eq_iff]
    intro S
    simp only [PowerSeries.egfCoeff, coeff_grandCanonicalGibbsDysonSeries]
    change
      (S.card.factorial : ℂ) *
          grandCanonicalGibbsDysonCoeff ε β μ (quarticInteraction g) S.card β =
        ∑ d : Combinatorics.VertexDiagram (fun _ : QuarticVertexLabel Mode => Fin 4) S,
          quarticDysonThermalAmplitude ε β μ g d β
    exact factorial_mul_grandCanonicalGibbsDysonCoeff_quarticInteraction_eq_sum_dysonThermalAmplitude
      ε β μ hpos g S β
  have huniv : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩).ne_empty
  change _ = W.connectedContribution (Finset.univ : Finset (Fin n))
  simpa using
    (Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution
      hZ W hMoment huniv)

end
end Bosonic
end SecondQuantization
