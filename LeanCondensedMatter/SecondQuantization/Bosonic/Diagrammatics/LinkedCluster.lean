import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Cumulant
import LeanCondensedMatter.SecondQuantization.Bosonic.Diagrammatics.DysonDiagramExpansion.Pairing
import LeanCondensedMatter.SecondQuantization.Bosonic.Perturbation.DysonGibbsSeries

set_option linter.style.header false

/-!
# Bosonic field-vertex Dyson linked-cluster theorem

For a summable free Gibbs weight, each coefficient of the formal logarithm
is a connected sum over a finite family of even-width vertices. The mode type
can be infinite; this does not imply convergence in the coupling.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- Bosonic field-vertex Dyson Linked Cluster Theorem for the physical convergence-aware Gibbs
coefficients. -/
theorem factorial_mul_coeff_logOf_grandCanonicalGibbsDysonSeries_eq_sum_connectedDysonThermalAmplitude
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (g : Label → ℂ) (n : ℕ) :
    (n.factorial : ℂ) *
        PowerSeries.coeff n
          (PowerSeries.logOf (grandCanonicalGibbsDysonSeries ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g))) =
      ∑ d : {d : Combinatorics.VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin n)) // d.IsConnected},
        dysonThermalAmplitude legs ε β μ g d.1 β := by
  letI : DecidableEq Mode := Classical.decEq Mode
  let W := Common.dysonAmplitudeMultiplicativeWeight
    (α := Fin n) (Leg := fun q => Fin (width q)) (fun q => by simpa only [Fintype.card_fin] using heven q) g
    (Common.vertexTimeFactor ε legs)
    (Common.continuous_vertexTimeFactor ε legs)
    .boson (fun q l (_ : ℝ) => legs q l)
    (Common.freeThermalPairValue .boson (fun i => ε i - μ) β)
    (fun {_} d order => by
      unfold Common.orderedVertexPairingEvaluation
      exact intervalIntegral.Continuous.measurableLocallyBounded continuous_const) β
  have hZ :
      PowerSeries.constantCoeff
          (grandCanonicalGibbsDysonSeries ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g)) = 1 :=
    constantCoeff_grandCanonicalGibbsDysonSeries ε β μ hs (Common.fieldInteractionOn Finset.univ create annihilate legs g)
  have hMoment :
      ∀ S : Finset (Fin n), PowerSeries.egfCoeff
          (grandCanonicalGibbsDysonSeries ε β μ (Common.fieldInteractionOn Finset.univ create annihilate legs g))
          S.card = W.objectMoment S := by
    intro S
    calc
      _ = ∑ d : Combinatorics.VertexDiagram (fun q => Fin (width q)) S,
          dysonThermalAmplitude legs ε β μ g d β := by
        simpa only [PowerSeries.egfCoeff, coeff_grandCanonicalGibbsDysonSeries] using
          factorial_mul_grandCanonicalGibbsDysonCoeff_fieldInteraction_eq_sum_dysonThermalAmplitude
            heven legs ε β μ hs g S β
      _ = _ := by
        unfold Combinatorics.MultiplicativeWeight.objectMoment
        exact @Fintype.sum_equiv _ _ ℂ inferInstance
          ((Combinatorics.VertexDiagram.connectedDecomposition (α := Fin n)
            (fun q => Fin (width q))).fintypeObject S) inferInstance
          (Equiv.refl (Combinatorics.VertexDiagram (fun q => Fin (width q)) S))
          (fun d => dysonThermalAmplitude legs ε β μ g d β)
          (fun d => dysonThermalAmplitude legs ε β μ g d β) (fun _ => rfl)
  change _ = W.connectedContribution (Finset.univ : Finset (Fin n))
  simpa using
    (Combinatorics.factorial_mul_coeff_logOf_eq_connectedContribution
      hZ W hMoment (s := (Finset.univ : Finset (Fin n))))

end
end Bosonic
end SecondQuantization
