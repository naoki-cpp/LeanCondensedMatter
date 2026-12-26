import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Ordered vertex evaluations and Dyson amplitudes

The scalar vertex evolution and local field contraction are independent inputs.
Ordered evaluations factor with their relative pairing weight. Bosonic weights need
no parity restriction on individual vertices: scalar cubic graphs already occur in
Polyak, *Feynman diagrams for pedestrians and mathematicians*, §2.6, Fig. 1(b);
§2.9, Eq. (21) gives the vertex/edge weight rule. Here the diagrams remain labelled
and their ordered time integrals are explicit.
-/

namespace SecondQuantization.Common

open Combinatorics
open VertexDiagram (orderedDataEquiv orderedDataPairingEvaluation)

variable {α Label Field : Type*} {Leg : Label → Type*}
  [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]

/-- Dyson amplitude with local fields and scalar vertex evolution on arbitrary labelled vertices. -/
noncomputable def vertexDysonAmplitude [DecidableEq α]
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (s : Statistics)
    (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S) (t : ℝ) : ℂ :=
  (-1 : ℂ) ^ S.card * d.vertexWeight g *
    ∑ order : Fin S.card ≃ ↥S, intervalIntegral.orderedSimplexIntegral S.card t
      (fun τ => orderedDataPairingEvaluation (s.zetaInt : ℂ) field kernel (orderedDataEquiv order d) τ *
        sequenceTimeFactor f (fun i => d.1 (order i)) τ)

/-- Integrated Dyson amplitudes factor for arbitrary bosonic valences, or for even fermionic
valences, under the stated regularity of the vertex and pairing factors. -/
theorem vertexDysonAmplitude_eq_prod_components [DecidableEq α]
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (hparity : s = .fermion → ∀ a, 2 ∣ Fintype.card (Leg a))
    (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    (hc : ∀ {T : Finset α} (e : VertexDiagram Leg T) (order : Fin T.card ≃ ↥T),
      intervalIntegral.MeasurableLocallyBounded (orderedDataPairingEvaluation (s.zetaInt : ℂ) field kernel (orderedDataEquiv order e)))
    {S : Finset α} (d : VertexDiagram Leg S) (t : ℝ) :
    vertexDysonAmplitude g f s field kernel d t =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        vertexDysonAmplitude g f s field kernel (d.restrictComponent B.2) t := by
  classical
  let π := d.vertexGraph.componentPartitionOn
  have hsum :=
    sum_order_orderedSimplexIntegral_eq_mul_prod_sum_familyOrders
      (total := S.card) (fun B : π.parts => ↥B.1) (fun B => B.1.card)
      (fun B => Fintype.card_coe B.1) (by rw [Finset.sum_coe_sort]; exact π.sum_card_parts)
      π.equivSigmaParts t
      (fun order τ => orderedDataPairingEvaluation (s.zetaInt : ℂ) field kernel (orderedDataEquiv order d) τ *
        sequenceTimeFactor f (fun i => d.1 (order i)) τ)
      (fun B order τ => orderedDataPairingEvaluation (s.zetaInt : ℂ) field kernel
        (orderedDataEquiv order (d.restrictComponent B.2)) τ *
        sequenceTimeFactor f (fun i => (d.restrictComponent B.2).1 (order i)) τ)
      1 (fun orders shuffle => funext fun τ => by
        rw [one_mul]
        exact VertexDiagram.orderedVertexEvaluation_eq_prod_components f
          (s.zetaInt : ℂ) (by rw [pow_two]; exact_mod_cast s.zeta_sq)
          (by
            intro h
            apply hparity
            cases s with
            | boson => exact (h (by simp)).elim
            | fermion => rfl) field kernel d orders shuffle τ)
      (fun B order => (hc _ order).mul
        (intervalIntegral.Continuous.measurableLocallyBounded
          (continuous_sequenceTimeFactor f hf
            (fun i => (d.restrictComponent B.2).1 (order i)))))
  simp only [one_mul] at hsum
  unfold vertexDysonAmplitude
  rw [d.pow_card_mul_vertexWeight_eq_prod_components (-1 : ℂ) g, hsum, ← Finset.prod_mul_distrib]

/-- Sum integrated diagrams in dependent ordered coordinates. Each vertex order contributes
the same sum for any finite vertex set, even with label-dependent local leg types. -/
theorem sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData
    [Fintype Label] [DecidableEq α] (S : Finset α)
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (s : Statistics)
    (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ) (t : ℝ) :
    (∑ d : VertexDiagram Leg S, vertexDysonAmplitude g f s field kernel d t) =
      (S.card.factorial : ℂ) *
        ∑ x : VertexDiagram.OrderedData Leg S.card,
          (-1 : ℂ) ^ S.card * (∏ i, g (x.1 i)) *
            intervalIntegral.orderedSimplexIntegral S.card t
              (fun τ => orderedDataPairingEvaluation (s.zetaInt : ℂ) field kernel x τ *
                sequenceTimeFactor f x.1 τ) := by
  classical
  rw [← nsmul_eq_mul, ← VertexDiagram.sum_orderedDataEquiv S]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [vertexDysonAmplitude, Finset.mul_sum]
  refine Finset.sum_congr rfl fun order _ => ?_
  rw [d.vertexWeight_eq_prod_vertexLabel_order g order]
  rfl

end SecondQuantization.Common
