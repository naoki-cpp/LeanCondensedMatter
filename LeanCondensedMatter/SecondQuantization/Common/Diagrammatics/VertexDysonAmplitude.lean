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

namespace SecondQuantization
namespace Common

open Combinatorics

/-- Contract the ordered legs with the statistics weight of their pairing. -/
noncomputable def orderedDataPairingEvaluation {Label Field : Type*} {Leg : Label → Type*}
    [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {k : ℕ} (x : VertexDiagram.OrderedData Leg k) (τ : Fin k → ℝ) : ℂ :=
  x.2.evaluation (x.2.weight s)
    (fun a b => kernel (field _ a.2 (τ a.1)) (field _ b.2 (τ b.1)))

/-- Evaluate an ordered vertex diagram using fields attached to each local leg and vertex time. -/
noncomputable def orderedVertexPairingEvaluation {α Label Field : Type*} {Leg : Label → Type*}
    [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S) {k : ℕ} (order : Fin k ≃ ↥S)
    (τ : Fin k → ℝ) : ℂ :=
  orderedDataPairingEvaluation s field kernel (VertexDiagram.orderedDataEquiv order d) τ

/-- If the ambient pairing weight is a scalar multiple of the component weights,
the fixed-time integrand factors with that same scalar. -/
theorem orderedVertexIntegrand_eq_mul_prod_components
    {α Label Field : Type*} [DecidableEq α] {Leg : Label → Type*}
    [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]
    (f : Label → ℝ → ℂ)
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (c : ℂ)
    (hweight :
      ((VertexDiagram.orderedDataEquiv (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2.weight s =
        c * ∏ B : d.vertexGraph.componentPartitionOn.parts,
          ((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2.weight s)
    (τ : Fin S.card → ℝ) :
    orderedVertexPairingEvaluation s field kernel d
        (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) τ *
      sequenceTimeFactor f
        (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ =
      c * ∏ B : d.vertexGraph.componentPartitionOn.parts,
        orderedVertexPairingEvaluation s field kernel (d.restrictComponent B.2)
          (orders B) (shuffle.timeAssignment τ B) *
        sequenceTimeFactor f (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))
          (shuffle.timeAssignment τ B) := by
  classical
  have hpair :
      orderedVertexPairingEvaluation s field kernel d
          (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) τ =
        c * ∏ B : d.vertexGraph.componentPartitionOn.parts,
          orderedVertexPairingEvaluation s field kernel (d.restrictComponent B.2)
            (orders B) (shuffle.timeAssignment τ B) := by
    unfold orderedVertexPairingEvaluation orderedDataPairingEvaluation
    have hcast {a b : Label} (h : a = b) (l : Leg a) (t : ℝ) :
        field b (Equiv.cast (congrArg Leg h) l) t = field a l t := by
      subst b
      rfl
    have hfield (B : d.vertexGraph.componentPartitionOn.parts)
        (p : Lex (Σ i : Fin (B : Finset α).card,
          Leg ((d.restrictComponent B.2).vertexLabel (orders B i)))) :
        let z := d.componentOrderedLegEquiv orders shuffle ⟨B, p⟩
        field (d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle z.1))
            z.2 (τ z.1) =
          field ((d.restrictComponent B.2).vertexLabel (orders B p.1)) p.2
            (τ (shuffle.slotEquiv ⟨B, p.1⟩)) := by
      obtain ⟨i, l⟩ := p
      exact hcast (d.restrictComponent_vertexLabel_assembleOrder orders shuffle B i) l _
    simpa only [FamilySlotShuffleTo.timeAssignment] using!
      PairingOn.evaluation_eq_mul_prod_components
        (((VertexDiagram.orderedDataEquiv
          (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2)
        (fun B => ((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2)
        (d.componentOrderedPairEquiv orders shuffle) _ c _
        (fun a b => kernel (field _ a.2 (τ a.1)) (field _ b.2 (τ b.1)))
        (fun B a b => kernel (field _ a.2 (τ (shuffle.slotEquiv ⟨B, a.1⟩)))
          (field _ b.2 (τ (shuffle.slotEquiv ⟨B, b.1⟩))))
        hweight
        (fun B pr => by
          rw [d.componentOrderedPairEquiv_apply orders shuffle B pr]
          exact congrArg₂ kernel (hfield B pr.1.1) (hfield B pr.1.2))
  have htime :
      sequenceTimeFactor f
        (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        sequenceTimeFactor f (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))
          (shuffle.timeAssignment τ B) := by
    unfold sequenceTimeFactor
    rw [← Equiv.prod_comp shuffle.slotEquiv, Finset.prod_sigma']
    apply Fintype.prod_congr
    intro ⟨B, i⟩
    simp only [FamilySlotShuffleTo.timeAssignment,
      ← d.restrictComponent_vertexLabel_assembleOrder orders shuffle B i]
  rw [hpair, htime, Finset.prod_mul_distrib, mul_assoc]

variable {α Label Field : Type*} {Leg : Label → Type*}
  [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]

/-- Pairing weights factor across shuffled components. Only fermions require even valences. -/
theorem orderedData_weight_eq_prod_components [DecidableEq α]
    (s : Statistics) (hparity : s = .fermion → ∀ a, 2 ∣ Fintype.card (Leg a))
    {S : Finset α} (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle) :
    ((VertexDiagram.orderedDataEquiv (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2.weight s =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        ((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2.weight s := by
  classical
  cases s with
  | boson => simp
  | fermion =>
    simp only [PairingOn.weight, Finset.prod_pow_eq_pow_sum]
    exact BlochDeDominicis.zetaInt_pow_eq_of_mod_two_eq _ <|
      d.orderedData_crossingCount_mod_two_eq_sum_components orders shuffle (hparity rfl)

/-- Dyson amplitude with local fields and scalar vertex evolution on arbitrary labelled vertices. -/
noncomputable def vertexDysonAmplitude [DecidableEq α]
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (s : Statistics)
    (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S) (t : ℝ) : ℂ :=
  (-1 : ℂ) ^ S.card * d.vertexWeight g *
    ∑ order : Fin S.card ≃ ↥S, intervalIntegral.orderedSimplexIntegral S.card t
      (fun τ => orderedVertexPairingEvaluation s field kernel d order τ *
        sequenceTimeFactor f (fun i => d.vertexLabel (order i)) τ)

/-- Integrated Dyson amplitudes factor for arbitrary bosonic valences, or for even fermionic
valences, under the stated regularity of the vertex and pairing factors. -/
theorem vertexDysonAmplitude_eq_prod_components [DecidableEq α]
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (hparity : s = .fermion → ∀ a, 2 ∣ Fintype.card (Leg a))
    (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    (hc : ∀ {T : Finset α} (e : VertexDiagram Leg T) (order : Fin T.card ≃ ↥T),
      intervalIntegral.MeasurableLocallyBounded (orderedVertexPairingEvaluation s field kernel e order))
    {S : Finset α} (d : VertexDiagram Leg S) (t : ℝ) :
    vertexDysonAmplitude g f s field kernel d t =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        vertexDysonAmplitude g f s field kernel (d.restrictComponent B.2) t := by
  classical
  let π := d.vertexGraph.componentPartitionOn
  have hcard : (∑ B : π.parts, B.1.card) = S.card := by
    rw [Finset.sum_coe_sort]
    exact π.sum_card_parts
  have hsum :=
    sum_order_orderedSimplexIntegral_eq_mul_prod_sum_familyOrders
      (fun B : π.parts => ↥B.1) (fun B => B.1.card)
      (fun B => Fintype.card_coe B.1) hcard π.equivSigmaParts t
      (fun order τ => orderedVertexPairingEvaluation s field kernel d order τ *
        sequenceTimeFactor f (fun i => d.vertexLabel (order i)) τ)
      (fun B order τ => orderedVertexPairingEvaluation s field kernel (d.restrictComponent B.2) order τ *
        sequenceTimeFactor f (fun i => (d.restrictComponent B.2).vertexLabel (order i)) τ)
      1 (fun orders shuffle => funext fun τ => by
        simpa only [one_mul, FamilySlotShuffleTo.ambientIntegrand, Finpartition.assembleOrder, π] using
          orderedVertexIntegrand_eq_mul_prod_components f s field kernel d orders shuffle 1 (by
            rw [one_mul]
            exact orderedData_weight_eq_prod_components s hparity d orders shuffle) τ)
      (fun B order => (hc _ order).mul
        (intervalIntegral.Continuous.measurableLocallyBounded
          (continuous_sequenceTimeFactor f hf
            (fun i => (d.restrictComponent B.2).vertexLabel (order i)))))
  simp only [one_mul] at hsum
  unfold vertexDysonAmplitude
  rw [d.pow_card_mul_vertexWeight_eq_prod_components (-1 : ℂ) g, hsum, ← Finset.prod_mul_distrib]

/-- Multiplicative weight of integrated vacuum diagrams; the even-valence hypothesis is used only for fermions. -/
noncomputable def dysonAmplitudeMultiplicativeWeight [DecidableEq α] [Fintype Label]
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (hparity : s = .fermion → ∀ a, 2 ∣ Fintype.card (Leg a))
    (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    (hc : ∀ {T : Finset α} (e : VertexDiagram Leg T) (order : Fin T.card ≃ ↥T),
      intervalIntegral.MeasurableLocallyBounded (orderedVertexPairingEvaluation s field kernel e order))
    (t : ℝ) : MultiplicativeWeight (VertexDiagram.connectedDecomposition (α := α) Leg) ℂ :=
  VertexDiagram.multiplicativeWeight
    (fun d => vertexDysonAmplitude g f s field kernel d t)
    (fun d => vertexDysonAmplitude_eq_prod_components g f hf s hparity field kernel hc d t)

/-- Sum integrated diagrams in dependent ordered coordinates. Each vertex order contributes
the same sum for any finite vertex set, even with label-dependent local leg types. -/
theorem sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData
    {L F : Type*} [Fintype L] {LocalLeg : L → Type*}
    [∀ a, Fintype (LocalLeg a)] [∀ a, LinearOrder (LocalLeg a)]
    [DecidableEq α] (S : Finset α)
    (g : L → ℂ) (f : L → ℝ → ℂ) (s : Statistics)
    (field : ∀ q, LocalLeg q → ℝ → F) (kernel : F → F → ℂ) (t : ℝ) :
    (∑ d : VertexDiagram LocalLeg S, vertexDysonAmplitude g f s field kernel d t) =
      (S.card.factorial : ℂ) *
        ∑ x : VertexDiagram.OrderedData LocalLeg S.card,
          (-1 : ℂ) ^ S.card * (∏ i, g (x.1 i)) *
            intervalIntegral.orderedSimplexIntegral S.card t
              (fun τ => orderedDataPairingEvaluation s field kernel x τ *
                sequenceTimeFactor f x.1 τ) := by
  classical
  have hcount : Fintype.card (Fin S.card ≃ ↥S) = S.card.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp)), Fintype.card_fin]
  conv_lhs =>
    simp only [vertexDysonAmplitude, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← hcount, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun order _ => ?_
  refine Fintype.sum_equiv (VertexDiagram.orderedDataEquiv order) _ _ fun d => ?_
  rw [d.vertexWeight_eq_prod_vertexLabel_order g order]
  rfl

end Common
end SecondQuantization
