import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Ordered vertex evaluations and Dyson amplitudes

The scalar vertex evolution and local field contraction are independent inputs.
Ordered evaluations factor with a residual crossing-parity weight; even leg types
allow the unsigned integrated factorization.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

/-- Evaluate a vertex diagram in any linearly ordered leg coordinates.
The kernel is supplied in these coordinates, so fixed external times, integrated
vertex times, and the choice of mixed time order are independent of the pairing. -/
noncomputable def vertexPairingEvaluation
    {α Label Position : Type*} {Leg : Label → Type*}
    [Fintype Position] [LinearOrder Position]
    (s : Statistics) {S : Finset α} (d : VertexDiagram Leg S)
    (order : Position ≃ (Σ v : ↥S, Leg (d.vertexLabel v)))
    (kernel : Position → Position → ℂ) : ℂ :=
  let p := d.pairing.transport order
  p.evaluation (p.weight s) kernel

/-- Evaluate an ordered vertex diagram using fields attached to each local leg and vertex time. -/
noncomputable def orderedVertexPairingEvaluation {α Label Field : Type*} {Leg : Label → Type*}
    [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S) {k : ℕ} (order : Fin k ≃ ↥S)
    (τ : Fin k → ℝ) : ℂ :=
  vertexPairingEvaluation s d (VertexDiagram.orderedLegEquiv d.vertexLabel order)
    (fun a b => kernel (field _ a.2 (τ a.1)) (field _ b.2 (τ b.1)))

/-- Fixed-time ordered vertex integrands factor after cancellation of the residual crossing-parity
weight. Vertex times may be fixed external parameters or integration variables. -/
theorem pow_mul_orderedVertexIntegrand_eq_prod_components
    {α Label Field : Type*} [DecidableEq α] {Leg : Label → Type*}
    [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]
    (f : Label → ℝ → ℂ)
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (inter : ℕ)
    (hcrossing :
      ((VertexDiagram.orderedDataEquiv (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2.crossingCount % 2 =
        ((∑ B : d.vertexGraph.componentPartitionOn.parts,
          ((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2.crossingCount) + inter) % 2)
    (τ : Fin S.card → ℝ) :
    (s.zetaInt : ℂ) ^ inter *
      (orderedVertexPairingEvaluation s field kernel d
          (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) τ *
        sequenceTimeFactor f
          (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ) =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        orderedVertexPairingEvaluation s field kernel (d.restrictComponent B.2)
          (orders B) (shuffle.timeAssignment τ B) *
        sequenceTimeFactor f (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))
          (shuffle.timeAssignment τ B) := by
  classical
  have hpair :
      (s.zetaInt : ℂ) ^ inter * orderedVertexPairingEvaluation s field kernel d
          (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) τ =
        ∏ B : d.vertexGraph.componentPartitionOn.parts,
          orderedVertexPairingEvaluation s field kernel (d.restrictComponent B.2)
            (orders B) (shuffle.timeAssignment τ B) := by
    unfold orderedVertexPairingEvaluation vertexPairingEvaluation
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
    simpa only [PairingOn.weight, FamilySlotShuffleTo.timeAssignment,
      VertexDiagram.orderedDataEquiv, VertexDiagram.equivSigma, Equiv.trans_apply,
      Equiv.sigmaCongr_apply, PairingOn.transportEquiv, Equiv.arrowCongr_apply,
      Equiv.refl_apply, Equiv.symm_symm] using
      PairingOn.pow_mul_evaluation_pow_crossingCount_eq_prod_components
        (s.zetaInt : ℂ) (by rw [pow_two]; exact_mod_cast s.zeta_sq)
        (((VertexDiagram.orderedDataEquiv
          (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2)
        (fun B => ((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2)
        (d.componentOrderedPairEquiv orders shuffle) inter
        (fun a b => kernel (field _ a.2 (τ a.1)) (field _ b.2 (τ b.1)))
        (fun B a b => kernel (field _ a.2 (τ (shuffle.slotEquiv ⟨B, a.1⟩)))
          (field _ b.2 (τ (shuffle.slotEquiv ⟨B, b.1⟩))))
        hcrossing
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
  rw [← mul_assoc, hpair, htime, ← Finset.prod_mul_distrib]

variable {α Label Field : Type*} {Leg : Label → Type*}
  [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]

/-- Dyson amplitude with local fields and scalar vertex evolution on arbitrary labelled vertices. -/
noncomputable def vertexDysonAmplitude [DecidableEq α]
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (s : Statistics)
    (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S) (t : ℝ) : ℂ :=
  (-1 : ℂ) ^ S.card * d.vertexWeight g *
    ∑ order : Fin S.card ≃ ↥S, intervalIntegral.orderedSimplexIntegral S.card t
      (fun τ => orderedVertexPairingEvaluation s field kernel d order τ *
        sequenceTimeFactor f (fun i => d.vertexLabel (order i)) τ)

/-- The Dyson amplitude factors over connected components for even-leg vertices and measurable,
locally bounded ordered pairing evaluations. -/
theorem vertexDysonAmplitude_eq_prod_components [DecidableEq α]
    (heven : ∀ a, 2 ∣ Fintype.card (Leg a))
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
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
        simpa only [pow_zero, one_mul, FamilySlotShuffleTo.ambientIntegrand,
          Finpartition.assembleOrder, π] using
          pow_mul_orderedVertexIntegrand_eq_prod_components f s field kernel d orders shuffle 0
            (by simpa only [Nat.add_zero] using
              d.orderedData_crossingCount_mod_two_eq_sum_components orders shuffle heven) τ)
      (fun B order => (hc _ order).mul
        (intervalIntegral.Continuous.measurableLocallyBounded
          (continuous_sequenceTimeFactor f hf
            (fun i => (d.restrictComponent B.2).vertexLabel (order i)))))
  simp only [one_mul] at hsum
  unfold vertexDysonAmplitude
  rw [d.pow_card_mul_vertexWeight_eq_prod_components (-1 : ℂ) g, hsum, ← Finset.prod_mul_distrib]

/-- Multiplicative weight of integrated vacuum diagrams with arbitrary even local leg types. -/
noncomputable def dysonAmplitudeMultiplicativeWeight [DecidableEq α] [Fintype Label]
    (heven : ∀ a, 2 ∣ Fintype.card (Leg a))
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    (hc : ∀ {T : Finset α} (e : VertexDiagram Leg T) (order : Fin T.card ≃ ↥T),
      intervalIntegral.MeasurableLocallyBounded (orderedVertexPairingEvaluation s field kernel e order))
    (t : ℝ) : MultiplicativeWeight (VertexDiagram.connectedDecomposition (α := α) Leg) ℂ :=
  VertexDiagram.multiplicativeWeight
    (fun d => vertexDysonAmplitude g f s field kernel d t)
    (fun d => vertexDysonAmplitude_eq_prod_components heven g f hf s field kernel hc d t)

/-- Sum integrated diagrams in dependent ordered coordinates. Each vertex order contributes
the same sum, even when the local leg type depends on the vertex label. -/
theorem sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData
    {L F : Type*} [Fintype L] {LocalLeg : L → Type*}
    [∀ a, Fintype (LocalLeg a)] [∀ a, LinearOrder (LocalLeg a)]
    {N : ℕ} (S : Finset (Fin N))
    (g : L → ℂ) (f : L → ℝ → ℂ) (s : Statistics)
    (field : ∀ q, LocalLeg q → ℝ → F) (kernel : F → F → ℂ) (t : ℝ) :
    (∑ d : VertexDiagram LocalLeg S, vertexDysonAmplitude g f s field kernel d t) =
      (S.card.factorial : ℂ) *
        ∑ x : (Σ q : Fin S.card → L, PairingOn (Lex (Σ i : Fin S.card, LocalLeg (q i)))),
          (-1 : ℂ) ^ S.card * (∏ i, g (x.1 i)) *
            intervalIntegral.orderedSimplexIntegral S.card t
              (fun τ => x.2.evaluation (x.2.weight s)
                (fun a b => kernel (field _ a.2 (τ a.1)) (field _ b.2 (τ b.1))) *
                sequenceTimeFactor f x.1 τ) := by
  classical
  let A : (Σ q : Fin S.card → L, PairingOn (Lex (Σ i : Fin S.card, LocalLeg (q i)))) → ℂ :=
    fun x => (-1 : ℂ) ^ S.card * (∏ i, g (x.1 i)) *
      intervalIntegral.orderedSimplexIntegral S.card t
        (fun τ => x.2.evaluation (x.2.weight s)
          (fun a b => kernel (field _ a.2 (τ a.1)) (field _ b.2 (τ b.1))) *
          sequenceTimeFactor f x.1 τ)
  change _ = (S.card.factorial : ℂ) * ∑ x, A x
  simp_rw [vertexDysonAmplitude, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ order : Fin S.card ≃ ↥S,
          ∑ d : VertexDiagram LocalLeg S, A (VertexDiagram.orderedDataEquiv order d) := by
        apply Finset.sum_congr rfl
        intro order _
        apply Finset.sum_congr rfl
        intro d _
        rw [d.vertexWeight_eq_prod_vertexLabel_order g order]
        rfl
    _ = ∑ _order : Fin S.card ≃ ↥S, ∑ x, A x :=
      Finset.sum_congr rfl fun order _ => Equiv.sum_comp (VertexDiagram.orderedDataEquiv order) A
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (S.orderIsoOfFin rfl).toEquiv,
        Fintype.card_fin]
      simp only [nsmul_eq_mul]
      rw [Finset.mul_sum]

end Common
end SecondQuantization
