import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered

set_option linter.style.header false

/-!
# Flattened quartic pairing evaluation

Transport the dependent-leg component factorization to the fixed-width quartic leg order.
-/

namespace SecondQuantization
namespace Common

open Combinatorics


/-- Evaluate an ordered vertex diagram using fields attached to each local leg and vertex time. -/
noncomputable def orderedVertexPairingEvaluation {α Label Field : Type*} {Leg : Label → Type*}
    [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S) {k : ℕ} (order : Fin k ≃ ↥S)
    (τ : Fin k → ℝ) : ℂ :=
  let p := ((VertexDiagram.orderedDataEquiv order) d).2
  p.evaluation (p.weight s) (fun a b =>
    kernel (field _ a.2 (τ a.1)) (field _ b.2 (τ b.1)))

/-- Local fields on arbitrary even-leg vertices give multiplicative ordered pairing evaluations.
The even-cardinality hypothesis is needed for the crossing-parity factorization. -/
theorem orderedVertexPairingEvaluation_eq_prod_components
    {α Label Field : Type*} [DecidableEq α] {Leg : Label → Type*}
    [∀ a, Fintype (Leg a)] [∀ a, LinearOrder (Leg a)]
    (heven : ∀ a, 2 ∣ Fintype.card (Leg a))
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset α} (d : VertexDiagram Leg S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (τ : Fin S.card → ℝ) :
    orderedVertexPairingEvaluation s field kernel d
        (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle) τ =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        orderedVertexPairingEvaluation s field kernel (d.restrictComponent B.2)
          (orders B) (fun i => τ (shuffle.slotEquiv ⟨B, i⟩)) := by
  classical
  unfold orderedVertexPairingEvaluation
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
  simpa only [one_mul] using PairingOn.evaluation_eq_mul_prod_components
    (((VertexDiagram.orderedDataEquiv
      (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)) d).2)
    (fun B => ((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2)
    (d.componentOrderedPairEquiv orders shuffle)
    _ (1 : ℂ)
    (fun B => (((VertexDiagram.orderedDataEquiv (orders B)) (d.restrictComponent B.2)).2).weight s)
    (fun a b => kernel (field _ a.2 (τ a.1)) (field _ b.2 (τ b.1)))
    (fun B a b => kernel (field _ a.2 (τ (shuffle.slotEquiv ⟨B, a.1⟩)))
      (field _ b.2 (τ (shuffle.slotEquiv ⟨B, b.1⟩))))
    (by
      rw [one_mul]
      exact BlochDeDominicis.PairingOn.weight_eq_prod_of_crossingCount_mod_two_eq s _ _
        (d.orderedData_crossingCount_mod_two_eq_sum_components orders shuffle heven))
    (fun B pr => by
      rw [d.componentOrderedPairEquiv_apply orders shuffle B pr]
      rw [hfield B pr.1.1, hfield B pr.1.2])

variable {Label : Type*} {N : ℕ}

/-- The scalar evaluation of an assembled ordered quartic pairing factors over connected components
for fields determined by a vertex label, a local leg, and the assigned time. -/
theorem QuarticDiagram.pairingInOrder_evaluation_eq_prod_components
    {Field : Type*} (s : Statistics) {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (orders : d.vertexGraph.componentPartitionOn.PartOrders)
    (shuffle : d.vertexGraph.componentPartitionOn.PartShuffle)
    (field : Label → Fin 4 → ℝ → Field) (kernel : Field → Field → ℂ)
    (τ : Fin S.card → ℝ) :
    let value {k : ℕ} (q : Fin k → Label) (t : Fin k → ℝ) :=
      fun (a b : Fin (2 * (2 * k))) => kernel (orderedQuarticLegFamily (fun i l => field (q i) l (t i)) a)
        (orderedQuarticLegFamily (fun i l => field (q i) l (t i)) b)
    (d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).evaluation
        ((d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).weight s)
        (value (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ) =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        (QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).evaluation
          ((QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).weight s)
          (value (fun i => (d.restrictComponent B.2).vertexLabel (orders B i)) (fun i => τ (shuffle.slotEquiv ⟨B, i⟩))) := by
  classical
  intro value
  let pairValue := value (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ
  let localPairValue := fun B : d.vertexGraph.componentPartitionOn.parts =>
    value (fun i => (d.restrictComponent B.2).vertexLabel (orders B i)) (fun i => τ (shuffle.slotEquiv ⟨B, i⟩))
  change (d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).evaluation
      ((d.pairingInOrder (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle)).weight s) pairValue =
    ∏ B : d.vertexGraph.componentPartitionOn.parts,
      (QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).evaluation
        ((QuarticDiagram.pairingInOrder (d.restrictComponent B.2) (orders B)).weight s) (localPairValue B)
  let e (n : ℕ) : Fin (2 * (2 * n)) ≃ Lex (Σ _ : Fin n, Fin 4) :=
    (orderedQuarticLegEquiv n).trans ((Equiv.sigmaEquivProd (Fin n) (Fin 4)).symm.trans toLex)
  have hmono (n : ℕ) : StrictMono (e n) := by
    intro p q hpq
    change Sigma.Lex (· < ·) (fun _ : Fin n => (· < ·))
      (⟨(orderedQuarticLegEquiv n p).1, (orderedQuarticLegEquiv n p).2⟩ : Σ _ : Fin n, Fin 4)
      (⟨(orderedQuarticLegEquiv n q).1, (orderedQuarticLegEquiv n q).2⟩ : Σ _ : Fin n, Fin 4)
    rcases (FiniteIndex.blockEquiv_lt_iff
      (by ring : 2 * (2 * n) = n * 4) p q).1 hpq with h | ⟨h, hl⟩
    · exact Sigma.Lex.left _ _ h
    · change (orderedQuarticLegEquiv n p).1 = (orderedQuarticLegEquiv n q).1 at h
      rw [h]
      exact Sigma.Lex.right _ _ hl
  have heval {T : Finset (Fin N)} (q : QuarticDiagram Label N T)
      (order : QuarticVertexOrder T) (v : Fin (2 * (2 * T.card)) → Fin (2 * (2 * T.card)) → ℂ) :
      (q.pairingInOrder order).evaluation ((q.pairingInOrder order).weight s) v =
        (((VertexDiagram.orderedDataEquiv order) q).2).evaluation
          (((VertexDiagram.orderedDataEquiv order) q).2.weight s)
          (fun a b => v ((e T.card).symm a) ((e T.card).symm b)) := by
    refine BlochDeDominicis.PairingOn.evaluation_eq_of_partnerEquiv_strictMono s _ _
      (e T.card) ?_ (hmono T.card) v
    intro p
    exact ((e T.card).apply_symm_apply (((VertexDiagram.orderedDataEquiv order) q).2.partner (e T.card p))).symm
  simp_rw [heval]
  simpa only [orderedVertexPairingEvaluation, pairValue, localPairValue, value,
    orderedQuarticLegFamily, e, Equiv.symm_trans_apply, Equiv.apply_symm_apply] using
    (orderedVertexPairingEvaluation_eq_prod_components
      (Leg := fun _ : Label => Fin 4) (fun _ => by decide) s field kernel d orders shuffle τ)


end Common
end SecondQuantization
