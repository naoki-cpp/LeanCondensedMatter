import LeanCondensedMatter.Math.Analysis.OrderedSimplex.FamilyShuffle
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Ordered vertex evaluations and Dyson amplitudes

The scalar vertex evolution and local field contraction are independent inputs.
Component factorization applies to arbitrary even local leg types. Flattened
even-width coordinates are used only to compare with finite-position Wick coefficients.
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
      exact congrArg₂ kernel (hfield B pr.1.1) (hfield B pr.1.2))

/-- The dependent-leg evaluation agrees with the flattened even-width Wick coordinates. -/
theorem orderedVertexPairingEvaluation_eq_flat {Label Field : Type*} {N : ℕ}
    (r : ℕ) (s : Statistics) (field : Label → Fin (2 * r) → ℝ → Field) (kernel : Field → Field → ℂ)
    {S : Finset (Fin N)} (d : Combinatorics.VertexDiagram (fun _ : Label => Fin (2 * r)) S)
    (order : (Fin S.card ≃ ↥S)) (τ : Fin S.card → ℝ) :
    orderedVertexPairingEvaluation (Leg := fun _ : Label => Fin (2 * r)) s field kernel d order τ =
      (d.pairingInOrder r order).evaluation ((d.pairingInOrder r order).weight s)
        (fun a b =>
          kernel (FiniteIndex.evenBlockFamily r (fun i l => field (d.vertexLabel (order i)) l (τ i)) a)
            (FiniteIndex.evenBlockFamily r (fun i l => field (d.vertexLabel (order i)) l (τ i)) b)) := by
  classical
  let e (n : ℕ) : Fin (2 * (r * n)) ≃ Lex (Σ _ : Fin n, Fin (2 * r)) :=
    (FiniteIndex.evenBlockEquiv r n).trans ((Equiv.sigmaEquivProd (Fin n) (Fin (2 * r))).symm.trans toLex)
  have hmono (n : ℕ) : StrictMono (e n) := by
    intro p q hpq
    change Sigma.Lex (· < ·) (fun _ : Fin n => (· < ·))
      (⟨(FiniteIndex.evenBlockEquiv r n p).1, (FiniteIndex.evenBlockEquiv r n p).2⟩ : Σ _ : Fin n, Fin (2 * r))
      (⟨(FiniteIndex.evenBlockEquiv r n q).1, (FiniteIndex.evenBlockEquiv r n q).2⟩ : Σ _ : Fin n, Fin (2 * r))
    rcases (FiniteIndex.blockEquiv_lt_iff
      (by ring : 2 * (r * n) = n * (2 * r)) p q).1 hpq with h | ⟨h, hl⟩
    · exact Sigma.Lex.left _ _ h
    · change (FiniteIndex.evenBlockEquiv r n p).1 = (FiniteIndex.evenBlockEquiv r n q).1 at h
      rw [h]
      exact Sigma.Lex.right _ _ hl
  let v : Fin (2 * (r * S.card)) → Fin (2 * (r * S.card)) → ℂ :=
    fun a b => kernel
      (FiniteIndex.evenBlockFamily r (fun i l => field (d.vertexLabel (order i)) l (τ i)) a)
      (FiniteIndex.evenBlockFamily r (fun i l => field (d.vertexLabel (order i)) l (τ i)) b)
  symm
  calc
    (d.pairingInOrder r order).evaluation ((d.pairingInOrder r order).weight s) v =
        (((VertexDiagram.orderedDataEquiv order) d).2).evaluation
          (((VertexDiagram.orderedDataEquiv order) d).2.weight s)
          (fun a b => v ((e S.card).symm a) ((e S.card).symm b)) := by
      refine BlochDeDominicis.PairingOn.evaluation_eq_of_partnerEquiv_strictMono s _ _
        (e S.card) ?_ (hmono S.card) v
      intro p
      exact ((e S.card).apply_symm_apply (((VertexDiagram.orderedDataEquiv order) d).2.partner (e S.card p))).symm
    _ = orderedVertexPairingEvaluation s field kernel d order τ := by
      unfold orderedVertexPairingEvaluation
      apply congrArg (fun K => (((VertexDiagram.orderedDataEquiv order) d).2).evaluation
        (((VertexDiagram.orderedDataEquiv order) d).2.weight s) K)
      funext a b
      simp only [v, e, FiniteIndex.evenBlockFamily, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
      rfl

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

/-- The Dyson amplitude factors over connected components for even-leg vertices and continuous
ordered integrands. -/
theorem vertexDysonAmplitude_eq_prod_components [DecidableEq α]
    (heven : ∀ a, 2 ∣ Fintype.card (Leg a))
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    (hc : ∀ {T : Finset α} (e : VertexDiagram Leg T) (order : Fin T.card ≃ ↥T),
      Continuous (orderedVertexPairingEvaluation s field kernel e order))
    {S : Finset α} (d : VertexDiagram Leg S) (t : ℝ) :
    vertexDysonAmplitude g f s field kernel d t =
      ∏ B : d.vertexGraph.componentPartitionOn.parts,
        vertexDysonAmplitude g f s field kernel (d.restrictComponent B.2) t := by
  classical
  have hsum :=
    Finpartition.sum_order_orderedSimplexIntegral_eq_prod_sum_partOrders
      d.vertexGraph.componentPartitionOn t
      (fun order τ => orderedVertexPairingEvaluation s field kernel d order τ *
        sequenceTimeFactor f (fun i => d.vertexLabel (order i)) τ)
      (fun B order τ => orderedVertexPairingEvaluation s field kernel (d.restrictComponent B.2) order τ *
        sequenceTimeFactor f (fun i => (d.restrictComponent B.2).vertexLabel (order i)) τ)
      (fun orders shuffle => by
        funext τ
        have htime :
            sequenceTimeFactor f
              (fun i => d.vertexLabel (d.vertexGraph.componentPartitionOn.assembleOrder orders shuffle i)) τ =
            ∏ B : d.vertexGraph.componentPartitionOn.parts,
              sequenceTimeFactor f (fun i => (d.restrictComponent B.2).vertexLabel (orders B i))
                (shuffle.timeAssignment τ B) := by
          unfold sequenceTimeFactor
          rw [← Equiv.prod_comp shuffle.slotEquiv, Finset.prod_sigma']
          apply Fintype.prod_congr
          intro x
          obtain ⟨B, i⟩ := x
          simp only [FamilySlotShuffleTo.timeAssignment_apply]
          rw [← d.restrictComponent_vertexLabel_assembleOrder orders shuffle B i]
        rw [orderedVertexPairingEvaluation_eq_prod_components heven s field kernel d orders shuffle τ, htime]
        simp only [FamilySlotShuffleTo.ambientIntegrand, Finset.prod_mul_distrib]
        rfl)
      (fun B order => intervalIntegral.Continuous.measurableLocallyBounded
        ((hc _ order).mul (continuous_sequenceTimeFactor f hf
          (fun i => (d.restrictComponent B.2).vertexLabel (order i)))))
  unfold vertexDysonAmplitude
  rw [d.pow_card_mul_vertexWeight_eq_prod_components (-1 : ℂ) g, hsum, ← Finset.prod_mul_distrib]

/-- Multiplicative weight of integrated vacuum diagrams with arbitrary even local leg types. -/
noncomputable def dysonAmplitudeMultiplicativeWeight [DecidableEq α] [Fintype Label]
    (heven : ∀ a, 2 ∣ Fintype.card (Leg a))
    (g : Label → ℂ) (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q))
    (s : Statistics) (field : ∀ q, Leg q → ℝ → Field) (kernel : Field → Field → ℂ)
    (hc : ∀ {T : Finset α} (e : VertexDiagram Leg T) (order : Fin T.card ≃ ↥T),
      Continuous (orderedVertexPairingEvaluation s field kernel e order))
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

/-- Sum integrated fixed even-width diagrams by ordered label sequences and flattened pairings.
Each vertex order contributes the same sum, giving the factorial multiplicity. -/
theorem sum_vertexDysonAmplitude_eq_factorial_mul_sum_orderedData
    {L F : Type*} [Fintype L] {N : ℕ} (r : ℕ) (S : Finset (Fin N))
    (g : L → ℂ) (f : L → ℝ → ℂ) (s : Statistics)
    (field : L → Fin (2 * r) → ℝ → F) (kernel : F → F → ℂ) (t : ℝ) :
    (∑ d : Combinatorics.VertexDiagram (fun _ : L => Fin (2 * r)) S, vertexDysonAmplitude g f s field kernel d t) =
      (S.card.factorial : ℂ) *
        ∑ x : Combinatorics.VertexDiagram.FlatOrderedData r L S.card,
          (-1 : ℂ) ^ S.card * (∏ i, g (x.1 i)) *
            intervalIntegral.orderedSimplexIntegral S.card t
              (fun τ => x.2.evaluation (x.2.weight s)
                (fun a b => kernel (FiniteIndex.evenBlockFamily r (fun i l => field (x.1 i) l (τ i)) a)
                  (FiniteIndex.evenBlockFamily r (fun i l => field (x.1 i) l (τ i)) b)) *
                sequenceTimeFactor f x.1 τ) := by
  classical
  let A : Combinatorics.VertexDiagram.FlatOrderedData r L S.card → ℂ := fun x =>
    (-1 : ℂ) ^ S.card * (∏ i, g (x.1 i)) *
      intervalIntegral.orderedSimplexIntegral S.card t
        (fun τ => x.2.evaluation (x.2.weight s)
          (fun a b => kernel (FiniteIndex.evenBlockFamily r (fun i l => field (x.1 i) l (τ i)) a)
            (FiniteIndex.evenBlockFamily r (fun i l => field (x.1 i) l (τ i)) b)) *
          sequenceTimeFactor f x.1 τ)
  change _ = (S.card.factorial : ℂ) * ∑ x, A x
  rw [sum_vertexDysonAmplitude_eq_factorial_mul_sum_dependentOrderedData]
  let e := VertexDiagram.flatOrderedDataEquiv (Label := L) r S.card
  rw [← Equiv.sum_comp e A]
  apply congrArg (fun z : ℂ => (S.card.factorial : ℂ) * z)
  apply Finset.sum_congr rfl
  intro x _
  let order : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  obtain ⟨d, rfl⟩ :=
    (VertexDiagram.orderedDataEquiv (Leg := fun _ : L => Fin (2 * r)) order).surjective x
  change (-1 : ℂ) ^ S.card * (∏ i, g (d.vertexLabel (order i))) *
      intervalIntegral.orderedSimplexIntegral S.card t
        (fun τ => orderedVertexPairingEvaluation s field kernel d order τ *
          sequenceTimeFactor f (fun i => d.vertexLabel (order i)) τ) =
    A (VertexDiagram.orderedFlatDataEquiv r order d)
  simp_rw [orderedVertexPairingEvaluation_eq_flat r]
  rfl

end Common
end SecondQuantization
