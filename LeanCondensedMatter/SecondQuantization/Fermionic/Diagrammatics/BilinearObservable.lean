import LeanCondensedMatter.Math.Combinatorics.Cumulant.Product
import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.LegOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.VertexProduct
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.VertexCoefficients
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.GroupedSourceMoments
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.SourceCumulants
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Logic.Equiv.Fin.Basic
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonInsertion
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonPartitionFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# One-body source Dyson expansions and thermal traces

Number-conserving one-body operators are lifted with `occupationDgamma`.
Their stable two-insertion Dyson coefficients expand in the canonical four
elementary source fields. Vacuum normalization removes vacuum components;
grouped connectedness removes the product of the normalized one-point moments.

The stable order retains the first observable at coincident times. For ordered
imaginary times on the thermal interval, the diagram coefficients are the
Taylor coefficients of the normalized interacting traces near zero coupling.
Finite configuration averaging follows normalization and subtraction.
-/

namespace SecondQuantization.Fermionic

open AlgebraicFock (occupationDgamma)

open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {r : ℕ}

/-- The fixed elementary field labels of two number-conserving bilinears.
The order is creation, annihilation, creation, annihilation. -/
def pairedObservableExternalLabels (p : (Mode × Mode) × (Mode × Mode)) : Fin 4 → Common.FieldLabel Mode :=
  fun e => if e = 0 then .creation p.1.1 else if e = 1 then .annihilation p.1.2
    else if e = 2 then .creation p.2.1 else .annihilation p.2.2

omit [Fintype Mode] in
/-- At every perturbative order, the signed four-field interaction-picture
product is the ordinary stable time-ordered product of two even bilinear
events and the full number-conserving interaction vertices. No fermionic sign is
attached to exchanging the composite events. At equal observable times this
identity uses the stable fixed-block order, not symmetric observable ordering. -/
theorem sourceVertexProduct_eq_pairedObservableProduct
    {n : ℕ} (ε : Mode → ℝ) (τ τ' : ℝ) (i j k l : Mode)
    (q : Fin n → Common.NumberConservingVertexLabel Mode r) (σ : Fin n → ℝ) :
    sourceVertexProduct (E := 2) ε
        (pairedObservableExternalLabels ((i, j), (k, l))) (Common.pairedExternalTimes τ τ') q σ =
      ((Combinatorics.stableEventOrder (m := 2)
          (fun e => if e = 0 then τ else τ') σ).map
        (fun e => ((Common.pairedExternalEventBlock e).map
          (vertexEventOperator (E := 2) ε (pairedObservableExternalLabels ((i, j), (k, l)))
            (Common.pairedExternalTimes τ τ') q σ)).prod)).prod := by
  unfold sourceVertexProduct
  rw [Common.stableEventOrder_paired]
  have hsign : sourceOrderSign (E := 2)
      (Common.pairedExternalTimes τ τ') = 1 := by
    unfold sourceOrderSign
    rw [Common.legOrderPerm_sign_paired (r := 0) τ τ'
      (Fin.elim0 : Fin 0 → ℝ)]
    simp
  rw [hsign, one_smul]
  rw [List.map_flatMap]
  simp only [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def]

/-- The two full observable insertions and unchanged interaction-picture vertices
in the stable composite-event ordering. -/
noncomputable def bilinearObservableTimedEventOperator {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode r) (σ : Fin n → ℝ) :
    (Fin (2 * 1) ⊕ Fin n) →
      OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Sum.elim
    (fun e => if e = 0 then imaginaryTimeEvolve ε τ (occupationDgamma leftKernel)
      else imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel))
    (fun v => Common.interactionPicture (fermionEnergy ε)
      (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg (q v)) (σ v))

/-- At every perturbative order, the stable product of full observables and
interaction vertices is the observable-kernel-weighted sum of the canonical
signed four-field products. Each composite observable occurs exactly once.
The equal-observable-time convention is stable, not half-symmetrized. -/
theorem bilinearObservableTimedEventProduct_eq_four_fields {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode r) (σ : Fin n → ℝ) :
    ((Combinatorics.stableEventOrder (m := 2)
        (fun e => if e = 0 then τ else τ') σ).map
      (bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ)).prod =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) • sourceVertexProduct (E := 2) ε
          (pairedObservableExternalLabels ((i, j), (k, l))) (Common.pairedExternalTimes τ τ') q σ := by
  classical
  let times := Common.twoPointExternalTimes τ τ'
  let A := Module.End ℂ (OccupationFock Mode)
  let P : (Fin 2 → A) →ₘₗ[ℂ] (Fin n → A) →ₘₗ[ℂ] A :=
    (Common.timeOrderedVertexProduct ℂ A (m := 2) times σ).currySum
  let vertex (v : Fin n) := Common.interactionPicture (fermionEnergy ε)
    (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg (q v)) (σ v)
  let weight (e : Fin 2) (p : Mode × Mode) :=
    (if e = 0 then leftKernel else rightKernel) p.1 p.2
  let field (e : Fin 2) (p : Mode × Mode) :=
    externalFieldOperator ε (times e) (.creation p.1) *
      externalFieldOperator ε (times e) (.annihilation p.2)
  have hfull : bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ =
      Sum.elim (fun e : Fin 2 => ∑ p, weight e p • field e p) vertex := by
    funext t
    cases t with
    | inl e =>
        fin_cases e <;> simp [bilinearObservableTimedEventOperator, imaginaryTimeEvolve_occupationDgamma_eq_sum,
          weight, field, times, Fintype.sum_prod_type]
    | inr v => rfl
  have hfixed (p : Fin 2 → Mode × Mode) :
      Sum.elim (fun e => field e (p e)) vertex =
        fun e => ((Common.pairedExternalEventBlock e).map
          (vertexEventOperator (E := 2) ε
            (pairedObservableExternalLabels (p 0, p 1))
            (Common.pairedExternalTimes τ τ') q σ)).prod := by
    funext t
    cases t with
    | inl e =>
        fin_cases e <;>
          simp [field, times, Common.twoPointExternalTimes, Common.pairedExternalEventBlock,
            pairedObservableExternalLabels, Common.pairedExternalTimes, vertexEventOperator]
    | inr v => simp [vertex, Common.pairedExternalEventBlock, vertexEventOperator]
  have h := congrArg (fun f => f vertex) (P.map_sum (fun e p => weight e p • field e p))
  rw [sum_apply, ← (finTwoArrowEquiv (Mode × Mode)).symm.sum_comp] at h
  simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, smul_apply, Fin.prod_univ_two] at h
  simp only [P, MultilinearMap.currySum_apply', Common.timeOrderedVertexProduct_apply,
    ← hfull, hfixed] at h
  simp only [Fintype.sum_prod_type] at h
  simp_rw [sourceVertexProduct_eq_pairedObservableProduct]
  exact h

/-- The stable composite-observable Dyson integrand, with physical
time evolution and chemical-potential-shifted free Gibbs weight. -/
private noncomputable def bilinearObservableDysonIntegrand
    {n : ℕ} (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (σ : Fin n → ℝ) : ℂ :=
  (-1 : ℂ) ^ n *
    ∑ q : Fin n → Common.NumberConservingVertexLabel Mode r,
      (∏ i : Fin n, g (q i)) *
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (((Combinatorics.stableEventOrder (m := 2)
              (Common.twoPointExternalTimes τ τ') σ).map
            (bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ)).prod)

private theorem bilinearObservableDysonIntegrand_eq_four_fields
    {n : ℕ} (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (σ : Fin n → ℝ) :
    bilinearObservableDysonIntegrand ε β μ τ τ' g leftKernel rightKernel σ =
      ∑ p : (Mode × Mode) × (Mode × Mode),
        (leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2) *
          sourceVertexDysonIntegrand (E := 2) ε β μ g
            (pairedObservableExternalLabels p)
            (Common.pairedExternalTimes τ τ') σ := by
  classical
  unfold bilinearObservableDysonIntegrand sourceVertexDysonIntegrand Common.twoPointExternalTimes
  simp only [bilinearObservableTimedEventProduct_eq_four_fields, map_sum, map_smul,
    smul_eq_mul, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  iterate 4
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro _ _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The finite weighted four-field expansion supplies both the integrability
of the composite integrand and its integrated coefficient. -/
private theorem bilinearObservableDysonIntegrand_properties
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    intervalIntegral.MeasurableLocallyBounded
        (bilinearObservableDysonIntegrand (n := n) ε β μ τ τ' g leftKernel rightKernel) ∧
      intervalIntegral.orderedSimplexIntegral n β
        (bilinearObservableDysonIntegrand ε β μ τ τ' g leftKernel rightKernel) =
        ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
          (leftKernel i j * rightKernel k l) *
            sourceVertexDysonCoefficient (E := 2) ε β μ g
              (pairedObservableExternalLabels ((i, j), (k, l))) (Common.pairedExternalTimes τ τ') n := by
  classical
  have h := bilinearObservableDysonIntegrand_eq_four_fields (n := n) ε β μ τ τ' g leftKernel rightKernel
  have hterm (p : (Mode × Mode) × (Mode × Mode)) :=
    (intervalIntegral.measurableLocallyBounded_const
      (leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2)).mul
      (measurableLocallyBounded_sourceVertexDysonIntegrand (E := 2) (n := n) ε β μ g
        (pairedObservableExternalLabels p)
        (Common.pairedExternalTimes τ τ'))
  constructor
  · rw [funext h]
    exact intervalIntegral.MeasurableLocallyBounded.finsetSum Finset.univ _ (fun p _ => hterm p)
  · rw [intervalIntegral.orderedSimplexIntegral_congr h,
      intervalIntegral.orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded
        Finset.univ n β _ (fun p _ => hterm p)]
    simp_rw [intervalIntegral.orderedSimplexIntegral_smul]
    simp only [Fintype.sum_prod_type, sourceVertexDysonCoefficient]

omit [LinearOrder Mode] [Fintype Mode] in
/-- The two number-conserving observable blocks carry no net chemical-potential
factor: each creation and annihilation share the same time. -/
private theorem externalFieldFamilyChemicalPotentialFactor_pairedObservable
    (μ τ τ' : ℝ) (p : (Mode × Mode) × (Mode × Mode)) :
    externalFieldFamilyChemicalPotentialFactor μ (pairedObservableExternalLabels p)
      (Common.pairedExternalTimes τ τ') = 1 := by
  simp [externalFieldFamilyChemicalPotentialFactor, Fin.prod_univ_four,
    pairedObservableExternalLabels, Common.pairedExternalTimes,
    externalFieldChemicalPotentialFactor, ← Complex.exp_add]

/-- The elementary fields of a single number-conserving bilinear insertion. -/
def creationAnnihilationSourceLabels (p : Mode × Mode) : Fin 2 → Common.FieldLabel Mode :=
  fun e => if e = 0 then .creation p.1 else .annihilation p.2

omit [LinearOrder Mode] [Fintype Mode] in
private theorem externalFieldFamilyChemicalPotentialFactor_creationAnnihilation
    (μ τ : ℝ) (p : Mode × Mode) :
    externalFieldFamilyChemicalPotentialFactor μ (creationAnnihilationSourceLabels p)
      (fun _ => τ) = 1 := by
  simp [creationAnnihilationSourceLabels, externalFieldFamilyChemicalPotentialFactor,
    Fin.prod_univ_two, externalFieldChemicalPotentialFactor, ← Complex.exp_add]

/-- The disconnected partition of the two composite observables: each observable
has its own external component, without any component joining the observables. -/
def observablePairPartition : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := (Finset.supIndep_pair (by decide :
    ({0, 1} : Finset (Fin 4)) ≠ {2, 3})).2 (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- Identify the two adjacent creation-annihilation pairs for graph connectivity. -/
def observablePairOwner (i : Fin 4) : Fin 2 :=
  if i < 2 then 0 else 1

private theorem fibers_observablePairOwner :
    Finpartition.fibers observablePairOwner = observablePairPartition := by
  apply Finpartition.eq_of_part_eq_on
  intro i _
  have h₀ : ∀ j : Fin 4, j ∈ ({0, 1} : Finset (Fin 4)) →
      observablePairPartition.part j = {0, 1} :=
    fun j hj => observablePairPartition.part_eq_of_mem (by decide) hj
  have h₁ : ∀ j : Fin 4, j ∈ ({2, 3} : Finset (Fin 4)) →
      observablePairPartition.part j = {2, 3} :=
    fun j hj => observablePairPartition.part_eq_of_mem (by decide) hj
  fin_cases i
  · rw [h₀ _ (by decide)]
    ext j
    rw [Finpartition.mem_fibers_part]
    fin_cases j <;> decide
  · rw [h₀ _ (by decide)]
    ext j
    rw [Finpartition.mem_fibers_part]
    fin_cases j <;> decide
  · rw [h₁ _ (by decide)]
    ext j
    rw [Finpartition.mem_fibers_part]
    fin_cases j <;> decide
  · rw [h₁ _ (by decide)]
    ext j
    rw [Finpartition.mem_fibers_part]
    fin_cases j <;> decide

open Classical in
/-- In the two-bilinear response, the coefficient of the kernel-weighted
normalized covariance keeps exactly the vacuum-free diagrams connected after
grouping the two slots of each observable. The original oriented Dyson
amplitude, with its interaction weights and sign, is unchanged. -/
theorem coeff_weightedGroupedSourceCumulantSeries_pair_eq_sum_preconnected
    (ε : Mode → ℝ) (β τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    PowerSeries.coeff n (weightedGroupedSourceCumulantSeries (E := 2) ε β g
        pairedObservableExternalLabels (Common.pairedExternalTimes τ τ') observablePairPartition
        (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2)) =
      ∑ p : (Mode × Mode) × (Mode × Mode),
        (leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2) *
          ∑ d : VacuumFreeFixedWickDiagram Mode r 2 n (pairedObservableExternalLabels p),
            if (d.1.1.vertexGraph.map (Sum.map observablePairOwner id)).Preconnected then
              d.1.1.dysonAmplitude ε β g (Common.pairedExternalTimes τ τ') else 0 := by
  unfold weightedGroupedSourceCumulantSeries
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_C_mul, ← fibers_observablePairOwner]
  have hs : Function.Surjective observablePairOwner := by
    intro b
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  rw [coeff_groupedSourceCumulant_eq_sum_preconnected (E := 2) observablePairOwner hs ε β hβ g
    (pairedObservableExternalLabels p) (Common.pairedExternalTimes τ τ') (by decide) n]
  · rw [fibers_observablePairOwner]
    intro A
    have ha : A.1 = {0, 1} ∨ A.1 = {2, 3} := by
      simpa [observablePairPartition] using A.2
    rcases ha with ha | ha <;> rw [ha] <;> decide
  · rw [fibers_observablePairOwner]
    intro A B hAB
    have ha : A.1 = {0, 1} ∨ A.1 = {2, 3} := by
      simpa [observablePairPartition] using A.2
    have hb : B.1 = {0, 1} ∨ B.1 = {2, 3} := by
      simpa [observablePairPartition] using B.2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact False.elim (hAB (Subtype.ext (ha.trans hb.symm)))
    · rw [ha, hb]
      left
      decide
    · rw [ha, hb]
      right
      decide
    · exact False.elim (hAB (Subtype.ext (ha.trans hb.symm)))

/-- The grouped covariance uses the full four-field moment and its two
two-field restrictions. The ordinary two-element cumulant is their covariance. -/
private theorem groupedPairedObservableMoment_eq_covariance
    (ε : Mode → ℝ) (β : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (τ τ' : ℝ) (i j k l : Mode) :
    Finpartition.cumulantFromMoment
      (fun C => externalSubsetMomentSeries (E := 2) ε β g
        (pairedObservableExternalLabels ((i, j), (k, l))) (Common.pairedExternalTimes τ τ')
        (C.sup id)) observablePairPartition.parts =
      vacuumFreeSourceDysonSeries (E := 2) ε β g
        (pairedObservableExternalLabels ((i, j), (k, l))) (Common.pairedExternalTimes τ τ') -
      connectedSourceDysonSeries (K := 1) ε β g
        (creationAnnihilationSourceLabels (i, j)) (fun _ => τ) *
      connectedSourceDysonSeries (K := 1) ε β g
        (creationAnnihilationSourceLabels (k, l)) (fun _ => τ') := by
  classical
  let labels := pairedObservableExternalLabels ((i, j), (k, l))
  let times := Common.pairedExternalTimes τ τ'
  change Finpartition.cumulantFromMoment
    (fun C => externalSubsetMomentSeries (E := 2) ε β g labels times (C.sup id))
    ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) = _
  rw [Finpartition.cumulantFromMoment_pair _
    (by decide : ({0, 1} : Finset (Fin 4)) ≠ {2, 3})]
  simp only [Finset.sup_insert, Finset.sup_singleton, id_eq]
  rw [show ({0, 1} : Finset (Fin 4)) ⊔ {2, 3} = Finset.univ by decide]
  have hm := (externalSubsetSeries_eq_of_enumeration (E := 2) ε β g labels times
    (S := Finset.univ) (K := 2) (by decide) (by decide) id strictMono_id
    (fun _ => Finset.mem_univ _)).1
  simp only [Function.comp_id] at hm
  rw [hm, externalSubsetMomentSeries_pair (E := 2) ε β g labels times 0 1 (by decide),
    externalSubsetMomentSeries_pair (E := 2) ε β g labels times 2 3 (by decide)]
  congr 1; congr 1 <;> congr 1 <;> funext e <;> fin_cases e <;> rfl

/-- The grouped two-source cumulant subtracts the product of normalized
one-source means. This is not the elementary four-field cumulant. -/
private theorem weightedGroupedSourceCumulantSeries_pair_eq_covariance
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
      pairedObservableExternalLabels (Common.pairedExternalTimes τ τ') observablePairPartition
      (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2) =
      normalizedWeightedSourceDysonSeries (E := 2) ε β μ g
        pairedObservableExternalLabels (Common.pairedExternalTimes τ τ')
        (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2) -
        normalizedWeightedSourceDysonSeries (E := 1) ε β μ g
          creationAnnihilationSourceLabels (fun _ => τ) (fun p => leftKernel p.1 p.2) *
          normalizedWeightedSourceDysonSeries (E := 1) ε β μ g
            creationAnnihilationSourceLabels (fun _ => τ') (fun p => rightKernel p.1 p.2) := by
  classical
  symm
  rw [normalizedWeightedSourceDysonSeries_eq_vacuumFree (E := 2)
    ε β μ hβ g pairedObservableExternalLabels (Common.pairedExternalTimes τ τ')
    (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2)
    (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2)
    (fun p => by rw [externalFieldFamilyChemicalPotentialFactor_pairedObservable μ τ τ' p, mul_one]),
    normalizedWeightedSourceDysonSeries_eq_vacuumFree (E := 1)
      ε β μ hβ g creationAnnihilationSourceLabels (fun _ => τ)
      (fun p => leftKernel p.1 p.2) (fun p => leftKernel p.1 p.2)
      (fun p => by rw [externalFieldFamilyChemicalPotentialFactor_creationAnnihilation μ τ p, mul_one]),
    normalizedWeightedSourceDysonSeries_eq_vacuumFree (E := 1)
      ε β μ hβ g creationAnnihilationSourceLabels (fun _ => τ')
      (fun p => rightKernel p.1 p.2) (fun p => rightKernel p.1 p.2)
      (fun p => by rw [externalFieldFamilyChemicalPotentialFactor_creationAnnihilation μ τ' p, mul_one])]
  unfold weightedGroupedSourceCumulantSeries
  simp only [Fintype.sum_prod_type, vacuumFreeSourceDysonSeries_eq_connected_two]
  simp_rw [groupedPairedObservableMoment_eq_covariance (fun m => ε m - μ) β g τ τ']
  simp only [mul_sub, Finset.sum_sub_distrib]
  apply congrArg₂ (fun a b : PowerSeries ℂ => a - b) rfl
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  iterate 4
    apply Finset.sum_congr rfl
    intro _ _
  rw [map_mul]
  ring


end
end SecondQuantization.Fermionic

/-! ## Thermal trace identification -/

namespace SecondQuantization.Fermionic

open AlgebraicFock (occupationDgamma)

open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {r : ℕ}

/-- At every order the free-partition-weighted composite Dyson coefficient
is the Taylor coefficient of the actual unnormalized two-insertion thermal
trace. The free energy includes the chemical potential, and both insertions
are number neutral. The ordering is stable, including coincident times. -/
theorem weightedPairedSourceDysonCoefficient_mul_partition_eq_trace
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    (QuantumTheory.eigenbasisPartitionFunction (fermionEnergy (fun i => ε i - μ)) β : ℂ) *
      (∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          sourceVertexDysonCoefficient (E := 2) ε β μ g
            (pairedObservableExternalLabels ((i, j), (k, l))) (Common.pairedExternalTimes τ τ') n) =
      Common.dysonTwoInsertionTraceCoeff (fermionEnergy (fun i => ε i - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma leftKernel))
        (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma rightKernel))
        (β - τ) (τ - τ') τ' n := by
  classical
  let δ : Mode → ℝ := fun i => ε i - μ
  let energy := fermionEnergy δ
  let V := Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g
  let A := occupationDgamma leftKernel
  let B := occupationDgamma rightKernel
  let Z : ℂ := QuantumTheory.eigenbasisPartitionFunction energy β
  simp_rw [sourceVertexDysonCoefficient_eq_shiftedDispersion (E := 2) ε β μ,
    externalFieldFamilyChemicalPotentialFactor_pairedObservable (Mode := Mode) μ τ τ', one_mul]
  have hsource := bilinearObservableDysonIntegrand_properties δ β 0 τ τ' g leftKernel rightKernel n
  rw [← hsource.2]
  change Z * intervalIntegral.orderedSimplexIntegral n β
    (bilinearObservableDysonIntegrand δ β 0 τ τ' g leftKernel rightKernel) =
      Common.dysonTwoInsertionTraceCoeff energy V
        (Common.finiteContinuousOperatorAlgEquiv A) (Common.finiteContinuousOperatorAlgEquiv B)
        (β - τ) (τ - τ') τ' n
  rw [← intervalIntegral.orderedSimplexIntegral_smul]
  apply Common.orderedSimplexIntegral_eq_dysonTwoInsertionTraceCoeff energy V A B n h0 horder hβ
  · exact (intervalIntegral.measurableLocallyBounded_const Z).mul
      hsource.1
  · intro σ hσ _
    let ext : Fin 2 → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode := fun e =>
      if e = 0 then imaginaryTimeEvolve δ τ (occupationDgamma leftKernel)
      else imaginaryTimeEvolve δ τ' (occupationDgamma rightKernel)
    let vertex : Fin n → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
      fun i => -Common.interactionPicture energy V (σ i)
    let X := ((Combinatorics.stableEventOrder (m := 2)
      (Common.twoPointExternalTimes τ τ') σ).map (Sum.elim ext vertex)).prod
    have hG : bilinearObservableDysonIntegrand δ β 0 τ τ' g leftKernel rightKernel σ =
        Common.finiteGibbsExpectation energy β X := by
      have h := congrArg (Common.finiteGibbsExpectation energy β)
        (stableEventOrder_prod_sum_eq_interaction δ
          (Common.twoPointExternalTimes τ τ') ext g σ)
      simpa only [bilinearObservableDysonIntegrand, bilinearObservableTimedEventOperator, sub_zero, map_sum, map_smul,
        smul_eq_mul, energy, X, ext, vertex, V] using h
    change Z * bilinearObservableDysonIntegrand δ β 0 τ τ' g leftKernel rightKernel σ = _
    rw [hG, Common.eigenbasisPartitionFunction_mul_finiteGibbsExpectation]
    have hcut := Common.stableEventOrder_prod_two_eq_cut τ' τ horder σ hσ ext vertex
    change X = _ at hcut
    rw [hcut]
    simp only [map_mul, map_list_prod, List.map_take, List.map_drop, List.map_ofFn,
      Function.comp_def, vertex, map_neg, Common.continuousInteractionPicture, ext,
      ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      Common.interactionPicture, imaginaryTimeEvolve, A, B, energy]

/-- The coincident creation-annihilation insertion has the actual
one-observable thermal trace coefficient, multiplied by the free partition
function on the diagrammatic side. The stable order fixes creation before
annihilation at the same time. -/
theorem sourceVertexDysonCoefficient_mul_partition_eq_oneInsertionTrace
    (ε : Mode → ℝ) (β μ τ : ℝ) (h0 : 0 ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) (n : ℕ) :
    (QuantumTheory.eigenbasisPartitionFunction (fermionEnergy (fun k => ε k - μ)) β : ℂ) *
      sourceVertexDysonCoefficient (E := 1) ε β μ g
        (creationAnnihilationSourceLabels (i, j)) (fun _ => τ) n =
      Common.dysonOneInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (create i * annihilate j))
        (β - τ) τ n := by
  classical
  let δ : Mode → ℝ := fun k => ε k - μ
  let energy := fermionEnergy δ
  let V := Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g
  let A : Module.End ℂ (OccupationFock Mode) := create i * annihilate j
  let Z : ℂ := QuantumTheory.eigenbasisPartitionFunction energy β
  let labels : Fin 2 → Common.FieldLabel Mode := fun e =>
    if e = 0 then .creation i else .annihilation j
  have hphase : externalFieldFamilyChemicalPotentialFactor μ labels (fun _ => τ) = 1 :=
    externalFieldFamilyChemicalPotentialFactor_creationAnnihilation μ τ (i, j)
  change Z * sourceVertexDysonCoefficient (E := 1) ε β μ g labels (fun _ => τ) n = _
  rw [sourceVertexDysonCoefficient_eq_shiftedDispersion (E := 1) ε β μ,
    hphase, one_mul]
  let f := sourceVertexDysonIntegrand (E := 1) (n := n) δ β 0 g labels (fun _ => τ)
  have hf : intervalIntegral.MeasurableLocallyBounded f :=
    measurableLocallyBounded_sourceVertexDysonIntegrand (E := 1) δ β 0 g labels (fun _ => τ)
  change Z * intervalIntegral.orderedSimplexIntegral n β f =
    Common.dysonOneInsertionTraceCoeff energy V (Common.finiteContinuousOperatorAlgEquiv A)
      (β - τ) τ n
  rw [← intervalIntegral.orderedSimplexIntegral_smul]
  apply Common.orderedSimplexIntegral_eq_dysonOneInsertionTraceCoeff energy V A n h0 hβ
  · exact (intervalIntegral.measurableLocallyBounded_const Z).mul hf
  · intro σ hσ _
    let ext : Fin 2 → Module.End ℂ (OccupationFock Mode) := fun e =>
      externalFieldOperator δ τ (labels e)
    let vertex : Fin n → Module.End ℂ (OccupationFock Mode) :=
      fun v => -Common.interactionPicture energy V (σ v)
    let L := Combinatorics.stableEventOrder (m := 2)
      (Common.twoPointExternalTimes τ τ) σ
    let X := (L.map (Sum.elim ext vertex)).prod
    have ht : (fun _ : Fin 2 => τ) = Common.twoPointExternalTimes τ τ := by
      funext e
      simp [Common.twoPointExternalTimes]
    have hfixed (q : Fin n → Common.NumberConservingVertexLabel Mode r) :
        sourceVertexProduct (E := 1) δ labels (fun _ => τ) q σ =
          (L.map (Sum.elim ext (fun v => Common.interactionPicture energy
            (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg (q v))
            (σ v)))).prod := by
      unfold sourceVertexProduct
      rw [ht, sourceOrderSign_twoPoint]
      simp only [twoPointExternalOrderSign, lt_irrefl, ite_false, one_smul]
      apply congrArg List.prod
      apply List.map_congr_left
      intro event _
      cases event with
      | inl e => simp [vertexEventOperator, ext, Common.twoPointExternalTimes]
      | inr v => rfl
    have hG : f σ = Common.finiteGibbsExpectation energy β X := by
      have h := congrArg (Common.finiteGibbsExpectation energy β)
        (stableEventOrder_prod_sum_eq_interaction
          δ (Common.twoPointExternalTimes τ τ) ext g σ)
      simpa only [f, sourceVertexDysonIntegrand, sub_zero, hfixed, map_sum, map_smul,
        smul_eq_mul, X, L, vertex, energy, V] using h
    change Z * f σ = _
    rw [hG, Common.eigenbasisPartitionFunction_mul_finiteGibbsExpectation]
    have hcut := Common.stableEventOrder_prod_two_eq_cut τ τ le_rfl σ hσ ext vertex
    change X = _ at hcut
    rw [hcut]
    have hA : ext 0 * ext 1 = Common.interactionPicture energy A τ := by
      change externalFieldOperator δ τ (labels 0) * externalFieldOperator δ τ (labels 1) =
        Common.heisenbergEvolve energy τ A
      simp only [labels, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
        ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), externalFieldOperator_creation,
        externalFieldOperator_annihilation, imaginaryTimeEvolve, energy, A, map_mul]
    simp only [Nat.sub_self, List.take_zero, List.prod_nil, one_mul, add_zero]
    rw [mul_assoc _ (ext 0), ← mul_assoc (ext 0), hA]
    simp only [map_mul, map_list_prod, List.map_take, List.map_drop, List.map_ofFn,
      Function.comp_def, vertex, map_neg, Common.continuousInteractionPicture, mul_assoc]

private theorem dysonOneInsertionTraceCoeff_occupationDgamma
    (energy : Occupation Mode → ℝ)
    (V : Module.End ℂ (OccupationFock Mode)) (kernel : Mode → Mode → ℂ)
    (a b : ℝ) (n : ℕ) :
    Common.dysonOneInsertionTraceCoeff energy V
      (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma kernel)) a b n =
      ∑ i : Mode, ∑ j : Mode, kernel i j *
        Common.dysonOneInsertionTraceCoeff energy V
          (Common.finiteContinuousOperatorAlgEquiv (create i * annihilate j)) a b n := by
  simp only [Common.dysonOneInsertionTraceCoeff, AlgebraicFock.occupationDgamma_eq_sum,
    map_sum, map_smul, Finset.mul_sum,
    Finset.sum_mul, smul_mul_assoc, mul_smul_comm, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

/-- Free normalization cancels from the single-observable Dyson series.
The denominator is the full interacting partition trace series. -/
theorem normalizedWeightedSourceDysonSeries_single_eq_traceSeries_mul_inv
    (ε : Mode → ℝ) (β μ τ : ℝ) (h0 : 0 ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (kernel : Mode → Mode → ℂ) :
    normalizedWeightedSourceDysonSeries (E := 1) ε β μ g
      creationAnnihilationSourceLabels (fun _ => τ) (fun p => kernel p.1 p.2) =
      PowerSeries.mk (Common.dysonOneInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma kernel))
        (β - τ) τ) *
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))⁻¹ := by
  unfold normalizedWeightedSourceDysonSeries
  simp only [Fintype.sum_prod_type]
  apply PowerSeries.mul_inv_normalizeByConstantCoeff
    (Common.constantCoeff_dysonTraceSeries_ne_zero _ _ _)
  rw [Common.constantCoeff_dysonTraceSeries]
  ext n
  simp only [PowerSeries.coeff_C_mul, map_sum, PowerSeries.coeff_mk,
    sourceVertexDysonSeries]
  rw [dysonOneInsertionTraceCoeff_occupationDgamma]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm, sourceVertexDysonCoefficient_mul_partition_eq_oneInsertionTrace
    ε β μ τ h0 hβ g i j n]

/-- The vacuum-normalized two-observable Dyson series equals the ratio
of the unnormalized interacting insertion and partition trace series. -/
theorem normalizedWeightedSourceDysonSeries_pair_eq_traceSeries_mul_inv
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    normalizedWeightedSourceDysonSeries (E := 2) ε β μ g
      pairedObservableExternalLabels (Common.pairedExternalTimes τ τ')
      (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2) =
      PowerSeries.mk (Common.dysonTwoInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma leftKernel))
        (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma rightKernel))
        (β - τ) (τ - τ') τ') *
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))⁻¹ := by
  unfold normalizedWeightedSourceDysonSeries
  simp only [Fintype.sum_prod_type]
  apply PowerSeries.mul_inv_normalizeByConstantCoeff
    (Common.constantCoeff_dysonTraceSeries_ne_zero _ _ _)
  ext n
  simp only [PowerSeries.coeff_C_mul, Common.constantCoeff_dysonTraceSeries,
    map_sum, sourceVertexDysonSeries, PowerSeries.coeff_mk]
  exact weightedPairedSourceDysonCoefficient_mul_partition_eq_trace ε β μ τ τ'
    h0 horder hβ g leftKernel rightKernel n

/-- The formal series of the connected bilinear thermal correlation is
the normalized two-insertion trace minus the product of the two
normalized single-insertion traces, with a common partition denominator.
The operator ordering remains stable at coincident imaginary times. -/
theorem weightedGroupedSourceCumulantSeries_pair_eq_traceSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    let energy := fermionEnergy (fun k => ε k - μ)
    let V := Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g
    let A := Common.finiteContinuousOperatorAlgEquiv (occupationDgamma leftKernel)
    let B := Common.finiteContinuousOperatorAlgEquiv (occupationDgamma rightKernel)
    let Z := Common.dysonTraceSeries energy β V
    weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
        pairedObservableExternalLabels (Common.pairedExternalTimes τ τ') observablePairPartition
        (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2) =
      PowerSeries.mk (Common.dysonTwoInsertionTraceCoeff energy V A B (β - τ) (τ - τ') τ') * Z⁻¹ -
        (PowerSeries.mk (Common.dysonOneInsertionTraceCoeff energy V A (β - τ) τ) * Z⁻¹) *
          (PowerSeries.mk (Common.dysonOneInsertionTraceCoeff energy V B (β - τ') τ') * Z⁻¹) := by
  dsimp only
  rw [weightedGroupedSourceCumulantSeries_pair_eq_covariance ε β μ τ τ' (h0.trans (horder.trans hβ)),
    normalizedWeightedSourceDysonSeries_pair_eq_traceSeries_mul_inv
      ε β μ τ τ' h0 horder hβ,
    normalizedWeightedSourceDysonSeries_single_eq_traceSeries_mul_inv ε β μ τ (h0.trans horder) hβ,
    normalizedWeightedSourceDysonSeries_single_eq_traceSeries_mul_inv ε β μ τ' h0 (horder.trans hβ)]

/-- The connected bilinear diagram series converges to the interacting
thermal correlation near zero coupling, including coincident times. -/
theorem hasFPowerSeriesAt_weightedGroupedSourceCumulantSeries_pair
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    HasFPowerSeriesAt (Common.analyticConnectedTwoInsertionTrace
      (fermionEnergy (fun k => ε k - μ))
      (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
      (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma leftKernel))
      (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma rightKernel))
      β τ τ') (.ofScalars ℂ fun n => PowerSeries.coeff n
        (weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
        pairedObservableExternalLabels (Common.pairedExternalTimes τ τ') observablePairPartition
        (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2))) 0 := by
  rw [weightedGroupedSourceCumulantSeries_pair_eq_traceSeries ε β μ τ τ' h0 horder hβ]
  exact Common.hasFPowerSeriesAt_analyticConnectedTwoInsertionTrace _ _ _ _ h0 horder hβ

/-- The imaginary-time weighted response coefficient is obtained by
integrating the connected linked-cluster diagram coefficient. This
includes the positive bosonic Matsubara phase as a continuous weight. -/
theorem coeff_taylorSeries_integral_eq_weightedGroupedSourceCumulantSeries_pair
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (w : ℝ → ℂ) (hw : Continuous w) (n : ℕ) :
    let energy := fermionEnergy (fun k => ε k - μ)
    let V := Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g
    let A := Common.finiteContinuousOperatorAlgEquiv (occupationDgamma leftKernel)
    let B := Common.finiteContinuousOperatorAlgEquiv (occupationDgamma rightKernel)
    PowerSeries.coeff n (PowerSeries.taylorSeries (fun z =>
      ∫ t in (0 : ℝ)..β, w t *
        Common.analyticConnectedTwoInsertionTrace energy V A B β t 0 z)) =
      ∫ t in (0 : ℝ)..β, w t * PowerSeries.coeff n
        (weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
          pairedObservableExternalLabels (Common.pairedExternalTimes t 0) observablePairPartition
          (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2)) := by
  dsimp only
  rw [(Common.analyticAt_and_coeff_taylorSeries_integral_analyticConnectedTwoInsertionTrace
    _ _ _ _ hβ w hw n).2]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hβ] at ht
  exact congrArg (fun S : PowerSeries ℂ => w t * PowerSeries.coeff n S)
    (PowerSeries.hasFPowerSeriesAt_coeff_iff.mp (hasFPowerSeriesAt_weightedGroupedSourceCumulantSeries_pair
      ε β μ t 0 le_rfl ht.1 ht.2 g leftKernel rightKernel)).2

/-- The normalized single-observable series converges near zero coupling
to the thermal expectation at time zero, including a one-body Peierls contact. -/
theorem hasFPowerSeriesAt_normalizedWeightedSourceDysonSeries_single
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (kernel : Mode → Mode → ℂ) :
    HasFPowerSeriesAt (Common.analyticNormalizedOneInsertionTrace
      (fermionEnergy (fun k => ε k - μ))
      (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
      (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma kernel)) β)
      (.ofScalars ℂ fun n => PowerSeries.coeff n
        (normalizedWeightedSourceDysonSeries (E := 1) ε β μ g
          creationAnnihilationSourceLabels (fun _ => 0) (fun p => kernel p.1 p.2))) 0 := by
  rw [normalizedWeightedSourceDysonSeries_single_eq_traceSeries_mul_inv ε β μ 0 le_rfl hβ, sub_zero]
  exact Common.hasFPowerSeriesAt_analyticNormalizedOneInsertionTrace _ _ _ hβ

private theorem constantCoeff_weightedSourceDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
      PowerSeries.C (leftKernel i j * rightKernel k l) *
        sourceVertexDysonSeries (E := 2) ε β μ g
          (pairedObservableExternalLabels ((i, j), (k, l))) (Common.pairedExternalTimes τ τ')) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (if τ < τ' then imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel) * imaginaryTimeEvolve ε τ (occupationDgamma leftKernel)
          else imaginaryTimeEvolve ε τ (occupationDgamma leftKernel) * imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) := by
  classical
  letI : Unique (Fin 0 → Common.NumberConservingVertexLabel Mode r) := Pi.uniqueOfIsEmpty _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [map_sum, PowerSeries.coeff_C_mul, sourceVertexDysonSeries, PowerSeries.coeff_mk]
  rw [← (bilinearObservableDysonIntegrand_properties ε β μ τ τ' g leftKernel rightKernel 0).2,
    intervalIntegral.orderedSimplexIntegral_zero]
  unfold bilinearObservableDysonIntegrand
  rw [Fintype.sum_unique]
  simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rw [Common.stableEventOrder_two_zero]
  by_cases h : τ < τ' <;> simp [h, bilinearObservableTimedEventOperator]

private theorem constantCoeff_sourceVertexDysonSeries_observablePair
    (ε : Mode → ℝ) (β μ τ : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) :
    PowerSeries.constantCoeff (sourceVertexDysonSeries (E := 1) ε β μ g
        (creationAnnihilationSourceLabels (i, j)) (fun _ => τ)) =
      Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β
        ((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))) := by
  classical
  unfold creationAnnihilationSourceLabels
  letI : Unique (Fin 0 → Common.NumberConservingVertexLabel Mode r) := Pi.uniqueOfIsEmpty _
  rw [sourceVertexDysonSeries, PowerSeries.constantCoeff_mk,
    sourceVertexDysonCoefficient, intervalIntegral.orderedSimplexIntegral_zero,
    sourceVertexDysonIntegrand, Fintype.sum_unique]
  simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have ht : (fun _ : Fin 2 => τ) = Common.twoPointExternalTimes τ τ := by
    funext e
    simp [Common.twoPointExternalTimes]
  rw [ht, sourceVertexProduct,
    sourceOrderSign_twoPoint, Common.stableEventOrder_two_zero]
  simp [twoPointExternalOrderSign, vertexEventOperator]

/-- The constant coefficient of the normalized single insertion is the free Gibbs mean. -/
theorem constantCoeff_normalizedWeightedSourceDysonSeries_single_eq_gibbs
    (ε : Mode → ℝ) (β μ τ : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (j : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (normalizedWeightedSourceDysonSeries (E := 1) ε β μ g
      creationAnnihilationSourceLabels (fun _ => τ) (fun p => j p.1 p.2)) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (imaginaryTimeEvolve ε τ (occupationDgamma j)) := by
  unfold normalizedWeightedSourceDysonSeries
  simp only [Fintype.sum_prod_type]
  rw [map_mul, PowerSeries.constantCoeff_inv,
    Common.constantCoeff_normalizeByConstantCoeff_dysonTraceSeries,
    inv_one, mul_one]
  simp only [map_sum, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_sourceVertexDysonSeries_observablePair,
    imaginaryTimeEvolve_occupationDgamma_eq_sum, map_smul, smul_eq_mul]

/-- At zero perturbative order the normalized connected two-observable series
is the stable time-ordered free grand-canonical Gibbs cumulant. This uses
physical time evolution at the unshifted dispersion and the thermal energy
shifted by the chemical potential. -/
theorem constantCoeff_weightedGroupedSourceCumulantSeries_pair_eq_gibbs
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (weightedGroupedSourceCumulantSeries (E := 2) (fun m => ε m - μ) β g
        pairedObservableExternalLabels (Common.pairedExternalTimes τ τ') observablePairPartition
        (fun p => leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2)) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (if τ < τ' then imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel) * imaginaryTimeEvolve ε τ (occupationDgamma leftKernel)
          else imaginaryTimeEvolve ε τ (occupationDgamma leftKernel) * imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) -
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel)) *
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) := by
  rw [weightedGroupedSourceCumulantSeries_pair_eq_covariance ε β μ τ τ' hβ, map_sub, map_mul,
    constantCoeff_normalizedWeightedSourceDysonSeries_single_eq_gibbs ε β μ τ,
    constantCoeff_normalizedWeightedSourceDysonSeries_single_eq_gibbs ε β μ τ']
  unfold normalizedWeightedSourceDysonSeries
  simp only [Fintype.sum_prod_type]
  rw [map_mul,
    PowerSeries.constantCoeff_inv,
    Common.constantCoeff_normalizeByConstantCoeff_dysonTraceSeries,
    inv_one, mul_one, constantCoeff_weightedSourceDysonSeries]

end
end SecondQuantization.Fermionic
