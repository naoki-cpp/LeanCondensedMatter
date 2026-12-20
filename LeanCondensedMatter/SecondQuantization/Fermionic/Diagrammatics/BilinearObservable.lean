import LeanCondensedMatter.Math.Combinatorics.Cumulant.Product
import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.LegOrder
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.VertexProduct
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.VertexCoefficients
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.ComponentSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.GroupedSourceMoments
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.PartitionFactorization
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.SourceCumulants
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Logic.Equiv.Fin.Basic
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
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
def pairedObservableExternalLabels (i j k l : Mode) : Fin 4 → Common.FieldLabel Mode :=
  fun e => if e = 0 then .creation i else if e = 1 then .annihilation j
    else if e = 2 then .creation k else .annihilation l

/-- The elementary field pair of each composite event, or an unchanged full
interaction vertex. This is the fixed-index integrand before summing the
observable matrix elements. -/
noncomputable def pairedObservableTimedEventOperator {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (i j k l : Mode)
    (q : Fin n → Common.NumberConservingVertexLabel Mode r) (σ : Fin n → ℝ) :
    (Fin (2 * 1) ⊕ Fin n) →
      OccupationFock Mode →ₗ[ℂ] OccupationFock Mode
  | .inl e =>
      if e = 0 then
        (externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))
      else
        (externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l))
  | .inr v => Common.interactionPicture (fermionEnergy ε)
      (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg (q v)) (σ v)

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
        (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') q σ =
      ((Combinatorics.stableEventOrder (m := 2)
          (fun e => if e = 0 then τ else τ') σ).map
        (pairedObservableTimedEventOperator ε τ τ' i j k l q σ)).prod := by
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
  refine congrArg List.prod (List.map_congr_left ?_)
  intro event _
  cases event with
  | inl e =>
      fin_cases e <;>
        simp [Common.pairedExternalEventBlock, pairedObservableTimedEventOperator,
          pairedObservableExternalLabels, Common.pairedExternalTimes,
          vertexEventOperator]
  | inr v =>
      simp [Common.pairedExternalEventBlock, pairedObservableTimedEventOperator,
        vertexEventOperator]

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
          (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') q σ := by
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
        pairedObservableTimedEventOperator ε τ τ' (p 0).1 (p 0).2 (p 1).1 (p 1).2 q σ := by
    funext t
    cases t with
    | inl e => fin_cases e <;> rfl
    | inr v => rfl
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
noncomputable def bilinearObservableDysonIntegrand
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

/-- The stable two-observable Dyson coefficient at finite perturbative order.
Equal observable times use stable block order rather than symmetric time ordering. -/
noncomputable def bilinearObservableDysonCoefficient
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (bilinearObservableDysonIntegrand ε β μ τ τ' g leftKernel rightKernel)

private theorem bilinearObservableDysonIntegrand_eq_four_fields
    {n : ℕ} (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (σ : Fin n → ℝ) :
    bilinearObservableDysonIntegrand ε β μ τ τ' g leftKernel rightKernel σ =
      ∑ p : (Mode × Mode) × (Mode × Mode),
        (leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2) *
          ((-1 : ℂ) ^ n *
            ∑ q : Fin n → Common.NumberConservingVertexLabel Mode r,
              (∏ i : Fin n, g (q i)) *
                Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
                  (sourceVertexProduct (E := 2) ε
                    (pairedObservableExternalLabels p.1.1 p.1.2 p.2.1 p.2.2)
                    (Common.pairedExternalTimes τ τ') q σ)) := by
  classical
  unfold bilinearObservableDysonIntegrand Common.twoPointExternalTimes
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

/-- The composite integrand is measurable and locally bounded, including
time crossings, by the finite weighted four-field expansion. -/
theorem measurableLocallyBounded_bilinearObservableDysonIntegrand
    {n : ℕ} (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    intervalIntegral.MeasurableLocallyBounded
      (bilinearObservableDysonIntegrand (n := n) ε β μ τ τ' g leftKernel rightKernel) := by
  rw [funext (bilinearObservableDysonIntegrand_eq_four_fields ε β μ τ τ' g leftKernel rightKernel)]
  exact intervalIntegral.MeasurableLocallyBounded.finsetSum Finset.univ _ (fun p _ =>
    (intervalIntegral.measurableLocallyBounded_const
      (leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2)).mul
      (measurableLocallyBounded_sourceVertexDysonIntegrand (E := 2) ε β μ g
        (pairedObservableExternalLabels p.1.1 p.1.2 p.2.1 p.2.2)
        (Common.pairedExternalTimes τ τ')))

/-- Integrating the composite-observable product gives a finite weighted sum of
the canonical four-external-field Dyson coefficients. -/
theorem bilinearObservableDysonCoefficient_eq_four_fields
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    bilinearObservableDysonCoefficient ε β μ τ τ' g leftKernel rightKernel n =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          sourceVertexDysonCoefficient (E := 2) ε β μ g
            (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') n := by
  classical
  unfold bilinearObservableDysonCoefficient
  rw [intervalIntegral.orderedSimplexIntegral_congr
    (bilinearObservableDysonIntegrand_eq_four_fields ε β μ τ τ' g leftKernel rightKernel)]
  rw [intervalIntegral.orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded
    Finset.univ n β _ (by
      intro p _
      exact (intervalIntegral.measurableLocallyBounded_const
        (leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2)).mul
        (measurableLocallyBounded_sourceVertexDysonIntegrand (E := 2) ε β μ g
          (pairedObservableExternalLabels p.1.1 p.1.2 p.2.1 p.2.2)
          (Common.pairedExternalTimes τ τ')))]
  simp_rw [intervalIntegral.orderedSimplexIntegral_smul]
  simp only [Fintype.sum_prod_type, sourceVertexDysonCoefficient,
    intervalIntegral.orderedSimplexIntegral_smul]

omit [LinearOrder Mode] [Fintype Mode] in
/-- The two number-conserving observable blocks carry no net chemical-potential
factor: each creation and annihilation share the same time. -/
theorem externalFieldFamilyChemicalPotentialFactor_pairedObservable
    (μ τ τ' : ℝ) (i j k l : Mode) :
    externalFieldFamilyChemicalPotentialFactor μ (pairedObservableExternalLabels i j k l)
      (Common.pairedExternalTimes τ τ') = 1 := by
  simp [externalFieldFamilyChemicalPotentialFactor, Fin.prod_univ_four,
    pairedObservableExternalLabels, Common.pairedExternalTimes,
    externalFieldChemicalPotentialFactor, ← Complex.exp_add]

/-- Both bilinear insertions are number neutral, so their Dyson coefficient
is unchanged when the chemical potential is absorbed into the dispersion. -/
theorem bilinearObservableDysonCoefficient_eq_shiftedDispersion
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    bilinearObservableDysonCoefficient ε β μ τ τ' g leftKernel rightKernel n =
      bilinearObservableDysonCoefficient (fun i => ε i - μ) β 0 τ τ' g leftKernel rightKernel n := by
  rw [bilinearObservableDysonCoefficient_eq_four_fields,
    bilinearObservableDysonCoefficient_eq_four_fields]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have h := sourceVertexDysonCoefficient_eq_shiftedDispersion (E := 2)
    ε β μ g (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') n
  rw [externalFieldFamilyChemicalPotentialFactor_pairedObservable μ τ τ' i j k l, one_mul] at h
  exact congrArg (fun z : ℂ => (leftKernel i j * rightKernel k l) * z) h

/-- Vacuum normalization uses the same free-state-normalized partition series
as the canonical expansion for an even source family. -/
noncomputable def partitionFunctionNormalizedBilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) : PowerSeries ℂ :=
  (∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
      PowerSeries.C (leftKernel i j * rightKernel k l) *
        sourceVertexDysonSeries (E := 2) ε β μ g
          (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) *
    (PowerSeries.normalizeByConstantCoeff
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)))⁻¹

/-- The existing arbitrary-external linked-cluster factorization removes
exactly the pure-vacuum components from the weighted two-observable series.
The remaining diagrams may have distinct externally supported components;
this is not yet the connected composite-observable cumulant. -/
theorem partitionFunctionNormalizedBilinearObservableDysonSeries_eq_vacuumFree
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    partitionFunctionNormalizedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (leftKernel i j * rightKernel k l) *
          vacuumFreeSourceDysonSeries (E := 2) (fun m => ε m - μ) β g
            (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') := by
  rw [partitionFunctionNormalizedBilinearObservableDysonSeries,
    Common.mul_inv_normalizedDysonTraceSeries_eq_iff]
  simp only [Finset.sum_mul]
  simp only [sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
    (E := 2) ε β μ hβ g, externalFieldFamilyChemicalPotentialFactor_pairedObservable (Mode := Mode) μ τ τ',
    map_one, one_mul, mul_assoc]

/-- The disconnected partition of the two composite observables: each observable
has its own external component, without any component joining the observables. -/
def observablePairPartition : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := (Finset.supIndep_pair (by decide :
    ({0, 1} : Finset (Fin 4)) ≠ {2, 3})).2 (by decide)
  sup_parts := by decide
  bot_notMem := by decide

private theorem observableSubsetMoment_pair
    (ε : Mode → ℝ) (β : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin 4 → Common.FieldLabel Mode) (times : Fin 4 → ℝ)
    (a b : Fin 4) (hab : a < b) :
    externalSubsetMomentSeries (E := 2) ε β g labels times {a, b} =
      connectedSourceDysonSeries (K := 1) ε β g
        (fun e => labels (if e = 0 then a else b))
        (fun e => times (if e = 0 then a else b)) := by
  rw [← vacuumFreeSourceDysonSeries_eq_connected_two]
  refine (externalSubsetSeries_eq_of_enumeration (E := 2)
    ε β g labels times (S := {a, b}) (K := 1) (by simp [hab.ne]) Nat.zero_lt_one
    (fun e => if e = 0 then a else b) ?_ ?_).1
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  · intro e
    by_cases h : e = 0 <;> simp [h]

private theorem observablePairPartition_ne_top : observablePairPartition ≠ ⊤ := by
  intro h
  have ha : ({0, 1} : Finset (Fin 4)) ∈ (⊤ : Finpartition Finset.univ).parts := by
    rw [← h]
    exact Finset.mem_insert_self _ _
  have hb := Finset.mem_singleton.mp ((Finpartition.parts_top_subset Finset.univ) ha)
  exact (by decide : ({0, 1} : Finset (Fin 4)) ≠ Finset.univ) hb

open Classical in
/-- Removing the product of the two normalized means leaves precisely the
elementary partitions connected over the pair of observable blocks. The
general refinement factorization supplies the disconnected contribution. -/
theorem vacuumFreePairedObservableSeries_sub_singleObservableProduct_eq_sum_connectedOver
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (τ τ' : ℝ) (i j k l : Mode) :
    vacuumFreeSourceDysonSeries (E := 2) ε β g
        (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') -
      connectedSourceDysonSeries (K := 1) ε β g
        (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ) *
      connectedSourceDysonSeries (K := 1) ε β g
        (fun e => if e = 0 then .creation k else .annihilation l) (fun _ => τ') =
      ∑ π : Finpartition (Finset.univ : Finset (Fin 4)),
        if π.IsConnectedOver observablePairPartition then
          PowerSeries.C (externalPartitionSourceSign (E := 2) π) *
            Finpartition.partitionProduct
              (externalSubsetConnectedDiagramSeries (E := 2) ε β g
                (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π
        else 0 := by
  classical
  let labels := pairedObservableExternalLabels i j k l
  let times := Common.pairedExternalTimes τ τ'
  have hm := (externalSubsetSeries_eq_of_enumeration (E := 2) ε β g labels times
    (S := Finset.univ) (K := 2) (by decide) (by decide) id strictMono_id
    (fun _ => Finset.mem_univ _)).1
  simp only [Function.comp_id] at hm
  have hsplit :
      Finpartition.partitionProduct (externalSubsetMomentSeries (E := 2) ε β g labels times)
        observablePairPartition =
      connectedSourceDysonSeries (K := 1) ε β g
        (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ) *
      connectedSourceDysonSeries (K := 1) ε β g
        (fun e => if e = 0 then .creation k else .annihilation l) (fun _ => τ') := by
    change (∏ B ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))),
      externalSubsetMomentSeries (E := 2) ε β g labels times B) = _
    rw [Finset.prod_insert (by decide :
      ({0, 1} : Finset (Fin 4)) ∉ ({{2, 3}} : Finset (Finset (Fin 4))))]
    simp only [Finset.prod_singleton, labels, times]
    rw [observableSubsetMoment_pair ε β g _ _ 0 1 (by decide),
      observableSubsetMoment_pair ε β g _ _ 2 3 (by decide)]
    congr 1 <;> congr 1 <;> funext e <;> fin_cases e <;> rfl
  have h := externalSubsetMomentSeries_sub_partitionProduct_eq_sum_connectedOver
    (E := 2) ε β g labels times observablePairPartition (A := {0, 1}) (B := {2, 3}) rfl
    observablePairPartition_ne_top
    (externalPartitionSourceSign_eq_one_of_separated (E := 2) observablePairPartition
      (by decide) (by decide)) hβ
  rw [hm, hsplit] at h
  exact h

/-- Observable-kernel-weighted single-observable normalized diagram moment. -/
noncomputable def normalizedSingleObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (j : Mode → Mode → ℂ) : PowerSeries ℂ :=
  ∑ i : Mode, ∑ k : Mode, PowerSeries.C (j i k) *
    connectedSourceDysonSeries (K := 1) (fun m => ε m - μ) β g
      (fun e => if e = 0 then .creation i else .annihilation k) (fun _ => τ)

/-- The single-observable diagram moment is also the normalized weighted
physical vertex Dyson series for the creation-annihilation pair. -/
theorem normalizedSingleObservableDysonSeries_eq_normalizedVertexSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (j : Mode → Mode → ℂ) :
    (∑ i : Mode, ∑ k : Mode, PowerSeries.C (j i k) *
      sourceVertexDysonSeries (E := 1) ε β μ g
        (fun e => if e = 0 then .creation i else .annihilation k) (fun _ => τ)) *
      (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy (fun m => ε m - μ)) β
          (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)))⁻¹ =
      normalizedSingleObservableDysonSeries ε β μ τ g j := by
  rw [Common.mul_inv_normalizedDysonTraceSeries_eq_iff]
  simp only [normalizedSingleObservableDysonSeries, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
    (E := 1) ε β μ hβ]
  have hfactor : externalFieldFamilyChemicalPotentialFactor μ
      (fun e : Fin 2 => if e = 0 then Common.FieldLabel.creation i else .annihilation k)
      (fun _ => τ) = 1 := by
    simp [externalFieldFamilyChemicalPotentialFactor, Fin.prod_univ_two,
      externalFieldChemicalPotentialFactor, ← Complex.exp_add]
  rw [hfactor, map_one, one_mul, vacuumFreeSourceDysonSeries_eq_connected_two,
    mul_assoc]

/-- Connected composite-observable response: subtract the product of the
two normalized single-observable moments, not the four-field cumulant. -/
noncomputable def connectedBilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (leftKernel rightKernel : Mode → Mode → ℂ) : PowerSeries ℂ :=
  partitionFunctionNormalizedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel -
    normalizedSingleObservableDysonSeries ε β μ τ g leftKernel *
      normalizedSingleObservableDysonSeries ε β μ τ' g rightKernel

open Classical in
/-- The connected composite-observable series is the weighted sum of the
vacuum-free four-field series retaining partitions connected over the observable blocks. -/
theorem connectedBilinearObservableDysonSeries_eq_sum_connectedOver
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (leftKernel i j * rightKernel k l) *
          (∑ π : Finpartition (Finset.univ : Finset (Fin 4)),
            if π.IsConnectedOver observablePairPartition then
              PowerSeries.C (externalPartitionSourceSign (E := 2) π) *
              Finpartition.partitionProduct
                (externalSubsetConnectedDiagramSeries (E := 2) (fun m => ε m - μ) β g
                  (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π
            else 0) := by
  classical
  simp_rw [← vacuumFreePairedObservableSeries_sub_singleObservableProduct_eq_sum_connectedOver
    (fun m => ε m - μ) β hβ g τ τ']
  rw [connectedBilinearObservableDysonSeries,
    partitionFunctionNormalizedBilinearObservableDysonSeries_eq_vacuumFree ε β μ τ τ' hβ]
  simp only [normalizedSingleObservableDysonSeries, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  iterate 4
    apply Finset.sum_congr rfl
    intro _ _
  rw [map_mul]
  ring


open Classical in
/-- The normalized kernel-weighted two-bilinear response is the ordinary cumulant of
the normalized subset moments on its two observable groups. This identifies the
previous covariance after observable grouping, not the elementary four-field cumulant. -/
theorem connectedBilinearObservableDysonSeries_eq_groupedSourceCumulant
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (leftKernel i j * rightKernel k l) *
          Finpartition.cumulantFromMoment
            (fun C => externalSubsetMomentSeries (E := 2) (fun m => ε m - μ) β g
              (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') (C.sup id))
            observablePairPartition.parts := by
  rw [connectedBilinearObservableDysonSeries_eq_sum_connectedOver ε β μ τ τ' hβ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  apply congrArg (fun x : PowerSeries ℂ => PowerSeries.C (leftKernel i j * rightKernel k l) * x)
  exact (groupedSourceCumulant_eq_sum_connectedOver (E := 2) (fun m => ε m - μ) β g
    (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')
    observablePairPartition (by decide) (by decide) (by decide) (fun _ => hβ)).symm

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
theorem bilinearObservableDysonCoefficient_mul_partition_eq_trace
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    (QuantumTheory.eigenbasisPartitionFunction (fermionEnergy (fun i => ε i - μ)) β : ℂ) *
      bilinearObservableDysonCoefficient ε β μ τ τ' g leftKernel rightKernel n =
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
  rw [bilinearObservableDysonCoefficient_eq_shiftedDispersion ε β μ]
  change Z * intervalIntegral.orderedSimplexIntegral n β
    (bilinearObservableDysonIntegrand δ β 0 τ τ' g leftKernel rightKernel) =
      Common.dysonTwoInsertionTraceCoeff energy V
        (Common.finiteContinuousOperatorAlgEquiv A) (Common.finiteContinuousOperatorAlgEquiv B)
        (β - τ) (τ - τ') τ' n
  rw [← intervalIntegral.orderedSimplexIntegral_smul]
  apply Common.orderedSimplexIntegral_eq_dysonTwoInsertionTraceCoeff energy V A B n h0 horder hβ
  · exact (intervalIntegral.measurableLocallyBounded_const Z).mul
      (measurableLocallyBounded_bilinearObservableDysonIntegrand δ β 0 τ τ' g leftKernel rightKernel)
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
        (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ) n =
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
  have hphase : externalFieldFamilyChemicalPotentialFactor μ labels (fun _ => τ) = 1 := by
    simp [labels, externalFieldFamilyChemicalPotentialFactor, Fin.prod_univ_two,
      externalFieldChemicalPotentialFactor, ← Complex.exp_add]
  change Z * sourceVertexDysonCoefficient (E := 1) ε β μ g labels (fun _ => τ) n = _
  rw [sourceVertexDysonCoefficient_eq_shiftedDispersion (E := 1) ε β μ,
    hphase, one_mul]
  let f (σ : Fin n → ℝ) := (-1 : ℂ) ^ n *
    ∑ q : Fin n → Common.NumberConservingVertexLabel Mode r,
      (∏ v, g (q v)) *
        Common.finiteGibbsExpectation energy β
          (sourceVertexProduct (E := 1) δ labels (fun _ => τ) q σ)
  have hf : intervalIntegral.MeasurableLocallyBounded f := by
    simpa only [f, energy, sub_zero] using
      (measurableLocallyBounded_sourceVertexDysonIntegrand (E := 1) (n := n)
        δ β 0 g labels (fun _ => τ))
  change Z * intervalIntegral.orderedSimplexIntegral n β
    (fun σ => (-1 : ℂ) ^ n * ∑ q : Fin n → Common.NumberConservingVertexLabel Mode r,
      (∏ v, g (q v)) * Common.finiteGibbsExpectation (fermionEnergy (fun k => δ k - 0)) β
        (sourceVertexProduct (E := 1) δ labels (fun _ => τ) q σ)) = _
  simp only [sub_zero]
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
      simpa only [f, hfixed, map_sum, map_smul, smul_eq_mul, X, L, vertex, energy, V] using h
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

/-- The kernel-weighted one-observable Dyson series, before vacuum
normalization, has the actual one-insertion trace coefficients divided by
the nonzero free partition function. -/
theorem singleObservableVertexDysonSeries_mul_partition_eq_traceSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (h0 : 0 ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (kernel : Mode → Mode → ℂ) :
    PowerSeries.C (QuantumTheory.eigenbasisPartitionFunction
        (fermionEnergy (fun k => ε k - μ)) β : ℂ) *
      (∑ i : Mode, ∑ j : Mode, PowerSeries.C (kernel i j) *
        sourceVertexDysonSeries (E := 1) ε β μ g
          (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ)) =
      PowerSeries.mk (Common.dysonOneInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma kernel))
        (β - τ) τ) := by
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

/-- Free normalization cancels from the single-observable Dyson series.
The denominator is the full interacting partition trace series. -/
theorem normalizedSingleObservableDysonSeries_eq_traceSeries_mul_inv
    (ε : Mode → ℝ) (β μ τ : ℝ) (h0 : 0 ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (kernel : Mode → Mode → ℂ) :
    normalizedSingleObservableDysonSeries ε β μ τ g kernel =
      PowerSeries.mk (Common.dysonOneInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma kernel))
        (β - τ) τ) *
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))⁻¹ := by
  rw [← normalizedSingleObservableDysonSeries_eq_normalizedVertexSeries ε β μ τ (h0.trans hβ)]
  apply PowerSeries.mul_inv_normalizeByConstantCoeff
    (Common.constantCoeff_dysonTraceSeries_ne_zero _ _ _)
  rw [Common.constantCoeff_dysonTraceSeries]
  exact singleObservableVertexDysonSeries_mul_partition_eq_traceSeries ε β μ τ h0 hβ g kernel

/-- The vacuum-normalized two-observable Dyson series equals the ratio
of the unnormalized interacting insertion and partition trace series. -/
theorem partitionFunctionNormalizedBilinearObservableDysonSeries_eq_traceSeries_mul_inv
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    partitionFunctionNormalizedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      PowerSeries.mk (Common.dysonTwoInsertionTraceCoeff (fermionEnergy (fun k => ε k - μ))
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
        (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma leftKernel))
        (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma rightKernel))
        (β - τ) (τ - τ') τ') *
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
        (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))⁻¹ := by
  unfold partitionFunctionNormalizedBilinearObservableDysonSeries
  apply PowerSeries.mul_inv_normalizeByConstantCoeff
    (Common.constantCoeff_dysonTraceSeries_ne_zero _ _ _)
  ext n
  simp only [PowerSeries.coeff_C_mul, Common.constantCoeff_dysonTraceSeries,
    map_sum, sourceVertexDysonSeries, PowerSeries.coeff_mk]
  rw [← bilinearObservableDysonCoefficient_eq_four_fields]
  exact bilinearObservableDysonCoefficient_mul_partition_eq_trace ε β μ τ τ'
    h0 horder hβ g leftKernel rightKernel n

/-- The formal series of the connected bilinear thermal correlation is
the normalized two-insertion trace minus the product of the two
normalized single-insertion traces, with a common partition denominator.
The operator ordering remains stable at coincident imaginary times. -/
theorem connectedBilinearObservableDysonSeries_eq_traceSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    let energy := fermionEnergy (fun k => ε k - μ)
    let V := Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g
    let A := Common.finiteContinuousOperatorAlgEquiv (occupationDgamma leftKernel)
    let B := Common.finiteContinuousOperatorAlgEquiv (occupationDgamma rightKernel)
    let Z := Common.dysonTraceSeries energy β V
    connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      PowerSeries.mk (Common.dysonTwoInsertionTraceCoeff energy V A B (β - τ) (τ - τ') τ') * Z⁻¹ -
        (PowerSeries.mk (Common.dysonOneInsertionTraceCoeff energy V A (β - τ) τ) * Z⁻¹) *
          (PowerSeries.mk (Common.dysonOneInsertionTraceCoeff energy V B (β - τ') τ') * Z⁻¹) := by
  dsimp only
  rw [connectedBilinearObservableDysonSeries,
    partitionFunctionNormalizedBilinearObservableDysonSeries_eq_traceSeries_mul_inv
      ε β μ τ τ' h0 horder hβ,
    normalizedSingleObservableDysonSeries_eq_traceSeries_mul_inv ε β μ τ (h0.trans horder) hβ,
    normalizedSingleObservableDysonSeries_eq_traceSeries_mul_inv ε β μ τ' h0 (horder.trans hβ)]

/-- The connected bilinear diagram series converges to the interacting
thermal correlation near zero coupling, including coincident times. -/
theorem hasFPowerSeriesAt_connectedBilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    HasFPowerSeriesAt (Common.analyticConnectedTwoInsertionTrace
      (fermionEnergy (fun k => ε k - μ))
      (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
      (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma leftKernel))
      (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma rightKernel))
      β τ τ') (.ofScalars ℂ fun n => PowerSeries.coeff n
        (connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel)) 0 := by
  rw [connectedBilinearObservableDysonSeries_eq_traceSeries ε β μ τ τ' h0 horder hβ]
  exact Common.hasFPowerSeriesAt_analyticConnectedTwoInsertionTrace _ _ _ _ h0 horder hβ

/-- The imaginary-time weighted response coefficient is obtained by
integrating the connected linked-cluster diagram coefficient. This
includes the positive bosonic Matsubara phase as a continuous weight. -/
theorem coeff_taylorSeries_integral_eq_connectedBilinearObservableDysonSeries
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
        (connectedBilinearObservableDysonSeries ε β μ t 0 g leftKernel rightKernel) := by
  dsimp only
  rw [(Common.analyticAt_and_coeff_taylorSeries_integral_analyticConnectedTwoInsertionTrace
    _ _ _ _ hβ w hw n).2]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hβ] at ht
  exact congrArg (fun S : PowerSeries ℂ => w t * PowerSeries.coeff n S)
    (PowerSeries.hasFPowerSeriesAt_coeff_iff.mp (hasFPowerSeriesAt_connectedBilinearObservableDysonSeries
      ε β μ t 0 le_rfl ht.1 ht.2 g leftKernel rightKernel)).2

/-- The normalized single-observable series converges near zero coupling
to the thermal expectation at time zero, including a one-body Peierls contact. -/
theorem hasFPowerSeriesAt_normalizedSingleObservableDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (kernel : Mode → Mode → ℂ) :
    HasFPowerSeriesAt (Common.analyticNormalizedOneInsertionTrace
      (fermionEnergy (fun k => ε k - μ))
      (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
      (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma kernel)) β)
      (.ofScalars ℂ fun n => PowerSeries.coeff n
        (normalizedSingleObservableDysonSeries ε β μ 0 g kernel)) 0 := by
  rw [normalizedSingleObservableDysonSeries_eq_traceSeries_mul_inv ε β μ 0 le_rfl hβ, sub_zero]
  exact Common.hasFPowerSeriesAt_analyticNormalizedOneInsertionTrace _ _ _ hβ

open Classical in
/-- Every Taylor coefficient of the configuration-wise normalized connected
thermal average is the finite weighted signed external-component sum.
The separated observable partition is excluded before configuration
averaging; no impurity Wick factorization is invoked. -/
theorem coeff_taylorSeries_finiteWeightedSum_analyticConnectedTwoInsertionTrace_eq_sum_connectedOver
    {Ω : Type*} [Fintype Ω] (w : Ω → ℂ)
    (ε : Ω → Mode → ℝ) (β μ τ τ' : ℝ)
    (h0 : 0 ≤ τ') (horder : τ' ≤ τ) (hβ : τ ≤ β)
    (g : Ω → Common.NumberConservingVertexLabel Mode r → ℂ)
    (leftKernel rightKernel : Ω → Mode → Mode → ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.taylorSeries (fun lam =>
      LinearMap.finiteWeightedSum w (fun ω =>
        Common.analyticConnectedTwoInsertionTrace
          (fermionEnergy (fun k => ε ω k - μ))
          (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg (g ω))
          (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma (leftKernel ω)))
          (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma (rightKernel ω)))
          β τ τ' lam))) =
      LinearMap.finiteWeightedSum w (fun ω =>
        ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
          (leftKernel ω i j * rightKernel ω k l) *
            (∑ π : Finpartition (Finset.univ : Finset (Fin 4)),
              if π.IsConnectedOver observablePairPartition then
                externalPartitionSourceSign (E := 2) π *
                  PowerSeries.coeff n (Finpartition.partitionProduct
                    (externalSubsetConnectedDiagramSeries (E := 2) (fun m => ε ω m - μ) β (g ω)
                      (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π)
              else 0)) := by
  let F (ω : Ω) := Common.analyticConnectedTwoInsertionTrace
    (fermionEnergy (fun k => ε ω k - μ))
    (Common.fieldInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg (g ω))
    (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma (leftKernel ω)))
    (Common.finiteContinuousOperatorAlgEquiv (occupationDgamma (rightKernel ω)))
    β τ τ'
  change PowerSeries.coeff n (PowerSeries.taylorSeries
    (fun lam => LinearMap.finiteWeightedSum w (fun ω => F ω lam))) = _
  have h (ω : Ω) := hasFPowerSeriesAt_connectedBilinearObservableDysonSeries
    (ε ω) β μ τ τ' h0 horder hβ (g ω) (leftKernel ω) (rightKernel ω)
  rw [PowerSeries.taylorSeries_finiteWeightedSum w F (fun ω => (h ω).analyticAt),
    LinearMap.map_finiteWeightedSum w (PowerSeries.coeff n)]
  apply congrArg (LinearMap.finiteWeightedSum w (E := ℂ))
  funext ω
  rw [(PowerSeries.hasFPowerSeriesAt_coeff_iff.mp (h ω)).2,
    connectedBilinearObservableDysonSeries_eq_sum_connectedOver (ε ω) β μ τ τ'
      (h0.trans (horder.trans hβ))]
  simp only [map_sum, PowerSeries.coeff_C_mul, apply_ite, map_zero]

private theorem constantCoeff_weightedSourceDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
      PowerSeries.C (leftKernel i j * rightKernel k l) *
        sourceVertexDysonSeries (E := 2) ε β μ g
          (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (if τ < τ' then imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel) * imaginaryTimeEvolve ε τ (occupationDgamma leftKernel)
          else imaginaryTimeEvolve ε τ (occupationDgamma leftKernel) * imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) := by
  classical
  letI : Unique (Fin 0 → Common.NumberConservingVertexLabel Mode r) := Pi.uniqueOfIsEmpty _
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [map_sum, PowerSeries.coeff_C_mul, sourceVertexDysonSeries, PowerSeries.coeff_mk]
  rw [← bilinearObservableDysonCoefficient_eq_four_fields, bilinearObservableDysonCoefficient,
    intervalIntegral.orderedSimplexIntegral_zero]
  unfold bilinearObservableDysonIntegrand
  rw [Fintype.sum_unique]
  simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  rw [Common.stableEventOrder_two_zero]
  by_cases h : τ < τ' <;> simp [h, bilinearObservableTimedEventOperator]

private theorem constantCoeff_sourceVertexDysonSeries_observablePair
    (ε : Mode → ℝ) (β μ τ : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ) (i j : Mode) :
    PowerSeries.constantCoeff (sourceVertexDysonSeries (E := 1) ε β μ g
        (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ)) =
      Common.finiteGibbsExpectation (fermionEnergy (fun k => ε k - μ)) β
        ((externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))) := by
  classical
  letI : Unique (Fin 0 → Common.NumberConservingVertexLabel Mode r) := Pi.uniqueOfIsEmpty _
  rw [sourceVertexDysonSeries, PowerSeries.constantCoeff_mk,
    sourceVertexDysonCoefficient, intervalIntegral.orderedSimplexIntegral_zero,
    Fintype.sum_unique]
  simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have ht : (fun _ : Fin 2 => τ) = Common.twoPointExternalTimes τ τ := by
    funext e
    simp [Common.twoPointExternalTimes]
  rw [ht, sourceVertexProduct,
    sourceOrderSign_twoPoint, Common.stableEventOrder_two_zero]
  simp [twoPointExternalOrderSign, vertexEventOperator]

/-- The constant coefficient of the normalized single insertion is the free Gibbs mean. -/
theorem constantCoeff_normalizedSingleObservableDysonSeries_eq_gibbs
    (ε : Mode → ℝ) (β μ τ : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (j : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (normalizedSingleObservableDysonSeries ε β μ τ g j) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (imaginaryTimeEvolve ε τ (occupationDgamma j)) := by
  rw [← normalizedSingleObservableDysonSeries_eq_normalizedVertexSeries ε β μ τ hβ g j,
    map_mul, PowerSeries.constantCoeff_inv,
    Common.constantCoeff_normalizeByConstantCoeff_dysonTraceSeries,
    inv_one, mul_one]
  simp only [map_sum, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_sourceVertexDysonSeries_observablePair,
    imaginaryTimeEvolve_occupationDgamma_eq_sum, map_smul, smul_eq_mul]

/-- At zero perturbative order the normalized connected two-observable series
is the stable time-ordered free grand-canonical Gibbs cumulant. This uses
physical time evolution at the unshifted dispersion and the thermal energy
shifted by the chemical potential. -/
theorem constantCoeff_connectedBilinearObservableDysonSeries_eq_gibbs
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    PowerSeries.constantCoeff (connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel) =
      Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (if τ < τ' then imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel) * imaginaryTimeEvolve ε τ (occupationDgamma leftKernel)
          else imaginaryTimeEvolve ε τ (occupationDgamma leftKernel) * imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) -
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel)) *
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) := by
  rw [connectedBilinearObservableDysonSeries, map_sub, map_mul,
    constantCoeff_normalizedSingleObservableDysonSeries_eq_gibbs ε β μ τ hβ,
    constantCoeff_normalizedSingleObservableDysonSeries_eq_gibbs ε β μ τ' hβ,
    partitionFunctionNormalizedBilinearObservableDysonSeries, map_mul,
    PowerSeries.constantCoeff_inv,
    Common.constantCoeff_normalizeByConstantCoeff_dysonTraceSeries,
    inv_one, mul_one, constantCoeff_weightedSourceDysonSeries]

end
end SecondQuantization.Fermionic
