import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.BilinearObservable
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Coarsening
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetMoment
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import Mathlib.LinearAlgebra.Multilinear.Basic

set_option linter.style.header false

/-!
# Dyson expansion of bilinear observables

Number-conserving bilinear insertions have two elementary legs each. The
composite time-ordered Dyson coefficients reduce to the canonical four-leg
external insertion expansion. Vacuum normalization and the disconnected
two-observable subtraction are distinct. A finite weighted sum commutes with
coefficient extraction after normalization and subtraction in each configuration.
The formal identities do not assume convergence to an interacting Gibbs state.
-/

namespace SecondQuantization.Fermionic

open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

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
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    Common.ExternalInsertionTimedEvent 1 n →
      OccupationFock Mode →ₗ[ℂ] OccupationFock Mode
  | .inl e =>
      if e = 0 then
        (externalFieldOperator ε τ (.creation i)).comp
          (externalFieldOperator ε τ (.annihilation j))
      else
        (externalFieldOperator ε τ' (.creation k)).comp
          (externalFieldOperator ε τ' (.annihilation l))
  | .inr v => Common.interactionPicture (fermionEnergy ε)
      (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q v)) (σ v)

omit [Fintype Mode] in
private theorem pairedObservableTimedEventOperator_eq_blockProduct {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (i j k l : Mode)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (event : Common.ExternalInsertionTimedEvent 1 n) :
    ((Common.pairedExternalEventBlock event).map
      (externalInsertionTimedEventOperator ε (pairedObservableExternalLabels i j k l)
        (Common.pairedExternalTimes τ τ') q σ)).prod =
      pairedObservableTimedEventOperator ε τ τ' i j k l q σ event := by
  cases event with
  | inl e =>
      fin_cases e <;>
        simp [Common.pairedExternalEventBlock, pairedObservableTimedEventOperator,
          pairedObservableExternalLabels, Common.pairedExternalTimes,
          externalInsertionTimedEventOperator, Module.End.mul_eq_comp,
          Module.End.one_eq_id]
  | inr v =>
      simp [Common.pairedExternalEventBlock, pairedObservableTimedEventOperator,
        externalInsertionTimedEventOperator]

omit [Fintype Mode] in
/-- At every perturbative order, the signed four-field interaction-picture
product is the ordinary stable time-ordered product of two even bilinear
events and the full quartic interaction vertices. No fermionic sign is
attached to exchanging the composite events. At equal observable times this
identity uses the stable fixed-block order, not symmetric observable ordering. -/
theorem externalInsertionMixedTimeOrderedVertexComp_eq_pairedObservableProduct
    {n : ℕ} (ε : Mode → ℝ) (τ τ' : ℝ) (i j k l : Mode)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    externalInsertionMixedTimeOrderedVertexComp (E := 2) ε
        (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') q σ =
      ((Common.orderedExternalInsertionTimedEvents (E := 1)
          (fun e => if e = 0 then τ else τ') σ).map
        (pairedObservableTimedEventOperator ε τ τ' i j k l q σ)).prod := by
  unfold externalInsertionMixedTimeOrderedVertexComp
  rw [Common.orderedExternalInsertionTimedEvents_paired]
  have hsign : externalInsertionMixedAtomicOrderSign (E := 2)
      (Common.pairedExternalTimes τ τ') σ = 1 := by
    simp [externalInsertionMixedAtomicOrderSign,
      Common.externalInsertionStandardToMixedAtomicPositionEquiv_sign_paired]
  rw [hsign, one_smul]
  rw [List.map_flatMap]
  simp only [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def,
    pairedObservableTimedEventOperator_eq_blockProduct]


/-- The two full observable insertions and unchanged interaction-picture vertices
in the stable composite-event ordering. -/
noncomputable def bilinearObservableTimedEventOperator {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    Common.ExternalInsertionTimedEvent 1 n →
      OccupationFock Mode →ₗ[ℂ] OccupationFock Mode
  | .inl e => if e = 0 then bilinearObservableInsertion ε τ leftKernel
      else bilinearObservableInsertion ε τ' rightKernel
  | .inr v => Common.interactionPicture (fermionEnergy ε)
      (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q v)) (σ v)

/-- At every perturbative order, the stable product of full observables and
interaction vertices is the observable-kernel-weighted sum of the canonical
signed four-field products. Each composite observable occurs exactly once.
The equal-observable-time convention is stable, not half-symmetrized. -/
theorem bilinearObservableTimedEventProduct_eq_four_fields {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    ((Common.orderedExternalInsertionTimedEvents (E := 1)
        (fun e => if e = 0 then τ else τ') σ).map
      (bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ)).prod =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) • externalInsertionMixedTimeOrderedVertexComp (E := 2) ε
          (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') q σ := by
  classical
  let times : Fin 2 → ℝ := fun e => if e = 0 then τ else τ'
  let L := Common.orderedExternalInsertionTimedEvents (E := 1) times σ
  let op (X Y : Module.End ℂ (OccupationFock Mode)) :
      Common.ExternalInsertionTimedEvent 1 n → Module.End ℂ (OccupationFock Mode)
    | .inl e => if e = 0 then X else Y
    | .inr v => Common.interactionPicture (fermionEnergy ε)
        (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q v)) (σ v)
  let x (p : Mode × Mode) := (externalFieldOperator ε τ (.creation p.1)).comp
    (externalFieldOperator ε τ (.annihilation p.2))
  let y (p : Mode × Mode) := (externalFieldOperator ε τ' (.creation p.1)).comp
    (externalFieldOperator ε τ' (.annihilation p.2))
  let wx (p : Mode × Mode) := leftKernel p.1 p.2
  let wy (p : Mode × Mode) := rightKernel p.1 p.2
  let X := bilinearObservableInsertion ε τ leftKernel
  let Y := bilinearObservableInsertion ε τ' rightKernel
  have hn : L.Nodup := Common.orderedExternalInsertionTimedEvents_nodup (E := 1) times σ
  have hm (e : Common.ExternalInsertionTimedEvent 1 n) : e ∈ L :=
    Common.orderedExternalInsertionTimedEvents_all_mem (E := 1) times σ e
  have hx : X = ∑ p : Mode × Mode, wx p • x p := by
    simp only [X, bilinearObservableInsertion, Fintype.sum_prod_type, wx, x]
  have hy : Y = ∑ p : Mode × Mode, wy p • y p := by
    simp only [Y, bilinearObservableInsertion, Fintype.sum_prod_type, wy, y]
  let e : Fin L.length ≃ Common.ExternalInsertionTimedEvent 1 n :=
    Equiv.ofBijective L.get ⟨hn.injective_get, fun a => List.mem_iff_get.mp (hm a)⟩
  let P := MultilinearMap.domDomCongr e
    (MultilinearMap.mkPiAlgebraFin ℂ L.length (Module.End ℂ (OccupationFock Mode)))
  have hprod (F : Common.ExternalInsertionTimedEvent 1 n → Module.End ℂ (OccupationFock Mode)) :
      P F = (L.map F).prod := by
    change (List.ofFn (fun k : Fin L.length => F L[(k : ℕ)])).prod = _
    rw [List.ofFn_getElem_eq_map]
  have hupdate (U V W : Module.End ℂ (OccupationFock Mode)) (a : Fin 2) :
      Function.update (op U V) (.inl a) W = if a = 0 then op W V else op U W := by
    funext t
    cases t with
    | inl t => fin_cases a <;> fin_cases t <;> simp [op]
    | inr v => fin_cases a <;> simp [op]
  have hfirst : P (op X Y) = ∑ p : Mode × Mode, wx p • P (op (x p) Y) := by
    have h := P.map_update_sum Finset.univ (.inl 0) (fun p => wx p • x p) (op X Y)
    simp only [MultilinearMap.map_update_smul] at h
    simpa [← hx, hupdate] using h
  have hsecond (p : Mode × Mode) :
      P (op (x p) Y) = ∑ r : Mode × Mode, wy r • P (op (x p) (y r)) := by
    have h := P.map_update_sum Finset.univ (.inl 1) (fun r => wy r • y r) (op (x p) Y)
    simp only [MultilinearMap.map_update_smul] at h
    simpa [← hy, hupdate] using h
  have hexp : (L.map (op X Y)).prod =
      ∑ p : Mode × Mode, ∑ r : Mode × Mode,
        (wx p * wy r) • (L.map (op (x p) (y r))).prod := by
    simp_rw [← hprod]
    rw [hfirst]
    simp_rw [hsecond, Finset.smul_sum, smul_smul]
  have hfull : op X Y = bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ := by
    funext e
    cases e with
    | inl e => fin_cases e <;> rfl
    | inr v => rfl
  have hfixed (p r : Mode × Mode) : op (x p) (y r) =
      pairedObservableTimedEventOperator ε τ τ' p.1 p.2 r.1 r.2 q σ := by
    funext e
    cases e with
    | inl e => fin_cases e <;> rfl
    | inr v => rfl
  simpa only [hfull, hfixed, wx, wy, Fintype.sum_prod_type,
    externalInsertionMixedTimeOrderedVertexComp_eq_pairedObservableProduct] using hexp

/-- The weighted four-field identity holds for every complex-linear expectation,
in particular the free-Gibbs expectation in the vertex Dyson integrand. -/
theorem bilinearObservableTimedEventProduct_expectation_eq_four_fields {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (q : Fin n → Common.QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ) :
    expectation (((Common.orderedExternalInsertionTimedEvents (E := 1)
        (fun e => if e = 0 then τ else τ') σ).map
      (bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ)).prod) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) * expectation
          (externalInsertionMixedTimeOrderedVertexComp (E := 2) ε
            (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') q σ) := by
  rw [bilinearObservableTimedEventProduct_eq_four_fields]
  simp only [map_sum, map_smul, smul_eq_mul]


/-- The stable two-observable Dyson coefficient at finite perturbative order,
with physical time evolution at ε and free Gibbs weight at ε − μ. Equal
observable times use stable block order rather than symmetric time ordering. -/
noncomputable def bilinearObservableDysonCoefficient
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (fun σ => (-1 : ℂ) ^ n *
      ∑ q : Fin n → Common.QuarticVertexLabel Mode,
        (∏ i : Fin n, g (q i)) *
          Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            (((Common.orderedExternalInsertionTimedEvents (E := 1)
                (fun e => if e = 0 then τ else τ') σ).map
              (bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ)).prod))

/-- Integrating the composite-observable product gives a finite weighted sum of
the canonical four-external-field Dyson coefficients. The sum/integral
exchange is justified by measurable local boundedness, including at time
crossings; no convergence of a perturbation series is assumed. -/
theorem bilinearObservableDysonCoefficient_eq_four_fields
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    bilinearObservableDysonCoefficient ε β μ τ τ' g leftKernel rightKernel n =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          externalInsertionVertexDysonCoefficient (E := 2) ε β μ g
            (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') n := by
  classical
  let F (p : (Mode × Mode) × (Mode × Mode)) (σ : Fin n → ℝ) :=
    (-1 : ℂ) ^ n *
      ∑ q : Fin n → Common.QuarticVertexLabel Mode,
        (∏ i : Fin n, g (q i)) *
          Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            (externalInsertionMixedTimeOrderedVertexComp (E := 2) ε
              (pairedObservableExternalLabels p.1.1 p.1.2 p.2.1 p.2.2)
              (Common.pairedExternalTimes τ τ') q σ)
  let w (p : (Mode × Mode) × (Mode × Mode)) := leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2
  have hpoint (σ : Fin n → ℝ) :
      (-1 : ℂ) ^ n *
        (∑ q : Fin n → Common.QuarticVertexLabel Mode,
          (∏ i : Fin n, g (q i)) *
            Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
              (((Common.orderedExternalInsertionTimedEvents (E := 1)
                  (fun e => if e = 0 then τ else τ') σ).map
                (bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ)).prod)) =
        ∑ p, w p * F p σ := by
    simp only [Common.finiteGibbsExpectation,
      bilinearObservableTimedEventProduct_expectation_eq_four_fields, F, w, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro q _
    ring
  unfold bilinearObservableDysonCoefficient
  rw [intervalIntegral.orderedSimplexIntegral_congr hpoint]
  rw [intervalIntegral.orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded
    Finset.univ n β (fun p σ => w p * F p σ) (by
      intro p _
      exact (intervalIntegral.measurableLocallyBounded_const (w p)).mul
        (measurableLocallyBounded_externalInsertionVertexDysonIntegrand (E := 2) ε β μ g
          (pairedObservableExternalLabels p.1.1 p.1.2 p.2.1 p.2.2)
          (Common.pairedExternalTimes τ τ')))]
  simp_rw [intervalIntegral.orderedSimplexIntegral_smul]
  simpa only [Fintype.sum_prod_type, w, F, externalInsertionVertexDysonCoefficient]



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

/-- Formal series of the independently integrated stable two-observable coefficients. -/
noncomputable def bilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (bilinearObservableDysonCoefficient ε β μ τ τ' g leftKernel rightKernel)

/-- The series-level weighted sum follows coefficientwise from the integrated
four-field identity, without an analytic convergence assumption. -/
theorem bilinearObservableDysonSeries_eq_four_fields
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    bilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (leftKernel i j * rightKernel k l) *
          externalInsertionVertexDysonSeries (E := 2) ε β μ g
            (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') := by
  ext n
  simp only [bilinearObservableDysonSeries, map_sum, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, externalInsertionVertexDysonSeries]
  exact bilinearObservableDysonCoefficient_eq_four_fields ε β μ τ τ' g leftKernel rightKernel n

/-- Vacuum normalization uses the same free-state-normalized partition series
as the canonical arbitrary-external insertion expansion. -/
noncomputable def partitionFunctionNormalizedBilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) : PowerSeries ℂ :=
  bilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel *
    (PowerSeries.normalizeByConstantCoeff
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
        (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)))⁻¹

/-- The existing arbitrary-external linked-cluster factorization removes
exactly the pure-vacuum components from the weighted two-observable series.
The remaining diagrams may have distinct externally supported components;
this is not yet the connected composite-observable cumulant. -/
theorem partitionFunctionNormalizedBilinearObservableDysonSeries_eq_vacuumFree
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    partitionFunctionNormalizedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (leftKernel i j * rightKernel k l) *
          vacuumFreeExternalInsertionDysonSeries (E := 2) (fun m => ε m - μ) β g
            (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') := by
  rw [partitionFunctionNormalizedBilinearObservableDysonSeries]
  refine Eq.symm ((PowerSeries.eq_mul_inv_iff_mul_eq ?_).2 (Eq.symm ?_))
  · rw [PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero
        (fermionEnergy (fun k => ε k - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))]
    exact one_ne_zero
  · rw [bilinearObservableDysonSeries_eq_four_fields]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [externalInsertionVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
      (E := 2) ε β μ hβ g (pairedObservableExternalLabels i j k l)
      (Common.pairedExternalTimes τ τ')]
    simp only [externalFieldFamilyChemicalPotentialFactor_pairedObservable μ τ τ' i j k l,
      map_one, one_mul, mul_assoc]


/-- The disconnected partition of the two composite observables: each observable
has its own external component, without any component joining the observables. -/
def observablePairPartition : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := (Finset.supIndep_pair (by decide :
    ({0, 1} : Finset (Fin 4)) ≠ {2, 3})).2 (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- The separated observable blocks have trivial Koszul sign. The two possible
orientations of their cross-block inversion count are zero and four. -/
private theorem externalPartitionSourceSign_observablePairPartition :
    externalPartitionSourceSign (E := 2) observablePairPartition = 1 := by
  classical
  let π := observablePairPartition
  let shuffle := π.shuffleOfIncreasingOrderFull
  have hslot (B : π.parts) : shuffle.blockSlotSet B = B.1 := by
    exact π.shuffleOfIncreasingOrderFull_blockSlotSet B
  have hInv (B C : π.parts) (hne : B ≠ C) :
      Even (shuffle.blockInversionCount B C) := by
    rw [shuffle.blockInversionCount_eq_sum_blockSlotSet hne, hslot, hslot]
    have hB : B.1 = ({0, 1} : Finset (Fin 4)) ∨ B.1 = {2, 3} := by
      simpa only [π, observablePairPartition, Finset.mem_insert, Finset.mem_singleton] using B.2
    have hC : C.1 = ({0, 1} : Finset (Fin 4)) ∨ C.1 = {2, 3} := by
      simpa only [π, observablePairPartition, Finset.mem_insert, Finset.mem_singleton] using C.2
    rcases hB with hB | hB <;> rcases hC with hC | hC
    · exact (hne (Subtype.ext (hB.trans hC.symm))).elim
    · rw [hB, hC]
      decide
    · rw [hB, hC]
      decide
    · exact (hne (Subtype.ext (hB.trans hC.symm))).elim
  have hEven : Even (shuffle.orderedBlockInversionCount (Fintype.equivFin π.parts)) := by
    unfold Combinatorics.FamilySlotShuffleTo.orderedBlockInversionCount
    apply Finset.even_sum
    intro BC hBC
    by_cases h : Fintype.equivFin π.parts BC.1 < Fintype.equivFin π.parts BC.2
    · rw [ite_eq_left h]
      exact hInv BC.1 BC.2 (Finset.mem_offDiag.mp hBC).2.2
    · rw [ite_eq_right h]
      decide
  unfold externalPartitionSourceSign externalPartitionOrderSign
  rw [← Finpartition.shuffleOfIncreasingOrderFull_orderedBlockInversionCount]
  change (Common.Statistics.fermion.zetaInt : ℂ) ^
    shuffle.orderedBlockInversionCount (Fintype.equivFin π.parts) = 1
  rw [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one,
    neg_one_pow_eq_ite, ite_eq_left hEven]

/-- Vacuum normalization with four external slots, expressed in the ambient
subset-moment API. -/
private theorem observableFullSubsetMoment_eq_vacuumFree
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (labels : Fin 4 → Common.FieldLabel Mode) (times : Fin 4 → ℝ) :
    externalSubsetMomentSeries (E := 2) ε β g labels times Finset.univ =
      vacuumFreeExternalInsertionDysonSeries (E := 2) ε β g labels times := by
  have hne : (Finset.univ : Finset (Fin 4)) ≠ ∅ := by decide
  have heven : Even (Finset.univ : Finset (Fin 4)).card := by decide
  simp only [externalSubsetMomentSeries, dite_eq_right hne, dite_eq_left heven]
  let o : Fin 4 ≃o ↥(Finset.univ : Finset (Fin 4)) :=
    Finset.evenOrderIso (α := Fin 4) Finset.univ heven
  have hidx (e : Fin 4) : (o e).1 = e :=
    Combinatorics.evenOrderIso_univ_apply heven (by decide) e
  have hl : Finset.restrictEvenOrder labels Finset.univ heven = labels := by
    funext e
    exact congrArg labels (hidx e)
  have ht : Finset.restrictEvenOrder times Finset.univ heven = times := by
    funext e
    exact congrArg times (hidx e)
  exact congrArg₂ (vacuumFreeExternalInsertionDysonSeries (E := 2) ε β g) hl ht

/-- Fixed-index normalized single-observable moment, in the effective-dispersion
two-external-leg diagram series. For two external legs, vacuum-free and
fully externally connected diagrams coincide. -/
noncomputable def singleObservableDiagramSeries
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (τ : ℝ) (i j : Mode) : PowerSeries ℂ :=
  connectedExternalInsertionDysonSeries (K := 1) ε β g
    (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ)

/-- An increasing enumeration of two distinct slots must send its two
indices to the lower and upper slots respectively. -/
private theorem observablePairOrderIso_endpoints {a b : Fin 4} (hab : a < b)
    (e : Fin 2 ≃o ↥({a, b} : Finset (Fin 4))) :
    (e 0).1 = a ∧ (e 1).1 = b := by
  have hlt : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  have h0 : (e 0).1 = a ∨ (e 0).1 = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (e 0).2
  have h1 : (e 1).1 = a ∨ (e 1).1 = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (e 1).2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · rw [h0, h1] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt
    exact (not_lt_of_ge hab.le hlt).elim
  · rw [h0, h1] at hlt
    exact (lt_irrefl _ hlt).elim

private theorem observableSubsetConnected_left
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (τ τ' : ℝ) (i j k l : Mode) :
    externalSubsetConnectedDiagramSeries (E := 2) ε β g
      (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') {0, 1} =
      singleObservableDiagramSeries ε β g τ i j := by
  have hn : ({0, 1} : Finset (Fin 4)) ≠ ∅ := by decide
  have he : Even ({0, 1} : Finset (Fin 4)).card := by decide
  simp only [externalSubsetConnectedDiagramSeries, dite_eq_right hn, dite_eq_left he,
    singleObservableDiagramSeries]
  have hidx := observablePairOrderIso_endpoints (by decide : (0 : Fin 4) < 1)
    (Finset.evenOrderIso (α := Fin 4) {0, 1} he)
  congr 1
  · funext e
    fin_cases e
    · exact congrArg (pairedObservableExternalLabels i j k l) hidx.1
    · exact congrArg (pairedObservableExternalLabels i j k l) hidx.2
  · funext e
    fin_cases e
    · exact congrArg (Common.pairedExternalTimes τ τ') hidx.1
    · exact congrArg (Common.pairedExternalTimes τ τ') hidx.2

private theorem observableSubsetConnected_right
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (τ τ' : ℝ) (i j k l : Mode) :
    externalSubsetConnectedDiagramSeries (E := 2) ε β g
      (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') {2, 3} =
      singleObservableDiagramSeries ε β g τ' k l := by
  have hn : ({2, 3} : Finset (Fin 4)) ≠ ∅ := by decide
  have he : Even ({2, 3} : Finset (Fin 4)).card := by decide
  simp only [externalSubsetConnectedDiagramSeries, dite_eq_right hn, dite_eq_left he,
    singleObservableDiagramSeries]
  have hidx := observablePairOrderIso_endpoints (by decide : (2 : Fin 4) < 3)
    (Finset.evenOrderIso (α := Fin 4) {2, 3} he)
  congr 1
  · funext e
    fin_cases e
    · exact congrArg (pairedObservableExternalLabels i j k l) hidx.1
    · exact congrArg (pairedObservableExternalLabels i j k l) hidx.2
  · funext e
    fin_cases e
    · exact congrArg (Common.pairedExternalTimes τ τ') hidx.1
    · exact congrArg (Common.pairedExternalTimes τ τ') hidx.2

open Classical in
/-- For fixed observable indices, subtracting the product of the two
single-observable moments retains precisely the partitions jointly connected with the observable grouping.
The separated two-block term is subtracted; its proper refinements vanish by
fermion parity. Inter-observable pairings retain their original signs. -/
theorem vacuumFreePairedObservableSeries_sub_singleObservableProduct_eq_sum
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β) (g : Common.QuarticVertexLabel Mode → ℂ)
    (τ τ' : ℝ) (i j k l : Mode) :
    vacuumFreeExternalInsertionDysonSeries (E := 2) ε β g
        (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') -
      singleObservableDiagramSeries ε β g τ i j * singleObservableDiagramSeries ε β g τ' k l =
      ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).filter
        (fun π => π.JointlyConnected observablePairPartition),
        PowerSeries.C (externalPartitionSourceSign (E := 2) π) *
          Finpartition.partitionProduct
            (externalSubsetConnectedDiagramSeries (E := 2) ε β g
              (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π := by
  classical
  let κ := externalSubsetConnectedDiagramSeries (E := 2) ε β g
    (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')
  let F (π : Finpartition (Finset.univ : Finset (Fin 4))) :=
    PowerSeries.C (externalPartitionSourceSign (E := 2) π) * Finpartition.partitionProduct κ π
  rw [← observableFullSubsetMoment_eq_vacuumFree,
    externalSubsetMomentSeries_eq_signedConnected ε β hβ g,
    externalSubsetSignedConnectedMomentSeries, Finpartition.weightedMomentFromCumulant]
  change (∑ π, F π) - _ =
    ∑ π ∈ Finset.univ.filter (fun π => π.JointlyConnected observablePairPartition), F π
  have hsplit : F observablePairPartition =
      singleObservableDiagramSeries ε β g τ i j * singleObservableDiagramSeries ε β g τ' k l := by
    change PowerSeries.C (externalPartitionSourceSign (E := 2) observablePairPartition) *
      Finpartition.partitionProduct κ observablePairPartition = _
    rw [externalPartitionSourceSign_observablePairPartition, map_one, one_mul]
    change (∏ B ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))), κ B) = _
    rw [Finset.prod_insert (by decide :
      ({0, 1} : Finset (Fin 4)) ∉ ({{2, 3}} : Finset (Finset (Fin 4))))]
    simp only [Finset.prod_singleton, κ]
    rw [observableSubsetConnected_left ε β g τ τ' i j k l,
      observableSubsetConnected_right ε β g τ τ' i j k l]
  rw [← Finset.sum_erase_add Finset.univ F (Finset.mem_univ observablePairPartition),
    hsplit, add_sub_cancel_right]
  have hconn (π : Finpartition (Finset.univ : Finset (Fin 4))) :
      π.JointlyConnected observablePairPartition ↔ ¬ π ≤ observablePairPartition :=
    Finpartition.jointlyConnected_iff_not_le_of_two_parts π observablePairPartition
      (by decide : ({0, 1} : Finset (Fin 4)) ≠ {2, 3}) rfl
  symm
  apply Finset.sum_subset
  · intro π hπ
    have hn := (hconn π).mp (Finset.mem_filter.mp hπ).2
    exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ le_rfl), Finset.mem_univ _⟩
  · intro π hπ hnot
    have hle : π ≤ observablePairPartition := by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hconn π).mpr hn⟩)
    by_contra hF
    have heven (C : Finset (Fin 4)) (hC : C ∈ π.parts) : Even C.card := by
      by_contra hn
      have hz := (externalSubsetSeries_eq_zero_of_odd (E := 2) ε β g
        (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') C hn).2
      apply hF
      change PowerSeries.C (externalPartitionSourceSign (E := 2) π) *
        Finpartition.partitionProduct κ π = 0
      rw [Finpartition.partitionProduct, Finset.prod_eq_zero hC hz, mul_zero]
    have hrev : observablePairPartition ≤ π := by
      intro B hB
      obtain ⟨C, hC, hCB⟩ := Finpartition.exists_le_of_le hle hB
      have hBcard : B.card = 2 := by
        have hb : B = ({0, 1} : Finset (Fin 4)) ∨ B = {2, 3} := by
          simpa only [observablePairPartition, Finset.mem_insert, Finset.mem_singleton] using hB
        rcases hb with rfl | rfl <;> decide
      have hpos := Finset.card_pos.mpr (π.nonempty_of_mem_parts hC)
      have hlecard := Finset.card_le_card hCB
      obtain ⟨n, hn⟩ := heven C hC
      have hcard : B.card ≤ C.card := by omega
      have he := Finset.eq_of_subset_of_card_le hCB hcard
      exact ⟨C, hC, he.symm ▸ le_rfl⟩
    exact (Finset.mem_erase.mp hπ).1 (le_antisymm hle hrev)

/-- Observable-kernel-weighted single-observable normalized diagram moment. -/
noncomputable def normalizedSingleObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (j : Mode → Mode → ℂ) : PowerSeries ℂ :=
  ∑ i : Mode, ∑ k : Mode, PowerSeries.C (j i k) *
    singleObservableDiagramSeries (fun m => ε m - μ) β g τ i k

/-- The single-observable diagram moment is also the normalized weighted
physical vertex Dyson series for the creation-annihilation pair. -/
theorem normalizedSingleObservableDysonSeries_eq_normalizedVertexSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (hβ : 0 ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (j : Mode → Mode → ℂ) :
    (∑ i : Mode, ∑ k : Mode, PowerSeries.C (j i k) *
      externalInsertionVertexDysonSeries (E := 1) ε β μ g
        (fun e => if e = 0 then .creation i else .annihilation k) (fun _ => τ)) *
      (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy (fun m => ε m - μ)) β
          (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)))⁻¹ =
      normalizedSingleObservableDysonSeries ε β μ τ g j := by
  refine Eq.symm ((PowerSeries.eq_mul_inv_iff_mul_eq ?_).2 (Eq.symm ?_))
  · rw [PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero
        (fermionEnergy (fun m => ε m - μ)) β (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))]
    exact one_ne_zero
  · simp only [normalizedSingleObservableDysonSeries, Finset.sum_mul, singleObservableDiagramSeries]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [externalInsertionVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
      (E := 1) ε β μ hβ]
    have hfactor : externalFieldFamilyChemicalPotentialFactor μ
        (fun e : Fin 2 => if e = 0 then Common.FieldLabel.creation i else .annihilation k)
        (fun _ => τ) = 1 := by
      simp [externalFieldFamilyChemicalPotentialFactor, Fin.prod_univ_two,
        externalFieldChemicalPotentialFactor, ← Complex.exp_add]
    rw [hfactor, map_one, one_mul, vacuumFreeExternalInsertionDysonSeries_eq_connected_two,
      mul_assoc]

/-- Connected composite-observable response: subtract the product of the
two normalized single-observable moments, not the four-field cumulant. -/
noncomputable def connectedBilinearObservableDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (leftKernel rightKernel : Mode → Mode → ℂ) : PowerSeries ℂ :=
  partitionFunctionNormalizedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel -
    normalizedSingleObservableDysonSeries ε β μ τ g leftKernel *
      normalizedSingleObservableDysonSeries ε β μ τ' g rightKernel

/-- The connected composite-observable series is the weighted sum of the
vacuum-free four-field series restricted to partitions jointly connected with the observable grouping. -/
theorem connectedBilinearObservableDysonSeries_eq_partitionSum
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (leftKernel i j * rightKernel k l) *
          (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).filter
        (fun π => π.JointlyConnected observablePairPartition),
            PowerSeries.C (externalPartitionSourceSign (E := 2) π) *
              Finpartition.partitionProduct
                (externalSubsetConnectedDiagramSeries (E := 2) (fun m => ε m - μ) β g
                  (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π) := by
  classical
  simp_rw [← vacuumFreePairedObservableSeries_sub_singleObservableProduct_eq_sum
    (fun m => ε m - μ) β hβ g τ τ']
  rw [connectedBilinearObservableDysonSeries,
    partitionFunctionNormalizedBilinearObservableDysonSeries_eq_vacuumFree ε β μ τ τ' hβ]
  simp only [normalizedSingleObservableDysonSeries, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul]
  ring

open Classical in
/-- At every perturbative order the finite weighted connected-observable coefficient
is the weighted sum of the signed external-component sum with
joint connectivity of the observable grouping imposed. Both partition-function
normalization and the disconnected-observable subtraction occur within each
configuration. No probability normalization is needed for the linear interchange. -/
theorem coeff_finiteWeightedSum_connectedBilinearObservableDysonSeries_eq_partitionSum
    {Ω : Type*} [Fintype Ω] (w : Ω → ℂ)
    (ε : Ω → Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Ω → Common.QuarticVertexLabel Mode → ℂ)
    (leftKernel rightKernel : Ω → Mode → Mode → ℂ) (n : ℕ) :
    PowerSeries.coeff n (LinearMap.finiteWeightedSum w (fun ω =>
      connectedBilinearObservableDysonSeries (ε ω) β μ τ τ' (g ω) (leftKernel ω) (rightKernel ω))) =
      LinearMap.finiteWeightedSum w (fun ω =>
        ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
          (leftKernel ω i j * rightKernel ω k l) *
            (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).filter
        (fun π => π.JointlyConnected observablePairPartition),
              externalPartitionSourceSign (E := 2) π *
                PowerSeries.coeff n (Finpartition.partitionProduct
                  (externalSubsetConnectedDiagramSeries (E := 2) (fun m => ε ω m - μ) β (g ω)
                    (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π))) := by
  calc
    _ = LinearMap.finiteWeightedSum w (fun ω => PowerSeries.coeff n
        (connectedBilinearObservableDysonSeries (ε ω) β μ τ τ' (g ω) (leftKernel ω) (rightKernel ω))) :=
      LinearMap.map_finiteWeightedSum w
        (PowerSeries.coeff n) _
    _ = _ := by
      apply congrArg (LinearMap.finiteWeightedSum w (E := ℂ))
      funext ω
      rw [connectedBilinearObservableDysonSeries_eq_partitionSum (ε ω) β μ τ τ' hβ]
      simp only [map_sum, PowerSeries.coeff_C_mul]

end
end SecondQuantization.Fermionic
