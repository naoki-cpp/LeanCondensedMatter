import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.BilinearObservable
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetMoment
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import Mathlib.LinearAlgebra.Multilinear.Basic
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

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
        (externalFieldOperator ε τ (.creation i) * externalFieldOperator ε τ (.annihilation j))
      else
        (externalFieldOperator ε τ' (.creation k) * externalFieldOperator ε τ' (.annihilation l))
  | .inr v => Common.interactionPicture (fermionEnergy ε)
      (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q v)) (σ v)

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
  simp only [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def]
  refine congrArg List.prod (List.map_congr_left ?_)
  intro event _
  cases event with
  | inl e =>
      fin_cases e <;>
        simp [Common.pairedExternalEventBlock, pairedObservableTimedEventOperator,
          pairedObservableExternalLabels, Common.pairedExternalTimes,
          externalInsertionTimedEventOperator]
  | inr v =>
      simp [Common.pairedExternalEventBlock, pairedObservableTimedEventOperator,
        externalInsertionTimedEventOperator]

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
  let x (p : Mode × Mode) :=
    externalFieldOperator ε τ (.creation p.1) * externalFieldOperator ε τ (.annihilation p.2)
  let y (p : Mode × Mode) :=
    externalFieldOperator ε τ' (.creation p.1) * externalFieldOperator ε τ' (.annihilation p.2)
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

/-- Independent quartic-vertex label sums reconstruct the full signed
interaction-picture product for any fixed external operators. -/
theorem externalInsertionTimedEvents_prod_sum_eq_interaction {E n : ℕ}
    (ε : Mode → ℝ) (times : Fin (2 * E) → ℝ)
    (ext : Fin (2 * E) → OccupationFock Mode →ₗ[ℂ] OccupationFock Mode)
    (g : Common.QuarticVertexLabel Mode → ℂ) (σ : Fin n → ℝ) :
    (-1 : ℂ) ^ n •
      (∑ q : Fin n → Common.QuarticVertexLabel Mode,
        (∏ i, g (q i)) •
          ((Common.orderedExternalInsertionTimedEvents times σ).map
            (Sum.elim ext (fun i => Common.interactionPicture (fermionEnergy ε)
              (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q i))
              (σ i)))).prod) =
      ((Common.orderedExternalInsertionTimedEvents times σ).map
        (Sum.elim ext
          (fun i => -Common.interactionPicture (fermionEnergy ε)
            (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
            (σ i)))).prod := by
  classical
  let vertex (i : Fin n) (q : Common.QuarticVertexLabel Mode) :=
    Common.interactionPicture (fermionEnergy ε)
      (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg q) (σ i)
  have hfull (i : Fin n) :
      -Common.interactionPicture (fermionEnergy ε)
          (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
          (σ i) = ∑ q : Common.QuarticVertexLabel Mode, (-g q) • vertex i q := by
    change -(Common.heisenbergEvolve (fermionEnergy ε) (σ i)
      (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)) = _
    simp only [Common.fieldInteractionOn, map_sum, map_smul, vertex, neg_smul,
      ← Finset.sum_neg_distrib, Common.interactionPicture]
  have hweight (q : Fin n → Common.QuarticVertexLabel Mode) :
      (∏ i, -g (q i)) = (-1 : ℂ) ^ n * ∏ i, g (q i) := by
    calc
      _ = ∏ i : Fin n, (-1 : ℂ) * g (q i) := by simp only [neg_one_mul]
      _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
  simp only [hfull]
  have hexp := Common.orderedExternalInsertionTimedEvents_prod_sum
    (R := ℂ) (A := Module.End ℂ (OccupationFock Mode)) (E := E) (n := n)
    times σ ext vertex (fun q => -g q)
  simpa only [hweight, Finset.smul_sum, smul_smul, vertex] using hexp.symm

/-- Summing independent vertex labels at fixed interaction times reconstructs
the stable product of the full signed interaction-picture operator with the
two observable insertions. The Dyson sign is carried by the interaction
factors, leaving the external observables unchanged. -/
theorem bilinearObservableTimedEventProduct_sum_eq_interaction {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (σ : Fin n → ℝ) :
    (-1 : ℂ) ^ n •
      (∑ q : Fin n → Common.QuarticVertexLabel Mode,
        (∏ i, g (q i)) •
          ((Common.orderedExternalInsertionTimedEvents (E := 1)
              (Common.twoPointExternalTimes τ τ') σ).map
            (bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ)).prod) =
      ((Common.orderedExternalInsertionTimedEvents (E := 1)
          (Common.twoPointExternalTimes τ τ') σ).map
        (Sum.elim
          (fun e => if e = 0 then bilinearObservableInsertion ε τ leftKernel
            else bilinearObservableInsertion ε τ' rightKernel)
          (fun i => -Common.interactionPicture (fermionEnergy ε)
            (Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g)
            (σ i)))).prod := by
  classical
  let ext (e : Fin 2) := if e = 0 then bilinearObservableInsertion ε τ leftKernel
    else bilinearObservableInsertion ε τ' rightKernel
  have hfixed (q : Fin n → Common.QuarticVertexLabel Mode) :
      Sum.elim ext (fun i => Common.interactionPicture (fermionEnergy ε)
        (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg (q i)) (σ i)) =
        bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ := by
    funext e
    cases e <;> rfl
  simpa only [hfixed, ext] using
    externalInsertionTimedEvents_prod_sum_eq_interaction (E := 1)
      ε (Common.twoPointExternalTimes τ τ') ext g σ

/-- The stable composite-observable Dyson integrand, with physical
time evolution and chemical-potential-shifted free Gibbs weight. -/
noncomputable def bilinearObservableDysonIntegrand
    {n : ℕ} (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (σ : Fin n → ℝ) : ℂ :=
  (-1 : ℂ) ^ n *
    ∑ q : Fin n → Common.QuarticVertexLabel Mode,
      (∏ i : Fin n, g (q i)) *
        Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (((Common.orderedExternalInsertionTimedEvents (E := 1)
              (Common.twoPointExternalTimes τ τ') σ).map
            (bilinearObservableTimedEventOperator ε τ τ' leftKernel rightKernel q σ)).prod)

/-- The stable two-observable Dyson coefficient at finite perturbative order.
Equal observable times use stable block order rather than symmetric time ordering. -/
noncomputable def bilinearObservableDysonCoefficient
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (bilinearObservableDysonIntegrand ε β μ τ τ' g leftKernel rightKernel)

private theorem bilinearObservableDysonIntegrand_eq_four_fields
    {n : ℕ} (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ)
    (σ : Fin n → ℝ) :
    bilinearObservableDysonIntegrand ε β μ τ τ' g leftKernel rightKernel σ =
      ∑ p : (Mode × Mode) × (Mode × Mode),
        (leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2) *
          ((-1 : ℂ) ^ n *
            ∑ q : Fin n → Common.QuarticVertexLabel Mode,
              (∏ i : Fin n, g (q i)) *
                Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
                  (externalInsertionMixedTimeOrderedVertexComp (E := 2) ε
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
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    intervalIntegral.MeasurableLocallyBounded
      (bilinearObservableDysonIntegrand (n := n) ε β μ τ τ' g leftKernel rightKernel) := by
  rw [funext (bilinearObservableDysonIntegrand_eq_four_fields ε β μ τ τ' g leftKernel rightKernel)]
  exact intervalIntegral.MeasurableLocallyBounded.finsetSum Finset.univ _ (fun p _ =>
    (intervalIntegral.measurableLocallyBounded_const
      (leftKernel p.1.1 p.1.2 * rightKernel p.2.1 p.2.2)).mul
      (measurableLocallyBounded_externalInsertionVertexDysonIntegrand (E := 2) ε β μ g
        (pairedObservableExternalLabels p.1.1 p.1.2 p.2.1 p.2.2)
        (Common.pairedExternalTimes τ τ')))

/-- Integrating the composite-observable product gives a finite weighted sum of
the canonical four-external-field Dyson coefficients. -/
theorem bilinearObservableDysonCoefficient_eq_four_fields
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    bilinearObservableDysonCoefficient ε β μ τ τ' g leftKernel rightKernel n =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          externalInsertionVertexDysonCoefficient (E := 2) ε β μ g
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
        (measurableLocallyBounded_externalInsertionVertexDysonIntegrand (E := 2) ε β μ g
          (pairedObservableExternalLabels p.1.1 p.1.2 p.2.1 p.2.2)
          (Common.pairedExternalTimes τ τ')))]
  simp_rw [intervalIntegral.orderedSimplexIntegral_smul]
  simp only [Fintype.sum_prod_type, externalInsertionVertexDysonCoefficient,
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
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) (n : ℕ) :
    bilinearObservableDysonCoefficient ε β μ τ τ' g leftKernel rightKernel n =
      bilinearObservableDysonCoefficient (fun i => ε i - μ) β 0 τ τ' g leftKernel rightKernel n := by
  rw [bilinearObservableDysonCoefficient_eq_four_fields,
    bilinearObservableDysonCoefficient_eq_four_fields]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have h := externalInsertionVertexDysonCoefficient_eq_shiftedDispersion (E := 2)
    ε β μ g (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') n
  rw [externalFieldFamilyChemicalPotentialFactor_pairedObservable μ τ τ' i j k l, one_mul] at h
  exact congrArg (fun z : ℂ => (leftKernel i j * rightKernel k l) * z) h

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
    simp only [externalInsertionVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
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

/-- Fixed-index normalized single-observable moment, in the effective-dispersion
two-external-leg diagram series. For two external legs, vacuum-free and
fully externally connected diagrams coincide. -/
noncomputable def singleObservableDiagramSeries
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (τ : ℝ) (i j : Mode) : PowerSeries ℂ :=
  connectedExternalInsertionDysonSeries (K := 1) ε β g
    (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ)

private theorem observableSubsetConnected_pair
    (ε : Mode → ℝ) (β : ℝ) (g : Common.QuarticVertexLabel Mode → ℂ)
    (labels : Fin 4 → Common.FieldLabel Mode) (times : Fin 4 → ℝ)
    (a b : Fin 4) (hab : a < b) :
    externalSubsetConnectedDiagramSeries (E := 2) ε β g labels times {a, b} =
      connectedExternalInsertionDysonSeries (K := 1) ε β g
        (fun e => labels (if e = 0 then a else b))
        (fun e => times (if e = 0 then a else b)) := by
  refine (externalSubsetSeries_eq_of_enumeration (E := 2)
    ε β g labels times (S := {a, b}) (K := 1) (by simp [hab.ne]) Nat.zero_lt_one
    (fun e => if e = 0 then a else b) ?_ ?_).2
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  · intro e
    by_cases h : e = 0 <;> simp [h]

/-- For fixed observable indices, subtracting the product of the two
single-observable moments deletes exactly the external partition separating
the observable blocks. Other partitions, including inter-observable pairings
with two fermion-connected components, are retained with their signs. -/
theorem vacuumFreePairedObservableSeries_sub_singleObservableProduct_eq_sum
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β) (g : Common.QuarticVertexLabel Mode → ℂ)
    (τ τ' : ℝ) (i j k l : Mode) :
    vacuumFreeExternalInsertionDysonSeries (E := 2) ε β g
        (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ') -
      singleObservableDiagramSeries ε β g τ i j * singleObservableDiagramSeries ε β g τ' k l =
      ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).erase
        observablePairPartition,
        PowerSeries.C (externalPartitionSourceSign (E := 2) π) *
          Finpartition.partitionProduct
            (externalSubsetConnectedDiagramSeries (E := 2) ε β g
              (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π := by
  classical
  let κ := externalSubsetConnectedDiagramSeries (E := 2) ε β g
    (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')
  let F (π : Finpartition (Finset.univ : Finset (Fin 4))) :=
    PowerSeries.C (externalPartitionSourceSign (E := 2) π) * Finpartition.partitionProduct κ π
  have hm := (externalSubsetSeries_eq_of_enumeration (E := 2) ε β g
    (pairedObservableExternalLabels i j k l) (Common.pairedExternalTimes τ τ')
    (S := Finset.univ) (K := 2) (by decide) (by decide) id strictMono_id
    (fun _ => Finset.mem_univ _)).1
  simp only [Function.comp_id] at hm
  rw [← hm, externalSubsetMomentSeries_eq_signedConnected ε β hβ g,
    externalSubsetSignedConnectedMomentSeries, Finpartition.weightedPartitionSum]
  change (∑ π, F π) - _ = ∑ π ∈ Finset.univ.erase observablePairPartition, F π
  have hsplit : F observablePairPartition =
      singleObservableDiagramSeries ε β g τ i j * singleObservableDiagramSeries ε β g τ' k l := by
    change PowerSeries.C (externalPartitionSourceSign (E := 2) observablePairPartition) *
      Finpartition.partitionProduct κ observablePairPartition = _
    rw [externalPartitionSourceSign_eq_one_of_separated (E := 2) observablePairPartition
      (by decide) (by decide), map_one, one_mul]
    change (∏ B ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))), κ B) = _
    rw [Finset.prod_insert (by decide :
      ({0, 1} : Finset (Fin 4)) ∉ ({{2, 3}} : Finset (Finset (Fin 4))))]
    simp only [Finset.prod_singleton, κ]
    rw [observableSubsetConnected_pair ε β g _ _ 0 1 (by decide),
      observableSubsetConnected_pair ε β g _ _ 2 3 (by decide)]
    simp only [singleObservableDiagramSeries]
    congr 1 <;> congr 1 <;> funext e <;> fin_cases e <;> rfl
  rw [← Finset.sum_erase_add Finset.univ F (Finset.mem_univ observablePairPartition),
    hsplit, add_sub_cancel_right]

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
vacuum-free four-field series with the separated observable partition removed. -/
theorem connectedBilinearObservableDysonSeries_eq_partitionSum
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : Common.QuarticVertexLabel Mode → ℂ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    connectedBilinearObservableDysonSeries ε β μ τ τ' g leftKernel rightKernel =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (leftKernel i j * rightKernel k l) *
          (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).erase
            observablePairPartition,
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
  iterate 4
    apply Finset.sum_congr rfl
    intro _ _
  rw [map_mul]
  ring

open Classical in
/-- At every perturbative order the finite weighted connected-observable coefficient
is the weighted sum of the signed external-component sum with
the separated observable partition removed. Both partition-function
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
            (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).erase
              observablePairPartition,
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
