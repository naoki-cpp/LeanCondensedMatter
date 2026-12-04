import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.TimedField
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.ExternalSubsetMoment
import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation
import Mathlib.LinearAlgebra.Multilinear.Basic

set_option linter.style.header false

/-!
# Finite fermionic current insertions as four external fields

A supplied one-body current kernel `j i k` produces the even-parity Fock-space
insertion `J(τ) = ∑ i k, j i k • cᵢ†(τ) cₖ(τ)`. Two such insertions
have four elementary fermionic legs. This file establishes their exact
finite-sum operator and linear-expectation expansions without assuming
a Gibbs state, particle-number ensemble, Wick factorization, a linked-cluster theorem,
a disorder average, or a Kubo/Středa limit.

Time ordering is applied to the two **even** current operators, hence uses
the positive exchange sign. Equal-time ordering retains the canonical
half-symmetrized convention of `Common.timeOrderedProduct`.

The expectation is a complex-linear functional on algebraic Fock endomorphisms.
For the physical second cumulant it should be normalized on the identity, but the finite-sum
expansions only require linearity. The connected subtraction is the generic
`connectedCorrelation`; it is not a four-fermion cumulant.
Concrete thermal states can supply their own functional.
-/ 

namespace SecondQuantization
namespace Fermionic
namespace Transport

open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- A finite one-body current kernel inserted on occupation Fock space at
imaginary time `τ`. It is a sum of creation-annihilation bilinears; the
kernel is supplied rather than identified with a particular hopping model. -/
noncomputable def bilinearCurrentInsertion (ε : Mode → ℝ) (τ : ℝ)
    (kernel : Mode → Mode → ℂ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  ∑ i : Mode, ∑ j : Mode,
    kernel i j •
      (externalFieldOperator ε τ (.creation i)).comp
        (externalFieldOperator ε τ (.annihilation j))

/-- Multiplying two finite bilinear current insertions is exactly a sum
over four elementary fermionic external-field operators, with the order
inside each composite current kept fixed. No four-field connectedness or
vacuum-bubble cancellation is claimed. -/
theorem bilinearCurrentInsertion_comp_eq_four_fields
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (jx jy : Mode → Mode → ℂ) :
    (bilinearCurrentInsertion ε τ jx).comp
        (bilinearCurrentInsertion ε τ' jy) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (jx i j * jy k l) •
          (((externalFieldOperator ε τ (.creation i)).comp
              (externalFieldOperator ε τ (.annihilation j))).comp
            ((externalFieldOperator ε τ' (.creation k)).comp
              (externalFieldOperator ε τ' (.annihilation l)))) := by
  simp only [bilinearCurrentInsertion, ← Module.End.mul_eq_comp]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- Time ordering of two even-parity composite currents. The positive
exchange sign here is not the negative exchange sign of individual
fermionic external fields. -/
noncomputable def timeOrderedBilinearCurrents
    (ε : Mode → ℝ) (jx jy : Mode → Mode → ℂ) (τ τ' : ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.timeOrderedProduct Common.Statistics.boson
    (bilinearCurrentInsertion ε τ jx)
    (bilinearCurrentInsertion ε τ' jy) τ τ'

/-- In the strictly ordered time chamber `τ' < τ`, the two-current
time-ordered product is exactly the four-field operator sum. -/
theorem timeOrderedBilinearCurrents_eq_four_fields_of_gt
    (ε : Mode → ℝ) (jx jy : Mode → Mode → ℂ)
    {τ τ' : ℝ} (h : τ' < τ) :
    timeOrderedBilinearCurrents ε jx jy τ τ' =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (jx i j * jy k l) •
          (((externalFieldOperator ε τ (.creation i)).comp
              (externalFieldOperator ε τ (.annihilation j))).comp
            ((externalFieldOperator ε τ' (.creation k)).comp
              (externalFieldOperator ε τ' (.annihilation l)))) := by
  rw [timeOrderedBilinearCurrents,
    Common.timeOrderedProduct_of_gt Common.Statistics.boson _ _ h]
  exact bilinearCurrentInsertion_comp_eq_four_fields ε τ τ' jx jy

/-- The expectation of two current insertions expands into the weighted sum of four-field
expectations for any complex-linear functional, independently of the statistical ensemble. -/
theorem bilinearCurrentCurrent_expectation_eq_four_fields
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ)
    (jx jy : Mode → Mode → ℂ) :
    expectation
        ((bilinearCurrentInsertion ε τ jx).comp
          (bilinearCurrentInsertion ε τ' jy)) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (jx i j * jy k l) *
          expectation
            (((externalFieldOperator ε τ (.creation i)).comp
                (externalFieldOperator ε τ (.annihilation j))).comp
              ((externalFieldOperator ε τ' (.creation k)).comp
                (externalFieldOperator ε τ' (.annihilation l)))) := by
  rw [bilinearCurrentInsertion_comp_eq_four_fields]
  simp only [map_sum, map_smul, smul_eq_mul]


/-- The reversed imaginary-time chamber contains the opposite ordering of
the two **even** current vertices. No extra fermionic minus sign is attached
to exchanging two composite current operators. -/
theorem timeOrderedBilinearCurrents_eq_four_fields_of_lt
    (ε : Mode → ℝ) (jx jy : Mode → Mode → ℂ)
    {τ τ' : ℝ} (h : τ < τ') :
    timeOrderedBilinearCurrents ε jx jy τ τ' =
      ∑ k : Mode, ∑ l : Mode, ∑ i : Mode, ∑ j : Mode,
        (jy k l * jx i j) •
          (((externalFieldOperator ε τ' (.creation k)).comp
              (externalFieldOperator ε τ' (.annihilation l))).comp
            ((externalFieldOperator ε τ (.creation i)).comp
              (externalFieldOperator ε τ (.annihilation j)))) := by
  rw [timeOrderedBilinearCurrents,
    Common.timeOrderedProduct_of_lt Common.Statistics.boson _ _ h]
  simp only [Common.Statistics.zetaInt_boson, Int.cast_one, one_smul]
  exact bilinearCurrentInsertion_comp_eq_four_fields ε τ' τ jy jx

/-- Equal-time current ordering uses the symmetric convention for **even**
composite insertions, not the antisymmetric elementary-fermion rule. -/
theorem timeOrderedBilinearCurrents_self_time
    (ε : Mode → ℝ) (jx jy : Mode → Mode → ℂ) (τ : ℝ) :
    timeOrderedBilinearCurrents ε jx jy τ τ =
      (2⁻¹ : ℂ) •
        ((bilinearCurrentInsertion ε τ jx).comp
            (bilinearCurrentInsertion ε τ jy) +
          (bilinearCurrentInsertion ε τ jy).comp
            (bilinearCurrentInsertion ε τ jx)) := by
  rw [timeOrderedBilinearCurrents,
    Common.timeOrderedProduct_self_time Common.Statistics.boson]
  simp only [Common.Statistics.zetaInt_boson, Int.cast_one, one_smul]

/-- Any complex-linear expectation of a current insertion is the finite weighted sum of
two elementary fermionic fields. -/
theorem bilinearCurrent_expectation_eq_two_fields
    (ε : Mode → ℝ) (τ : ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ)
    (kernel : Mode → Mode → ℂ) :
    expectation
        (bilinearCurrentInsertion ε τ kernel) =
      ∑ i : Mode, ∑ j : Mode,
        kernel i j *
          expectation
            ((externalFieldOperator ε τ (.creation i)).comp
              (externalFieldOperator ε τ (.annihilation j))) := by
  simp only [bilinearCurrentInsertion, map_sum, map_smul, smul_eq_mul]

/-- The connected two-current subtraction is a four-field sum with only the
**disconnected current-vertex product** removed. Wick contractions joining the
composite current vertices survive even if four elementary field legs are not
one cumulant component. No Wick assumption is used. -/
theorem connectedCorrelation_bilinearCurrentInsertion_eq_four_fields
    (ε : Mode → ℝ) (τ τ' : ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ)
    (jx jy : Mode → Mode → ℂ) :
    connectedCorrelation expectation
        (bilinearCurrentInsertion ε τ jx)
        (bilinearCurrentInsertion ε τ' jy) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (jx i j * jy k l) *
          (expectation
              (((externalFieldOperator ε τ (.creation i)).comp
                  (externalFieldOperator ε τ (.annihilation j))).comp
                ((externalFieldOperator ε τ' (.creation k)).comp
                  (externalFieldOperator ε τ' (.annihilation l)))) -
            expectation
                ((externalFieldOperator ε τ (.creation i)).comp
                  (externalFieldOperator ε τ (.annihilation j))) *
              expectation
                ((externalFieldOperator ε τ' (.creation k)).comp
                  (externalFieldOperator ε τ' (.annihilation l)))) := by
  simp only [connectedCorrelation, Module.End.mul_eq_comp]
  rw [bilinearCurrentCurrent_expectation_eq_four_fields,
    bilinearCurrent_expectation_eq_two_fields,
    bilinearCurrent_expectation_eq_two_fields]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The fixed elementary field labels of two number-conserving bilinears.
The order is creation, annihilation, creation, annihilation. -/
def pairedCurrentExternalLabels (i j k l : Mode) : Fin 4 → Common.FieldLabel Mode :=
  fun e => if e = 0 then .creation i else if e = 1 then .annihilation j
    else if e = 2 then .creation k else .annihilation l

/-- The elementary field pair of each composite event, or an unchanged full
interaction vertex. This is the fixed-index integrand before summing the
current matrix elements. -/
noncomputable def pairedCurrentTimedEventOperator {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (i j k l : Mode)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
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
      (quarticVertexOperator (q v)) (σ v)

omit [Fintype Mode] in
private theorem pairedCurrentTimedEventOperator_eq_blockProduct {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (i j k l : Mode)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (event : Common.ExternalInsertionTimedEvent 1 n) :
    ((Common.pairedExternalEventBlock event).map
      (externalInsertionTimedEventOperator ε (pairedCurrentExternalLabels i j k l)
        (Common.pairedExternalTimes τ τ') q σ)).prod =
      pairedCurrentTimedEventOperator ε τ τ' i j k l q σ event := by
  cases event with
  | inl e =>
      fin_cases e <;>
        simp [Common.pairedExternalEventBlock, pairedCurrentTimedEventOperator,
          pairedCurrentExternalLabels, Common.pairedExternalTimes,
          externalInsertionTimedEventOperator, Module.End.mul_eq_comp,
          Module.End.one_eq_id]
  | inr v =>
      simp [Common.pairedExternalEventBlock, pairedCurrentTimedEventOperator,
        externalInsertionTimedEventOperator]

omit [Fintype Mode] in
/-- At every perturbative order, the signed four-field interaction-picture
product is the ordinary stable time-ordered product of two even bilinear
events and the full quartic interaction vertices. No fermionic sign is
attached to exchanging the composite events. At equal current times this
identity uses the stable fixed-block order, not symmetric current ordering. -/
theorem externalInsertionMixedTimeOrderedVertexComp_eq_pairedCurrentProduct
    {n : ℕ} (ε : Mode → ℝ) (τ τ' : ℝ) (i j k l : Mode)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    externalInsertionMixedTimeOrderedVertexComp (E := 2) ε
        (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ') q σ =
      ((Common.orderedExternalInsertionTimedEvents (E := 1)
          (fun e => if e = 0 then τ else τ') σ).map
        (pairedCurrentTimedEventOperator ε τ τ' i j k l q σ)).prod := by
  unfold externalInsertionMixedTimeOrderedVertexComp
  rw [Common.orderedExternalInsertionTimedEvents_paired]
  have hsign : externalInsertionMixedAtomicOrderSign (E := 2)
      (Common.pairedExternalTimes τ τ') σ = 1 := by
    simp [externalInsertionMixedAtomicOrderSign,
      Common.externalInsertionStandardToMixedAtomicPositionEquiv_sign_paired]
  rw [hsign, one_smul]
  rw [List.map_flatMap]
  simp only [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def,
    pairedCurrentTimedEventOperator_eq_blockProduct]


/-- The two full current insertions and unchanged interaction-picture vertices
in the stable composite-event ordering. -/
noncomputable def bilinearCurrentTimedEventOperator {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (jx jy : Mode → Mode → ℂ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    Common.ExternalInsertionTimedEvent 1 n →
      OccupationFock Mode →ₗ[ℂ] OccupationFock Mode
  | .inl e => if e = 0 then bilinearCurrentInsertion ε τ jx
      else bilinearCurrentInsertion ε τ' jy
  | .inr v => Common.interactionPicture (fermionEnergy ε)
      (quarticVertexOperator (q v)) (σ v)

/-- At every perturbative order, the stable product of full currents and
interaction vertices is the current-kernel-weighted sum of the canonical
signed four-field products. Each composite current occurs exactly once.
The equal-current-time convention is stable, not half-symmetrized. -/
theorem bilinearCurrentTimedEventProduct_eq_four_fields {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (jx jy : Mode → Mode → ℂ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ) :
    ((Common.orderedExternalInsertionTimedEvents (E := 1)
        (fun e => if e = 0 then τ else τ') σ).map
      (bilinearCurrentTimedEventOperator ε τ τ' jx jy q σ)).prod =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (jx i j * jy k l) • externalInsertionMixedTimeOrderedVertexComp (E := 2) ε
          (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ') q σ := by
  classical
  let times : Fin 2 → ℝ := fun e => if e = 0 then τ else τ'
  let L := Common.orderedExternalInsertionTimedEvents (E := 1) times σ
  let op (X Y : Module.End ℂ (OccupationFock Mode)) :
      Common.ExternalInsertionTimedEvent 1 n → Module.End ℂ (OccupationFock Mode)
    | .inl e => if e = 0 then X else Y
    | .inr v => Common.interactionPicture (fermionEnergy ε)
        (quarticVertexOperator (q v)) (σ v)
  let x (p : Mode × Mode) := (externalFieldOperator ε τ (.creation p.1)).comp
    (externalFieldOperator ε τ (.annihilation p.2))
  let y (p : Mode × Mode) := (externalFieldOperator ε τ' (.creation p.1)).comp
    (externalFieldOperator ε τ' (.annihilation p.2))
  let wx (p : Mode × Mode) := jx p.1 p.2
  let wy (p : Mode × Mode) := jy p.1 p.2
  let X := bilinearCurrentInsertion ε τ jx
  let Y := bilinearCurrentInsertion ε τ' jy
  have hn : L.Nodup := Common.orderedExternalInsertionTimedEvents_nodup (E := 1) times σ
  have hm (e : Common.ExternalInsertionTimedEvent 1 n) : e ∈ L :=
    Common.orderedExternalInsertionTimedEvents_all_mem (E := 1) times σ e
  have hx : X = ∑ p : Mode × Mode, wx p • x p := by
    simp only [X, bilinearCurrentInsertion, Fintype.sum_prod_type, wx, x]
  have hy : Y = ∑ p : Mode × Mode, wy p • y p := by
    simp only [Y, bilinearCurrentInsertion, Fintype.sum_prod_type, wy, y]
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
  have hfull : op X Y = bilinearCurrentTimedEventOperator ε τ τ' jx jy q σ := by
    funext e
    cases e with
    | inl e => fin_cases e <;> rfl
    | inr v => rfl
  have hfixed (p r : Mode × Mode) : op (x p) (y r) =
      pairedCurrentTimedEventOperator ε τ τ' p.1 p.2 r.1 r.2 q σ := by
    funext e
    cases e with
    | inl e => fin_cases e <;> rfl
    | inr v => rfl
  simpa only [hfull, hfixed, wx, wy, Fintype.sum_prod_type,
    externalInsertionMixedTimeOrderedVertexComp_eq_pairedCurrentProduct] using hexp

/-- The weighted four-field identity holds for every complex-linear expectation,
in particular the free-Gibbs expectation in the vertex Dyson integrand. -/
theorem bilinearCurrentTimedEventProduct_expectation_eq_four_fields {n : ℕ}
    (ε : Mode → ℝ) (τ τ' : ℝ) (jx jy : Mode → Mode → ℂ)
    (q : Fin n → QuarticVertexLabel Mode) (σ : Fin n → ℝ)
    (expectation : (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) →ₗ[ℂ] ℂ) :
    expectation (((Common.orderedExternalInsertionTimedEvents (E := 1)
        (fun e => if e = 0 then τ else τ') σ).map
      (bilinearCurrentTimedEventOperator ε τ τ' jx jy q σ)).prod) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (jx i j * jy k l) * expectation
          (externalInsertionMixedTimeOrderedVertexComp (E := 2) ε
            (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ') q σ) := by
  rw [bilinearCurrentTimedEventProduct_eq_four_fields]
  simp only [map_sum, map_smul, smul_eq_mul]


/-- The stable two-current Dyson coefficient at finite perturbative order,
with physical time evolution at ε and free Gibbs weight at ε − μ. Equal
current times use stable block order rather than symmetric time ordering. -/
noncomputable def bilinearCurrentDysonCoefficient
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (jx jy : Mode → Mode → ℂ) (n : ℕ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (fun σ => (-1 : ℂ) ^ n *
      ∑ q : Fin n → QuarticVertexLabel Mode,
        (∏ i : Fin n, g (q i)) *
          Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            (((Common.orderedExternalInsertionTimedEvents (E := 1)
                (fun e => if e = 0 then τ else τ') σ).map
              (bilinearCurrentTimedEventOperator ε τ τ' jx jy q σ)).prod))

/-- Integrating the composite-current product gives a finite weighted sum of
the canonical four-external-field Dyson coefficients. The sum/integral
exchange is justified by measurable local boundedness, including at time
crossings; no convergence of a perturbation series is assumed. -/
theorem bilinearCurrentDysonCoefficient_eq_four_fields
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (jx jy : Mode → Mode → ℂ) (n : ℕ) :
    bilinearCurrentDysonCoefficient ε β μ τ τ' g jx jy n =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (jx i j * jy k l) *
          externalInsertionVertexDysonCoefficient (E := 2) ε β μ g
            (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ') n := by
  classical
  let F (p : (Mode × Mode) × (Mode × Mode)) (σ : Fin n → ℝ) :=
    (-1 : ℂ) ^ n *
      ∑ q : Fin n → QuarticVertexLabel Mode,
        (∏ i : Fin n, g (q i)) *
          Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            (externalInsertionMixedTimeOrderedVertexComp (E := 2) ε
              (pairedCurrentExternalLabels p.1.1 p.1.2 p.2.1 p.2.2)
              (Common.pairedExternalTimes τ τ') q σ)
  let w (p : (Mode × Mode) × (Mode × Mode)) := jx p.1.1 p.1.2 * jy p.2.1 p.2.2
  have hpoint (σ : Fin n → ℝ) :
      (-1 : ℂ) ^ n *
        (∑ q : Fin n → QuarticVertexLabel Mode,
          (∏ i : Fin n, g (q i)) *
            Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
              (((Common.orderedExternalInsertionTimedEvents (E := 1)
                  (fun e => if e = 0 then τ else τ') σ).map
                (bilinearCurrentTimedEventOperator ε τ τ' jx jy q σ)).prod)) =
        ∑ p, w p * F p σ := by
    simp only [Common.finiteGibbsExpectation,
      bilinearCurrentTimedEventProduct_expectation_eq_four_fields, F, w, Fintype.sum_prod_type]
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
  unfold bilinearCurrentDysonCoefficient
  rw [intervalIntegral.orderedSimplexIntegral_congr hpoint]
  rw [intervalIntegral.orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded
    Finset.univ n β (fun p σ => w p * F p σ) (by
      intro p _
      exact (intervalIntegral.measurableLocallyBounded_const (w p)).mul
        (measurableLocallyBounded_externalInsertionVertexDysonIntegrand (E := 2) ε β μ g
          (pairedCurrentExternalLabels p.1.1 p.1.2 p.2.1 p.2.2)
          (Common.pairedExternalTimes τ τ')))]
  simp_rw [intervalIntegral.orderedSimplexIntegral_smul]
  simpa only [Fintype.sum_prod_type, w, F, externalInsertionVertexDysonCoefficient]



omit [LinearOrder Mode] [Fintype Mode] in
/-- The two number-conserving current blocks carry no net chemical-potential
factor: each creation and annihilation share the same time. -/
theorem externalFieldFamilyChemicalPotentialFactor_pairedCurrent
    (μ τ τ' : ℝ) (i j k l : Mode) :
    externalFieldFamilyChemicalPotentialFactor μ (pairedCurrentExternalLabels i j k l)
      (Common.pairedExternalTimes τ τ') = 1 := by
  simp [externalFieldFamilyChemicalPotentialFactor, Fin.prod_univ_four,
    pairedCurrentExternalLabels, Common.pairedExternalTimes,
    externalFieldChemicalPotentialFactor, ← Complex.exp_add]

/-- Formal series of the independently integrated stable two-current coefficients. -/
noncomputable def bilinearCurrentDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (jx jy : Mode → Mode → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (bilinearCurrentDysonCoefficient ε β μ τ τ' g jx jy)

/-- The series-level weighted sum follows coefficientwise from the integrated
four-field identity, without an analytic convergence assumption. -/
theorem bilinearCurrentDysonSeries_eq_four_fields
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (jx jy : Mode → Mode → ℂ) :
    bilinearCurrentDysonSeries ε β μ τ τ' g jx jy =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (jx i j * jy k l) *
          externalInsertionVertexDysonSeries (E := 2) ε β μ g
            (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ') := by
  ext n
  simp only [bilinearCurrentDysonSeries, map_sum, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, externalInsertionVertexDysonSeries]
  exact bilinearCurrentDysonCoefficient_eq_four_fields ε β μ τ τ' g jx jy n

/-- Vacuum normalization uses the same free-state-normalized partition series
as the canonical arbitrary-external insertion expansion. -/
noncomputable def partitionFunctionNormalizedBilinearCurrentDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) (jx jy : Mode → Mode → ℂ) : PowerSeries ℂ :=
  bilinearCurrentDysonSeries ε β μ τ τ' g jx jy *
    (PowerSeries.normalizeByConstantCoeff
      (Common.dysonTraceSeries (fermionEnergy (fun k => ε k - μ)) β
        (quarticInteraction g)))⁻¹

/-- The existing arbitrary-external linked-cluster factorization removes
exactly the pure-vacuum components from the weighted two-current series.
The remaining diagrams may have distinct externally supported components;
this is not yet the connected composite-current cumulant. -/
theorem partitionFunctionNormalizedBilinearCurrentDysonSeries_eq_vacuumFree
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (jx jy : Mode → Mode → ℂ) :
    partitionFunctionNormalizedBilinearCurrentDysonSeries ε β μ τ τ' g jx jy =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (jx i j * jy k l) *
          vacuumFreeExternalInsertionDysonSeries (E := 2) (fun m => ε m - μ) β g
            (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ') := by
  rw [partitionFunctionNormalizedBilinearCurrentDysonSeries]
  refine Eq.symm ((PowerSeries.eq_mul_inv_iff_mul_eq ?_).2 (Eq.symm ?_))
  · rw [PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero
        (fermionEnergy (fun k => ε k - μ)) β (quarticInteraction g))]
    exact one_ne_zero
  · rw [bilinearCurrentDysonSeries_eq_four_fields]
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
      (E := 2) ε β μ hβ g (pairedCurrentExternalLabels i j k l)
      (Common.pairedExternalTimes τ τ')]
    simp only [externalFieldFamilyChemicalPotentialFactor_pairedCurrent μ τ τ' i j k l,
      map_one, one_mul, mul_assoc]


/-- The disconnected partition of the two composite currents: each current
has its own external component, without any component joining the currents. -/
def currentPairPartition : Finpartition (Finset.univ : Finset (Fin 4)) where
  parts := {{0, 1}, {2, 3}}
  supIndep := (Finset.supIndep_pair (by decide :
    ({0, 1} : Finset (Fin 4)) ≠ {2, 3})).2 (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- The separated current blocks have trivial Koszul sign. The two possible
orientations of their cross-block inversion count are zero and four. -/
private theorem externalPartitionSourceSign_currentPairPartition :
    externalPartitionSourceSign (E := 2) currentPairPartition = 1 := by
  classical
  let π := currentPairPartition
  let shuffle := π.shuffleOfIncreasingOrderFull
  have hslot (B : π.parts) : shuffle.blockSlotSet B = B.1 := by
    exact π.shuffleOfIncreasingOrderFull_blockSlotSet B
  have hInv (B C : π.parts) (hne : B ≠ C) :
      Even (shuffle.blockInversionCount B C) := by
    rw [shuffle.blockInversionCount_eq_sum_blockSlotSet hne, hslot, hslot]
    have hB : B.1 = ({0, 1} : Finset (Fin 4)) ∨ B.1 = {2, 3} := by
      simpa only [π, currentPairPartition, Finset.mem_insert, Finset.mem_singleton] using B.2
    have hC : C.1 = ({0, 1} : Finset (Fin 4)) ∨ C.1 = {2, 3} := by
      simpa only [π, currentPairPartition, Finset.mem_insert, Finset.mem_singleton] using C.2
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
private theorem currentFullSubsetMoment_eq_vacuumFree
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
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

/-- Fixed-index normalized single-current moment, in the effective-dispersion
two-external-leg diagram series. For two external legs, vacuum-free and
fully externally connected diagrams coincide. -/
noncomputable def singleCurrentDiagramSeries
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (τ : ℝ) (i j : Mode) : PowerSeries ℂ :=
  connectedExternalInsertionDysonSeries (K := 1) ε β g
    (fun e => if e = 0 then .creation i else .annihilation j) (fun _ => τ)

/-- An increasing enumeration of two distinct slots must send its two
indices to the lower and upper slots respectively. -/
private theorem currentPairOrderIso_endpoints {a b : Fin 4} (hab : a < b)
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

private theorem currentSubsetConnected_left
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (τ τ' : ℝ) (i j k l : Mode) :
    externalSubsetConnectedDiagramSeries (E := 2) ε β g
      (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ') {0, 1} =
      singleCurrentDiagramSeries ε β g τ i j := by
  have hn : ({0, 1} : Finset (Fin 4)) ≠ ∅ := by decide
  have he : Even ({0, 1} : Finset (Fin 4)).card := by decide
  simp only [externalSubsetConnectedDiagramSeries, dite_eq_right hn, dite_eq_left he,
    singleCurrentDiagramSeries]
  have hidx := currentPairOrderIso_endpoints (by decide : (0 : Fin 4) < 1)
    (Finset.evenOrderIso (α := Fin 4) {0, 1} he)
  congr 1
  · funext e
    fin_cases e
    · exact congrArg (pairedCurrentExternalLabels i j k l) hidx.1
    · exact congrArg (pairedCurrentExternalLabels i j k l) hidx.2
  · funext e
    fin_cases e
    · exact congrArg (Common.pairedExternalTimes τ τ') hidx.1
    · exact congrArg (Common.pairedExternalTimes τ τ') hidx.2

private theorem currentSubsetConnected_right
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (τ τ' : ℝ) (i j k l : Mode) :
    externalSubsetConnectedDiagramSeries (E := 2) ε β g
      (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ') {2, 3} =
      singleCurrentDiagramSeries ε β g τ' k l := by
  have hn : ({2, 3} : Finset (Fin 4)) ≠ ∅ := by decide
  have he : Even ({2, 3} : Finset (Fin 4)).card := by decide
  simp only [externalSubsetConnectedDiagramSeries, dite_eq_right hn, dite_eq_left he,
    singleCurrentDiagramSeries]
  have hidx := currentPairOrderIso_endpoints (by decide : (2 : Fin 4) < 3)
    (Finset.evenOrderIso (α := Fin 4) {2, 3} he)
  congr 1
  · funext e
    fin_cases e
    · exact congrArg (pairedCurrentExternalLabels i j k l) hidx.1
    · exact congrArg (pairedCurrentExternalLabels i j k l) hidx.2
  · funext e
    fin_cases e
    · exact congrArg (Common.pairedExternalTimes τ τ') hidx.1
    · exact congrArg (Common.pairedExternalTimes τ τ') hidx.2

open Classical in
/-- For fixed current indices, subtracting the product of the two
single-current moments deletes exactly the external partition separating
the current blocks. Other partitions, including inter-current pairings
with two fermion-connected components, are retained with their signs. -/
theorem vacuumFreePairedCurrentSeries_sub_singleCurrentProduct_eq_sum
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β) (g : QuarticVertexLabel Mode → ℂ)
    (τ τ' : ℝ) (i j k l : Mode) :
    vacuumFreeExternalInsertionDysonSeries (E := 2) ε β g
        (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ') -
      singleCurrentDiagramSeries ε β g τ i j * singleCurrentDiagramSeries ε β g τ' k l =
      ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).erase
        currentPairPartition,
        PowerSeries.C (externalPartitionSourceSign (E := 2) π) *
          Finpartition.partitionProduct
            (externalSubsetConnectedDiagramSeries (E := 2) ε β g
              (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π := by
  classical
  let κ := externalSubsetConnectedDiagramSeries (E := 2) ε β g
    (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ')
  let F (π : Finpartition (Finset.univ : Finset (Fin 4))) :=
    PowerSeries.C (externalPartitionSourceSign (E := 2) π) * Finpartition.partitionProduct κ π
  rw [← currentFullSubsetMoment_eq_vacuumFree,
    externalSubsetMomentSeries_eq_signedConnected ε β hβ g,
    externalSubsetSignedConnectedMomentSeries, Finpartition.weightedMomentFromCumulant]
  change (∑ π, F π) - _ = ∑ π ∈ Finset.univ.erase currentPairPartition, F π
  have hsplit : F currentPairPartition =
      singleCurrentDiagramSeries ε β g τ i j * singleCurrentDiagramSeries ε β g τ' k l := by
    change PowerSeries.C (externalPartitionSourceSign (E := 2) currentPairPartition) *
      Finpartition.partitionProduct κ currentPairPartition = _
    rw [externalPartitionSourceSign_currentPairPartition, map_one, one_mul]
    change (∏ B ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))), κ B) = _
    rw [Finset.prod_insert (by decide :
      ({0, 1} : Finset (Fin 4)) ∉ ({{2, 3}} : Finset (Finset (Fin 4))))]
    simp only [Finset.prod_singleton, κ]
    rw [currentSubsetConnected_left ε β g τ τ' i j k l,
      currentSubsetConnected_right ε β g τ τ' i j k l]
  rw [← Finset.sum_erase_add Finset.univ F (Finset.mem_univ currentPairPartition),
    hsplit, add_sub_cancel_right]

/-- Current-kernel-weighted single-current normalized diagram moment. -/
noncomputable def normalizedSingleCurrentDysonSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (j : Mode → Mode → ℂ) : PowerSeries ℂ :=
  ∑ i : Mode, ∑ k : Mode, PowerSeries.C (j i k) *
    singleCurrentDiagramSeries (fun m => ε m - μ) β g τ i k

/-- The single-current diagram moment is also the normalized weighted
physical vertex Dyson series for the creation-annihilation pair. -/
theorem normalizedSingleCurrentDysonSeries_eq_normalizedVertexSeries
    (ε : Mode → ℝ) (β μ τ : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (j : Mode → Mode → ℂ) :
    (∑ i : Mode, ∑ k : Mode, PowerSeries.C (j i k) *
      externalInsertionVertexDysonSeries (E := 1) ε β μ g
        (fun e => if e = 0 then .creation i else .annihilation k) (fun _ => τ)) *
      (PowerSeries.normalizeByConstantCoeff
        (Common.dysonTraceSeries (fermionEnergy (fun m => ε m - μ)) β
          (quarticInteraction g)))⁻¹ =
      normalizedSingleCurrentDysonSeries ε β μ τ g j := by
  refine Eq.symm ((PowerSeries.eq_mul_inv_iff_mul_eq ?_).2 (Eq.symm ?_))
  · rw [PowerSeries.constantCoeff_normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero
        (fermionEnergy (fun m => ε m - μ)) β (quarticInteraction g))]
    exact one_ne_zero
  · simp only [normalizedSingleCurrentDysonSeries, Finset.sum_mul, singleCurrentDiagramSeries]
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

/-- Connected composite-current response: subtract the product of the
two normalized single-current moments, not the four-field cumulant. -/
noncomputable def connectedBilinearCurrentDysonSeries
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (jx jy : Mode → Mode → ℂ) : PowerSeries ℂ :=
  partitionFunctionNormalizedBilinearCurrentDysonSeries ε β μ τ τ' g jx jy -
    normalizedSingleCurrentDysonSeries ε β μ τ g jx *
      normalizedSingleCurrentDysonSeries ε β μ τ' g jy

/-- The connected composite-current series is the weighted sum of the
vacuum-free four-field series with the separated current partition removed. -/
theorem connectedBilinearCurrentDysonSeries_eq_partitionSum
    (ε : Mode → ℝ) (β μ τ τ' : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ) (jx jy : Mode → Mode → ℂ) :
    connectedBilinearCurrentDysonSeries ε β μ τ τ' g jx jy =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        PowerSeries.C (jx i j * jy k l) *
          (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 4)))).erase
            currentPairPartition,
            PowerSeries.C (externalPartitionSourceSign (E := 2) π) *
              Finpartition.partitionProduct
                (externalSubsetConnectedDiagramSeries (E := 2) (fun m => ε m - μ) β g
                  (pairedCurrentExternalLabels i j k l) (Common.pairedExternalTimes τ τ')) π) := by
  classical
  simp_rw [← vacuumFreePairedCurrentSeries_sub_singleCurrentProduct_eq_sum
    (fun m => ε m - μ) β hβ g τ τ']
  rw [connectedBilinearCurrentDysonSeries,
    partitionFunctionNormalizedBilinearCurrentDysonSeries_eq_vacuumFree ε β μ τ τ' hβ]
  simp only [normalizedSingleCurrentDysonSeries, mul_sub, Finset.sum_sub_distrib]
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

end
end Transport
end Fermionic
end SecondQuantization
