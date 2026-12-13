import LeanCondensedMatter.Math.Analysis.OrderedSimplex.BinarySlotShuffle
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import Mathlib.Analysis.Complex.Basic
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleDecomposition
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FinpartitionOrderShuffle

set_option linter.style.header false

/-!
# Finite-family and partition-order simplex shuffle identities

The binary ordered-simplex shuffle identity iterates over a finite family of ordered slot blocks.
The integrand layer below owns coordinate restriction, products of local integrands, continuity,
and measurable local boundedness for `FamilySlotShuffleTo`. The head-versus-tail decomposition of
`FamilySlotShuffle` then shows that the finite sum over all family shuffles equals the product
of the local ordered-simplex integrals.
-/

/-!
# Integrands associated with finite-family slot shuffles

Coordinate restriction, shuffled products, continuity, and measurable local boundedness belong to the
ordered-simplex analysis layer. The canonical integrand API is defined on `FamilySlotShuffleTo`,
with `FamilySlotShuffle` using it directly as the canonical-total abbreviation.
-/

namespace Combinatorics

variable {ι : Type*}

/-- Restrict an ambient assignment to one local block for a shuffle into an arbitrary ambient total. -/
def FamilySlotShuffleTo.timeAssignment {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total) (τ : Fin total → ℝ) (i : ι) :
    Fin (size i) → ℝ :=
  fun j => τ (shuffle.slotEquiv ⟨i, j⟩)

variable [Fintype ι]

/-- Product of local integrands after embedding their coordinates into an arbitrary ambient total.
This is the `FamilySlotShuffleTo` form used when the ambient cardinality is only propositionally
equal to the sum of local block sizes. -/
noncomputable def FamilySlotShuffleTo.ambientIntegrand {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (τ : Fin total → ℝ) : ℂ :=
  ∏ i, localIntegrand i (shuffle.timeAssignment τ i)

/-- A finite product of continuous local integrands remains continuous after embedding their
coordinates by an arbitrary-total family shuffle. -/
theorem FamilySlotShuffleTo.continuous_ambientIntegrand {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (hlocal : ∀ i, Continuous (localIntegrand i)) :
    Continuous (shuffle.ambientIntegrand localIntegrand) := by
  unfold FamilySlotShuffleTo.ambientIntegrand
  exact continuous_finsetProd _ fun i _ =>
    (hlocal i).comp (continuous_pi fun j => continuous_apply (shuffle.slotEquiv ⟨i, j⟩))

/-- A finite product of measurable locally bounded local integrands remains measurable locally
bounded after embedding their coordinates by an arbitrary-total family shuffle. -/
theorem FamilySlotShuffleTo.measurableLocallyBounded_ambientIntegrand
    {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (hlocal : ∀ i, intervalIntegral.MeasurableLocallyBounded (localIntegrand i)) :
    intervalIntegral.MeasurableLocallyBounded (shuffle.ambientIntegrand localIntegrand) := by
  classical
  change intervalIntegral.MeasurableLocallyBounded
    (fun τ : Fin total → ℝ =>
      ∏ i, localIntegrand i (fun j => τ (shuffle.slotEquiv ⟨i, j⟩)))
  simpa using
    intervalIntegral.MeasurableLocallyBounded.finsetProd Finset.univ
      (fun i τ => localIntegrand i (fun j => τ (shuffle.slotEquiv ⟨i, j⟩)))
      (fun i _ => (hlocal i).comp_finCoordinateSelection
        (fun j => shuffle.slotEquiv ⟨i, j⟩))

end Combinatorics

namespace Combinatorics

open intervalIntegral
open BinaryShuffle

/-- The ordered-simplex term associated with a recursively constructed family shuffle is the binary
ambient-slot term whose right integrand is the shuffled tail-family integrand. -/
theorem FamilySlotShuffle.orderedSimplexIntegral_cons {k : ℕ}
    (size : Fin (k + 1) → ℕ)
    (outer : SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size))
    (tail : FamilySlotShuffle (FamilySlotShuffle.tailSize size))
    (β : ℝ)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ) :
    orderedSimplexIntegral (∑ i, size i) β
        ((FamilySlotShuffle.cons size outer tail).ambientIntegrand localIntegrand) =
      orderedSimplexIntegral (size 0 + FamilySlotShuffle.tailTotal size) β
        (outer.integrand (localIntegrand 0)
          (tail.ambientIntegrand (fun i => localIntegrand i.succ))) := by
  rw [intervalIntegral.orderedSimplexIntegral_cast
    (Fin.sum_univ_succ size)]
  apply orderedSimplexIntegral_congr
  intro τ
  unfold FamilySlotShuffleTo.ambientIntegrand SlotShuffle.integrand
  rw [Fin.prod_univ_succ]
  apply congrArg₂ (· * ·)
  · apply congrArg (localIntegrand 0)
    funext j
    simp [FamilySlotShuffleTo.timeAssignment]
  · apply congrArg (fun h : Fin k → ℂ => ∏ i, h i)
    funext i
    apply congrArg (localIntegrand i.succ)
    funext j
    simp [FamilySlotShuffleTo.timeAssignment]

/-- Finite-family ordered-simplex shuffle product identity under measurable local boundedness. -/
private theorem FamilySlotShuffle.sum_integral_eq_prod_fin :
    ∀ (k : ℕ) (size : Fin k → ℕ) (β : ℝ)
      (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ),
      (∀ i, MeasurableLocallyBounded (localIntegrand i)) →
      (∑ shuffle : FamilySlotShuffle size,
        orderedSimplexIntegral (∑ i, size i) β
          (shuffle.ambientIntegrand localIntegrand)) =
        ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i)
  | 0, size, β, localIntegrand, _ => by
      let h : (∑ i : Fin 0, size i) = 0 := by simp
      calc
        (∑ shuffle : FamilySlotShuffle size,
            orderedSimplexIntegral (∑ i, size i) β
              (shuffle.ambientIntegrand localIntegrand)) =
          orderedSimplexIntegral (∑ i, size i) β
            ((default : FamilySlotShuffle size).ambientIntegrand localIntegrand) := by simp
        _ = orderedSimplexIntegral 0 β (fun τ =>
              (default : FamilySlotShuffle size).ambientIntegrand localIntegrand
                (fun i => τ (Fin.cast h i))) :=
          intervalIntegral.orderedSimplexIntegral_cast h β
            ((default : FamilySlotShuffle size).ambientIntegrand localIntegrand)
        _ = 1 := by simp [FamilySlotShuffleTo.ambientIntegrand]
        _ = ∏ i : Fin 0, orderedSimplexIntegral (size i) β (localIntegrand i) := by simp
  | k + 1, size, β, localIntegrand, hlocal => by
      classical
      let tailIntegrand : ∀ i : Fin k, (Fin (FamilySlotShuffle.tailSize size i) → ℝ) → ℂ :=
        fun i => localIntegrand i.succ
      have htail : ∀ i, MeasurableLocallyBounded (tailIntegrand i) := fun i => hlocal i.succ
      have houter (tail : FamilySlotShuffle (FamilySlotShuffle.tailSize size)) :
          (∑ outer : SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size),
            orderedSimplexIntegral (size 0 + FamilySlotShuffle.tailTotal size) β
              (outer.integrand (localIntegrand 0) (tail.ambientIntegrand tailIntegrand))) =
            orderedSimplexIntegral (size 0) β (localIntegrand 0) *
              orderedSimplexIntegral (FamilySlotShuffle.tailTotal size) β
                (tail.ambientIntegrand tailIntegrand) :=
        BinaryShuffle.sum_slotShuffle_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded
          (size 0) (FamilySlotShuffle.tailTotal size) β
          (localIntegrand 0) (tail.ambientIntegrand tailIntegrand)
          (hlocal 0) (tail.measurableLocallyBounded_ambientIntegrand tailIntegrand htail)
      calc
        (∑ shuffle : FamilySlotShuffle size,
            orderedSimplexIntegral (∑ i, size i) β
              (shuffle.ambientIntegrand localIntegrand)) =
          ∑ p : SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size) ×
              FamilySlotShuffle (FamilySlotShuffle.tailSize size),
            orderedSimplexIntegral (∑ i, size i) β
              ((FamilySlotShuffle.cons size p.1 p.2).ambientIntegrand localIntegrand) := by
                rw [← Equiv.sum_comp (FamilySlotShuffle.consEquiv size)]
                apply Finset.sum_congr rfl
                intro p _
                rfl
        _ = ∑ outer : SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size),
              ∑ tail : FamilySlotShuffle (FamilySlotShuffle.tailSize size),
                orderedSimplexIntegral (size 0 + FamilySlotShuffle.tailTotal size) β
                  (outer.integrand (localIntegrand 0) (tail.ambientIntegrand tailIntegrand)) := by
                rw [Fintype.sum_prod_type]
                apply Finset.sum_congr rfl
                intro outer _
                apply Finset.sum_congr rfl
                intro tail _
                exact FamilySlotShuffle.orderedSimplexIntegral_cons
                  size outer tail β localIntegrand
        _ = ∑ tail : FamilySlotShuffle (FamilySlotShuffle.tailSize size),
              ∑ outer : SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size),
                orderedSimplexIntegral (size 0 + FamilySlotShuffle.tailTotal size) β
                  (outer.integrand (localIntegrand 0) (tail.ambientIntegrand tailIntegrand)) := by
                rw [Finset.sum_comm]
        _ = ∑ tail : FamilySlotShuffle (FamilySlotShuffle.tailSize size),
              orderedSimplexIntegral (size 0) β (localIntegrand 0) *
                orderedSimplexIntegral (FamilySlotShuffle.tailTotal size) β
                  (tail.ambientIntegrand tailIntegrand) := by
                apply Finset.sum_congr rfl
                intro tail _
                exact houter tail
        _ = orderedSimplexIntegral (size 0) β (localIntegrand 0) *
              ∑ tail : FamilySlotShuffle (FamilySlotShuffle.tailSize size),
                orderedSimplexIntegral (FamilySlotShuffle.tailTotal size) β
                  (tail.ambientIntegrand tailIntegrand) := by
                rw [Finset.mul_sum]
        _ = orderedSimplexIntegral (size 0) β (localIntegrand 0) *
              ∏ i : Fin k,
                orderedSimplexIntegral (FamilySlotShuffle.tailSize size i) β
                  (tailIntegrand i) := by
                rw [FamilySlotShuffle.sum_integral_eq_prod_fin
                  k (FamilySlotShuffle.tailSize size) β tailIntegrand htail]
        _ = ∏ i : Fin (k + 1),
              orderedSimplexIntegral (size i) β (localIntegrand i) := by
                rw [Fin.prod_univ_succ]


end Combinatorics

/-!
## Arbitrary finite index types

The recursive proof above is indexed by `Fin k`. The following transport makes the same shuffle
identity available directly for any finite component type without exposing that implementation
choice to consumers.
-/

namespace Combinatorics

open intervalIntegral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable section

/-- Finite-family ordered-simplex shuffle product identity for an arbitrary finite block-index type,
under measurable local boundedness. -/
private theorem FamilySlotShuffle.sum_integral_eq_prod
    (size : ι → ℕ) (β : ℝ)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (hlocal : ∀ i, MeasurableLocallyBounded (localIntegrand i)) :
    (∑ shuffle : FamilySlotShuffle size,
      orderedSimplexIntegral (∑ i, size i) β (shuffle.ambientIntegrand localIntegrand)) =
      ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let sizeFin : Fin (Fintype.card ι) → ℕ := fun j => size (e j)
  let localFin : ∀ j, (Fin (sizeFin j) → ℝ) → ℂ := fun j => localIntegrand (e j)
  let hsum : (∑ j, sizeFin j) = ∑ i, size i := Equiv.sum_comp e size
  let reindex : FamilySlotShuffle size ≃ FamilySlotShuffle sizeFin :=
    (FamilySlotShuffleTo.reindexEquiv e size).trans
      (FamilySlotShuffleTo.castTotalEquiv hsum.symm)
  calc
    (∑ shuffle : FamilySlotShuffle size,
        orderedSimplexIntegral (∑ i, size i) β (shuffle.ambientIntegrand localIntegrand)) =
      ∑ shuffle : FamilySlotShuffle size,
        orderedSimplexIntegral (∑ j, sizeFin j) β
          ((reindex shuffle).ambientIntegrand localFin) := by
            apply Fintype.sum_congr
            intro shuffle
            symm
            dsimp [sizeFin, localFin]
            rw [intervalIntegral.orderedSimplexIntegral_cast hsum]
            apply orderedSimplexIntegral_congr
            intro τ
            unfold FamilySlotShuffleTo.ambientIntegrand FamilySlotShuffleTo.timeAssignment
            have hterm : ∀ i : Fin (Fintype.card ι),
                localIntegrand (e i) (fun a =>
                  (fun z => τ (Fin.cast hsum z))
                    ((reindex shuffle).slotEquiv ⟨i, a⟩)) =
                  localIntegrand (e i) (fun a => τ (shuffle.slotEquiv ⟨e i, a⟩)) := by
              intro i
              apply congrArg (localIntegrand (e i))
              funext a
              simp [reindex, FamilySlotShuffleTo.reindexEquiv,
                FamilySlotShuffleTo.castTotalEquiv, Equiv.sigmaCongrLeft]
            simp_rw [hterm]
            exact Equiv.prod_comp e
              (fun j => localIntegrand j (fun a => τ (shuffle.slotEquiv ⟨j, a⟩)))
    _ = ∑ shuffle : FamilySlotShuffle sizeFin,
        orderedSimplexIntegral (∑ j, sizeFin j) β (shuffle.ambientIntegrand localFin) :=
      Equiv.sum_comp reindex
        (fun shuffle => orderedSimplexIntegral (∑ j, sizeFin j) β
          (shuffle.ambientIntegrand localFin))
    _ = ∏ j, orderedSimplexIntegral (sizeFin j) β (localFin j) :=
      FamilySlotShuffle.sum_integral_eq_prod_fin
        (Fintype.card ι) sizeFin β localFin (fun j => hlocal (e j))
    _ = ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i) :=
      Equiv.prod_comp e (fun i => orderedSimplexIntegral (size i) β (localIntegrand i))

/-- Finite-family ordered-simplex shuffle product identity directly over an ambient total that is
propositionally equal to the sum of local block sizes. -/
theorem FamilySlotShuffleTo.sum_integral_eq_mul_prod
    (size : ι → ℕ) (total : ℕ) (hTotal : (∑ i, size i) = total) (β : ℝ)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (globalIntegrand : FamilySlotShuffleTo size total → (Fin total → ℝ) → ℂ)
    (c : ℂ)
    (hfactor : ∀ shuffle, globalIntegrand shuffle =
      fun τ => c * shuffle.ambientIntegrand localIntegrand τ)
    (hlocal : ∀ i, MeasurableLocallyBounded (localIntegrand i)) :
    (∑ shuffle : FamilySlotShuffleTo size total,
      orderedSimplexIntegral total β (globalIntegrand shuffle)) =
      c * ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i) := by
  simp_rw [hfactor, orderedSimplexIntegral_smul]
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ shuffle : FamilySlotShuffleTo size total,
        orderedSimplexIntegral total β (shuffle.ambientIntegrand localIntegrand)) =
      ∑ shuffle : FamilySlotShuffle size,
        orderedSimplexIntegral total β
          ((FamilySlotShuffleTo.castTotalEquiv hTotal shuffle).ambientIntegrand localIntegrand) :=
      (Equiv.sum_comp (FamilySlotShuffleTo.castTotalEquiv hTotal)
        (fun shuffle => orderedSimplexIntegral total β
          (shuffle.ambientIntegrand localIntegrand))).symm
    _ = ∑ shuffle : FamilySlotShuffle size,
        orderedSimplexIntegral (∑ i, size i) β (shuffle.ambientIntegrand localIntegrand) := by
      apply Fintype.sum_congr
      intro shuffle
      calc
        orderedSimplexIntegral total β
            ((FamilySlotShuffleTo.castTotalEquiv hTotal shuffle).ambientIntegrand localIntegrand) =
          orderedSimplexIntegral total β (fun τ =>
            shuffle.ambientIntegrand localIntegrand (fun j => τ (Fin.cast hTotal j))) := by
              apply orderedSimplexIntegral_congr
              intro τ
              unfold FamilySlotShuffleTo.ambientIntegrand
                FamilySlotShuffleTo.timeAssignment FamilySlotShuffleTo.castTotalEquiv
              rfl
        _ = orderedSimplexIntegral (∑ i, size i) β (shuffle.ambientIntegrand localIntegrand) := by
          symm
          exact intervalIntegral.orderedSimplexIntegral_cast hTotal β
            (shuffle.ambientIntegrand localIntegrand)
    _ = ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i) :=
      FamilySlotShuffle.sum_integral_eq_prod
        size β localIntegrand hlocal

/-- The finite-family ordered-simplex integral product identity, indexed by
assignments of ambient interaction slots to blocks rather than by
order-preserving shuffles. The owner/shuffle equivalence ensures every
assignment with prescribed block sizes occurs once, including zero-size
blocks. This is an analytic bridge; identifying physical Wick-diagram
amplitudes with these local integrands is a separate step. -/
theorem FamilySlotShuffleTo.sum_fixedSizeOwner_integral_eq_prod
    (size : ι → ℕ) (total : ℕ)
    (hTotal : (∑ i, size i) = total) (β : ℝ)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (hlocal : ∀ i, MeasurableLocallyBounded (localIntegrand i)) :
    (∑ owner ∈ fixedSizeOwnerFiniteDomain
        (ι := ι) (size := size) (total := total),
      orderedSimplexIntegral total β
        ((familyShuffleOwnerEquiv.symm owner).ambientIntegrand localIntegrand)) =
      ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i) := by
  classical
  calc
    (∑ owner ∈ fixedSizeOwnerFiniteDomain
        (ι := ι) (size := size) (total := total),
      orderedSimplexIntegral total β
        ((familyShuffleOwnerEquiv.symm owner).ambientIntegrand localIntegrand)) =
      ∑ shuffle : FamilySlotShuffleTo size total,
        orderedSimplexIntegral total β
          (shuffle.ambientIntegrand localIntegrand) := by
      exact (sum_familyShuffles_eq_sum_fixedSizeOwners
        (size := size) (total := total)
        (fun shuffle =>
          orderedSimplexIntegral total β
            (shuffle.ambientIntegrand localIntegrand))).symm
    _ = _ := by
      simpa only [one_mul] using
        (FamilySlotShuffleTo.sum_integral_eq_mul_prod size total hTotal β localIntegrand
          (fun shuffle => shuffle.ambientIntegrand localIntegrand) 1
          (fun _ => by simp only [one_mul]) hlocal)

end

/-- Sum integrated weights over every order of a selected finite support.
The fibers are arbitrary finite types, including empty ones. Fixed external
times can be parameters of the global and local integrands; only the slots
of these fibers are integrated. -/
theorem sum_order_orderedSimplexIntegral_eq_mul_prod_sum_familyOrders
    {α : Type*} [Fintype α] [DecidableEq α]
    (F : ι → Type*) [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (size : ι → ℕ) (hcard : ∀ i, Fintype.card (F i) = size i)
    {total : ℕ} (hTotal : (∑ i, size i) = total) (e : α ≃ Σ i, F i)
    (β : ℝ)
    (globalIntegrand : (Fin total ≃ α) → (Fin total → ℝ) → ℂ)
    (localIntegrand : ∀ i, (Fin (size i) ≃ F i) → (Fin (size i) → ℝ) → ℂ)
    (c : ℂ)
    (hshuffle : ∀ (orders : FamilyOrdersOf F size) (shuffle : FamilySlotShuffleTo size total),
      globalIntegrand (assembleFamilyOrderOfSize F size e orders shuffle) =
        fun τ => c * shuffle.ambientIntegrand (fun i => localIntegrand i (orders i)) τ)
    (hlocal : ∀ i order, intervalIntegral.MeasurableLocallyBounded (localIntegrand i order)) :
    (∑ order : Fin total ≃ α,
      intervalIntegral.orderedSimplexIntegral total β (globalIntegrand order)) =
      c * ∏ i, ∑ order : Fin (size i) ≃ F i,
        intervalIntegral.orderedSimplexIntegral (size i) β (localIntegrand i order) := by
  exact sum_order_eq_mul_prod_sum_familyOrders F size hcard e
    (fun order => intervalIntegral.orderedSimplexIntegral total β (globalIntegrand order))
    (fun i order => intervalIntegral.orderedSimplexIntegral (size i) β (localIntegrand i order))
    c (fun orders => FamilySlotShuffleTo.sum_integral_eq_mul_prod size total hTotal β
      (fun i => localIntegrand i (orders i))
      (fun shuffle => globalIntegrand (assembleFamilyOrderOfSize F size e orders shuffle))
      c (hshuffle orders) (fun i => hlocal i (orders i)))

end Combinatorics
