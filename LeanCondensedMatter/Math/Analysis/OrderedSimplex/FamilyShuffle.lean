import LeanCondensedMatter.Math.Analysis.OrderedSimplex.BinaryShuffle
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.Combinatorics.Shuffle.Basic
import Mathlib.Analysis.Complex.Basic
import LeanCondensedMatter.Math.Combinatorics.Shuffle.Decomposition
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle

set_option linter.style.header false

/-!
# Finite-family ordered-simplex shuffle identities

The binary ordered-simplex shuffle identity iterates over a finite family of ordered slot blocks.
The integrand layer below owns coordinate restriction, products of local integrands, continuity,
and measurable local boundedness for `ShuffleTo`. The head-versus-tail decomposition of
`Shuffle` then shows that the finite sum over all family shuffles equals the product
of the local ordered-simplex integrals.
-/

namespace Combinatorics

variable {ι : Type*}

/-- Restrict an ambient assignment to one local block for a shuffle into an arbitrary ambient total. -/
def ShuffleTo.timeAssignment {size : ι → ℕ} {total : ℕ}
    (shuffle : ShuffleTo size total) (τ : Fin total → ℝ) (i : ι) :
    Fin (size i) → ℝ :=
  fun j => τ (shuffle.toEquiv ⟨i, j⟩)

variable [Fintype ι]

/-- Product of local integrands after embedding their coordinates into an arbitrary ambient total.
This is the `ShuffleTo` form used when the ambient cardinality is only propositionally
equal to the sum of local block sizes. -/
noncomputable def ShuffleTo.ambientIntegrand {size : ι → ℕ} {total : ℕ}
    (shuffle : ShuffleTo size total)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (τ : Fin total → ℝ) : ℂ :=
  ∏ i, localIntegrand i (shuffle.timeAssignment τ i)

/-- A finite product of continuous local integrands remains continuous after embedding their
coordinates by an arbitrary-total family shuffle. -/
theorem ShuffleTo.continuous_ambientIntegrand {size : ι → ℕ} {total : ℕ}
    (shuffle : ShuffleTo size total)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (hlocal : ∀ i, Continuous (localIntegrand i)) :
    Continuous (shuffle.ambientIntegrand localIntegrand) := by
  unfold ShuffleTo.ambientIntegrand
  exact continuous_finsetProd _ fun i _ =>
    (hlocal i).comp (continuous_pi fun j => continuous_apply (shuffle.toEquiv ⟨i, j⟩))

/-- A finite product of measurable locally bounded local integrands remains measurable locally
bounded after embedding their coordinates by an arbitrary-total family shuffle. -/
theorem ShuffleTo.measurableLocallyBounded_ambientIntegrand
    {size : ι → ℕ} {total : ℕ}
    (shuffle : ShuffleTo size total)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (hlocal : ∀ i, intervalIntegral.MeasurableLocallyBounded (localIntegrand i)) :
    intervalIntegral.MeasurableLocallyBounded (shuffle.ambientIntegrand localIntegrand) := by
  exact intervalIntegral.MeasurableLocallyBounded.finsetProd Finset.univ
    (fun i τ => localIntegrand i (shuffle.timeAssignment τ i))
    (fun i _ => (hlocal i).comp_continuous
      (continuous_pi fun j => continuous_apply (shuffle.toEquiv ⟨i, j⟩)))

open intervalIntegral

/-- The ordered-simplex term associated with a recursively constructed family shuffle is the binary
ambient-slot term whose right integrand is the shuffled tail-family integrand. -/
theorem Shuffle.orderedSimplexIntegral_cons {k : ℕ}
    (size : Fin (k + 1) → ℕ)
    (outer : Set.powersetCard (Fin ((size 0) + (∑ i : Fin k, size i.succ))) (size 0))
    (tail : Shuffle (Fin.tail size))
    (β : ℝ)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ) :
    orderedSimplexIntegral (∑ i, size i) β
        ((Shuffle.cons size outer tail).ambientIntegrand localIntegrand) =
      orderedSimplexIntegral (size 0 + ∑ i : Fin k, size i.succ) β
        (BinaryShuffle.integrand outer (localIntegrand 0)
          (tail.ambientIntegrand (fun i => localIntegrand i.succ))) := by
  rw [orderedSimplexIntegral_cast (Fin.sum_univ_succ size)]
  apply orderedSimplexIntegral_congr
  intro τ
  unfold ShuffleTo.ambientIntegrand BinaryShuffle.integrand
  rw [Fin.prod_univ_succ]
  apply congrArg₂ (· * ·)
  · apply congrArg (localIntegrand 0)
    funext j
    simp [ShuffleTo.timeAssignment]
  · refine Finset.prod_congr rfl fun i _ => ?_
    apply congrArg (localIntegrand i.succ)
    funext j
    simp [ShuffleTo.timeAssignment]

/-- Finite-family ordered-simplex shuffle product identity under measurable local boundedness. -/
private theorem Shuffle.sum_integral_eq_prod_fin :
    ∀ (k : ℕ) (size : Fin k → ℕ) (β : ℝ)
      (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ),
      (∀ i, MeasurableLocallyBounded (localIntegrand i)) →
      (∑ shuffle : Shuffle size,
        orderedSimplexIntegral (∑ i, size i) β
          (shuffle.ambientIntegrand localIntegrand)) =
        ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i)
  | 0, size, β, localIntegrand, _ => by
      let h : (∑ i : Fin 0, size i) = 0 := by simp
      rw [Fintype.sum_unique, intervalIntegral.orderedSimplexIntegral_cast h]
      simp [ShuffleTo.ambientIntegrand]
  | k + 1, size, β, localIntegrand, hlocal => by
      classical
      let tailIntegrand : ∀ i : Fin k, (Fin (size i.succ) → ℝ) → ℂ :=
        fun i => localIntegrand i.succ
      have htail : ∀ i, MeasurableLocallyBounded (tailIntegrand i) := fun i => hlocal i.succ
      rw [← Equiv.sum_comp (Shuffle.consEquiv size), Fintype.sum_prod_type_right,
        Fin.prod_univ_succ, ← Shuffle.sum_integral_eq_prod_fin
          k (fun i => size i.succ) β tailIntegrand htail, Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail _ => ?_
      refine Eq.trans ?_
        (BinaryShuffle.sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded
          (size 0) (∑ i : Fin k, size i.succ) β
          (localIntegrand 0) (tail.ambientIntegrand tailIntegrand)
          (hlocal 0) (tail.measurableLocallyBounded_ambientIntegrand tailIntegrand htail))
      exact Finset.sum_congr rfl fun outer _ =>
        Shuffle.orderedSimplexIntegral_cons size outer tail β localIntegrand

/-- Transport the product identity from `Fin k` to an arbitrary finite family. -/
private theorem Shuffle.sum_integral_eq_prod
    (size : ι → ℕ) (β : ℝ)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (hlocal : ∀ i, MeasurableLocallyBounded (localIntegrand i)) :
    (∑ shuffle : Shuffle size,
      orderedSimplexIntegral (∑ i, size i) β (shuffle.ambientIntegrand localIntegrand)) =
      ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let sizeFin : Fin (Fintype.card ι) → ℕ := fun j => size (e j)
  let localFin : ∀ j, (Fin (sizeFin j) → ℝ) → ℂ := fun j => localIntegrand (e j)
  let hsum : (∑ j, sizeFin j) = ∑ i, size i := Equiv.sum_comp e size
  let reindex : Shuffle size ≃ Shuffle sizeFin :=
    (ShuffleTo.reindexEquiv e size).trans
      (ShuffleTo.castTotalEquiv hsum.symm)
  calc
    _ = ∑ shuffle : Shuffle sizeFin,
        orderedSimplexIntegral (∑ j, sizeFin j) β (shuffle.ambientIntegrand localFin) := by
      refine Fintype.sum_equiv reindex _ _ fun shuffle => ?_
      symm
      rw [orderedSimplexIntegral_cast hsum]
      refine orderedSimplexIntegral_congr fun τ => ?_
      unfold ShuffleTo.ambientIntegrand
      refine Fintype.prod_equiv e _ _ fun i => ?_
      apply congrArg (localIntegrand (e i))
      funext a
      simp [ShuffleTo.timeAssignment, reindex, ShuffleTo.reindexEquiv,
        ShuffleTo.castTotalEquiv, Equiv.sigmaCongrLeft]
    _ = ∏ j, orderedSimplexIntegral (sizeFin j) β (localFin j) :=
      Shuffle.sum_integral_eq_prod_fin
        (Fintype.card ι) sizeFin β localFin (fun j => hlocal (e j))
    _ = ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i) :=
      Equiv.prod_comp e (fun i => orderedSimplexIntegral (size i) β (localIntegrand i))

/-- Finite-family ordered-simplex shuffle product identity directly over an ambient total that is
propositionally equal to the sum of local block sizes. -/
theorem ShuffleTo.sum_integral_eq_mul_prod
    (size : ι → ℕ) (total : ℕ) (hTotal : (∑ i, size i) = total) (β : ℝ)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (globalIntegrand : ShuffleTo size total → (Fin total → ℝ) → ℂ)
    (c : ℂ)
    (hfactor : ∀ shuffle, globalIntegrand shuffle =
      fun τ => c * shuffle.ambientIntegrand localIntegrand τ)
    (hlocal : ∀ i, MeasurableLocallyBounded (localIntegrand i)) :
    (∑ shuffle : ShuffleTo size total,
      orderedSimplexIntegral total β (globalIntegrand shuffle)) =
      c * ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i) := by
  subst total
  simp_rw [hfactor, fun σ : Shuffle size =>
    orderedSimplexIntegral_smul _ β c _ (σ.measurableLocallyBounded_ambientIntegrand localIntegrand hlocal)]
  rw [← Finset.mul_sum, Shuffle.sum_integral_eq_prod size β localIntegrand hlocal]

open Classical in
/-- The finite-family ordered-simplex integral product identity, indexed by
assignments of ambient interaction slots to blocks rather than by
order-preserving shuffles. The owner/shuffle equivalence ensures every
assignment with prescribed block sizes occurs once, including zero-size
blocks. This is an analytic bridge; identifying physical Wick-diagram
amplitudes with these local integrands is a separate step. -/
theorem ShuffleTo.sum_fixedSizeOwner_integral_eq_prod
    (size : ι → ℕ) (total : ℕ)
    (hTotal : (∑ i, size i) = total) (β : ℝ)
    (localIntegrand : ∀ i, (Fin (size i) → ℝ) → ℂ)
    (hlocal : ∀ i, MeasurableLocallyBounded (localIntegrand i)) :
    (∑ owner : {o : Fin total → ι //
        ∀ i, Fintype.card {v : Fin total // o v = i} = size i},
      orderedSimplexIntegral total β
        (((ShuffleTo.equivOwner (size := size) (total := total)).symm owner).ambientIntegrand localIntegrand)) =
      ∏ i, orderedSimplexIntegral (size i) β (localIntegrand i) := by
  classical
  refine (Equiv.sum_comp (ShuffleTo.equivOwner (size := size) (total := total)).symm
    (fun shuffle => orderedSimplexIntegral total β (shuffle.ambientIntegrand localIntegrand))).trans ?_
  subst total
  exact Shuffle.sum_integral_eq_prod size β localIntegrand hlocal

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
    (hshuffle : ∀ (orders : FamilyOrders F size) (shuffle : ShuffleTo size total),
      globalIntegrand (assembleFamilyOrder F size e orders shuffle) =
        fun τ => c * shuffle.ambientIntegrand (fun i => localIntegrand i (orders i)) τ)
    (hlocal : ∀ i order, intervalIntegral.MeasurableLocallyBounded (localIntegrand i order)) :
    (∑ order : Fin total ≃ α,
      intervalIntegral.orderedSimplexIntegral total β (globalIntegrand order)) =
      c * ∏ i, ∑ order : Fin (size i) ≃ F i,
        intervalIntegral.orderedSimplexIntegral (size i) β (localIntegrand i order) := by
  exact sum_order_eq_mul_prod_sum_familyOrders F size hcard e
    (fun order => intervalIntegral.orderedSimplexIntegral total β (globalIntegrand order))
    (fun i order => intervalIntegral.orderedSimplexIntegral (size i) β (localIntegrand i order))
    c (fun orders => ShuffleTo.sum_integral_eq_mul_prod size total hTotal β
      (fun i => localIntegrand i (orders i))
      (fun shuffle => globalIntegrand (assembleFamilyOrder F size e orders shuffle))
      c (hshuffle orders) (fun i => hlocal i (orders i)))

end Combinatorics
