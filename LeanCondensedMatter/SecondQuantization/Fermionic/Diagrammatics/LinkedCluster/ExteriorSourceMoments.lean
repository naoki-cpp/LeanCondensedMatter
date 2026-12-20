import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.SourceMonomials
import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.SourceExponential
import LeanCondensedMatter.Math.RingTheory.PowerSeries.FiniteLog
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.SourceCumulants

set_option linter.style.header false

/-!
# Exterior partition coefficients of fermionic source moments

Increasing exterior monomials encode the same regrouping sign as the connected
Dyson partition sum. This module identifies a physical source moment with the
coefficient of a sum of ordered exterior products of connected blocks, and
then with the coefficient of the nilpotent exponential. The exterior algebra
uses a generator per slot, not a generator per physical mode.
-/

namespace SecondQuantization.Fermionic

open Common

variable {Mode V : Type*} [LinearOrder Mode] [Fintype Mode]
  [AddCommGroup V] [Module (PowerSeries ℂ) V] {r E : ℕ}

/-- The coefficient of the ordered exterior partition sum is the vacuum-normalized
physical Dyson moment. The existing connected diagram theorem supplies the coefficients;
only an even support of at least four slots uses the inverse-temperature hypothesis. -/
theorem exteriorPartitionCoeff_eq_externalSubsetMomentSeries
    (b : Module.Basis (Fin (2 * E)) (PowerSeries ℂ) V)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hβ : 4 ≤ S.card ∧ Even S.card → 0 ≤ β) :
    b.ExteriorAlgebra.repr
      (∑ π : Finpartition S, (List.ofFn fun i =>
        externalSubsetConnectedDiagramSeries ε β g labels times
            ((Fintype.equivFin π.parts).symm i).val •
          b.ExteriorAlgebra ((Fintype.equivFin π.parts).symm i).val).prod) S =
      externalSubsetMomentSeries ε β g labels times S := by
  classical
  let κ := externalSubsetConnectedDiagramSeries ε β g labels times
  have hwedge :
      (∑ π : Finpartition S, (List.ofFn fun i =>
        κ ((Fintype.equivFin π.parts).symm i).val •
          b.ExteriorAlgebra ((Fintype.equivFin π.parts).symm i).val).prod) =
        externalSubsetSignedConnectedMomentSeries ε β g labels times S • b.ExteriorAlgebra S := by
    rw [externalSubsetSignedConnectedMomentSeries, Finpartition.weightedPartitionSum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [π.exteriorBasis_orderedProd_smul b (Fintype.equivFin π.parts) κ]
    have hp : (∏ B : π.parts, κ B.val) = Finpartition.partitionProduct κ π :=
      (Finset.prod_subtype (F := inferInstanceAs (Fintype π.parts)) π.parts
        (fun _ => Iff.rfl) κ).symm
    rw [hp]
    unfold externalPartitionSourceSign externalPartitionOrderSign
    simp [Statistics.zetaInt_fermion, κ]
  change b.ExteriorAlgebra.repr
      (∑ π : Finpartition S, (List.ofFn fun i =>
        κ ((Fintype.equivFin π.parts).symm i).val •
          b.ExteriorAlgebra ((Fintype.equivFin π.parts).symm i).val).prod) S = _
  rw [hwedge, map_smul, Module.Basis.repr_self]
  rw [externalSubsetMomentSeries_eq_signedConnected ε β g labels times S hβ]
  simp

/-- Rational coefficients for the finite exponential and logarithm act through
the Dyson-series coefficient ring. -/
noncomputable local instance exteriorSourceRatAlgebra :
    Algebra ℚ (ExteriorAlgebra (PowerSeries ℂ) V) :=
  Algebra.compHom _ (algebraMap ℚ (PowerSeries ℂ))

/-- Finite Grassmann source exponential: the coefficient of the vacuum-normalized
Dyson moment at `S` is obtained by exponentiating the connected source polynomial.
As with the signed partition theorem, only even supports of at least four slots
require the inverse-temperature hypothesis. -/
theorem repr_exp_connectedSources_eq_externalSubsetMomentSeries
    (b : Module.Basis (Fin (2 * E)) (PowerSeries ℂ) V)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hβ : 4 ≤ S.card ∧ Even S.card → 0 ≤ β) :
    b.ExteriorAlgebra.repr
      (IsNilpotent.exp (∑ T, externalSubsetConnectedDiagramSeries ε β g labels times T •
        b.ExteriorAlgebra T)) S = externalSubsetMomentSeries ε β g labels times S := by
  rw [ExteriorAlgebra.repr_exp_sum_sourceTerms b _
    (externalSubsetConnectedDiagramSeries_empty ε β g labels times)
    (fun T h => (externalSubsetSeries_eq_zero_of_odd ε β g labels times T h).2)]
  exact exteriorPartitionCoeff_eq_externalSubsetMomentSeries b ε β g labels times S hβ

/-- The physical moment polynomial is the finite exterior exponential of the
existing signed triangular cumulant polynomial. The all-support assertion needs
the inverse-temperature hypothesis on all even supports of size at least four. -/
theorem externalSubsetMomentPolynomial_eq_exp_sourceCumulants
    (b : Module.Basis (Fin (2 * E)) (PowerSeries ℂ) V)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    (hβ : 4 ≤ 2 * E → 0 ≤ β) :
    (∑ S, externalSubsetMomentSeries ε β g labels times S • b.ExteriorAlgebra S) =
      IsNilpotent.exp (∑ T,
        externalSubsetSourceCumulantSeries (externalSubsetMomentSeries ε β g labels times) T •
          b.ExteriorAlgebra T) := by
  classical
  have hlocal (T : Finset (Fin (2 * E))) (h : 4 ≤ T.card ∧ Even T.card) : 0 ≤ β :=
    hβ (h.1.trans (by simpa using Finset.card_le_univ T))
  have hc (T : Finset (Fin (2 * E))) :=
    externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries ε β g labels times T (hlocal T)
  simp_rw [hc]
  apply b.ExteriorAlgebra.repr.injective
  apply Finsupp.ext
  intro S
  rw [repr_exp_connectedSources_eq_externalSubsetMomentSeries b ε β g labels times S (hlocal S)]
  let coeff : ExteriorAlgebra (PowerSeries ℂ) V →ₗ[PowerSeries ℂ] PowerSeries ℂ :=
    (Finsupp.lapply S).comp b.ExteriorAlgebra.repr.toLinearMap
  change coeff _ = _
  rw [map_sum]
  simp [coeff, Finsupp.single_apply]

/-- The same signed triangular cumulant polynomial is the finite exterior logarithm
of the normalized moment polynomial; its nonconstant part is nilpotent. -/
theorem externalSubsetSourceCumulantPolynomial_eq_finiteLog_moments
    (b : Module.Basis (Fin (2 * E)) (PowerSeries ℂ) V)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    (hβ : 4 ≤ 2 * E → 0 ≤ β) :
    (∑ T, externalSubsetSourceCumulantSeries
      (externalSubsetMomentSeries ε β g labels times) T • b.ExteriorAlgebra T) =
      IsNilpotent.finiteLog (∑ S, externalSubsetMomentSeries ε β g labels times S •
        b.ExteriorAlgebra S) := by
  rw [externalSubsetMomentPolynomial_eq_exp_sourceCumulants b ε β g labels times hβ]
  have hc (T : Finset (Fin (2 * E))) :=
    externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries ε β g labels times T
      (fun h => hβ (h.1.trans (by simpa using Finset.card_le_univ T)))
  simp_rw [hc]
  exact (IsNilpotent.finiteLog_exp (ExteriorAlgebra.isNilpotent_sum_sourceTerms b _
    (externalSubsetConnectedDiagramSeries_empty ε β g labels times)
    (fun T h => (externalSubsetSeries_eq_zero_of_odd ε β g labels times T h).2))).symm

end SecondQuantization.Fermionic
