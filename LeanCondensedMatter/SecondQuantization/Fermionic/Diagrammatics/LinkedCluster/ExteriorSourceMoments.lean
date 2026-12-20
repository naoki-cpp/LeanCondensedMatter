import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.SourceMonomials
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.SourceCumulants

set_option linter.style.header false

/-!
# Exterior partition coefficients of fermionic source moments

Increasing exterior monomials encode the same regrouping sign as the connected
Dyson partition sum. This module identifies a physical source moment with the
coefficient of a sum of ordered exterior products of connected blocks. It does
not yet identify the exterior partition sum with an exponential.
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

end SecondQuantization.Fermionic
