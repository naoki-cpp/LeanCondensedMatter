import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.SourceMonomials
import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.SourceExponential
import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import Mathlib.GroupTheory.Submonoid.Centralizer

set_option linter.style.header false

/-!
# Signed refinement products of exterior source blocks

Regrouping even exterior monomials along a coarser partition contributes the
Koszul sign of the coarse partition, in addition to the signs of the finer
partitions of its blocks. Odd elementary weights are zero. No ordering of
odd exterior monomials is identified.
-/

namespace Finpartition

open scoped BigOperators

variable {I R V : Type*} [LinearOrder I] [CommRing R] [AddCommGroup V] [Module R V]
  {S : Finset I}

/-- The canonical increasing-source product on the blocks of a partition,
including the sign of their shuffle. -/
noncomputable def exteriorWeight (π : Finpartition S) (c : Finset I → R) : R :=
  (-1 : R) ^ π.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin π.parts) *
    partitionProduct c π

private theorem map_partitionProduct_eq_exteriorWeight
    {A : Type*} [CommMonoid A] (φ : A →* ExteriorAlgebra R V)
    (b : Module.Basis I R V) (π : Finpartition S) (u : Finset I → A) (c : Finset I → R)
    (h : ∀ B ∈ π.parts, φ (u B) = c B • b.ExteriorAlgebra B) :
    φ (partitionProduct u π) = π.exteriorWeight c • b.ExteriorAlgebra S := by
  classical
  let e := Fintype.equivFin π.parts
  have he : partitionProduct u π = (List.ofFn fun i => u (e.symm i).val).prod := by
    rw [partitionProduct, ← Finset.prod_coe_sort, List.prod_ofFn,
      Equiv.prod_comp e.symm (fun B : π.parts => u B.val)]
  rw [he, map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, h _ (e.symm _).property]
  rw [π.exteriorBasis_orderedProd_smul b e c]
  have hp : (∏ B : π.parts, c B.val) = partitionProduct c π :=
    Finset.prod_coe_sort π.parts c
  rw [hp]
  rfl

/-- Signed block weights for a refinement multiply over its coarse blocks,
with the **additional** exterior shuffle sign of the coarse partition.
Nonzero elementary source coefficients must have even degree. -/
theorem exteriorWeight_bind (b : Module.Basis I R V) (σ : Finpartition S)
    (Q : ∀ B ∈ σ.parts, Finpartition B) (c : Finset I → R)
    (hodd : ∀ T, ¬ Even T.card → c T = 0) :
    (σ.bind Q).exteriorWeight c =
      (-1 : R) ^ σ.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin σ.parts) *
        ∏ B ∈ σ.parts.attach, (Q B.val B.property).exteriorWeight c := by
  classical
  let t (B : Finset I) := c B • b.ExteriorAlgebra B
  let M := Submonoid.closure (Set.range t)
  have hc : (Set.range t).Pairwise Commute := by
    rintro _ ⟨U, rfl⟩ _ ⟨T, rfl⟩ _
    exact ExteriorAlgebra.sourceTerm_commute b c hodd U T
  let : IsMulCommutative M := Submonoid.isMulCommutative_closure _ hc
  let : CommMonoid M := { (inferInstance : Monoid ↥M) with mul_comm := mul_comm' }
  let u (B : Finset I) : M := ⟨t B, Submonoid.subset_closure ⟨B, rfl⟩⟩
  let v (B : Finset I) : M :=
    if h : B ∈ σ.parts then partitionProduct u (Q B h) else 1
  let k (B : Finset I) : R := if h : B ∈ σ.parts then (Q B h).exteriorWeight c else 0
  have hv (B : Finset I) (hB : B ∈ σ.parts) :
      M.subtype (v B) = k B • b.ExteriorAlgebra B := by
    simp only [v, k, dite_eq_left hB]
    exact map_partitionProduct_eq_exteriorWeight M.subtype b (Q B hB) u c (fun _ _ => rfl)
  have hsum : partitionProduct u (σ.bind Q) = partitionProduct v σ := by
    calc
      _ = ∏ B ∈ σ.parts.attach, partitionProduct u (Q B.val B.property) :=
        partitionProduct_bind u σ Q
      _ = ∏ B ∈ σ.parts.attach, v B.val :=
        Finset.prod_congr rfl fun B _ => by simp only [v, dite_eq_left B.property]
      _ = _ := Finset.prod_attach σ.parts v
  have hh : (σ.bind Q).exteriorWeight c • b.ExteriorAlgebra S =
      σ.exteriorWeight k • b.ExteriorAlgebra S :=
    (map_partitionProduct_eq_exteriorWeight M.subtype b (σ.bind Q) u c (fun _ _ => rfl)).symm.trans
      ((congrArg M.subtype hsum).trans (map_partitionProduct_eq_exteriorWeight M.subtype b σ v k hv))
  have hh' := congrArg (fun y => b.ExteriorAlgebra.repr y S) hh
  change b.ExteriorAlgebra.repr ((σ.bind Q).exteriorWeight c • b.ExteriorAlgebra S) S =
    b.ExteriorAlgebra.repr (σ.exteriorWeight k • b.ExteriorAlgebra S) S at hh'
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at hh'
  rw [hh', exteriorWeight]
  congr 1
  calc
    partitionProduct k σ = ∏ B ∈ σ.parts.attach, k B.val := (Finset.prod_attach σ.parts k).symm
    _ = _ := Finset.prod_congr rfl fun B _ => by simp only [k, dite_eq_left B.property]

end Finpartition
