/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.PointGroup
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Gram matrices and lattice point-group automorphisms

Lattice point-group elements are characterized by Gram-preserving integral automorphisms.
For a full Euclidean lattice with primitive basis and metric tensor `G`, the
arithmetic holohedry is the subgroup of `GL(n, ℤ)` satisfying `Aᵀ G A = G`.
See the IUCr Subcommittee report on nomenclature of n-dimensional crystallography,
Part II, Acta Cryst. A58 (2002), Definitions 5, 7 and 10,
[DOI:10.1107/S010876730201379X](https://doi.org/10.1107/S010876730201379X).
Use the intrinsic isometry subgroup, its integral representation and Mathlib's
basis-dependent matrix API rather than a separate group of coordinate matrices.
-/

namespace LeanCondensedMatter.Crystal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem finite_basis_span [FiniteDimensional ℝ V] {ι : Type*}
    {L : Submodule ℤ V} [DiscreteTopology L] (b : Module.Basis ι ℤ L) :
    Module.Finite ℤ (Submodule.span ℤ (Set.range (L.subtype ∘ b))) := by
  have hspan : Submodule.span ℤ (Set.range (L.subtype ∘ b)) = L := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  rw [hspan]
  infer_instance

/-- The metric tensor of a lattice basis is positive definite. Discreteness suffices:
the lattice may lie in a proper subspace and no atomic motif is required. -/
theorem gram_posDef_of_latticeBasis [FiniteDimensional ℝ V] {ι : Type*}
    {L : Submodule ℤ V} [DiscreteTopology L] (b : Module.Basis ι ℤ L) :
    (Matrix.gram ℝ (fun i => (b i : V))).PosDef := by
  letI := Module.Finite.finite_basis b
  letI := Fintype.ofFinite ι
  have hspan : Submodule.span ℤ (Set.range (L.subtype ∘ b)) = L := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  letI := finite_basis_span b
  change (Matrix.gram ℝ (L.subtype ∘ b)).PosDef
  rw [Matrix.posDef_gram_iff_linearIndependent, linearIndependent_iff_card_eq_finrank_span,
    Real.finrank_eq_int_finrank_of_discrete (by rw [hspan]; infer_instance),
    Set.finrank, hspan, Module.finrank_eq_card_basis b]

namespace latticePointGroup

noncomputable section

/-- The Gram matrix of the images of basis vectors transforms by congruence.
The integral map need not be invertible or preserve the metric. -/
theorem gram_integral_image
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ V) (b : Module.Basis ι ℤ L) (f : L →ₗ[ℤ] L) :
    let A := (LinearMap.toMatrix b b f).map (Int.cast : ℤ → ℝ)
    Matrix.gram ℝ (fun i => (f (b i) : V)) =
      A.transpose * Matrix.gram ℝ (fun i => (b i : V)) * A := by
  intro A
  let v : ι → V := fun i => b i
  have hcol (j : ι) : ∑ i, A i j • v i = (f (b j) : V) := by
    simpa only [A, v, Matrix.map_apply, LinearMap.toMatrix_apply, Submodule.coe_sum,
      Submodule.coe_smul, Int.cast_smul_eq_zsmul] using
      congrArg (fun x : L => (x : V)) (b.sum_repr (f (b j)))
  ext i j
  rw [Matrix.gram_apply, ← hcol i, ← hcol j, Matrix.mul_assoc]
  simpa [v, Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct] using
    (Matrix.star_dotProduct_gram_mulVec v (fun k => A k i) (fun k => A k j)).symm

/-- Integral bases of the same lattice have unimodularly congruent Gram
matrices. No discreteness, ambient spanning or reduction is required. -/
theorem exists_gram_congruence_of_bases
    {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Submodule ℤ V}
    (b d : Module.Basis ι ℤ L) :
    ∃ P : Matrix.GeneralLinearGroup ι ℤ,
      let A := P.val.map (Int.cast : ℤ → ℝ)
      A.transpose * Matrix.gram ℝ (fun i => (b i : V)) * A = Matrix.gram ℝ (fun i => (d i : V)) := by
  let f := b.equiv d (Equiv.refl _)
  have hf (i) : f (b i) = d i := b.equiv_apply i d (Equiv.refl _)
  have hu : IsUnit (LinearMap.toMatrix b b f.toLinearMap) :=
    (LinearMap.isUnit_toMatrix_iff b).mpr ((Module.End.isUnit_iff _).mpr f.bijective)
  refine ⟨hu.unit, ?_⟩
  rw [show hu.unit.val = LinearMap.toMatrix b b f.toLinearMap from hu.unit_spec]
  simpa only [LinearEquiv.coe_coe, hf] using (gram_integral_image L b f.toLinearMap).symm

/-- Restricting an intrinsic lattice isometry preserves the Gram matrix of any
integral lattice basis. This statement needs neither periodicity nor a choice
of coordinate representation for the isometry. -/
theorem gram_restrict
    {ι : Type*}
    (L : Submodule ℤ V) (b : Module.Basis ι ℤ L)
    (g : latticePointGroup L) :
    Matrix.gram ℝ (fun i => (((restrict L g) (b i) : L) : V)) =
      Matrix.gram ℝ (fun i => ((b i : L) : V)) := by
  ext i j
  exact LinearIsometryEquiv.inner_map_map (g : V ≃ₗᵢ[ℝ] V) _ _

/-- The integral-coordinate action of a lattice isometry preserves its basis Gram
matrix. No ambient spanning, discreteness or finite-dimensionality hypothesis is needed. -/
theorem gram_congruence
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ V)
    (g : latticePointGroup L) (b : Module.Basis ι ℤ L) :
    let A : Matrix ι ι ℤ :=
      LinearMap.toMatrix b b (latticePointGroup.restrict L g).toLinearMap
    let G : Matrix ι ι ℝ := Matrix.gram ℝ (fun i => ((b i : L) : V))
    (A.map (Int.cast : ℤ → ℝ)).transpose * G * (A.map (Int.cast : ℤ → ℝ)) = G :=
  (gram_integral_image L b (restrict L g).toLinearMap).symm.trans (gram_restrict L b g)

/-- A real-linear automorphism that preserves a full basis Gram matrix is
an isometry. If it also preserves lattice membership, it belongs to the
intrinsic lattice point group. This separates the metric and arithmetic
parts of constructing Bravais-lattice symmetries. Equality of the two bilinear
forms on the basis suffices, without a finite-index hypothesis. -/
def ofBasisGramPreservingLinearEquiv
    {ι : Type*}
    (L : Submodule ℤ V) (b : Module.Basis ι ℝ V)
    (f : V ≃ₗ[ℝ] V)
    (hL : ∀ x : V, f x ∈ L ↔ x ∈ L)
    (hGram : Matrix.gram ℝ (fun i => f (b i)) =
      Matrix.gram ℝ (fun i => b i)) :
    latticePointGroup L := by
  have hForm : (innerₗ V).compl₁₂ f.toLinearMap f.toLinearMap = innerₗ V := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change inner ℝ (f (b i)) (f (b j)) = inner ℝ (b i) (b j)
    exact congrArg (fun G : Matrix ι ι ℝ => G i j) hGram
  have hInner (x y : V) :
      inner ℝ (f x) (f y) = inner ℝ x y :=
    congrArg (fun B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ => B x y) hForm
  exact ⟨f.isometryOfInner hInner, mem_latticePointGroup.mpr hL⟩

/-- Extend an integral-linear automorphism of a full lattice to an ambient
real-linear automorphism by using the real bases induced by its source and image
integer bases. No independent lattice or matrix representation is needed. -/
noncomputable def extendIntegralLinearEquiv [FiniteDimensional ℝ V]
    {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (e : L ≃ₗ[ℤ] L) : V ≃ₗ[ℝ] V :=
  (b.ofZLatticeBasis ℝ L).equiv ((b.map e).ofZLatticeBasis ℝ L) (Equiv.refl ι)

/-- The ambient extension agrees with the integral-linear automorphism on
every integer basis vector. -/
@[simp]
theorem extendIntegralLinearEquiv_apply_basis [FiniteDimensional ℝ V]
    {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (e : L ≃ₗ[ℤ] L) (i : ι) :
    extendIntegralLinearEquiv L b e ((b i : L) : V) = ((e (b i) : L) : V) := by
  simpa only [extendIntegralLinearEquiv, Module.Basis.ofZLatticeBasis_apply,
    Module.Basis.map_apply, Equiv.refl_apply] using
    (b.ofZLatticeBasis ℝ L).equiv_apply i ((b.map e).ofZLatticeBasis ℝ L) (Equiv.refl ι)

/-- An integral-linear lattice automorphism extends to an ambient real-linear
automorphism that preserves lattice membership in both directions. -/
theorem extendIntegralLinearEquiv_mem_iff [FiniteDimensional ℝ V]
    {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (e : L ≃ₗ[ℤ] L) (x : V) :
    extendIntegralLinearEquiv L b e x ∈ L ↔ x ∈ L := by
  let f := (extendIntegralLinearEquiv L b e).restrictScalars ℤ
  have hmap : L.map (f : V →ₗ[ℤ] V) = L := by
    simpa only [f, extendIntegralLinearEquiv, Module.Basis.map_equiv, Equiv.refl_symm,
      Module.Basis.reindex_refl, Module.Basis.ofZLatticeBasis_span] using
      ZSpan.map (b.ofZLatticeBasis ℝ L) (extendIntegralLinearEquiv L b e)
  have h := Submodule.mem_map_equiv L (e := f) (x := f x)
  rwa [hmap, LinearEquiv.symm_apply_apply] at h

/-- Every integral-linear automorphism of a full lattice preserving the
Gram matrix of its integral basis determines an intrinsic lattice-point-group
isometry. This is the converse to the intrinsic Gram congruence at the
coordinate-free lattice-automorphism level. -/
noncomputable def ofIntegralLinearEquivGramPreserving [FiniteDimensional ℝ V]
    {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (e : L ≃ₗ[ℤ] L)
    (hGram :
      Matrix.gram ℝ (fun i => ((e (b i) : L) : V)) =
        Matrix.gram ℝ (fun i => ((b i : L) : V))) :
    latticePointGroup L :=
  ofBasisGramPreservingLinearEquiv L (b.ofZLatticeBasis ℝ L)
    (extendIntegralLinearEquiv L b e)
    (extendIntegralLinearEquiv_mem_iff L b e)
    (by
      simpa only [Module.Basis.ofZLatticeBasis_apply,
        extendIntegralLinearEquiv_apply_basis] using hGram)

/-- The intrinsic lattice isometry constructed from an integral-linear
automorphism restricts back to that automorphism. This makes the metric
extension compatible with the original integral action. -/
@[simp]
theorem restrict_ofIntegralLinearEquivGramPreserving [FiniteDimensional ℝ V]
    {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (e : L ≃ₗ[ℤ] L)
    (hGram :
      Matrix.gram ℝ (fun i => ((e (b i) : L) : V)) =
        Matrix.gram ℝ (fun i => ((b i : L) : V))) :
    restrict L (ofIntegralLinearEquivGramPreserving L b e hGram) = e :=
  b.ext' fun i => Subtype.ext (extendIntegralLinearEquiv_apply_basis L b e i)

/-- Extending the restriction of an intrinsic lattice isometry back to the
ambient real vector space recovers the original isometry. Together with
`restrict_ofIntegralLinearEquivGramPreserving`, this completes the
coordinate-free round trip between lattice symmetries and Gram-preserving
integral lattice automorphisms. -/
@[simp]
theorem ofIntegralLinearEquivGramPreserving_restrict [FiniteDimensional ℝ V]
    {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (g : latticePointGroup L) :
    ofIntegralLinearEquivGramPreserving L b (restrict L g)
      (gram_restrict L b g) = g := by
  apply representation_injective L (IsZLattice.span_top (K := ℝ) (L := L))
  exact restrict_ofIntegralLinearEquivGramPreserving L b (restrict L g) (gram_restrict L b g)

/-- For a full lattice, the image of the integral representation consists
exactly of the integral automorphisms preserving the basis Gram matrix.
Together with `representationEquivRange`, this realizes the Bravais group
without defining a second group or choosing coordinates for its multiplication. -/
theorem mem_representation_range_iff_gram [FiniteDimensional ℝ V]
    {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (e : L ≃ₗ[ℤ] L) :
    e ∈ (representation L).range ↔
      Matrix.gram ℝ (fun i => ((e (b i) : L) : V)) =
        Matrix.gram ℝ (fun i => ((b i : L) : V)) := by
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    exact gram_restrict L b g
  · intro hGram
    exact ⟨ofIntegralLinearEquivGramPreserving L b e hGram,
      restrict_ofIntegralLinearEquivGramPreserving L b e hGram⟩

/-- In a primitive integral basis, the arithmetic holohedry of a full lattice
consists of the invertible integer matrices preserving its metric tensor.
Use Mathlib's general linear group equivalence to test membership in the
existing integral representation range, without a separate lifting API. -/
theorem mem_representation_range_toLin_iff_gram_congruence [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (A : Matrix.GeneralLinearGroup ι ℤ) :
    (Matrix.GeneralLinearGroup.toLin' b A).toLinearEquiv ∈ (representation L).range ↔
      (let G := Matrix.gram ℝ (fun i => ((b i : L) : V))
       ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)).transpose * G *
         ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) = G) := by
  rw [mem_representation_range_iff_gram L b]
  change Matrix.gram ℝ (fun i => (Matrix.toLin b b (A : Matrix ι ι ℤ) (b i) : V)) = _ ↔ _
  rw [gram_integral_image, LinearMap.toMatrix_toLin]

end

end latticePointGroup

end LeanCondensedMatter.Crystal
