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
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Gram matrices and lattice point-group automorphisms

Lattice point-group elements are characterized by Gram-preserving integral automorphisms.
The constructions extend integral lattice maps to the ambient real space and relate basis changes
to Gram congruence.
-/

namespace LeanCondensedMatter.Crystal

namespace latticePointGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable section

/-- Changing a finite family of vectors by real matrix coefficients transforms its
Gram matrix by congruence. This helper stays private to the lattice-metric proof. -/
private theorem gram_matrix_congruence
    {ι : Type*} [Fintype ι]
    (v : ι → V) (A : Matrix ι ι ℝ) :
    Matrix.gram ℝ (fun j => ∑ i, A i j • v i) =
      A.transpose * Matrix.gram ℝ v * A := by
  ext i j
  rw [Matrix.mul_assoc]
  simpa [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct] using
    (Matrix.star_dotProduct_gram_mulVec v (fun k => A k i) (fun k => A k j)).symm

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
  change inner ℝ ((g : V ≃ₗᵢ[ℝ] V) ((b i : L) : V))
    ((g : V ≃ₗᵢ[ℝ] V) ((b j : L) : V)) =
      inner ℝ ((b i : L) : V) ((b j : L) : V)
  exact LinearIsometryEquiv.inner_map_map (g : V ≃ₗᵢ[ℝ] V) _ _

/-- The integral-coordinate action of a lattice isometry preserves its basis Gram
matrix. No ambient spanning, discreteness or finite-dimensionality hypothesis is needed. -/
theorem gram_congruence
    {ι : Type*} [Fintype ι]
    (L : Submodule ℤ V)
    (g : latticePointGroup L) (b : Module.Basis ι ℤ L) :
    let A : Matrix ι ι ℤ :=
      Matrix.of fun i j => (b.repr (latticePointGroup.restrict L g (b j))) i
    let G : Matrix ι ι ℝ := Matrix.gram ℝ (fun i => ((b i : L) : V))
    (A.map (Int.cast : ℤ → ℝ)).transpose * G * (A.map (Int.cast : ℤ → ℝ)) = G := by
  classical
  let A : Matrix ι ι ℤ :=
    Matrix.of fun i j => (b.repr (restrict L g (b j))) i
  let Ar : Matrix ι ι ℝ := A.map (Int.cast : ℤ → ℝ)
  let v : ι → V := fun i => ((b i : L) : V)
  have hcomb (j : ι) :
      ∑ i, Ar i j • v i = ((restrict L g (b j) : L) : V) := by
    have h := congrArg (fun x : L => (x : V)) (b.sum_repr (restrict L g (b j)))
    simpa only [Ar, A, v, Matrix.map_apply, Matrix.of_apply, Submodule.coe_sum,
      Submodule.coe_smul, Int.cast_smul_eq_zsmul] using h
  change Ar.transpose * Matrix.gram ℝ v * Ar = Matrix.gram ℝ v
  calc
    _ = Matrix.gram ℝ (fun j => ∑ i, Ar i j • v i) :=
      (gram_matrix_congruence v Ar).symm
    _ = Matrix.gram ℝ (fun j => ((restrict L g (b j) : L) : V)) := by
      congr 1
      funext j
      exact hcomb j
    _ = _ := gram_restrict L b g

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
  refine ⟨f.isometryOfInner hInner, mem_latticePointGroup.mpr ?_⟩
  intro x
  simpa only [LinearEquiv.coe_isometryOfInner] using hL x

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
  calc
    _ = extendIntegralLinearEquiv L b e (b.ofZLatticeBasis ℝ L i) :=
      congrArg (extendIntegralLinearEquiv L b e) (b.ofZLatticeBasis_apply ℝ L i).symm
    _ = _ := by
      unfold extendIntegralLinearEquiv
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.ofZLatticeBasis_apply,
        Module.Basis.map_apply]

/-- An integral-linear lattice automorphism extends to an ambient real-linear
automorphism that preserves lattice membership in both directions. -/
theorem extendIntegralLinearEquiv_mem_iff [FiniteDimensional ℝ V]
    {ι : Type*}
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (e : L ≃ₗ[ℤ] L) (x : V) :
    extendIntegralLinearEquiv L b e x ∈ L ↔ x ∈ L := by
  let rb : Module.Basis ι ℝ V := b.ofZLatticeBasis ℝ L
  let rb' : Module.Basis ι ℝ V := (b.map e).ofZLatticeBasis ℝ L
  let f : V ≃ₗ[ℤ] V := (extendIntegralLinearEquiv L b e).restrictScalars ℤ
  have hFun : (fun i : ι => (f : V →ₗ[ℤ] V) (rb i)) = (rb' : ι → V) := by
    funext i
    change extendIntegralLinearEquiv L b e (rb i) = rb' i
    simpa only [rb, rb', Module.Basis.ofZLatticeBasis_apply, Module.Basis.map_apply] using
      extendIntegralLinearEquiv_apply_basis L b e i
  have hmap : L.map (f : V →ₗ[ℤ] V) = L := by
    calc
      _ = (Submodule.span ℤ (Set.range rb)).map (f : V →ₗ[ℤ] V) :=
        congrArg (fun p : Submodule ℤ V => p.map (f : V →ₗ[ℤ] V))
          (b.ofZLatticeBasis_span ℝ).symm
      _ = Submodule.span ℤ (Set.range rb') := by
        rw [Submodule.map_span, ← Set.range_comp', hFun]
      _ = L := (b.map e).ofZLatticeBasis_span ℝ
  change f x ∈ L ↔ x ∈ L
  calc
    _ ↔ f x ∈ L.map (f : V →ₗ[ℤ] V) := by rw [hmap]
    _ ↔ _ := by rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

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

/-- An invertible integer matrix preserving the metric of a full lattice basis
induces an intrinsic lattice isometry. The matrix is interpreted using Mathlib's
general linear group, not a separate crystallographic matrix group. -/
noncomputable def ofGLGramPreserving [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (A : Matrix.GeneralLinearGroup ι ℤ)
    (hGram :
      let G := Matrix.gram ℝ (fun i => ((b i : L) : V))
      ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)).transpose * G *
        ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) = G) :
    latticePointGroup L := by
  classical
  let e : L ≃ₗ[ℤ] L := (Matrix.GeneralLinearGroup.toLin' b A).toLinearEquiv
  let Ar : Matrix ι ι ℝ := (A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)
  let v : ι → V := fun i => ((b i : L) : V)
  have hBasis (j : ι) :
      e (b j) = ∑ i, (A : Matrix ι ι ℤ) i j • b i := by
    change (Matrix.GeneralLinearGroup.toLin' b A).toLinearEquiv (b j) = _
    rw [Matrix.GeneralLinearGroup.toLin'_apply]
    simp only [Module.Basis.repr_self, Finsupp.single_eq_pi_single,
      Matrix.mulVec_single_one, Matrix.col_apply, Fintype.linearCombination_apply]
  have hImage (j : ι) :
      ((e (b j) : L) : V) = ∑ i, Ar i j • v i := by
    have h := congrArg (fun x : L => (x : V)) (hBasis j)
    simpa only [v, Ar, Matrix.map_apply, Submodule.coe_sum,
      Submodule.coe_smul, Int.cast_smul_eq_zsmul] using h
  apply ofIntegralLinearEquivGramPreserving L b e
  calc
    Matrix.gram ℝ (fun i => ((e (b i) : L) : V)) =
        Matrix.gram ℝ (fun j => ∑ i, Ar i j • v i) := by
      congr 1
      funext j
      exact hImage j
    _ = Ar.transpose * Matrix.gram ℝ v * Ar :=
      gram_matrix_congruence v Ar
    _ = Matrix.gram ℝ (fun i => ((b i : L) : V)) := by
      exact hGram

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
    restrict L (ofIntegralLinearEquivGramPreserving L b e hGram) = e := by
  have hLin :
      (restrict L (ofIntegralLinearEquivGramPreserving L b e hGram)).toLinearMap =
        e.toLinearMap := by
    apply b.ext
    intro i
    apply Subtype.ext
    change extendIntegralLinearEquiv L b e ((b i : L) : V) = ((e (b i) : L) : V)
    exact extendIntegralLinearEquiv_apply_basis L b e i
  exact LinearEquiv.ext (fun x => LinearMap.congr_fun hLin x)

/-- Lifting a Gram-preserving unimodular integer matrix to an intrinsic lattice
isometry and restricting to the lattice recovers Mathlib's original integral
linear automorphism represented by that matrix. -/
@[simp]
theorem restrict_ofGLGramPreserving [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (A : Matrix.GeneralLinearGroup ι ℤ)
    (hGram :
      let G := Matrix.gram ℝ (fun i => ((b i : L) : V))
      ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)).transpose * G *
        ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) = G) :
    restrict L (ofGLGramPreserving L b A hGram) =
      (Matrix.GeneralLinearGroup.toLin' b A).toLinearEquiv := by
  unfold ofGLGramPreserving
  apply restrict_ofIntegralLinearEquivGramPreserving

/-- In the chosen integral basis, the intrinsic lattice isometry obtained from
a Gram-preserving integer matrix has *exactly* that matrix as its coordinate
representation. This connects concrete planar symmetry matrices to geometry. -/
theorem ofGLGramPreserving_basis_coordinates [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (A : Matrix.GeneralLinearGroup ι ℤ)
    (hGram :
      let G := Matrix.gram ℝ (fun i => ((b i : L) : V))
      ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)).transpose * G *
        ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) = G)
    (i j : ι) :
    (b.repr (restrict L (ofGLGramPreserving L b A hGram) (b j))) i =
      (A : Matrix ι ι ℤ) i j := by
  rw [restrict_ofGLGramPreserving]
  rw [Matrix.GeneralLinearGroup.toLin'_apply]
  simp only [Module.Basis.repr_self, Finsupp.single_eq_pi_single,
    Matrix.mulVec_single_one, Matrix.col_apply, Fintype.linearCombination_apply]
  rw [Module.Basis.repr_sum_self]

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

/-- A unimodular integer matrix is realized as the integral-coordinate action
of an intrinsic lattice isometry if and only if it stabilizes the basis Gram
matrix. This gives the rank-independent classification criterion used to
identify symmetries of concrete Bravais metrics. -/
theorem exists_basis_coordinates_iff_gram_congruence [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (A : Matrix.GeneralLinearGroup ι ℤ) :
    (∃ g : latticePointGroup L, ∀ i j : ι,
      (b.repr (restrict L g (b j))) i = (A : Matrix ι ι ℤ) i j) ↔
      (let G := Matrix.gram ℝ (fun i => ((b i : L) : V))
       ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)).transpose * G *
         ((A : Matrix ι ι ℤ).map (Int.cast : ℤ → ℝ)) = G) := by
  constructor
  · rintro ⟨g, hg⟩
    let M : Matrix ι ι ℤ :=
      Matrix.of fun i j => (b.repr (restrict L g (b j))) i
    have hM : M = (A : Matrix ι ι ℤ) := by
      ext i j
      exact hg i j
    have hInv := gram_congruence L g b
    change (M.map (Int.cast : ℤ → ℝ)).transpose *
      Matrix.gram ℝ (fun i => ((b i : L) : V)) *
        (M.map (Int.cast : ℤ → ℝ)) =
      Matrix.gram ℝ (fun i => ((b i : L) : V)) at hInv
    rw [hM] at hInv
    exact hInv
  · intro hGram
    exact ⟨ofGLGramPreserving L b A hGram,
      ofGLGramPreserving_basis_coordinates L b A hGram⟩

/-- A Gram-metric stabilizer condition is invariant under an invertible
change of coordinates. In a lattice basis change the matrices `P` and `Q`
have integral entries and satisfy `Q = P⁻¹`; the statement only uses their
real inverse relations. The symmetry matrix changes by conjugation, while
the Gram matrix changes by congruence. -/
theorem gram_congruence_change_basis_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G A P Q : Matrix ι ι ℝ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (A.transpose * G * A = G) ↔
      (Q * A * P).transpose * (P.transpose * G * P) *
        (Q * A * P) = P.transpose * G * P := by
  have forward (G A P Q : Matrix ι ι ℝ)
      (hPQ : P * Q = 1) (h : A.transpose * G * A = G) :
      (Q * A * P).transpose * (P.transpose * G * P) *
        (Q * A * P) = P.transpose * G * P := by
    calc
      (Q * A * P).transpose * (P.transpose * G * P) *
          (Q * A * P) =
        P.transpose * A.transpose * (P * Q).transpose *
          G * (P * Q) * A * P := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P.transpose * (A.transpose * G * A) * P := by
        rw [hPQ]
        simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = P.transpose * G * P := by rw [h]
  constructor
  · exact forward G A P Q hPQ
  · intro h
    have hBack := forward (P.transpose * G * P) (Q * A * P) Q P hQP h
    have hA : P * (Q * A * P) * Q = A := by
      calc
        P * (Q * A * P) * Q = (P * Q) * A * (P * Q) := by
          simp only [Matrix.mul_assoc]
        _ = A := by rw [hPQ]; simp
    have hG :
        Q.transpose * (P.transpose * G * P) * Q = G := by
      calc
        Q.transpose * (P.transpose * G * P) * Q =
            (P * Q).transpose * G * (P * Q) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = G := by rw [hPQ]; simp
    rw [hA, hG] at hBack
    exact hBack

end

end latticePointGroup

end LeanCondensedMatter.Crystal
