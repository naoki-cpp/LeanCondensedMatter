/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.Translation
import LeanCondensedMatter.Math.LinearAlgebra.AffineSpace.Translation
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Point groups of atomic configurations

For an atomic configuration in a real normed affine space, every ambient isometry is affine by the
Mazur–Ulam theorem. Taking its linear isometry part therefore gives a homomorphism from the full
species-preserving symmetry group to the linear-isometry group. Pure translations are exactly the
kernel of this homomorphism, so they form a normal subgroup and the point group is its range.

This formulation keeps nonsymmorphic space-group extensions representable: no splitting or
semidirect-product decomposition is assumed.
-/

namespace LeanCondensedMatter.Crystal

section LatticeStabilizer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

open scoped Pointwise

/-- Ambient linear isometries act on vectors by evaluation. -/
local instance linearIsometryMulAction : MulAction (V ≃ₗᵢ[ℝ] V) V where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The setwise stabilizer of an integral submodule under ambient linear isometries.
For a full Euclidean lattice this is its Bravais group, independent of the atomic motif. -/
def latticePointGroup (L : Submodule ℤ V) : Subgroup (V ≃ₗᵢ[ℝ] V) :=
  MulAction.stabilizer (V ≃ₗᵢ[ℝ] V) (L : Set V)

@[simp]
theorem mem_latticePointGroup {L : Submodule ℤ V} {g : V ≃ₗᵢ[ℝ] V} :
    g ∈ latticePointGroup L ↔ ∀ v : V, g v ∈ L ↔ v ∈ L :=
  MulAction.mem_stabilizer_set

end LatticeStabilizer

namespace latticePointGroup

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Restrict a linear isometry preserving an integral lattice to an integral-linear
automorphism of the lattice itself. No lattice basis is required. -/
def restrict (L : Submodule ℤ V) (g : latticePointGroup L) : L ≃ₗ[ℤ] L := by
  let f := (g : V ≃ₗᵢ[ℝ] V).toLinearEquiv.restrictScalars ℤ
  refine f.ofSubmodules L L ?_
  ext x
  rw [Submodule.mem_map_equiv]
  exact mem_latticePointGroup.mp (g⁻¹ : latticePointGroup L).property x

/-- The canonical integral-linear representation of the intrinsic lattice point group. -/
def representation (L : Submodule ℤ V) : latticePointGroup L →* (L ≃ₗ[ℤ] L) where
  toFun := restrict L
  map_one' := by
    ext v
    rfl
  map_mul' g h := by
    ext v
    rfl

/-- Restriction to a spanning integral submodule is faithful, since real-linear
maps are determined by their values on any real spanning set. -/
theorem representation_injective (L : Submodule ℤ V)
    (hspan : Submodule.span ℝ (L : Set V) = ⊤) :
    Function.Injective (representation L) := by
  intro g h hgh
  have heq : (g : V ≃ₗᵢ[ℝ] V).toLinearEquiv.toLinearMap =
      (h : V ≃ₗᵢ[ℝ] V).toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_on hspan
    intro x hx
    exact congrArg Subtype.val (DFunLike.congr_fun hgh (⟨x, hx⟩ : L))
  apply Subtype.ext
  apply LinearIsometryEquiv.ext
  intro x
  exact LinearMap.congr_fun heq x

/-- The point group of a spanning integral submodule is isomorphic to the
image of its integral representation, without choosing a basis. -/
noncomputable def representationEquivRange (L : Submodule ℤ V)
    (hspan : Submodule.span ℝ (L : Set V) = ⊤) :
    latticePointGroup L ≃* (representation L).range :=
  MonoidHom.ofInjective (representation_injective L hspan)

/-- A discrete integral submodule of a finite-dimensional real normed space
has only finitely many vectors of bounded norm. -/
theorem finite_lattice_vectors_norm_le [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] (R : ℝ) :
    {x : L | ‖x‖ ≤ R}.Finite := by
  have hClosed : IsClosed (L : Set V) := by
    change IsClosed ((L.toAddSubgroup : AddSubgroup V) : Set V)
    infer_instance
  letI : ProperSpace L := ProperSpace.of_isClosed hClosed
  have hCompact : IsCompact (Metric.closedBall (0 : L) R) :=
    isCompact_closedBall (0 : L) R
  have hFinite := hCompact.finite_of_discrete
  simpa only [Metric.closedBall, Set.mem_ofPred_eq, dist_zero_right] using hFinite

/-- The point group of a full discrete lattice is finite. An isometry is
determined by the images of the finitely many basis vectors, each lying in
a finite bounded subset of the lattice. This argument is independent of rank. -/
theorem finite [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    Finite (latticePointGroup L) := by
  classical
  letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  letI : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  letI : Finite (Module.Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  letI (i : Module.Free.ChooseBasisIndex ℤ L) : Finite {x : L // ‖x‖ ≤ ‖b i‖} :=
    Set.finite_coe_iff.mpr (finite_lattice_vectors_norm_le L ‖b i‖)
  let f : latticePointGroup L → (i : Module.Free.ChooseBasisIndex ℤ L) →
      {x : L // ‖x‖ ≤ ‖b i‖} :=
    fun g i => ⟨restrict L g (b i), by
      change ‖(g : V ≃ₗᵢ[ℝ] V) (↑(b i) : V)‖ ≤ ‖(↑(b i) : V)‖
      rw [(g : V ≃ₗᵢ[ℝ] V).norm_map]⟩
  apply Finite.of_injective f
  intro g h hgh
  apply representation_injective L (IsZLattice.span_top (K := ℝ) (L := L))
  apply b.ext'
  intro i
  exact congrArg Subtype.val (congrFun hgh i)

end latticePointGroup

namespace AtomicConfiguration

variable {V E Species : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [MetricSpace E] [NormedAddTorsor V E]

noncomputable section

/-- The linear isometry carried by each species-preserving configuration symmetry. -/
def symmetryLinearPartHom (X : AtomicConfiguration E Species) :
    X.symmetryGroup →* (V ≃ₗᵢ[ℝ] V) where
  toFun g := (g : E ≃ᵢ E).toRealAffineIsometryEquiv.linearIsometryEquiv
  map_one' := by
    have h : (1 : E ≃ᵢ E).toRealAffineIsometryEquiv = (1 : E ≃ᵃⁱ[ℝ] E) :=
      AffineIsometryEquiv.ext fun _ => rfl
    exact congrArg AffineIsometryEquiv.linearIsometryEquiv h
  map_mul' g h := by
    have hcomp : ((g * h : X.symmetryGroup) : E ≃ᵢ E).toRealAffineIsometryEquiv =
        (g : E ≃ᵢ E).toRealAffineIsometryEquiv * (h : E ≃ᵢ E).toRealAffineIsometryEquiv :=
      AffineIsometryEquiv.ext fun _ => rfl
    exact congrArg AffineIsometryEquiv.linearIsometryEquiv hcomp

/-- The point group as the image of the linear-part homomorphism. This definition does not
require a discrete, cocompact symmetry group. -/
def pointGroup (X : AtomicConfiguration E Species) : Subgroup (V ≃ₗᵢ[ℝ] V) :=
  (X.symmetryLinearPartHom (V := V)).range

/-- Pure translation symmetries are exactly the kernel of the symmetry linear-part homomorphism. -/
theorem translationSymmetrySubgroup_eq_ker_symmetryLinearPartHom
    (X : AtomicConfiguration E Species) :
    X.translationSymmetrySubgroup (V := V) = (X.symmetryLinearPartHom (V := V)).ker := by
  apply le_antisymm
  · rintro g ⟨v, rfl⟩
    rw [MonoidHom.mem_ker]
    have hAffine : (IsometryEquiv.constVAdd (v.toAdd : V) : E ≃ᵢ E).toRealAffineIsometryEquiv =
        AffineIsometryEquiv.constVAdd ℝ E (v.toAdd : V) :=
      AffineIsometryEquiv.ext fun _ => rfl
    exact congrArg AffineIsometryEquiv.linearIsometryEquiv hAffine
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    change ((g : E ≃ᵢ E).toRealAffineIsometryEquiv).linearIsometryEquiv = 1 at hg
    have hlinear : ((g : E ≃ᵢ E).toRealAffineIsometryEquiv).toAffineEquiv.linear = 1 :=
      congrArg (fun f : V ≃ₗᵢ[ℝ] V => f.toLinearEquiv) hg
    have hker : ((g : E ≃ᵢ E).toRealAffineIsometryEquiv).toAffineEquiv ∈
        (AffineEquiv.linearHom : (E ≃ᵃ[ℝ] E) →* (V ≃ₗ[ℝ] V)).ker :=
      MonoidHom.mem_ker.mpr hlinear
    rw [← AffineEquiv.constVAddHom_range_eq_ker_linearHom] at hker
    obtain ⟨w, hw⟩ := hker
    have he : (IsometryEquiv.constVAdd w.toAdd : E ≃ᵢ E) = g :=
      IsometryEquiv.ext fun x => DFunLike.congr_fun hw x
    have hv : w.toAdd ∈ X.translationSubgroup := mem_translationSubgroup.mpr (he ▸ g.property)
    exact ⟨Multiplicative.ofAdd ⟨w.toAdd, hv⟩, Subtype.ext he⟩

/-- The pure-translation subgroup is normal in the full species-preserving symmetry group. -/
instance translationSymmetrySubgroup_normal (X : AtomicConfiguration E Species) :
    (X.translationSymmetrySubgroup (V := V)).Normal := by
  rw [X.translationSymmetrySubgroup_eq_ker_symmetryLinearPartHom (V := V)]
  infer_instance

/-- The quotient of the full symmetry group by pure translations is canonically isomorphic to the
point group. No splitting of this extension is assumed. -/
def quotientTranslationEquivPointGroup (X : AtomicConfiguration E Species) :
    X.symmetryGroup ⧸ X.translationSymmetrySubgroup (V := V) ≃* X.pointGroup (V := V) :=
  (QuotientGroup.quotientMulEquivOfEq
    (X.translationSymmetrySubgroup_eq_ker_symmetryLinearPartHom (V := V))).trans
      (QuotientGroup.quotientKerEquivRange (X.symmetryLinearPartHom (V := V)))

end

end AtomicConfiguration

end LeanCondensedMatter.Crystal
