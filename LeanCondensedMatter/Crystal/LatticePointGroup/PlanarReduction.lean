/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.PointGroup
import LeanCondensedMatter.Crystal.LatticePointGroup.Gram
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PlanarGram
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Lagrange–Gauss reduction and planar Bravais metric types

We minimize the first basis vector, then the length of the second under integral shears.
The two unit shears give the Euclidean Gram inequalities of Lagrange–Gauss reduction
([Galbraith, §17.1, Definition 17.1.1, (17.1), Lemma 17.1.4](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch17.pdf#page=2)).
Both signs of the cross term are allowed. This does not select the non-acute reduced
cell of [Bright, Cooper and Kurlin, Definition 2.1](https://doi.org/10.1107/S2053273322010075).
-/

namespace LeanCondensedMatter.Crystal

/-- The five metric strata of planar Bravais lattices. These identify symmetry
types, not individual isometry classes or symmetries of a labeled motif. -/
inductive PlanarBravaisType where
  | oblique
  | primitiveRectangular
  | centeredRectangular
  | square
  | hexagonal

/-- Read the upper triangle of a Gauss-reduced Gram matrix. In the ordered conorms
`|b|, a - |b|, c - |b|`, either adjacent equality gives a centered rectangle away
from the square and hexagonal endpoints. See Bright, Cooper and Kurlin,
[Example 3.3 and Fig. 8](https://doi.org/10.1107/S2053273322010075). -/
def PlanarBravaisType.Matches (k : PlanarBravaisType) (G : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  let a := G 0 0
  let t := 2 * |G 0 1|
  let c := G 1 1
  match k with
  | .oblique => a < c ∧ 0 < t ∧ t < a
  | .primitiveRectangular => a < c ∧ t = 0
  | .centeredRectangular => (a = c ∧ 0 < t ∧ t < a) ∨ (a < c ∧ t = a)
  | .square => a = c ∧ t = 0
  | .hexagonal => a = c ∧ t = a

/-- The wall intersections belong to exactly one type, also when the primitive
vectors have equal length or when the cross term is negative. -/
theorem PlanarBravaisType.existsUnique_of_reduced {G : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : 0 < G 0 0) (hac : G 0 0 ≤ G 1 1) (ht : 2 * |G 0 1| ≤ G 0 0) :
    ∃! k : PlanarBravaisType, k.Matches G := by
  have h₀ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (G 0 1))
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases hac.eq_or_lt with h | h
    · rcases h₀.eq_or_lt with hz | hp
      · exact ⟨.square, h, hz.symm⟩
      rcases ht.eq_or_lt with he | hi
      · exact ⟨.hexagonal, h, he⟩
      · exact ⟨.centeredRectangular, Or.inl ⟨h, hp, hi⟩⟩
    · rcases h₀.eq_or_lt with hz | hp
      · exact ⟨.primitiveRectangular, h, hz.symm⟩
      rcases ht.eq_or_lt with he | hi
      · exact ⟨.centeredRectangular, Or.inr ⟨h, he⟩⟩
      · exact ⟨.oblique, h, hp, hi⟩
  · intro k l
    cases k <;> cases l <;> simp only [Matches] <;> grind

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A planar lattice has the indicated metric type in some reduced primitive
basis. The witness is not part of the lattice data. -/
def HasPlanarBravaisType (L : Submodule ℤ V) (k : PlanarBravaisType) : Prop :=
  ∃ d : Module.Basis (Fin 2) ℤ L,
    let G := Matrix.gram ℝ (fun i => (d i : V))
    G 0 0 ≤ G 1 1 ∧ 2 * |G 0 1| ≤ G 0 0 ∧ k.Matches G

namespace latticePointGroup

private theorem exists_shortest_image [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] {α : Type*} (a : α) (f : α → L) :
    ∃ b, ∀ c, ‖f b‖ ≤ ‖f c‖ := by
  let S := {v : L | v ∈ Set.range f ∧ ‖v‖ ≤ ‖f a‖}
  have hS : S.Finite := (finite_lattice_vectors_norm_le L ‖f a‖).subset fun _ hv => hv.2
  obtain ⟨_, ⟨⟨b, rfl⟩, hb⟩, h⟩ :=
    Set.exists_min_image S (fun v => ‖v‖) hS ⟨f a, ⟨a, rfl⟩, le_rfl⟩
  refine ⟨b, fun c => ?_⟩
  exact (le_total ‖f c‖ ‖f a‖).elim (fun hc => h _ ⟨⟨c, rfl⟩, hc⟩) hb.trans

/-- Minimize the first vector over integral bases. Swapping the vectors shows that
the first is no longer than the second. -/
theorem exists_basis_shortest_first_vector [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L]
    (b : Module.Basis (Fin 2) ℤ L) :
    ∃ c : Module.Basis (Fin 2) ℤ L,
      (∀ d : Module.Basis (Fin 2) ℤ L, ‖c 0‖ ≤ ‖d 0‖) ∧
        ‖c 0‖ ≤ ‖c 1‖ := by
  obtain ⟨c, h⟩ := exists_shortest_image b fun d => d 0
  refine ⟨c, h, ?_⟩
  simpa [Module.Basis.reindex_apply] using h (c.reindex (Equiv.swap (0 : Fin 2) 1))

/-- Every discrete rank-two lattice admits a Lagrange–Gauss reduced basis.
The Gram conditions include both length ordering and size reduction. -/
theorem exists_gauss_reduced_basis [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L]
    (b : Module.Basis (Fin 2) ℤ L) :
    ∃ d : Module.Basis (Fin 2) ℤ L,
      let G := Matrix.gram ℝ (fun i => ((d i : L) : V))
      G 0 0 ≤ G 1 1 ∧ 2 * |G 0 1| ≤ G 0 0 := by
  obtain ⟨c, hc, _⟩ := exists_basis_shortest_first_vector L b
  obtain ⟨n, hn⟩ := exists_shortest_image (0 : ℤ) fun m => c 1 + m • c 0
  let d := c.map (LinearEquiv.transvection (f := c.coord 1) (v := n • c 0)
    (by simp [Module.Basis.coord_apply]))
  have hd₀ : d 0 = c 0 := by
    simp [d, Module.Basis.map_apply, LinearMap.transvection.apply, Module.Basis.coord_apply]
  have hd₁ : d 1 = c 1 + n • c 0 := by
    simp [d, Module.Basis.map_apply, LinearMap.transvection.apply, Module.Basis.coord_apply]
  have hshort (m : ℤ) : ‖d 1‖ ≤ ‖d 1 + m • d 0‖ := by
    rw [hd₁, hd₀, add_assoc, ← add_smul]
    exact hn _
  refine ⟨d, ?_⟩
  simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq]
  constructor
  · apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [Module.Basis.reindex_apply, hd₀] using hc (d.reindex (Equiv.swap (0 : Fin 2) 1))
  · have hp : ‖(d 1 : V)‖ ^ 2 ≤ ‖(d 1 : V) + d 0‖ ^ 2 := by
      change ‖d 1‖ ^ 2 ≤ ‖d 1 + d 0‖ ^ 2
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hshort 1) 2
    have hm : ‖(d 1 : V)‖ ^ 2 ≤ ‖(d 1 : V) - d 0‖ ^ 2 := by
      change ‖d 1‖ ^ 2 ≤ ‖d 1 - d 0‖ ^ 2
      simpa [sub_eq_add_neg] using pow_le_pow_left₀ (norm_nonneg _) (hshort (-1)) 2
    rw [norm_add_sq_real, real_inner_comm, add_assoc, le_add_iff_nonneg_right] at hp
    rw [norm_sub_sq_real, real_inner_comm, sub_add_eq_add_sub, le_sub_iff_add_le,
      add_le_add_iff_left] at hm
    rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul, abs_le]
    exact ⟨neg_le_iff_add_nonneg.mpr hp, hm⟩

/-- All Gauss-reduced primitive bases of a discrete rank-two lattice give one
and the same Bravais metric type. No choice of a privileged basis, ambient
spanning condition or motif is needed. -/
theorem existsUnique_planarBravaisType [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] (b : Module.Basis (Fin 2) ℤ L) :
    ∃! k, HasPlanarBravaisType L k := by
  let G (d : Module.Basis (Fin 2) ℤ L) := Matrix.gram ℝ (fun i => (d i : V))
  have hpos (d : Module.Basis (Fin 2) ℤ L) : 0 < G d 0 0 :=
    real_inner_self_pos.mpr fun h => d.ne_zero 0 (Subtype.ext h)
  have hsymm (d : Module.Basis (Fin 2) ℤ L) : G d 0 1 = G d 1 0 :=
    real_inner_comm _ _
  obtain ⟨d, hd, hd'⟩ := exists_gauss_reduced_basis L b
  obtain ⟨k, hk, huniq⟩ := PlanarBravaisType.existsUnique_of_reduced (hpos d) hd hd'
  refine ⟨k, ⟨d, hd, hd', hk⟩, ?_⟩
  rintro l ⟨e, he, he', hl⟩
  let f := e.equiv d (Equiv.refl _)
  have hf (i) : f (e i) = d i := e.equiv_apply i d (Equiv.refl _)
  have hu : IsUnit (LinearMap.toMatrix e e f.toLinearMap) :=
    (LinearMap.isUnit_toMatrix_iff e).mpr ((Module.End.isUnit_iff _).mpr f.bijective)
  obtain ⟨e₀, e₀₁, e₁⟩ := Matrix.reduced_gram_entries_eq_of_congruent
    (hsymm e) (hpos e) he he' (hsymm d) (hpos d) hd hd' hu.unit
    (by
      rw [show hu.unit.val = LinearMap.toMatrix e e f.toLinearMap from hu.unit_spec]
      simpa only [G, LinearEquiv.coe_coe, hf] using (gram_integral_image L e f.toLinearMap).symm)
  apply huniq
  change l.Matches (G e) at hl
  simpa only [PlanarBravaisType.Matches, e₀, e₀₁, e₁] using hl

-- On the shear edge the conventional vectors are (2,0) and (0,4), not a primitive basis.
example :
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[2, 0], !₂[1, 2]]
    ∀ k, HasPlanarBravaisType (Submodule.span ℤ (Set.range v)) k ↔
      k = .centeredRectangular := by
  intro v
  have hg : Matrix.gram ℝ v = !![4, 2; 2, 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [v, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, EuclideanSpace.real_norm_sq_eq]
  have hv : LinearIndependent ℝ v :=
    Matrix.linearIndependent_of_det_gram_ne_zero (by rw [hg]; norm_num [Matrix.det_fin_two])
  let b := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hv _
  rw [← hb]
  have hc : HasPlanarBravaisType (Submodule.span ℤ (Set.range b)) .centeredRectangular := by
    refine ⟨b.restrictScalars ℤ, ?_⟩
    simp only [Module.Basis.restrictScalars_apply, hb, hg]
    norm_num [PlanarBravaisType.Matches]
  intro k
  exact ⟨fun h => (existsUnique_planarBravaisType _ (b.restrictScalars ℤ)).unique h hc,
    fun h => h.symm ▸ hc⟩

end latticePointGroup

end LeanCondensedMatter.Crystal
