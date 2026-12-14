/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.PointGroup
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Lagrange–Gauss reduction of rank-two lattice bases

We minimize the first basis vector, then the length of the second under integral shears.
The two unit shears give the Euclidean Gram inequalities of Lagrange–Gauss reduction
([Galbraith, §17.1, Definition 17.1.1, (17.1), Lemma 17.1.4](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch17.pdf#page=2)).
Both signs of the cross term are allowed. This does not select the non-acute reduced
cell of [Bright, Cooper and Kurlin, Definition 2.1](https://doi.org/10.1107/S2053273322010075).
-/

namespace LeanCondensedMatter.Crystal.latticePointGroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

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

end LeanCondensedMatter.Crystal.latticePointGroup
