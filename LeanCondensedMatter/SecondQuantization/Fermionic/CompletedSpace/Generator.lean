import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.UnitaryLift
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.ResolventEvolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option linter.style.header false

/-!
# Infinitesimal Fock evolution on invariant one-particle subspaces

If the one-particle orbit of `j v` has derivative `-i j(T v)` at zero, the lifted orbit of a
finite exterior expression has derivative given by the existing algebraic `-i dΓ(T)` under the
same realization. The Stone specialization makes the one-particle domain and its invariance
explicit. This identifies the infinitesimal action on these vectors, not the maximal domain,
essential self-adjointness, or closure of the resulting Fock generator.
-/

namespace SecondQuantization.Fermionic

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]

/-- On a realized algebraic exterior space, one-particle infinitesimal evolution lifts to the
existing `dGamma`. The source vector space can be an invariant domain of an unbounded operator. -/
theorem completedFockUnitary_completedExterior_hasDerivAt_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (j : V →ₗ[ℂ] Common.CompletedFock Mode) (T : V →ₗ[ℂ] V)
    (e : ℝ → (Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Mode))
    (hzero : e 0 = LinearIsometryEquiv.refl ℂ (Common.CompletedFock Mode))
    (he : ∀ v, HasDerivAt (fun t : ℝ => e t (j v)) ((-Complex.I) • j (T v)) 0)
    (x : AlgebraicFock V) :
    HasDerivAt (fun t : ℝ =>
      completedFockUnitary (e t) (completedExterior (ExteriorAlgebra.map j x)))
      ((-Complex.I) • completedExterior (ExteriorAlgebra.map j (AlgebraicFock.dGamma V T x)))
      0 := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a =>
      simp only [AlgHom.commutes, completedExterior_algebraMap, map_smul,
        completedFockUnitary_vacuum, AlgebraicFock.dGamma_algebraMap, map_zero, smul_zero]
      exact hasDerivAt_const 0 _
  | add x y hx hy =>
      simp only [map_add, smul_add]
      change HasDerivAt
        ((fun t : ℝ => completedFockUnitary (e t) (completedExterior (ExteriorAlgebra.map j x))) +
          (fun t : ℝ => completedFockUnitary (e t) (completedExterior (ExteriorAlgebra.map j y)))) _ 0
      exact hx.add hy
  | ι_mul x v hx =>
      change HasDerivAt (fun t : ℝ => completedFockUnitary (e t)
        (completedExterior (ExteriorAlgebra.map j (AlgebraicFock.create V v x))))
        ((-Complex.I) • completedExterior
          (ExteriorAlgebra.map j (AlgebraicFock.dGamma V T (AlgebraicFock.create V v x)))) 0
      have hd := ContinuousLinearMap.hasDerivAt_of_bilinear
        (B := (completedCreateField (Mode := Mode)).bilinearRestrictScalars ℝ)
        (fun _ => he v) (fun _ => hx)
      simp only [ContinuousLinearMap.bilinearRestrictScalars_apply_apply] at hd
      rw [add_comm] at hd
      rw [show AlgebraicFock.dGamma V T (AlgebraicFock.create V v x) =
          AlgebraicFock.create V (T v) x +
            AlgebraicFock.create V v (AlgebraicFock.dGamma V T x) from
        AlgebraicFock.dGamma_oneParticle_mul V T v x]
      simp only [map_add, smul_add, AlgebraicFock.map_create_apply,
        completedExterior_create, completedFockUnitary_createField]
      have hid : LinearIsometryEquiv.refl ℂ (Common.CompletedFock Mode) (j v) = j v := rfl
      simpa only [hzero, hid, completedFockUnitary_refl,
        map_smul, smul_apply] using hd

/-- For a self-adjoint one-particle Hamiltonian, the lifted Stone orbit has infinitesimal action
`-i dGamma(T)` on finite exterior expressions from any explicitly invariant subspace `D`.
No assertion that this subspace is an operator core is made. -/
theorem completedFock_stoneEvolution_hasDerivAt_zero
    (A : Common.CompletedFock Mode →ₗ.[ℂ] Common.CompletedFock Mode)
    (hA : IsSelfAdjoint A) (D : Submodule ℂ (Common.CompletedFock Mode))
    (T : D →ₗ[ℂ] D) (hdom : ∀ v : D, (v : Common.CompletedFock Mode) ∈ A.domain)
    (hT : ∀ v : D, A ⟨v, hdom v⟩ = (T v : Common.CompletedFock Mode))
    (x : AlgebraicFock D) :
    HasDerivAt (fun t : ℝ =>
      (completedFockUnitaryGroup (LinearPMap.stoneEvolutionUnitaryGroup A hA)
        (Multiplicative.ofAdd t) : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode)
          (completedExterior (ExteriorAlgebra.map D.subtype x)))
      ((-Complex.I) • completedExterior
        (ExteriorAlgebra.map D.subtype (AlgebraicFock.dGamma D T x))) 0 := by
  change HasDerivAt (fun t : ℝ => completedFockUnitary
    (Unitary.linearIsometryEquiv (LinearPMap.stoneEvolutionUnitaryGroup A hA
      (Multiplicative.ofAdd t))) (completedExterior (ExteriorAlgebra.map D.subtype x)))
    ((-Complex.I) • completedExterior
      (ExteriorAlgebra.map D.subtype (AlgebraicFock.dGamma D T x))) 0
  apply completedFockUnitary_completedExterior_hasDerivAt_zero D.subtype T
    (fun t : ℝ => Unitary.linearIsometryEquiv
      (LinearPMap.stoneEvolutionUnitaryGroup A hA (Multiplicative.ofAdd t))) ?_ ?_ x
  · apply LinearIsometryEquiv.ext
    intro v
    change LinearPMap.stoneEvolution A hA 0 v = v
    simp only [LinearPMap.stoneEvolution_zero, one_apply_eq_self]
  · intro v
    have h := LinearPMap.stoneEvolution_apply_hasDerivAt_zero A hA ⟨v, hdom v⟩
    rw [hT v] at h
    exact h

/-- The second-quantized Hamiltonian on finite exterior expressions is the restriction
of the exact strong derivative generator to their realized image. The derivative
formula for `dGamma` guarantees independence of the chosen expression automatically. -/
def completedFockHamiltonianOn
    (A : Common.CompletedFock Mode →ₗ.[ℂ] Common.CompletedFock Mode)
    (hA : IsSelfAdjoint A) (D : Submodule ℂ (Common.CompletedFock Mode))
    (T : D →ₗ[ℂ] D) (hdom : ∀ v : D, (v : Common.CompletedFock Mode) ∈ A.domain)
    (hT : ∀ v : D, A ⟨v, hdom v⟩ = (T v : Common.CompletedFock Mode)) :
    CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode := by
  let J := (completedExterior (Mode := Mode)).comp (ExteriorAlgebra.map D.subtype).toLinearMap
  let U := completedFockUnitaryGroup (LinearPMap.stoneEvolutionUnitaryGroup A hA)
  let G := LinearPMap.unitaryGroupGenerator U
  have hle : LinearMap.range J ≤ G.domain := by
    rintro _ ⟨x, rfl⟩
    exact (LinearPMap.mem_unitaryGroupGenerator_domain_iff U _).mpr
      (completedFock_stoneEvolution_hasDerivAt_zero A hA D T hdom hT x).differentiableAt
  exact ⟨LinearMap.range J, G.toFun.comp (Submodule.inclusion hle)⟩

/-- The restriction acts by the existing algebraic `dGamma` on each realized exterior
expression, by uniqueness of the strong derivative. -/
theorem completedFockHamiltonianOn_apply
    (A : Common.CompletedFock Mode →ₗ.[ℂ] Common.CompletedFock Mode)
    (hA : IsSelfAdjoint A) (D : Submodule ℂ (Common.CompletedFock Mode))
    (T : D →ₗ[ℂ] D) (hdom : ∀ v : D, (v : Common.CompletedFock Mode) ∈ A.domain)
    (hT : ∀ v : D, A ⟨v, hdom v⟩ = (T v : Common.CompletedFock Mode)) :
    ∀ x : AlgebraicFock D,
    completedFockHamiltonianOn A hA D T hdom hT
      ⟨completedExterior (ExteriorAlgebra.map D.subtype x), ⟨x, rfl⟩⟩ =
        completedExterior (ExteriorAlgebra.map D.subtype (AlgebraicFock.dGamma D T x)) := by
  intro x
  let U := completedFockUnitaryGroup (LinearPMap.stoneEvolutionUnitaryGroup A hA)
  let y : (LinearPMap.unitaryGroupGenerator U).domain :=
    ⟨completedExterior (ExteriorAlgebra.map D.subtype x),
      (LinearPMap.mem_unitaryGroupGenerator_domain_iff U _).mpr
        (completedFock_stoneEvolution_hasDerivAt_zero A hA D T hdom hT x).differentiableAt⟩
  change LinearPMap.unitaryGroupGenerator U y = _
  have h := (LinearPMap.unitaryGroupGenerator_hasDerivAt_zero U y).unique
    (completedFock_stoneEvolution_hasDerivAt_zero A hA D T hdom hT x)
  simpa [smul_smul] using congrArg (fun v : CompletedFockSpace Mode => Complex.I • v) h

/-- Every vector in the realized Hamiltonian's domain has lifted Stone derivative `-i Hψ`.
This is an operator statement on the explicit partial domain, without a maximal-domain claim. -/
theorem completedFockHamiltonianOn_hasDerivAt_zero
    (A : Common.CompletedFock Mode →ₗ.[ℂ] Common.CompletedFock Mode)
    (hA : IsSelfAdjoint A) (D : Submodule ℂ (Common.CompletedFock Mode))
    (T : D →ₗ[ℂ] D) (hdom : ∀ v : D, (v : Common.CompletedFock Mode) ∈ A.domain)
    (hT : ∀ v : D, A ⟨v, hdom v⟩ = (T v : Common.CompletedFock Mode))
    (ψ : (completedFockHamiltonianOn A hA D T hdom hT).domain) :
    HasDerivAt (fun t : ℝ =>
      (completedFockUnitaryGroup (LinearPMap.stoneEvolutionUnitaryGroup A hA)
        (Multiplicative.ofAdd t) : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) ψ)
      ((-Complex.I) • completedFockHamiltonianOn A hA D T hdom hT ψ) 0 := by
  rcases ψ with ⟨ψ, x, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [completedFockHamiltonianOn_apply]
  exact completedFock_stoneEvolution_hasDerivAt_zero A hA D T hdom hT x

/-- A dense invariant one-particle subspace gives a densely defined realized Fock Hamiltonian. -/
theorem completedFockHamiltonianOn_dense_domain
    (A : Common.CompletedFock Mode →ₗ.[ℂ] Common.CompletedFock Mode)
    (hA : IsSelfAdjoint A) (D : Submodule ℂ (Common.CompletedFock Mode))
    (T : D →ₗ[ℂ] D) (hdom : ∀ v : D, (v : Common.CompletedFock Mode) ∈ A.domain)
    (hT : ∀ v : D, A ⟨v, hdom v⟩ = (T v : Common.CompletedFock Mode))
    (hD : Dense (D : Set (Common.CompletedFock Mode))) :
    Dense ((completedFockHamiltonianOn A hA D T hdom hT).domain :
      Set (CompletedFockSpace Mode)) := by
  have hj : DenseRange D.subtype := by
    have heq : Set.range D.subtype = (D : Set (Common.CompletedFock Mode)) := by
      ext v
      simp
    intro v
    simpa only [heq] using hD v
  exact completedExterior_map_denseRange D.subtype hj

/-- The realized partial Fock Hamiltonian is symmetric. It is a restriction of the exact symmetric group generator and does not require density of the chosen one-particle subspace. -/
theorem completedFockHamiltonianOn_isFormalAdjoint
    (A : Common.CompletedFock Mode →ₗ.[ℂ] Common.CompletedFock Mode)
    (hA : IsSelfAdjoint A) (D : Submodule ℂ (Common.CompletedFock Mode))
    (T : D →ₗ[ℂ] D) (hdom : ∀ v : D, (v : Common.CompletedFock Mode) ∈ A.domain)
    (hT : ∀ v : D, A ⟨v, hdom v⟩ = (T v : Common.CompletedFock Mode)) :
    (completedFockHamiltonianOn A hA D T hdom hT).IsFormalAdjoint
      (completedFockHamiltonianOn A hA D T hdom hT) := by
  intro ψ φ
  let U := completedFockUnitaryGroup (LinearPMap.stoneEvolutionUnitaryGroup A hA)
  have hle := LinearPMap.le_unitaryGroupGenerator_of_hasDerivAt_zero U
    (completedFockHamiltonianOn A hA D T hdom hT)
    (completedFockHamiltonianOn_hasDerivAt_zero A hA D T hdom hT)
  rw [LinearPMap.apply_comp_inclusion hle ψ, LinearPMap.apply_comp_inclusion hle φ]
  exact LinearPMap.unitaryGroupGenerator_isFormalAdjoint U
    (Submodule.inclusion hle.1 ψ) (Submodule.inclusion hle.1 φ)

end
end SecondQuantization.Fermionic
