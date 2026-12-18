import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.Math.LinearAlgebra.LinearPMap.Composition
import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Ladder
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel

set_option linter.style.header false

/-!
# Completed bosonic quartic vertices

This file gives the ordered number-conserving quartic monomial

`a†_{create₁} a†_{create₂} a_{annihilate₂} a_{annihilate₁}`

a genuine meaning on completed bosonic Fock space.  The four unbounded ladder operators are composed
with the exact `LinearPMap.compOnNaturalDomain` domain at every stage, so no operator product is formed outside the
domain on which the preceding result lies in the next operator's domain.

Finite families of completed quartic vertices are combined on the intersection of their exact
domains, producing a densely defined quartic-interaction `LinearPMap` that agrees with the existing
algebraic interaction on the finite-support subspace. Here "algebraic core" means this dense
invariant test space; no graph-norm density, self-adjointness or closed-form weighted `ℓ²`
description of the quartic operators is asserted.
-/

namespace SecondQuantization
namespace Bosonic

open Common (algebraicToCompleted)

noncomputable section

variable {Mode : Type*}

/-- The ordered bosonic quartic vertex as a partially defined linear operator on completed Fock
space.  Its domain is the exact iterated composition domain of the four ladder operators. -/
noncomputable def completedQuarticVertexOperator (q : Common.NumberConservingVertexLabel Mode 2) :
    CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode :=
  (completedCreate (q.creationModes 0)).compOnNaturalDomain
    ((completedCreate (q.creationModes 1)).compOnNaturalDomain
      ((completedAnnihilate (q.annihilationModes 1)).compOnNaturalDomain
        (completedAnnihilate (q.annihilationModes 0))))

/-- Domain membership and intertwining on finite-support vectors travel together. -/
private def AgreesOnFiniteSupport
    (T : CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode)
    (a : Module.End ℂ (FockSpace Mode)) : Prop :=
  ∀ x, ∃ h : algebraicToCompleted x ∈ T.domain,
    T ⟨algebraicToCompleted x, h⟩ = algebraicToCompleted (a x)

private theorem AgreesOnFiniteSupport.comp
    {T U : CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode}
    {a b : Module.End ℂ (FockSpace Mode)}
    (hT : AgreesOnFiniteSupport T a) (hU : AgreesOnFiniteSupport U b) :
    AgreesOnFiniteSupport (T.compOnNaturalDomain U) (a.comp b) := by
  intro x
  obtain ⟨hUmem, hUeq⟩ := hU x
  obtain ⟨hTmem, hTeq⟩ := hT (b x)
  have hTU : U ⟨algebraicToCompleted x, hUmem⟩ ∈ T.domain := hUeq.symm ▸ hTmem
  refine ⟨(LinearPMap.mem_compOnNaturalDomain_domain_iff T U _).2 ⟨hUmem, hTU⟩, ?_⟩
  exact (congrArg T.toFun (Subtype.ext hUeq)).trans hTeq

private theorem quartic_agreesOnFiniteSupport (q : Common.NumberConservingVertexLabel Mode 2) :
    AgreesOnFiniteSupport (completedQuarticVertexOperator q)
      (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg q) := by
  have hCreate (i : Mode) : AgreesOnFiniteSupport (completedCreate i) (create i) :=
    fun y => ⟨Common.algebraicToCompleted_mem_completedDiagonalDomain _ y,
      LinearMap.congr_fun (completedCreate_comp_algebraicCore i) y⟩
  have hAnnihilate (i : Mode) : AgreesOnFiniteSupport (completedAnnihilate i) (annihilate i) :=
    fun y => ⟨Common.algebraicToCompleted_mem_completedDiagonalDomain _ y,
      LinearMap.congr_fun (completedAnnihilate_comp_algebraicCore i) y⟩
  exact (hCreate (q.creationModes 0)).comp ((hCreate (q.creationModes 1)).comp
    ((hAnnihilate (q.annihilationModes 1)).comp (hAnnihilate (q.annihilationModes 0))))

/-- Every finite-support algebraic bosonic Fock vector lies in the exact domain of every completed
quartic vertex. -/
theorem algebraicToCompleted_mem_completedQuarticVertexOperator_domain
    (q : Common.NumberConservingVertexLabel Mode 2) (x : FockSpace Mode) :
    algebraicToCompleted x ∈ (completedQuarticVertexOperator q).domain :=
  (quartic_agreesOnFiniteSupport q x).choose

/-- The completed quartic vertex agrees with the algebraic quartic vertex on the finite-support
core. -/
theorem completedQuarticVertexOperator_algebraicCore
    (q : Common.NumberConservingVertexLabel Mode 2) (x : FockSpace Mode) :
    completedQuarticVertexOperator q
        ⟨algebraicToCompleted x,
          algebraicToCompleted_mem_completedQuarticVertexOperator_domain q x⟩ =
      algebraicToCompleted (Common.fieldVertexOperator create annihilate Common.NumberConservingVertexLabel.localLeg q x) := by
  exact (quartic_agreesOnFiniteSupport q x).choose_spec

private theorem dense_of_contains_finiteSupport {D : Submodule ℂ (CompletedFockSpace Mode)}
    (h : ∀ x, algebraicToCompleted x ∈ D) : Dense (D : Set (CompletedFockSpace Mode)) := by
  apply Dense.mono ?_ (Common.algebraicToCompleted_denseRange (Config := Occupation Mode))
  rintro _ ⟨x, rfl⟩
  exact h x

/-- The exact domain of every completed quartic vertex is dense. -/
theorem completedQuarticVertexOperator_denseDomain
    (q : Common.NumberConservingVertexLabel Mode 2) :
    Dense (((completedQuarticVertexOperator q).domain :
      Submodule ℂ (CompletedFockSpace Mode)) : Set (CompletedFockSpace Mode)) :=
  dense_of_contains_finiteSupport (algebraicToCompleted_mem_completedQuarticVertexOperator_domain q)

/-- Common domain of a finite family of completed quartic vertices. -/
noncomputable def completedQuarticInteractionDomain
    (support : Finset (Common.NumberConservingVertexLabel Mode 2)) :
    Submodule ℂ (CompletedFockSpace Mode) :=
  ⨅ q : support, (completedQuarticVertexOperator q.1).domain

/-- Membership in the finite common quartic-interaction domain means membership in every supported
quartic-vertex domain. -/
theorem mem_completedQuarticInteractionDomain_iff
    (support : Finset (Common.NumberConservingVertexLabel Mode 2))
    (ψ : CompletedFockSpace Mode) :
    ψ ∈ completedQuarticInteractionDomain support ↔
      ∀ q : support, ψ ∈ (completedQuarticVertexOperator q.1).domain := by
  simp [completedQuarticInteractionDomain, Submodule.mem_iInf]

private noncomputable def completedQuarticVertexOnInteractionDomain
    (support : Finset (Common.NumberConservingVertexLabel Mode 2)) (q : support) :
    completedQuarticInteractionDomain support →ₗ[ℂ] CompletedFockSpace Mode :=
  (completedQuarticVertexOperator q.1).toFun.comp
    (Submodule.inclusion (iInf_le (fun r : support => (completedQuarticVertexOperator r.1).domain) q))

/-- Finite quartic sum on the common domain of its vertices. The coefficients `g` include any
pair-counting factor, e.g. `1/2` for the ordered-pair convention in *Second Quantization of
Identical Bosons* (UT Austin), Eqs. (37)–(38). -/
noncomputable def completedQuarticInteractionOn
    (support : Finset (Common.NumberConservingVertexLabel Mode 2))
    (g : Common.NumberConservingVertexLabel Mode 2 → ℂ) :
    CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode where
  domain := completedQuarticInteractionDomain support
  toFun :=
    ∑ q ∈ support.attach, g q.1 • completedQuarticVertexOnInteractionDomain support q

@[simp]
theorem completedQuarticInteractionOn_domain
    (support : Finset (Common.NumberConservingVertexLabel Mode 2))
    (g : Common.NumberConservingVertexLabel Mode 2 → ℂ) :
    (completedQuarticInteractionOn support g).domain =
      completedQuarticInteractionDomain support :=
  rfl

/-- Every algebraic finite-support bosonic Fock vector lies in the common domain of every finite
completed quartic interaction. -/
theorem algebraicToCompleted_mem_completedQuarticInteractionDomain
    (support : Finset (Common.NumberConservingVertexLabel Mode 2)) (x : FockSpace Mode) :
    algebraicToCompleted x ∈ completedQuarticInteractionDomain support := by
  rw [mem_completedQuarticInteractionDomain_iff]
  intro q
  exact algebraicToCompleted_mem_completedQuarticVertexOperator_domain q.1 x

/-- The domain of every finite completed quartic interaction is dense. -/
theorem completedQuarticInteractionDomain_dense
    (support : Finset (Common.NumberConservingVertexLabel Mode 2)) :
    Dense ((completedQuarticInteractionDomain support :
      Submodule ℂ (CompletedFockSpace Mode)) : Set (CompletedFockSpace Mode)) :=
  dense_of_contains_finiteSupport (algebraicToCompleted_mem_completedQuarticInteractionDomain support)

/-- The finite completed quartic interaction agrees with the algebraic quartic interaction on the
finite-support core. -/
theorem completedQuarticInteractionOn_algebraicCore
    (support : Finset (Common.NumberConservingVertexLabel Mode 2))
    (g : Common.NumberConservingVertexLabel Mode 2 → ℂ) (x : FockSpace Mode) :
    completedQuarticInteractionOn support g
        ⟨algebraicToCompleted x,
          algebraicToCompleted_mem_completedQuarticInteractionDomain support x⟩ =
      algebraicToCompleted (Common.fieldInteractionOn support create annihilate Common.NumberConservingVertexLabel.localLeg g x) := by
  classical
  change
    (∑ q ∈ support.attach, g q.1 •
      completedQuarticVertexOnInteractionDomain support q)
        ⟨algebraicToCompleted x,
          algebraicToCompleted_mem_completedQuarticInteractionDomain support x⟩ =
      _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Common.fieldInteractionOn, LinearMap.sum_apply, map_sum]
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [LinearMap.smul_apply, map_smul]
  congr 1
  exact completedQuarticVertexOperator_algebraicCore q.1 x

end
end Bosonic
end SecondQuantization
