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
algebraic interaction on the finite-support core. The present file deliberately does not replace
these exact domains by closed-form weighted `ℓ²` descriptions.
-/

namespace SecondQuantization
namespace Bosonic

noncomputable section

variable {Mode : Type*}

/-- The ordered bosonic quartic vertex as a partially defined linear operator on completed Fock
space.  Its domain is the exact iterated composition domain of the four ladder operators. -/
noncomputable def completedQuarticVertexOperator (q : Common.QuarticVertexLabel Mode) :
    CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode :=
  (completedCreate (q.creationModes 0)).compOnNaturalDomain
    ((completedCreate (q.creationModes 1)).compOnNaturalDomain
      ((completedAnnihilate (q.annihilationModes 1)).compOnNaturalDomain
        (completedAnnihilate (q.annihilationModes 0))))

/-- The algebraic-core intertwining property is stable under natural-domain composition.
Each input core vector lies in the right operator's domain, and its image lies in the left
operator's domain, so no unrestricted composition of unbounded operators is assumed. -/
private theorem compOnNaturalDomain_algebraicCore
    (T U : CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode)
    (a b : FockSpace Mode →ₗ[ℂ] FockSpace Mode)
    (hT : ∀ y : FockSpace Mode,
      ∃ h : algebraicToCompleted y ∈ T.domain,
        T ⟨algebraicToCompleted y, h⟩ = algebraicToCompleted (a y))
    (hU : ∀ y : FockSpace Mode,
      ∃ h : algebraicToCompleted y ∈ U.domain,
        U ⟨algebraicToCompleted y, h⟩ = algebraicToCompleted (b y))
    (x : FockSpace Mode) :
    ∃ h : algebraicToCompleted x ∈ (T.compOnNaturalDomain U).domain,
      (T.compOnNaturalDomain U) ⟨algebraicToCompleted x, h⟩ =
        algebraicToCompleted ((a.comp b) x) := by
  obtain ⟨hUmem, hUeq⟩ := hU x
  obtain ⟨hTmem, hTeq⟩ := hT (b x)
  have hTU : U ⟨algebraicToCompleted x, hUmem⟩ ∈ T.domain := by
    rw [hUeq]
    exact hTmem
  have hcomp : algebraicToCompleted x ∈ (T.compOnNaturalDomain U).domain :=
    (LinearPMap.mem_compOnNaturalDomain_domain_iff T U _).2 ⟨hUmem, hTU⟩
  refine ⟨hcomp, ?_⟩
  rw [LinearPMap.compOnNaturalDomain_apply T U hcomp hUmem hTU]
  have hinner :
      (⟨U ⟨algebraicToCompleted x, hUmem⟩, hTU⟩ : T.domain) =
        ⟨algebraicToCompleted (b x), hTmem⟩ := Subtype.ext hUeq
  rw [hinner, hTeq]
  rfl

/-- Natural-domain quartic composition inherits the algebraic-core action by three applications
of the generic composition lemma. -/
private theorem completedQuarticVertexOperator_algebraicCore_aux
    (q : Common.QuarticVertexLabel Mode) (x : FockSpace Mode) :
    ∃ h : algebraicToCompleted x ∈ (completedQuarticVertexOperator q).domain,
      completedQuarticVertexOperator q ⟨algebraicToCompleted x, h⟩ =
        algebraicToCompleted (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg q x) := by
  have hCreate (i : Mode) (y : FockSpace Mode) :
      ∃ h : algebraicToCompleted y ∈ (completedCreate i).domain,
        completedCreate i ⟨algebraicToCompleted y, h⟩ = algebraicToCompleted (create i y) :=
    ⟨Common.algebraicToCompleted_mem_completedDiagonalDomain
      (fun n : Occupation Mode => (Real.sqrt (n i + 1 : ℝ) : ℂ)) y,
      LinearMap.congr_fun (completedCreate_comp_algebraicCore i) y⟩
  have hAnnihilate (i : Mode) (y : FockSpace Mode) :
      ∃ h : algebraicToCompleted y ∈ (completedAnnihilate i).domain,
        completedAnnihilate i ⟨algebraicToCompleted y, h⟩ = algebraicToCompleted (annihilate i y) :=
    ⟨Common.algebraicToCompleted_mem_completedDiagonalDomain
      (fun n : Occupation Mode => (Real.sqrt (n i : ℝ) : ℂ)) y,
      LinearMap.congr_fun (completedAnnihilate_comp_algebraicCore i) y⟩
  exact compOnNaturalDomain_algebraicCore _ _ _ _ (hCreate (q.creationModes 0))
    (compOnNaturalDomain_algebraicCore _ _ _ _ (hCreate (q.creationModes 1))
      (compOnNaturalDomain_algebraicCore _ _ _ _
        (hAnnihilate (q.annihilationModes 1)) (hAnnihilate (q.annihilationModes 0)))) x

/-- Every finite-support algebraic bosonic Fock vector lies in the exact domain of every completed
quartic vertex. -/
theorem algebraicToCompleted_mem_completedQuarticVertexOperator_domain
    (q : Common.QuarticVertexLabel Mode) (x : FockSpace Mode) :
    algebraicToCompleted x ∈ (completedQuarticVertexOperator q).domain :=
  (completedQuarticVertexOperator_algebraicCore_aux q x).choose

/-- The completed quartic vertex agrees with the algebraic quartic vertex on the finite-support
core. -/
theorem completedQuarticVertexOperator_algebraicCore
    (q : Common.QuarticVertexLabel Mode) (x : FockSpace Mode) :
    completedQuarticVertexOperator q
        ⟨algebraicToCompleted x,
          algebraicToCompleted_mem_completedQuarticVertexOperator_domain q x⟩ =
      algebraicToCompleted (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg q x) := by
  exact (completedQuarticVertexOperator_algebraicCore_aux q x).choose_spec

/-- The exact domain of every completed quartic vertex is dense. -/
theorem completedQuarticVertexOperator_denseDomain
    (q : Common.QuarticVertexLabel Mode) :
    Dense (((completedQuarticVertexOperator q).domain :
      Submodule ℂ (CompletedFockSpace Mode)) : Set (CompletedFockSpace Mode)) := by
  apply Dense.mono ?_
    (Common.algebraicToCompleted_denseRange (Config := Occupation Mode))
  rintro _ ⟨x, rfl⟩
  simpa [algebraicToCompleted] using
    algebraicToCompleted_mem_completedQuarticVertexOperator_domain q x

/-- Common domain of a finite family of completed quartic vertices. -/
noncomputable def completedQuarticInteractionDomain
    (support : Finset (Common.QuarticVertexLabel Mode)) :
    Submodule ℂ (CompletedFockSpace Mode) :=
  ⨅ q : support, (completedQuarticVertexOperator q.1).domain

/-- Membership in the finite common quartic-interaction domain means membership in every supported
quartic-vertex domain. -/
theorem mem_completedQuarticInteractionDomain_iff
    (support : Finset (Common.QuarticVertexLabel Mode))
    (ψ : CompletedFockSpace Mode) :
    ψ ∈ completedQuarticInteractionDomain support ↔
      ∀ q : support, ψ ∈ (completedQuarticVertexOperator q.1).domain := by
  simp [completedQuarticInteractionDomain, Submodule.mem_iInf]

private theorem completedQuarticInteractionDomain_le
    (support : Finset (Common.QuarticVertexLabel Mode)) (q : support) :
    completedQuarticInteractionDomain support ≤
      (completedQuarticVertexOperator q.1).domain := by
  intro ψ hψ
  exact (mem_completedQuarticInteractionDomain_iff support ψ).1 hψ q

private noncomputable def completedQuarticVertexOnInteractionDomain
    (support : Finset (Common.QuarticVertexLabel Mode)) (q : support) :
    completedQuarticInteractionDomain support →ₗ[ℂ] CompletedFockSpace Mode :=
  (completedQuarticVertexOperator q.1).toFun.comp
    (Submodule.inclusion (completedQuarticInteractionDomain_le support q))

/-- Finite completed bosonic quartic interaction on the common domain of its supported vertices. -/
noncomputable def completedQuarticInteractionOn
    (support : Finset (Common.QuarticVertexLabel Mode))
    (g : Common.QuarticVertexLabel Mode → ℂ) :
    CompletedFockSpace Mode →ₗ.[ℂ] CompletedFockSpace Mode where
  domain := completedQuarticInteractionDomain support
  toFun :=
    ∑ q ∈ support.attach, g q.1 • completedQuarticVertexOnInteractionDomain support q

@[simp]
theorem completedQuarticInteractionOn_domain
    (support : Finset (Common.QuarticVertexLabel Mode))
    (g : Common.QuarticVertexLabel Mode → ℂ) :
    (completedQuarticInteractionOn support g).domain =
      completedQuarticInteractionDomain support :=
  rfl

/-- Every algebraic finite-support bosonic Fock vector lies in the common domain of every finite
completed quartic interaction. -/
theorem algebraicToCompleted_mem_completedQuarticInteractionDomain
    (support : Finset (Common.QuarticVertexLabel Mode)) (x : FockSpace Mode) :
    algebraicToCompleted x ∈ completedQuarticInteractionDomain support := by
  rw [mem_completedQuarticInteractionDomain_iff]
  intro q
  exact algebraicToCompleted_mem_completedQuarticVertexOperator_domain q.1 x

/-- The domain of every finite completed quartic interaction is dense. -/
theorem completedQuarticInteractionDomain_dense
    (support : Finset (Common.QuarticVertexLabel Mode)) :
    Dense ((completedQuarticInteractionDomain support :
      Submodule ℂ (CompletedFockSpace Mode)) : Set (CompletedFockSpace Mode)) := by
  apply Dense.mono ?_
    (Common.algebraicToCompleted_denseRange (Config := Occupation Mode))
  rintro _ ⟨x, rfl⟩
  simpa [algebraicToCompleted] using
    algebraicToCompleted_mem_completedQuarticInteractionDomain support x

/-- The finite completed quartic interaction agrees with the algebraic quartic interaction on the
finite-support core. -/
theorem completedQuarticInteractionOn_algebraicCore
    (support : Finset (Common.QuarticVertexLabel Mode))
    (g : Common.QuarticVertexLabel Mode → ℂ) (x : FockSpace Mode) :
    completedQuarticInteractionOn support g
        ⟨algebraicToCompleted x,
          algebraicToCompleted_mem_completedQuarticInteractionDomain support x⟩ =
      algebraicToCompleted (Common.fieldInteractionOn support create annihilate Common.quarticLocalLeg g x) := by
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
  change
    completedQuarticVertexOperator q.1
        ⟨algebraicToCompleted x,
          completedQuarticInteractionDomain_le support q
            (algebraicToCompleted_mem_completedQuarticInteractionDomain support x)⟩ =
      algebraicToCompleted
        (Common.fieldVertexOperator create annihilate Common.quarticLocalLeg q.1 x)
  simpa using completedQuarticVertexOperator_algebraicCore q.1 x

end
end Bosonic
end SecondQuantization
