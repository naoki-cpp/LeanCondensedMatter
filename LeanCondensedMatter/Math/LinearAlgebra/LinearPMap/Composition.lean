module

public import Mathlib.LinearAlgebra.LinearPMap

public section

set_option linter.style.header false

/-!
# Natural-domain composition of partially defined linear maps

For partially defined linear maps `f : E →ₗ.[R] F` and `g : F →ₗ.[R] G`, the natural
composition domain consists exactly of those `x` in the domain of `f` whose image `f x`
lies in the domain of `g`.

Mathlib's `LinearPMap.comp` composes two partial maps when the whole domain of the inner map is
already mapped into the outer domain.  The construction here restricts the inner map to the natural domain of the operator
product before calling Mathlib's composition.
-/

namespace LinearPMap

variable {R E F G : Type*} [Ring R]
variable [AddCommGroup E] [Module R E]
variable [AddCommGroup F] [Module R F]
variable [AddCommGroup G] [Module R G]

/-- Composition on the natural domain of the operator product:
`D(g ∘ f) = {x ∈ D(f) | f x ∈ D(g)}`.
See Teschl, Mathematical Methods in Quantum Mechanics, 2nd ed., §2.2.
Restrict the inner map before using Mathlib's composition. -/
@[expose] def compOnNaturalDomain (g : F →ₗ.[R] G) (f : E →ₗ.[R] F) : E →ₗ.[R] G := by
  let p := (g.domain.comap f.toFun).map f.domain.subtype
  have hp : p ≤ f.domain := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  refine g.comp ⟨p, f.toFun.comp (Submodule.inclusion hp)⟩ ?_
  intro x
  obtain ⟨y, hy, heq⟩ := x.2
  change f ⟨(x : E), hp x.2⟩ ∈ g.domain
  have hxy : (⟨(x : E), hp x.2⟩ : f.domain) = y := Subtype.ext heq.symm
  rw [hxy]
  exact hy

/-- Evaluation of the composition is ordinary function composition on its domain. -/
theorem compOnNaturalDomain_apply (g : F →ₗ.[R] G) (f : E →ₗ.[R] F) {x : E}
    (hx : x ∈ (g.compOnNaturalDomain f).domain) (hxf : x ∈ f.domain)
    (hgf : f ⟨x, hxf⟩ ∈ g.domain) :
    g.compOnNaturalDomain f ⟨x, hx⟩ = g ⟨f ⟨x, hxf⟩, hgf⟩ := by
  rfl

/-- Membership in the natural domain of the operator product. -/
theorem mem_compOnNaturalDomain_domain_iff (g : F →ₗ.[R] G) (f : E →ₗ.[R] F) (x : E) :
    x ∈ (g.compOnNaturalDomain f).domain ↔
      ∃ hx : x ∈ f.domain, f ⟨x, hx⟩ ∈ g.domain := by
  change x ∈ (g.domain.comap f.toFun).map f.domain.subtype ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hg⟩
    exact ⟨⟨x, hx⟩, hg, rfl⟩

end LinearPMap
