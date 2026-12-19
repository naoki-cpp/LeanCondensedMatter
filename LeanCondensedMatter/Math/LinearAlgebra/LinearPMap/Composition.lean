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
See [Teschl, §2.2, immediately before Eq. (2.15)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=70).
Restrict the inner map before using Mathlib's composition. -/
@[expose] def compOnNaturalDomain (g : F →ₗ.[R] G) (f : E →ₗ.[R] F) : E →ₗ.[R] G := by
  let p := (g.domain.comap f.toFun).map f.domain.subtype
  have hp : p ≤ f.domain := f.domain.map_subtype_le _
  refine g.comp ⟨p, f.toFun.comp (Submodule.inclusion hp)⟩ ?_
  rintro ⟨_, y, hy, rfl⟩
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

/-- Two graph elements compose through their shared intermediate value.
No assumption that the entire inner domain maps into the outer domain is needed. -/
theorem mem_graph_compOnNaturalDomain {g : F →ₗ.[R] G} {f : E →ₗ.[R] F}
    {x : E} {y : F} {z : G} (hf : (x, y) ∈ f.graph) (hg : (y, z) ∈ g.graph) :
    (x, z) ∈ (g.compOnNaturalDomain f).graph := by
  obtain ⟨u, rfl, rfl⟩ := (mem_graph_iff f).mp hf
  have hy := mem_domain_of_mem_graph hg
  apply (image_iff ((mem_compOnNaturalDomain_domain_iff g f _).mpr ⟨u.2, hy⟩)).mp
  exact (image_iff hy).mpr hg

end LinearPMap
