import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Set.Finite.Range

set_option linter.style.header false

/-!
# Finite orbit representatives

Finite orbit quotients give finite sets of representatives. For free additive group actions
the representatives give unique decompositions.
-/

namespace AddAction

variable {G X : Type*} [AddGroup G] [AddAction G X]

/-- A finite orbit quotient admits one representative per orbit. Without freeness the
representative is unique, but the element carrying it to a given point need not be. -/
theorem exists_finite_orbit_representatives (h : Finite (AddAction.orbitRel.Quotient G X)) :
    ∃ M : Set X, M.Finite ∧ ∀ x : X, ∃! m, m ∈ M ∧ ∃ v : G, v +ᵥ m = x := by
  let Q := AddAction.orbitRel.Quotient G X
  letI : Finite Q := h
  refine ⟨Set.range (fun q : Q => q.out), Set.finite_range _, fun x => ?_⟩
  let q : Q := Quotient.mk'' x
  refine ⟨q.out, ⟨⟨q, rfl⟩, Quotient.exact (Quotient.out_eq' q).symm⟩, ?_⟩
  rintro _ ⟨⟨r, rfl⟩, v, hv⟩
  have hr : r = q := (Quotient.out_eq' r).symm.trans
    (Quotient.sound (show AddAction.orbitRel G X x r.out from ⟨v, hv⟩)).symm
  exact congrArg Quotient.out hr

/-- Freeness makes the translation unique as well as the orbit representative. -/
theorem exists_finite_orbit_normal_form
    [IsCancelVAdd G X]
    (h : Finite (AddAction.orbitRel.Quotient G X)) :
    ∃ M : Set X, M.Finite ∧ ∀ x : X, ∃! p : G × X, p.2 ∈ M ∧ p.1 +ᵥ p.2 = x := by
  obtain ⟨M, hM, hrep⟩ := exists_finite_orbit_representatives h
  refine ⟨M, hM, fun x => ?_⟩
  obtain ⟨m, ⟨hm, v, hv⟩, hu⟩ := hrep x
  refine ⟨⟨v, m⟩, ⟨hm, hv⟩, ?_⟩
  rintro ⟨w, n⟩ ⟨hn, hw⟩
  obtain rfl := hu n ⟨hn, w, hw⟩
  exact Prod.ext (IsCancelVAdd.right_cancel w v n (hw.trans hv.symm)) rfl

end AddAction
