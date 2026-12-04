import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Finite.Range

set_option linter.style.header false

/-!
# Finite orbit representatives

Finite orbit quotients give finite sets of representatives. For free additive group actions
the representatives give unique decompositions.
-/

namespace AddAction

variable {G X : Type*} [AddGroup G] [AddAction G X]

/-- A finite orbit quotient admits a finite set of representatives whose orbits cover the space. -/
theorem exists_finite_orbit_representatives (h : Finite (AddAction.orbitRel.Quotient G X)) :
    ∃ M : Set X,
      M.Finite ∧
        ∀ x : X,
          ∃ m ∈ M, ∃ v : G, v +ᵥ m = x := by
  let Q := AddAction.orbitRel.Quotient G X
  letI : Finite Q := h
  refine ⟨Set.range (fun q : Q => q.out), Set.finite_range _, ?_⟩
  intro x
  let q : Q := Quotient.mk'' x
  refine ⟨q.out, ⟨q, rfl⟩, ?_⟩
  have hq : (Quotient.mk'' x : Q) = Quotient.mk'' q.out := (Quotient.out_eq' q).symm
  obtain ⟨v, hv⟩ := Quotient.exact hq
  exact ⟨v, hv⟩

/-- A free additive group action with finite orbit quotient admits a finite set of
representatives giving a unique group-element/representative decomposition. -/
theorem exists_finite_orbit_normal_form
    [IsCancelVAdd G X]
    (h : Finite (AddAction.orbitRel.Quotient G X)) :
    ∃ M : Set X,
      M.Finite ∧
        ∀ x : X,
          ∃! p : G × X,
            p.2 ∈ M ∧ p.1 +ᵥ p.2 = x := by
  let Q := AddAction.orbitRel.Quotient G X
  letI : Finite Q := h
  refine ⟨Set.range (fun q : Q => q.out), Set.finite_range _, ?_⟩
  intro x
  let q : Q := Quotient.mk'' x
  have hq : (Quotient.mk'' x : Q) = Quotient.mk'' q.out := (Quotient.out_eq' q).symm
  obtain ⟨v, hv⟩ := Quotient.exact hq
  refine ⟨⟨v, q.out⟩, ⟨⟨q, rfl⟩, hv⟩, ?_⟩
  rintro ⟨w, m⟩ ⟨hm, hwm⟩
  rcases hm with ⟨r, rfl⟩
  have hrq : r = q := by
    calc
      r = Quotient.mk'' r.out := (Quotient.out_eq' r).symm
      _ = Quotient.mk'' x := (Quotient.sound (show
        AddAction.orbitRel G X x r.out from
          ⟨w, hwm⟩)).symm
      _ = q := rfl
  subst r
  apply Prod.ext
  · exact IsCancelVAdd.right_cancel w v q.out (hwm.trans hv.symm)
  · rfl

end AddAction
