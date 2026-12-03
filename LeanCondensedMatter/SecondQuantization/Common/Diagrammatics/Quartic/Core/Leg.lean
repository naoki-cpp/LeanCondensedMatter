import LeanCondensedMatter.Combinatorics.FiniteIndex.Block
import Mathlib

set_option linter.style.header false

/-!
# Quartic leg indexing

Statistics-independent indexing of four-legged vertices, both by abstract vertex slots and by a
fixed enumeration of a finite vertex set.
-/

namespace SecondQuantization
namespace Common

variable {N : ℕ}

/-- A flattened position is a vertex slot together with a local leg. -/
noncomputable def orderedQuarticLegEquiv (n : ℕ) : Fin (2 * (2 * n)) ≃ Fin n × Fin 4 :=
  Combinatorics.FiniteIndex.blockEquiv (by ring)

/-- Reindex a vertex-indexed family of four local values into the canonical row-major
flattened quartic-leg order. -/
noncomputable def orderedQuarticLegFamily {α : Type*} {n : ℕ}
    (f : Fin n → Fin 4 → α) : Fin (2 * (2 * n)) → α :=
  fun p =>
    let vl := orderedQuarticLegEquiv n p
    f vl.1 vl.2

/-- The product of the canonical row-major flattened quartic-leg family is the ordered product
of the four-leg product at each vertex. -/
theorem prod_orderedQuarticLegFamily_eq_vertexProducts {α : Type*} [Monoid α]
    {n : ℕ} (f : Fin n → Fin 4 → α) :
    (List.ofFn (orderedQuarticLegFamily f)).prod =
      (List.ofFn (fun i => (List.ofFn (f i)).prod)).prod := by
  have h : 2 * (2 * n) = n * 4 := by ring
  rw [List.ofFn_congr h, List.ofFn_mul]
  simp only [orderedQuarticLegFamily, orderedQuarticLegEquiv,
    Combinatorics.FiniteIndex.blockEquiv_cast_mul_add h,
    List.prod_flatten, List.map_ofFn, Function.comp_def]

/-- The vertex slot containing an ordered flattened quartic leg. -/
noncomputable def flatVertexIndex (n : ℕ) (p : Fin (2 * (2 * n))) : Fin n :=
  (orderedQuarticLegEquiv n p).1

/-- The local leg index of an ordered flattened quartic leg. -/
noncomputable def flatLocalLeg (n : ℕ) (p : Fin (2 * (2 * n))) : Fin 4 :=
  (orderedQuarticLegEquiv n p).2

/-- Equivalence between ordered vertex slots and vertices of a finite vertex set. -/
noncomputable def quarticVertexEquiv (S : Finset (Fin N)) : Fin S.card ≃ (↥S) :=
  (finCongr (Fintype.card_coe S)).symm.trans (Fintype.equivFin (↥S)).symm

/-- A flattened position is a vertex of `S` together with a local leg. -/
noncomputable def quarticLegEquiv (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card)) ≃ (↥S) × Fin 4 :=
  (orderedQuarticLegEquiv S.card).trans ((quarticVertexEquiv S).prodCongr (Equiv.refl (Fin 4)))

/-- Vertex incident to a flattened quartic leg. -/
noncomputable def vertexOfLeg {S : Finset (Fin N)} (leg : Fin (2 * (2 * S.card))) : ↥S :=
  (quarticLegEquiv S leg).1

/-- Local leg index of a flattened quartic leg. -/
noncomputable def localLegOfLeg {S : Finset (Fin N)} (leg : Fin (2 * (2 * S.card))) : Fin 4 :=
  (quarticLegEquiv S leg).2

/-- Flatten a vertex and local leg index into the global leg index. -/
noncomputable def legOfVertexLocal {S : Finset (Fin N)} (v : ↥S) (l : Fin 4) :
    Fin (2 * (2 * S.card)) :=
  (quarticLegEquiv S).symm (v, l)

@[simp] theorem vertexOfLeg_legOfVertexLocal {S : Finset (Fin N)} (v : ↥S) (l : Fin 4) :
    vertexOfLeg (legOfVertexLocal v l) = v := by simp [vertexOfLeg, legOfVertexLocal]

@[simp] theorem localLegOfLeg_legOfVertexLocal {S : Finset (Fin N)} (v : ↥S) (l : Fin 4) :
    localLegOfLeg (legOfVertexLocal v l) = l := by simp [localLegOfLeg, legOfVertexLocal]

end Common

end SecondQuantization
