import LeanCondensedMatter.Math.Combinatorics.Order.StableEvents
import Mathlib.LinearAlgebra.Multilinear.Curry

set_option linter.style.header false

/-!
# Multilinear products in stable event order

Independent sums over the right family expand without commuting any factors.
-/

namespace Combinatorics

variable {α : Type*} [LinearOrder α]

/-- Multilinear product in stable event order. The external and interaction
operators need not commute. -/
noncomputable def timeOrderedVertexProduct
    (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    {m n : ℕ} (times : Fin m → α) (σ : Fin n → α) :
    ((Fin m ⊕ Fin n) → A) →ₘₗ[R] A :=
  MultilinearMap.domDomCongr (stableEventEquiv times σ)
    (MultilinearMap.mkPiAlgebraFin R _ A)

/-- Evaluate the multilinear product by reading the sorted events from left to right. -/
theorem timeOrderedVertexProduct_apply
    (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {m n : ℕ} (times : Fin m → α) (σ : Fin n → α)
    (f : (Fin m ⊕ Fin n) → A) :
    timeOrderedVertexProduct R A times σ f =
      ((stableEventOrder times σ).map f).prod := by
  rw [← ofFn_stableEventEquiv, List.map_ofFn]
  rfl

/-- Expanding a finite weighted interaction at every vertex of a stable
mixed-event product gives a sum over independent vertex labels. The
external factors remain fixed; no commutation of the algebra elements
is required. -/
theorem stableEventOrder_prod_sum
    {R A Label : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Fintype Label]
    {m n : ℕ} (times : Fin m → α) (σ : Fin n → α)
    (ext : Fin m → A) (vertex : Fin n → Label → A) (g : Label → R) :
    ((stableEventOrder times σ).map
      (Sum.elim ext (fun i => ∑ q : Label, g q • vertex i q))).prod =
      ∑ q : Fin n → Label, (∏ i, g (q i)) •
        ((stableEventOrder times σ).map
          (Sum.elim ext (fun i => vertex i (q i)))).prod := by
  classical
  let Q := (timeOrderedVertexProduct R A times σ).currySum ext
  have hQ (F : Fin n → A) :
      Q F = ((stableEventOrder times σ).map (Sum.elim ext F)).prod :=
    timeOrderedVertexProduct_apply R times σ _
  rw [← hQ, Q.map_sum (fun i q => g q • vertex i q)]
  apply Finset.sum_congr rfl
  intro q _
  rw [Q.map_smul_univ (fun i => g (q i)) (fun i => vertex i (q i))]
  simp only [RingHom.id_apply, hQ]

end Combinatorics
