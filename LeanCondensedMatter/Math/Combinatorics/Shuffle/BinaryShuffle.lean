import Mathlib.Data.Fintype.BigOperators

set_option linter.style.header false

/-!
# Binary order-preserving shuffles

`BinaryShuffle m n` records an interleaving of `m` left slots and `n` right slots while preserving
both internal orders. Constructors add the outermost slot, matching the recursive structure used by
ordered-simplex shuffle integrals.
-/

namespace Combinatorics

/-- An order-preserving interleaving of `m` left slots and `n` right slots.

The constructors add the outermost slot. Thus a positive-dimensional shuffle is uniquely classified
by whether its outermost slot comes from the left or the right input. -/
inductive BinaryShuffle : ℕ → ℕ → Type
  | nil : BinaryShuffle 0 0
  | consLeft {m n : ℕ} : BinaryShuffle m n → BinaryShuffle (m + 1) n
  | consRight {m n : ℕ} : BinaryShuffle m n → BinaryShuffle m (n + 1)
  deriving DecidableEq

namespace BinaryShuffle

/-- The unique shuffle with no left slots. -/
def allRight : (n : ℕ) → BinaryShuffle 0 n
  | 0 => .nil
  | n + 1 => .consRight (allRight n)

/-- The unique shuffle with no right slots. -/
def allLeft : (m : ℕ) → BinaryShuffle m 0
  | 0 => .nil
  | m + 1 => .consLeft (allLeft m)

/-- Every shuffle with no left slots is the all-right shuffle. -/
theorem eq_allRight : ∀ {n : ℕ} (σ : BinaryShuffle 0 n), σ = allRight n
  | 0, .nil => rfl
  | _ + 1, .consRight σ => congrArg consRight (eq_allRight σ)

/-- Every shuffle with no right slots is the all-left shuffle. -/
theorem eq_allLeft : ∀ {m : ℕ} (σ : BinaryShuffle m 0), σ = allLeft m
  | 0, .nil => rfl
  | _ + 1, .consLeft σ => congrArg consLeft (eq_allLeft σ)

/-- Shuffles with no left slots form a singleton type. -/
def zeroLeftEquiv (n : ℕ) : BinaryShuffle 0 n ≃ Unit where
  toFun _ := ()
  invFun _ := allRight n
  left_inv σ := (eq_allRight σ).symm
  right_inv _ := rfl

/-- Shuffles with no right slots form a singleton type. -/
def zeroRightEquiv (m : ℕ) : BinaryShuffle m 0 ≃ Unit where
  toFun _ := ()
  invFun _ := allLeft m
  left_inv σ := (eq_allLeft σ).symm
  right_inv _ := rfl

/-- A positive-dimensional binary shuffle is classified by the side of its outermost slot. -/
def outerEquiv (m n : ℕ) :
    BinaryShuffle (m + 1) (n + 1) ≃
      BinaryShuffle m (n + 1) ⊕ BinaryShuffle (m + 1) n where
  toFun
    | .consLeft σ => Sum.inl σ
    | .consRight σ => Sum.inr σ
  invFun
    | Sum.inl σ => .consLeft σ
    | Sum.inr σ => .consRight σ
  left_inv := by
    intro σ
    cases σ <;> rfl
  right_inv := by
    intro σ
    cases σ <;> rfl

end BinaryShuffle
end Combinatorics
