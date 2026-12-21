import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Ring.GeomSum

set_option linter.style.header false

/-!
# Abstract Dyson self-energy

This module isolates the model-independent algebraic meaning of a self-energy from any particular
Born, self-consistent Born, interaction, or disorder construction.

At a fixed spectral parameter, `IsSelfEnergy G₀ G Σ` means that the dressed Green operator satisfies
both noncommutative Dyson orientations (Aoki et al., arXiv:1310.5329, §II.A.1.d, Eqs. (38)–(39);
only the product order is used here, not contour convolution):

```text
G = G₀ + G₀ Σ G,
G = G₀ + G Σ G₀.
```

Keeping both orientations in the abstract relation makes it stable under adjunction: the adjoint of
the left Dyson equation is the right Dyson equation for the adjointed data, and conversely. The
relation does not require inverses in its definition. When compatible two-sided inverses are
available, it recovers the conventional identity `Σ = G₀⁻¹ - G⁻¹`. Approximation schemes may
construct candidate self-energies without thereby asserting that a separately truncated Green
approximation satisfies the exact Dyson relation.
-/

namespace QuantumTheory
namespace Transport

variable {A : Type*}

/-- `selfEnergy` is a self-energy relating `freeGreen` and `dressedGreen` when both the left- and
right-oriented Dyson relations hold. -/
def IsSelfEnergy [Add A] [Mul A] (freeGreen dressedGreen selfEnergy : A) : Prop :=
  dressedGreen = freeGreen + freeGreen * selfEnergy * dressedGreen ∧
    dressedGreen = freeGreen + dressedGreen * selfEnergy * freeGreen

namespace IsSelfEnergy

/-- The left-oriented Dyson equation carried by an abstract self-energy relation. -/
theorem leftDyson [Add A] [Mul A]
    {freeGreen dressedGreen selfEnergy : A}
    (hself : IsSelfEnergy freeGreen dressedGreen selfEnergy) :
    dressedGreen = freeGreen + freeGreen * selfEnergy * dressedGreen :=
  hself.1

/-- The exact left Dyson increment, in its noncommutative product order. -/
theorem leftDyson_sub [AddCommGroup A] [Mul A] {F G σ : A} (h : IsSelfEnergy F G σ) :
    G - F = F * σ * G :=
  sub_eq_iff_eq_add'.mpr h.leftDyson

/-- The right-oriented Dyson equation carried by an abstract self-energy relation. -/
theorem rightDyson [Add A] [Mul A]
    {freeGreen dressedGreen selfEnergy : A}
    (hself : IsSelfEnergy freeGreen dressedGreen selfEnergy) :
    dressedGreen = freeGreen + dressedGreen * selfEnergy * freeGreen :=
  hself.2

/-- Iterating the left Dyson equation once leaves the exact dressed Green operator
at the right end of the quadratic remainder. No norm or convergence condition is needed. -/
theorem leftDyson_secondOrder [NonUnitalSemiring A] {F G σ : A} (h : IsSelfEnergy F G σ) :
    G = F + F * σ * F + F * σ * F * σ * G := by
  refine h.leftDyson.trans ?_
  simpa only [mul_add, mul_assoc, add_assoc] using congrArg (fun x => F + F * σ * x) h.leftDyson

/-- Exact finite truncation of the left-oriented Dyson recurrence with combined rung `Q`.
The order is `Q^k * F`, and the remainder ends in the actual dressed value `G`.
No two-sided equation, inverse, norm bound or infinite series is needed. -/
theorem eq_leftDyson_truncation [Ring A] {F G Q : A} (h : G = F + Q * G) (n : ℕ) :
    G = (∑ k ∈ Finset.range n, Q ^ k) * F + Q ^ n * G := by
  have hF : F = (1 - Q) * G := by
    simpa only [sub_mul, one_mul] using eq_sub_of_add_eq h.symm
  rw [hF, ← mul_assoc, geom_sum_mul_neg, sub_mul, one_mul, sub_add_cancel]

/-- The two-sided Dyson self-energy relation is preserved by adjunction. The two Dyson orientations
are exchanged because `star` reverses noncommutative multiplication order. -/
theorem star_closed [NonUnitalSemiring A] [StarRing A]
    {freeGreen dressedGreen selfEnergy : A}
    (hself : IsSelfEnergy freeGreen dressedGreen selfEnergy) :
    IsSelfEnergy (star freeGreen) (star dressedGreen) (star selfEnergy) := by
  constructor <;> apply star_injective <;> simp only [star_add, star_mul, star_star, ← mul_assoc]
  · exact hself.rightDyson
  · exact hself.leftDyson

/-- A Dyson self-energy follows from two-sided inverse equations for the free and dressed shifts
together with `freeShift = dressedShift + selfEnergy`. -/
theorem of_shift [Semiring A]
    {freeGreen dressedGreen selfEnergy freeShift dressedShift : A}
    (hfreeGreenShift : freeGreen * freeShift = 1)
    (hfreeShiftGreen : freeShift * freeGreen = 1)
    (hdressedShiftGreen : dressedShift * dressedGreen = 1)
    (hdressedGreenShift : dressedGreen * dressedShift = 1)
    (hshift : freeShift = dressedShift + selfEnergy) :
    IsSelfEnergy freeGreen dressedGreen selfEnergy := by
  constructor
  · calc
      dressedGreen = freeGreen * (freeShift * dressedGreen) := by
        rw [← mul_assoc, hfreeGreenShift, one_mul]
      _ = freeGreen + freeGreen * selfEnergy * dressedGreen := by
        rw [hshift, add_mul, hdressedShiftGreen, mul_add, mul_one, ← mul_assoc]
  · calc
      dressedGreen = (dressedGreen * freeShift) * freeGreen := by
        rw [mul_assoc, hfreeShiftGreen, mul_one]
      _ = freeGreen + dressedGreen * selfEnergy * freeGreen := by
        rw [hshift, mul_add, hdressedGreenShift, add_mul, one_mul]

/-- For two-sided inverses, the two-sided Dyson relation is equivalent to the inverse-difference
definition of self-energy. -/
theorem iff_eq_inverse_sub_inverse [Ring A]
    {freeGreen dressedGreen selfEnergy freeInverse dressedInverse : A}
    (hfreeLeft : freeInverse * freeGreen = 1)
    (hfreeRight : freeGreen * freeInverse = 1)
    (hdressedLeft : dressedInverse * dressedGreen = 1)
    (hdressedRight : dressedGreen * dressedInverse = 1) :
    IsSelfEnergy freeGreen dressedGreen selfEnergy ↔
      selfEnergy = freeInverse - dressedInverse := by
  rw [eq_sub_iff_add_eq']
  constructor
  · intro hself
    have h := congrArg (fun x : A => freeInverse * x * dressedInverse) hself.leftDyson
    simp only [mul_add, add_mul, ← mul_assoc, hfreeLeft, one_mul] at h
    simpa only [mul_assoc, hdressedRight, mul_one] using h.symm
  · exact fun h => of_shift hfreeRight hfreeLeft hdressedLeft hdressedRight h.symm

end IsSelfEnergy

end Transport
end QuantumTheory
