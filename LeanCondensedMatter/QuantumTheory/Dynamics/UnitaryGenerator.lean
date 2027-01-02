import LeanCondensedMatter.Math.OperatorTheory.Unbounded.UnitaryGenerator
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative

/-!
# Physical normalization on the domain of a unitary generator

On the domain of Mathlib's unitary group generator, the physical generator
acts as ℏ times the Stone generator. Membership in this domain is determined
by differentiability of the orbit and is independent of the normalization ℏ.
-/

namespace QuantumTheory

/-- For a unitary action the pointwise generator on a differentiable vector is
ℏ times the Stone generator. The domain is independent of the value of ℏ. -/
theorem physicalGenerator_eq_hbar_smul_unitaryGroupGenerator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ℏ : ℝ) (U : Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (x : (LinearPMap.unitaryGroupGenerator U).domain) :
    physicalGenerator ℏ U id (x : H) x.property =
      ℏ • LinearPMap.unitaryGroupGenerator U x := by
  unfold physicalGenerator
  change _ = ℏ • (Complex.I • U.infinitesimalGenerator id (x : H) x.property)
  rw [← Complex.coe_smul, smul_smul, mul_comm]

end QuantumTheory
