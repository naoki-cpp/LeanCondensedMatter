import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Imaginary-time evolution of ordered field products

A vertex can be any ordered family of creation and annihilation fields. The scalar
evolution of its product is determined by the sum of the individual energy shifts,
independently of the number of fields or particle statistics.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Mode Config Label : Type*} {r : ℕ}

/-- Scalar imaginary-time factor of an ordered family of ladder fields. -/
noncomputable def vertexTimeFactor (ε : Mode → ℝ)
    (legs : Label → Fin r → FieldLabel Mode) (q : Label) (τ : ℝ) : ℂ :=
  Complex.exp ((τ : ℂ) * (FieldLabel.totalEnergyShift ε (legs q) : ℂ))

/-- The scalar time factor of each vertex is continuous. -/
theorem continuous_vertexTimeFactor (ε : Mode → ℝ)
    (legs : Label → Fin r → FieldLabel Mode) (q : Label) :
    Continuous (vertexTimeFactor ε legs q) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)

/-- A vertex assembled from ladder eigenoperators evolves with the total energy shift
of its ordered fields. The number of fields is arbitrary. -/
theorem heisenbergEvolve_fieldProduct
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (legs : Label → Fin r → FieldLabel Mode) (q : Label) (τ : ℝ)
    (hcreate : ∀ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    heisenbergEvolve energy τ
        (orderedOperatorProduct (fun l : FieldLabel Mode => l.ladderOperator create annihilate)
          (legs q)) =
      vertexTimeFactor ε legs q τ •
        orderedOperatorProduct (fun l : FieldLabel Mode => l.ladderOperator create annihilate)
          (legs q) := by
  exact heisenbergEvolve_prod_ofFn_eq_smul energy τ
    (fun l => (legs q l).ladderOperator create annihilate)
    (fun l => (legs q l).energyShift ε) (fun l => by
      generalize legs q l = field
      cases field with
      | creation i => exact hcreate i
      | annihilation i =>
          simpa only [FieldLabel.ladderOperator, FieldLabel.energyShift,
            Complex.ofReal_neg, mul_neg, neg_mul] using hannihilate i)

end
end Common
end SecondQuantization
