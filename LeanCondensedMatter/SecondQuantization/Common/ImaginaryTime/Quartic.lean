import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
import LeanCondensedMatter.SecondQuantization.Common.Interaction.Quartic
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Imaginary-time evolution of generic quartic interactions

The quartic interaction constructors are owned by `Common.Interaction.Quartic`. This module contains
the generic diagonal Heisenberg-evolution results for quartic vertices.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Mode Config : Type*}

/-- Scalar imaginary-time factor carried by one quartic vertex. -/
noncomputable def quarticVertexTimeFactor (ε : Mode → ℝ)
    (q : QuarticVertexLabel Mode) (τ : ℝ) : ℂ :=
  Complex.exp ((τ : ℂ) * (FieldLabel.totalEnergyShift ε (quarticLocalLeg q) : ℂ))

/-- The scalar imaginary-time factor of a quartic vertex is continuous. -/
theorem continuous_quarticVertexTimeFactor (ε : Mode → ℝ) (q : QuarticVertexLabel Mode) :
    Continuous (quarticVertexTimeFactor ε q) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)

/-- A quartic vertex assembled from ladder eigenoperators evolves with their total energy shift. -/
theorem heisenbergEvolve_quarticVertexOperator
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (q : QuarticVertexLabel Mode) (τ : ℝ)
    (hcreate : ∀ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    heisenbergEvolve energy τ (quarticVertexOperator create annihilate q) =
      quarticVertexTimeFactor ε q τ • quarticVertexOperator create annihilate q := by
  unfold quarticVertexTimeFactor
  exact heisenbergEvolve_prod_ofFn_eq_smul energy τ
    (fun l : Fin 4 => quarticLocalLegOperator create annihilate q l)
    (fun l => (quarticLocalLeg q l).energyShift ε) (fun l => by
      change heisenbergEvolve energy τ ((quarticLocalLeg q l).ladderOperator create annihilate) =
        Complex.exp ((τ : ℂ) * ((quarticLocalLeg q l).energyShift ε : ℂ)) •
          (quarticLocalLeg q l).ladderOperator create annihilate
      generalize quarticLocalLeg q l = field
      cases field with
      | creation i => exact hcreate i
      | annihilation i =>
          simpa only [FieldLabel.ladderOperator, FieldLabel.energyShift,
            Complex.ofReal_neg, mul_neg, neg_mul] using hannihilate i)

end
end Common
end SecondQuantization
