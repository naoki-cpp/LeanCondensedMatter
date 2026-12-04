import LeanCondensedMatter.Math.Algebra.ScalarExchange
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

/-- Ordered interaction-picture product of a finite quartic-vertex sequence. Coordinate zero is
the outermost/latest operator, matching the ordered-simplex convention used by Dyson expansion. -/
noncomputable def quarticVertexSequenceInteractionPicture
    (energy : Config → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (n : ℕ) (q : Fin n → QuarticVertexLabel Mode) (times : Fin n → ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  (List.ofFn (fun i : Fin n =>
    interactionPicture energy (quarticVertexOperator create annihilate (q i)) (times i))).prod

/-- A quartic interaction-picture vertex sequence built from ladder eigenoperators is its bare
ordered vertex product multiplied by the product of the scalar imaginary-time factors. -/
theorem quarticVertexSequenceInteractionPicture_eq_smul
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hcreate : ∀ τ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ τ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    ∀ (n : ℕ) (q : Fin n → QuarticVertexLabel Mode) (τ : Fin n → ℝ),
      quarticVertexSequenceInteractionPicture energy create annihilate n q τ =
        sequenceTimeFactor (quarticVertexTimeFactor ε) q τ •
          orderedOperatorProduct (quarticVertexOperator create annihilate) q := by
  intro n q τ
  simp only [quarticVertexSequenceInteractionPicture, interactionPicture,
    sequenceTimeFactor, orderedOperatorProduct]
  simp_rw [heisenbergEvolve_quarticVertexOperator energy ε create annihilate _ _
    (hcreate _) (hannihilate _)]
  exact ScalarExchange.prod_ofFn_smul _ _

/-- A finitely supported quartic interaction evolves as the finite sum of its bare vertices with
scalar vertex time factors, provided the ladder operators obey the stated free evolution laws. -/
theorem heisenbergEvolve_quarticInteractionOn_eq_sum
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (support : Finset (QuarticVertexLabel Mode)) (g : QuarticVertexLabel Mode → ℂ) (τ : ℝ)
    (hcreate : ∀ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    heisenbergEvolve energy τ (quarticInteractionOn support create annihilate g) =
      ∑ q : ↥support,
        (g q * quarticVertexTimeFactor ε q τ) • quarticVertexOperator create annihilate q := by
  classical
  have hinteraction :
      quarticInteractionOn support create annihilate g =
        ∑ q : ↥support, g q • quarticVertexOperator create annihilate q := by
    change (∑ q ∈ support, g q • quarticVertexOperator create annihilate q) = _
    rw [← Finset.sum_subtype support (fun _ => Iff.rfl)
      (fun q => g q • quarticVertexOperator create annihilate q)]
  rw [hinteraction, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_smul, heisenbergEvolve_quarticVertexOperator energy ε create annihilate
    (q : QuarticVertexLabel Mode) τ hcreate hannihilate]
  simp [smul_smul]

end
end Common
end SecondQuantization
