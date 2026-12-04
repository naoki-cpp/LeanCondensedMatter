import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.Quartic
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.DysonExpansion

set_option linter.style.header false

/-!
# Quartic Dyson sequence helpers

Statistics-independent scalar and ordered-simplex identities used when a quartic Dyson expansion is
resolved into fixed vertex-label sequences. Particle-statistics-specific layers provide the concrete
interaction operators whose Dyson coefficients consume these helpers.
-/

namespace SecondQuantization
namespace Common

noncomputable section

variable {Mode Config : Type*}

/-- The scalar time factor of a fixed vertex sequence is jointly continuous. -/
theorem continuous_quarticVertexSequenceTimeFactor {n : ℕ}
    (ε : Mode → ℝ) (q : Fin n → QuarticVertexLabel Mode) :
    Continuous (quarticVertexSequenceTimeFactor ε q) := by
  unfold quarticVertexSequenceTimeFactor quarticVertexTimeFactor
  exact continuous_finsetProd _ fun i _ =>
    Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_apply i))).mul continuous_const)

/-- Scalar coefficient of one fixed vertex-label sequence in a quartic Dyson expansion. -/
noncomputable def quarticDysonSequenceCoeff {n : ℕ}
    (ε : Mode → ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (q : Fin n → QuarticVertexLabel Mode) (t : ℝ) : ℂ :=
  ((-1 : ℂ) ^ n * ∏ i, g (q i)) *
    intervalIntegral.orderedSimplexIntegral n t (quarticVertexSequenceTimeFactor ε q)

/-- The finite-order Dyson coefficient of a finitely supported quartic interaction is the sum over
support-valued vertex sequences of their scalar ordered-simplex coefficients multiplying the
corresponding bare vertex products. This is statistics-independent once the ladder operators obey
the stated free imaginary-time eigenoperator laws. -/
theorem dysonCoeff_quarticInteractionOn_eq_sum
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (support : Finset (QuarticVertexLabel Mode)) (g : QuarticVertexLabel Mode → ℂ)
    (hcreate : ∀ τ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ τ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    ∀ (n : ℕ) (t : ℝ),
      dysonCoeff energy (quarticInteractionOn support create annihilate g) n t =
        ∑ q : Fin n → ↥support,
          quarticDysonSequenceCoeff ε g
              (fun i => (q i : QuarticVertexLabel Mode)) t •
            quarticVertexSequenceOperator create annihilate
              (fun i => (q i : QuarticVertexLabel Mode)) := by
  classical
  exact dysonCoeff_eq_sum_sequences energy (quarticInteractionOn support create annihilate g)
    (fun q : ↥support => quarticVertexOperator create annihilate q)
    (fun q : ↥support => quarticVertexTimeFactor ε q) (fun q : ↥support => g q)
    (fun q => Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const))
    (fun τ => heisenbergEvolve_quarticInteractionOn_eq_sum energy ε create annihilate
      support g τ (hcreate τ) (hannihilate τ))

/-- On a finite mode type, the quartic Dyson coefficient is the sum over all vertex-label
sequences of the statistics-independent scalar ordered-simplex coefficient times the bare vertex
product. -/
theorem dysonCoeff_quarticInteraction_eq_sum [Fintype Mode]
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (g : QuarticVertexLabel Mode → ℂ)
    (hcreate : ∀ τ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ τ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i)
    (n : ℕ) (t : ℝ) :
    dysonCoeff energy (quarticInteraction create annihilate g) n t =
      ∑ q : Fin n → QuarticVertexLabel Mode,
        quarticDysonSequenceCoeff ε g q t •
          quarticVertexSequenceOperator create annihilate q := by
  classical
  refine dysonCoeff_eq_sum_sequences energy (quarticInteraction create annihilate g)
    (quarticVertexOperator create annihilate) (quarticVertexTimeFactor ε) g
    (fun q => Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)) ?_ n t
  intro τ
  change heisenbergEvolve energy τ (quarticInteraction create annihilate g) = _
  unfold quarticInteraction quarticInteractionOn
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_smul, heisenbergEvolve_quarticVertexOperator energy ε create annihilate
    q τ (hcreate τ) (hannihilate τ)]
  simp [smul_smul]

end
end Common
end SecondQuantization
