import LeanCondensedMatter.Math.OperatorTheory.Unbounded.LowerResolvent
import LeanCondensedMatter.Math.OperatorTheory.Spectral.EigenvectorFamily

set_option linter.style.header false

/-!
# Eigenbasis from a compact resolvent

The positive inverse `R = (A - a I)⁻¹` is injective, so its nonzero eigenvectors
span densely. The index includes one vector per dimension of each eigenspace.
-/

namespace LinearPMap

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {a m : ℝ}

/-- A compact lower resolvent gives a Hilbert basis of domain eigenvectors.
Each resolvent eigenvalue `r` contributes energy `a + 1/r` with its multiplicity. -/
theorem exists_eigenbasis_of_isCompactOperator_lowerResolvent
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m)
    (hR : IsCompactOperator (lowerResolvent A hA ha hm)) :
    ∃ b : HilbertBasis (EigenvectorIndex (lowerResolvent A hA ha hm)) ℂ H,
      ∀ i, lowerResolvent A hA ha hm (b i) = (i.1.1 : ℂ) • b i ∧
        ∃ x : A.domain, (x : H) = b i ∧ A x = ((a + i.1.1⁻¹ : ℝ) : ℂ) • b i := by
  have hs := (lowerResolvent_isPositive hA ha hm).isSelfAdjoint.isSymmetric
  have hbot : (Submodule.span ℂ (Set.range (eigenvectorFamily hR)))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure, orthogonal_closure_span_eigenvectorFamily hR hs,
      Module.End.eigenspace_zero, LinearMap.ker_eq_bot]
    exact lowerResolvent_injective hA ha hm
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot (orthonormal_eigenvectorFamily hR hs) hbot, ?_⟩
  intro i
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  let v := eigenvectorFamily hR i
  have he : lowerResolvent A hA ha hm v = (i.1.1 : ℂ) • v := apply_eigenvectorFamily hR i
  let y := (i.1.1 : ℂ)⁻¹ • v
  have hy : lowerResolvent A hA ha hm y = v := by
    unfold y
    rw [ContinuousLinearMap.map_smul, he, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr i.1.2)]
  refine ⟨he, ⟨_, lowerResolvent_mem_domain hA ha hm y⟩, hy, ?_⟩
  rw [sub_eq_iff_eq_add.mp (apply_sub_smul_lowerResolvent hA ha hm y), hy,
    Complex.ofReal_add, Complex.ofReal_inv, add_smul]
  exact add_comm _ _

end LinearPMap
