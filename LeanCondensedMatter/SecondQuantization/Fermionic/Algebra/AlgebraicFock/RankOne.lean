import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.Annihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization

set_option linter.style.header false

/-!
# Rank-one operators on algebraic fermionic Fock space

For a one-particle vector `f` and algebraic dual vector `d`, the rank-one map
`g ↦ d(g) f` second-quantizes to the number-conserving bilinear `a†(f) a(d)`.
The proof uses the fermionic CAR and the creation commutator, as in Dereziński,
arXiv:math-ph/0511030, §5.7, Theorems 17(2) and 18(4). Algebraic contraction
by a dual vector requires neither finite dimensionality nor an inner product.
-/

namespace SecondQuantization
namespace Fermionic
namespace AlgebraicFock

noncomputable section

variable (𝓗₁ : Type*) [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]

/-- The second quantization of an algebraic rank-one map contracts first, then creates. -/
theorem dGamma_dualRankOne (f : 𝓗₁) (d : Module.Dual ℂ 𝓗₁) :
    dGamma 𝓗₁ (d.smulRight f) =
      create 𝓗₁ f * annihilateDual 𝓗₁ d := by
  refine dGamma_eq_of_oneParticle_mul 𝓗₁ (fun c => by
    simp [annihilateDual]) ?_
  intro g Ψ
  change create 𝓗₁ f (annihilateDual 𝓗₁ d (create 𝓗₁ g Ψ)) =
    create 𝓗₁ (d g • f) Ψ + create 𝓗₁ g (create 𝓗₁ f (annihilateDual 𝓗₁ d Ψ))
  rw [annihilateDual_create_apply, map_sub, map_smul, map_smul, LinearMap.smul_apply]
  have h := LinearMap.congr_fun (create_comp_add_swap 𝓗₁ f g) (annihilateDual 𝓗₁ d Ψ)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at h
  rw [eq_neg_of_add_eq_zero_left h, sub_neg_eq_add]

end
end AlgebraicFock
end Fermionic
end SecondQuantization
