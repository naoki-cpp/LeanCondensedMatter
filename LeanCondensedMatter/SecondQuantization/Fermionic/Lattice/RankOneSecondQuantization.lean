import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.RankOne
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.DiscreteLattice
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence

set_option linter.style.header false

/-!
# Lattice rank-one second-quantization adapter

This module specializes the basis-independent algebraic rank-one theorem to lattice matrix units.
The generic `dGamma_dualRankOne` theorem is owned upstream by `Fermionic.AlgebraicFock`, with the
rank-one one-particle map represented directly by Mathlib's `LinearMap.smulRight`.
-/

namespace SecondQuantization
namespace Fermionic
namespace Lattice

noncomputable section

open scoped BigOperators

variable {Site : Type*}

/-- The second quantization of a lattice matrix unit factors into creation and annihilation fields. -/
theorem dGamma_matrixUnit (x y : Site) :
    AlgebraicFock.dGamma ((Site →₀ ℂ)) (Finsupp.matrixUnit x y) =
      (AlgebraicFock.create ((Site →₀ ℂ)) (latticeKet x)).comp
        (AlgebraicFock.annihilateDual ((Site →₀ ℂ)) (Finsupp.lapply y)) := by
  have h : Finsupp.matrixUnit x y =
      (Finsupp.lapply y : Module.Dual ℂ (Site →₀ ℂ)).smulRight (latticeKet x) := by
    apply LinearMap.ext
    intro ψ
    change Finsupp.single x (ψ y) = (ψ y) • Finsupp.single x 1
    exact (Finsupp.smul_single_one x (ψ y)).symm
  rw [h]
  exact AlgebraicFock.dGamma_dualRankOne
    ((Site →₀ ℂ)) (latticeKet x) (Finsupp.lapply y)

variable [LinearOrder Site]

/-- Lattice matrix units become occupation-basis creation-annihilation bilinears for
arbitrary site sets, before any finite-dimensional bounded transport. -/
theorem occupationConjugate_dGamma_matrixUnit (x y : Site) :
    AlgebraicFock.occupationConjugate
        (Finsupp.basisSingleOne : Module.Basis Site ℂ (Site →₀ ℂ))
        (AlgebraicFock.dGamma ((Site →₀ ℂ)) (Finsupp.matrixUnit x y)) =
      (create x).comp (annihilate y) := by
  rw [dGamma_matrixUnit]
  have hConj := map_mul
    (AlgebraicFock.occupationConjugate
      (Finsupp.basisSingleOne : Module.Basis Site ℂ (Site →₀ ℂ)))
    (AlgebraicFock.create ((Site →₀ ℂ)) (latticeKet x))
    (AlgebraicFock.annihilateDual ((Site →₀ ℂ)) (Finsupp.lapply y))
  simp only [Module.End.mul_eq_comp] at hConj
  rw [hConj]
  have hx :
      (Finsupp.basisSingleOne : Module.Basis Site ℂ (Site →₀ ℂ)) x =
        latticeKet x := rfl
  have hy :
      (Finsupp.basisSingleOne : Module.Basis Site ℂ (Site →₀ ℂ)).coord y =
        (Finsupp.lapply y : Module.Dual ℂ (Site →₀ ℂ)) := by
    ext ψ
    rfl
  rw [← hx, ← hy, AlgebraicFock.occupationConjugate_create,
    AlgebraicFock.occupationConjugate_annihilateDual]

end
end Lattice
end Fermionic
end SecondQuantization
