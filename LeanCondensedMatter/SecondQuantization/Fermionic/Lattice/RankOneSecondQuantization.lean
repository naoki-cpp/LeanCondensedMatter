import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.MatrixUnit
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Diagonal
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.RankOne
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.DiscreteLattice
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.NumberOperator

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
    rw [Finsupp.matrixUnit_apply]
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

/-- Second quantization of a diagonal one-particle operator sums its coefficients over the
occupied modes. Real coefficients give the occupation-energy free Hamiltonian. -/
theorem occupationConjugate_dGamma_diagonalOperator [Finite Site] (a : Site → ℂ) :
    AlgebraicFock.occupationConjugate
        (Finsupp.basisSingleOne : Module.Basis Site ℂ (Site →₀ ℂ))
        (AlgebraicFock.dGamma ((Site →₀ ℂ)) (Finsupp.diagonalOperator a)) =
      Finsupp.diagonalOperator (fun n : Occupation Site => ∑ i ∈ n, a i) := by
  classical
  letI : Fintype Site := Fintype.ofFinite Site
  rw [Finsupp.diagonalOperator_eq_sum_matrixUnit]
  change AlgebraicFock.occupationConjugate _
    (AlgebraicFock.dGammaLinear ((Site →₀ ℂ)) (∑ i, a i • Finsupp.matrixUnit i i)) = _
  simp only [map_sum, map_smul, AlgebraicFock.dGammaLinear_apply,
    occupationConjugate_dGamma_matrixUnit]
  apply Common.linearMap_ext_basisState
  intro n
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.diagonalOperator_single]
  change (∑ i, a i • numberOperator i (Common.basisState n)) =
    (∑ i ∈ n, a i) • Common.basisState n
  have hnumber : (∑ i, a i • numberOperator i (Common.basisState n)) =
      ∑ i, if i ∈ n then a i • Common.basisState n else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simpa only [SecondQuantization.Fermionic.basisState, smul_ite, smul_zero] using
      congrArg (fun v => a i • v) (numberOperator_basisState i n)
  rw [hnumber]
  have hfilter : (Finset.univ : Finset Site).filter (fun i => i ∈ n) = n := by
    ext i
    simp
  rw [← Finset.sum_filter, hfilter, Finset.sum_smul]

end
end Lattice
end Fermionic
end SecondQuantization
