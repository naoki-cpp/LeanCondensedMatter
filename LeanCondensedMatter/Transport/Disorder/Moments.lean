import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Finite
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option linter.style.header false

/-!
# Finite-disorder moments and centering

This module owns the finite second-moment map shared by Born and SCBA transport
approximations, together with the explicit centering property used by first-Born averaging.
The second moment is constructed canonically as a bounded complex-linear operator on bounded
operators; its finite-average formula and adjoint compatibility are theorems rather than supplied
data.

No resolvent, Born closure, self-consistency, or thermodynamic-limit structure is introduced here.
-/

namespace QuantumTheory
namespace Transport

open scoped BigOperators

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Normalized finite second-moment map `X ↦ E[Vω X Vω]`, represented canonically as a
bounded complex-linear map on bounded operators. This is exact finite-ensemble data and carries no
Born or self-consistency approximation. -/
noncomputable def secondMoment :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ensemble.average (fun ω =>
    (ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H))
      (ensemble.impurityPotential ω).1 (ensemble.impurityPotential ω).1)

/-- Weighted second moment `E[uω²]` of a supplied real scalar impurity amplitude. -/
noncomputable def scalarSecondMomentStrength (amplitude : Ω → ℝ) : ℂ :=
  ensemble.average (fun ω => (amplitude ω : ℂ) ^ 2)

/-- The second-moment map is the normalized finite operator average `E[Vω X Vω]`. -/
theorem secondMoment_eq_average
    (kernel : H →L[ℂ] H) :
    ensemble.secondMoment kernel =
      ensemble.average (fun ω =>
        (ensemble.impurityPotential ω).1 * kernel *
          (ensemble.impurityPotential ω).1) := by
  simp [secondMoment, average, LinearMap.finiteWeightedAverage,
    LinearMap.finiteWeightedSum_apply]

/-- Right multiplication by a fixed scalar commutes with the ensemble average. -/
theorem average_mul_const (f : Ω → ℂ) (k : ℂ) :
    ensemble.average (fun ω => f ω * k) = ensemble.average f * k := by
  simp [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply,
    Finset.sum_mul, mul_assoc]

/-- The raw pair moment of two real impurity coordinates. For centered coordinates
it is the covariance (no centering is assumed here). -/
noncomputable def scalarPairMoment {S : Type*} (u : Ω → S → ℝ) (a b : S) : ℂ :=
  ensemble.average (fun ω => (u ω a : ℂ) * (u ω b : ℂ))

/-- A site-diagonal scalar pair moment reduces the canonical second-moment operation to
a weighted sum of local compressions. Site fibers need not have rank one. -/
theorem secondMoment_eq_diagonal_site_sum {S : Type*} [Fintype S] [DecidableEq S]
    (P : S → H →L[ℂ] H) (u : Ω → S → ℝ) (variance : ℝ)
    (hV : ∀ ω, (ensemble.impurityPotential ω).1 = ∑ a, (u ω a : ℂ) • P a)
    (hpair : ∀ a b, ensemble.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (M : H →L[ℂ] H) :
    ensemble.secondMoment M = ∑ a, (variance : ℂ) • (P a * M * P a) := by
  let z := fun (a b : S) (ω : Ω) => (u ω a : ℂ) * u ω b
  let T := fun a b => P a * M * P b
  have hv : (fun ω => (ensemble.impurityPotential ω).1 * M * (ensemble.impurityPotential ω).1) =
      ∑ a, ∑ b, fun ω => z a b ω • T a b := by
    funext ω
    simp only [hV, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, Finset.smul_sum, smul_smul, T, z]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  have ha (a b) : ensemble.average (fun ω => z a b ω • T a b) =
      ensemble.scalarPairMoment u a b • T a b := by
    simp only [z, scalarPairMoment, average, LinearMap.finiteWeightedAverage,
      LinearMap.finiteWeightedSum_apply, Finset.sum_smul, smul_smul, smul_eq_mul]
  rw [secondMoment_eq_average, hv]
  simp only [map_sum, ha, hpair, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, T]

/-- For scalar local disorder the canonical second-moment map on a rank-one site
block multiplies it by the scalar pair moment. The vectors can carry extra internal
degrees of freedom and need not form a complete basis. -/
theorem secondMoment_rankOne_of_eigenvectors
    {S : Type*} (u : Ω → S → ℝ) (a b : S) (v w : H)
    (hv : ∀ ω, (ensemble.impurityPotential ω).1 v = (u ω a : ℂ) • v)
    (hw : ∀ ω, (ensemble.impurityPotential ω).1 w = (u ω b : ℂ) • w) :
    ensemble.secondMoment (InnerProductSpace.rankOne ℂ v w) =
      ensemble.scalarPairMoment u a b • InnerProductSpace.rankOne ℂ v w := by
  have h (ω : Ω) :
      (ensemble.impurityPotential ω).1 * InnerProductSpace.rankOne ℂ v w *
          (ensemble.impurityPotential ω).1 =
        ((u ω a : ℂ) * (u ω b : ℂ)) • InnerProductSpace.rankOne ℂ v w := by
    ext x
    simp only [mul_apply_eq_comp, smul_apply, InnerProductSpace.rankOne_apply,
      map_smul, hv, smul_smul]
    have hadj := ContinuousLinearMap.adjoint_inner_right
      (ensemble.impurityPotential ω).1 w x
    have hreal : (starRingEnd ℂ) (u ω b : ℂ) = (u ω b : ℂ) := by simp
    rw [← ContinuousLinearMap.star_eq_adjoint, (ensemble.impurityPotential ω).2.star_eq,
      hw, inner_smul_left, hreal] at hadj
    rw [hadj]
    congr 1
    ring
  rw [secondMoment_eq_average]
  simp only [h, scalarPairMoment, average, LinearMap.finiteWeightedAverage,
    LinearMap.finiteWeightedSum_apply, Finset.sum_smul, smul_smul, smul_eq_mul]

/-- The raw second-moment map is bounded by the mean squared potential norm.
Neither centering nor a uniform potential bound is needed. -/
theorem norm_secondMoment_le :
    ‖ensemble.secondMoment‖ ≤
      ∑ ω, ensemble.probability ω * ‖(ensemble.impurityPotential ω).1‖ ^ 2 := by
  refine LinearMap.norm_finiteWeightedAverage_le_sum_of_forall ensemble.probability
    ensemble.probability_nonneg _ _ fun ω => ?_
  rw [sq]
  exact ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ _ _ _

/-- The second-moment map preserves signed imaginary quadratic-form nonpositivity. -/
theorem secondMoment_dissipative
    (γ : ℝ) (kernel : H →L[ℂ] H)
    (hkernel : ∀ ψ : H, γ * (inner ℂ ψ (kernel ψ)).im ≤ 0) (ψ : H) :
    γ * (inner ℂ ψ (ensemble.secondMoment kernel ψ)).im ≤ 0 := by
  rw [ensemble.secondMoment_eq_average]
  change γ * (inner ℂ ψ ((∑ ω, (ensemble.probability ω : ℂ) •
    ((ensemble.impurityPotential ω).1 * kernel * (ensemble.impurityPotential ω).1)) ψ)).im ≤ 0
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, Complex.im_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_nonpos
  intro ω _
  let V := (ensemble.impurityPotential ω).1
  have hV : IsSelfAdjoint V := (ensemble.impurityPotential ω).2
  have hinner : inner ℂ ψ (V (kernel (V ψ))) = inner ℂ (V ψ) (kernel (V ψ)) := by
    simpa only [← ContinuousLinearMap.star_eq_adjoint, hV.star_eq] using
      (ContinuousLinearMap.adjoint_inner_right V ψ (kernel (V ψ)))
  change γ * (ensemble.probability ω * (inner ℂ ψ (V (kernel (V ψ)))).im) ≤ 0
  rw [hinner, mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (ensemble.probability_nonneg ω) (hkernel (V ψ))

/-- For scalar impurities the entire second-moment map is `E[uω²] • id`.
The coefficient is a raw second moment; the amplitudes need not be centered. -/
theorem secondMoment_eq_scalarSecondMomentStrength_smul_id
    (amplitude : Ω → ℝ)
    (hscalar : ∀ ω, (ensemble.impurityPotential ω).1 =
      (amplitude ω : ℂ) • (1 : H →L[ℂ] H)) :
    ensemble.secondMoment =
      ensemble.scalarSecondMomentStrength amplitude • ContinuousLinearMap.id ℂ (H →L[ℂ] H) := by
  apply ContinuousLinearMap.ext
  intro kernel
  rw [ensemble.secondMoment_eq_average, smul_apply, ContinuousLinearMap.id_apply]
  simp only [hscalar, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
    scalarSecondMomentStrength, average, LinearMap.finiteWeightedAverage,
    LinearMap.finiteWeightedSum_apply, smul_eq_mul, pow_two, Finset.sum_smul]

/-- The second-moment map preserves adjoints because every impurity potential is
self-adjoint and every ensemble weight is real. -/
theorem secondMoment_star
    (kernel : H →L[ℂ] H) :
    ensemble.secondMoment (star kernel) =
      star (ensemble.secondMoment kernel) := by
  rw [secondMoment_eq_average, secondMoment_eq_average]
  simp only [average, ← LinearMap.finiteWeightedAverage_star]
  apply congrArg ensemble.average
  funext ω
  simp [star_mul, (ensemble.impurityPotential ω).2.star_eq, mul_assoc]

/-- Right equivariance of the second-moment map. If every impurity potential commutes with a
bounded operator, that operator can be moved through the right side of the second-moment action. -/
theorem secondMoment_mul_of_commutes
    (kernel right : H →L[ℂ] H)
    (hcommute : ∀ ω, Commute (ensemble.impurityPotential ω).1 right) :
    ensemble.secondMoment kernel * right =
      ensemble.secondMoment (kernel * right) := by
  rw [ensemble.secondMoment_eq_average, ensemble.secondMoment_eq_average]
  let v := fun ω => (ensemble.impurityPotential ω).1
  calc
    _ = ensemble.average (fun ω => (v ω * kernel * v ω) * right) :=
      LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
        ((LinearMap.mul ℂ (H →L[ℂ] H)).flip right) (fun ω => v ω * kernel * v ω)
    _ = _ := congrArg ensemble.average (funext fun ω => by
      simpa only [mul_assoc] using congrArg (fun a => v ω * kernel * a) (hcommute ω).eq)

/-- Left equivariance of the second-moment map. If every impurity potential commutes with a
bounded operator, that operator can be moved through the left side of the second-moment action. -/
theorem mul_secondMoment_of_commutes
    (left kernel : H →L[ℂ] H)
    (hcommute : ∀ ω, Commute (ensemble.impurityPotential ω).1 left) :
    left * ensemble.secondMoment kernel =
      ensemble.secondMoment (left * kernel) := by
  apply star_injective
  rw [star_mul, ← secondMoment_star, ← secondMoment_star, star_mul]
  apply ensemble.secondMoment_mul_of_commutes
  intro ω
  simpa only [(ensemble.impurityPotential ω).2.star_eq] using (hcommute ω).star_star

/-- Exact centered-disorder property `E[Vω] = 0`. The second moment is computed canonically and is
not stored as additional data. -/
def IsCentered : Prop :=
  ensemble.average (fun ω => (ensemble.impurityPotential ω).1) = 0

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
