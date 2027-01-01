import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.QuantumTheory.Dynamics.Free
import LeanCondensedMatter.Math.OperatorTheory.DiagonalExpectation
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Exact finite disorder ensembles

This module introduces the finite probabilistic layer used before any weak-disorder or
thermodynamic-limit approximation. A finite ensemble consists of a clean bounded Hamiltonian,
a self-adjoint impurity potential for each configuration, and a normalized nonnegative weight.

For every configuration the exact Hamiltonian is `Hω = H₀ + Vω`. Scalar and operator-valued
ensemble averages are finite weighted sums kept outside the configuration-wise response. The raw second-moment map
`X ↦ E[Vω X Vω]` and explicit centering property are computed from these weights
and operators, not stored as independent inputs.

No Gaussian law, independence assumption, Born approximation, disorder expansion, trace per unit
volume, or infinite-volume limit is introduced here.
-/

namespace QuantumTheory

open scoped BigOperators
open LinearResponse

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact finite disorder data on a bounded Hilbert-space Hamiltonian. -/
structure FiniteDisorderEnsemble [Fintype Ω] where
  /-- Clean bounded self-adjoint Hamiltonian. -/
  baseHamiltonian : Observable H
  /-- Bounded self-adjoint impurity potential in each finite configuration. -/
  impurityPotential : Ω → Observable H
  /-- The normalized, nonnegative law on configurations. -/
  law : Convexity.StdSimplex ℝ Ω

namespace FiniteDisorderEnsemble

variable [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Exact configuration Hamiltonian `Hω = H₀ + Vω`. -/
noncomputable def configurationHamiltonian (ω : Ω) : Observable H :=
  ⟨ensemble.baseHamiltonian.1 + (ensemble.impurityPotential ω).1, by
    exact ensemble.baseHamiltonian.2.add (ensemble.impurityPotential ω).2⟩

/-- Configuration-wise bounded free system with a common positive reduced Planck constant. -/
noncomputable def configurationSystem
    (hbar : ℝ) (hbar_pos : 0 < hbar) (ω : Ω) : BoundedFreeSystem H where
  hamiltonian := ensemble.configurationHamiltonian ω
  hbar := hbar
  hbar_pos := hbar_pos

/-- Exact normalized finite disorder averaging for any complex module. -/
noncomputable def average {E : Type*} [AddCommMonoid E] [Module ℂ E] :
    (Ω → E) →ₗ[ℂ] E :=
  LinearMap.finiteWeightedAverage ensemble.law.weights

/-- A complex-linear map can be applied either before or after finite disorder averaging. -/
theorem map_average {E F : Type*} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
    (f : E →ₗ[ℂ] F) (response : Ω → E) :
    f (ensemble.average response) = ensemble.average (fun ω => f (response ω)) :=
  LinearMap.map_finiteWeightedSum _ f response

/-- Normalization makes the finite disorder average fix constant families. -/
@[simp]
theorem average_const {E : Type*} [AddCommMonoid E] [Module ℂ E] (value : E) :
    ensemble.average (fun _ => value) = value :=
  LinearMap.finiteWeightedAverage_const ensemble.law.weights ensemble.law.total_of_fintype value

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Uniform bound on the averaged impurity commutator. -/
theorem norm_average_impurity_lie_le
    (Y : Ω → H →L[ℂ] H) (M D : ℝ)
    (hV : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (hY : ∀ ω, ‖Y ω‖ ≤ D) :
    ‖ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, Y ω⁆)‖ ≤ 2 * M * D :=
  ensemble.law.norm_finiteWeightedAverage_le_of_forall _ _
    (fun ω => norm_lie_le_of_le _ _ (hV ω) (hY ω))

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
          (ensemble.impurityPotential ω).1) :=
  ensemble.map_average (ContinuousLinearMap.apply ℂ _ kernel).toLinearMap _

/-- The averaged double commutator with a sandwiched impurity is determined by
the second-moment map alone. The deterministic factors need not be unitary. -/
theorem average_doubleCommutator_eq_secondMoment (P Q A : H →L[ℂ] H) :
    let V := fun ω => (ensemble.impurityPotential ω).1
    ensemble.average (fun ω =>
      V ω * (P * V ω * Q * A - A * (P * V ω * Q)) -
        (P * V ω * Q * A - A * (P * V ω * Q)) * V ω) =
      ensemble.secondMoment P * Q * A - ensemble.secondMoment (A * P) * Q -
        P * ensemble.secondMoment (Q * A) + A * P * ensemble.secondMoment Q := by
  intro V
  have hmap (B X C : H →L[ℂ] H) :
      ensemble.average (fun ω => B * (V ω * X * V ω) * C) =
        B * ensemble.secondMoment X * C := by
    rw [ensemble.secondMoment_eq_average]
    exact (ensemble.map_average (ContinuousLinearMap.mulLeftRight ℂ _ B C).toLinearMap _).symm
  have hsplit :
      (fun ω => V ω * (P * V ω * Q * A - A * (P * V ω * Q)) -
        (P * V ω * Q * A - A * (P * V ω * Q)) * V ω) =
      (fun ω => 1 * (V ω * P * V ω) * (Q * A)) -
      (fun ω => 1 * (V ω * (A * P) * V ω) * Q) -
      (fun ω => P * (V ω * (Q * A) * V ω) * 1) +
      (fun ω => (A * P) * (V ω * Q * V ω) * 1) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, one_mul, mul_one, mul_sub, sub_mul, mul_assoc]
    abel
  rw [hsplit, map_add, map_sub, map_sub, hmap, hmap, hmap, hmap]
  simp only [one_mul, mul_one, mul_assoc]

/-- Matrix elements of the second moment of a rank-one operator are raw impurity pair moments. -/
theorem inner_secondMoment_rankOne (x u v y : H) :
    inner ℂ x (ensemble.secondMoment (InnerProductSpace.rankOne ℂ u v) y) =
      ensemble.average (fun ω =>
        inner ℂ x ((ensemble.impurityPotential ω).1 u) *
          inner ℂ v ((ensemble.impurityPotential ω).1 y)) := by
  let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
  change L (ensemble.secondMoment (InnerProductSpace.rankOne ℂ u v)) = _
  rw [ensemble.secondMoment_eq_average]
  refine (ensemble.map_average L.toLinearMap _).trans ?_
  apply congrArg ensemble.average
  funext ω
  change inner ℂ x (((ensemble.impurityPotential ω).1 *
    InnerProductSpace.rankOne ℂ u v * (ensemble.impurityPotential ω).1) y) = _
  simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, map_smul, inner_smul_right,
    mul_comm]

/-- The diagonal quadratic form of the second moment is a spectral sum weighted by impurity intensities. -/
theorem inner_secondMoment_of_diagonal
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (X : H →L[ℂ] H) (d : ι → ℂ)
    (hdiag : ∀ i, X (b i) = d i • b i) (v : H) :
    inner ℂ v (ensemble.secondMoment X v) =
      ∑ m, d m * ((∑ ω, ensemble.law.weights ω *
        ‖inner ℂ (b m) ((ensemble.impurityPotential ω).1 v)‖ ^ 2 : ℝ) : ℂ) := by
  have h (ω : Ω) :
      inner ℂ v (((ensemble.impurityPotential ω).1 * X * (ensemble.impurityPotential ω).1) v) =
        ∑ m, d m * ((‖inner ℂ (b m) ((ensemble.impurityPotential ω).1 v)‖ ^ 2 : ℝ) : ℂ) := by
    let V := (ensemble.impurityPotential ω).1
    change inner ℂ v (V (X (V v))) = _
    rw [← (ensemble.impurityPotential ω).2.isSymmetric.apply_clm]
    exact b.inner_map_eq_sum_of_diagonal (X : H →ₗ[ℂ] H) d hdiag (V v)
  rw [ensemble.secondMoment_eq_average]
  simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply,
    sum_apply, smul_apply, inner_sum, inner_smul_right, h, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The raw pair moment of two real impurity coordinates. For centered coordinates
it is the covariance (no centering is assumed here). -/
noncomputable def scalarPairMoment {S : Type*} (u : Ω → S → ℝ) (a b : S) : ℂ :=
  ensemble.average (fun ω => (u ω a : ℂ) * (u ω b : ℂ))

private theorem average_smul_operator (u : Ω → ℂ) (A : H →L[ℂ] H) :
    ensemble.average (fun ω => u ω • A) = ensemble.average u • A :=
  (ensemble.map_average (LinearMap.id.smulRight A) u).symm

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
    rw [hV, Finset.sum_mul, Fintype.sum_mul_sum]
    simp only [Finset.sum_apply, smul_mul_assoc, mul_smul_comm, smul_smul, T, z, mul_comm]
  change ∀ a b, ensemble.average (z a b) = _ at hpair
  rw [secondMoment_eq_average, hv]
  simp only [map_sum, average_smul_operator, hpair, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, T]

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
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne,
      InnerProductSpace.rankOne_comp, (ensemble.impurityPotential ω).2.adjoint_eq, hv, hw]
    simp only [map_smul, smul_apply, map_smulₛₗ, Complex.conj_ofReal, smul_smul, mul_comm]
  rw [secondMoment_eq_average]
  simp only [h, scalarPairMoment, average_smul_operator]

/-- The raw second-moment map is bounded by the mean squared potential norm.
Neither centering nor a uniform potential bound is needed. -/
theorem norm_secondMoment_le :
    ‖ensemble.secondMoment‖ ≤
      ∑ ω, ensemble.law.weights ω * ‖(ensemble.impurityPotential ω).1‖ ^ 2 := by
  refine LinearMap.norm_finiteWeightedAverage_le_sum_of_forall ensemble.law.weights
    ensemble.law.nonneg _ _ fun ω => ?_
  rw [sq]
  exact ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ _ _ _

/-- The second-moment map preserves signed imaginary quadratic-form nonpositivity. -/
theorem secondMoment_dissipative
    (γ : ℝ) (kernel : H →L[ℂ] H)
    (hkernel : ∀ ψ : H, γ * (inner ℂ ψ (kernel ψ)).im ≤ 0) (ψ : H) :
    γ * (inner ℂ ψ (ensemble.secondMoment kernel ψ)).im ≤ 0 := by
  rw [ensemble.secondMoment_eq_average]
  change γ * (inner ℂ ψ ((∑ ω, (ensemble.law.weights ω : ℂ) •
    ((ensemble.impurityPotential ω).1 * kernel * (ensemble.impurityPotential ω).1)) ψ)).im ≤ 0
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, Complex.im_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_nonpos
  intro ω _
  let V := (ensemble.impurityPotential ω).1
  change γ * (ensemble.law.weights ω * (inner ℂ ψ (V (kernel (V ψ)))).im) ≤ 0
  rw [← (ensemble.impurityPotential ω).2.isSymmetric.apply_clm ψ (kernel (V ψ)), mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (ensemble.law.weights_nonneg ω) (hkernel (V ψ))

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
    scalarSecondMomentStrength, pow_two, average_smul_operator]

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

/-- The finite second-moment map respects the left and right actions of operators
that commute pointwise with the impurity potentials. The two operators need not commute
with each other, and the kernel is arbitrary. -/
theorem mul_secondMoment_mul_of_commutes
    (left kernel right : H →L[ℂ] H)
    (hleft : ∀ ω, Commute (ensemble.impurityPotential ω).1 left)
    (hright : ∀ ω, Commute (ensemble.impurityPotential ω).1 right) :
    left * ensemble.secondMoment kernel * right =
      ensemble.secondMoment (left * kernel * right) := by
  let v := fun ω => (ensemble.impurityPotential ω).1
  let f : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    ((LinearMap.mul ℂ _).flip right).comp ((LinearMap.mul ℂ _) left)
  rw [ensemble.secondMoment_eq_average, ensemble.secondMoment_eq_average]
  change f (ensemble.average (fun ω => v ω * kernel * v ω)) = _
  rw [ensemble.map_average]
  apply congrArg ensemble.average
  funext ω
  change left * (v ω * kernel * v ω) * right = v ω * (left * kernel * right) * v ω
  calc
    _ = (left * v ω) * kernel * (v ω * right) := by simp only [mul_assoc]
    _ = (v ω * left) * kernel * (right * v ω) := by rw [← (hleft ω).eq, (hright ω).eq]
    _ = _ := by simp only [mul_assoc]

/-- Exact centered-disorder property `E[Vω] = 0`. The second moment is computed canonically and is
not stored as additional data. -/
def IsCentered : Prop :=
  ensemble.average (fun ω => (ensemble.impurityPotential ω).1) = 0

/-- Mean potential of the finite ensemble, self-adjoint since the weights are real. -/
def meanPotential : Observable H :=
  ⟨ensemble.average (fun ω => (ensemble.impurityPotential ω).1), by
    change star (ensemble.average (fun ω => (ensemble.impurityPotential ω).1)) = _
    simp only [average, ← LinearMap.finiteWeightedAverage_star]
    apply congrArg ensemble.average
    funext ω
    exact (ensemble.impurityPotential ω).2.star_eq⟩

/-- Absorb the mean potential into the reference Hamiltonian and subtract it
from each impurity, preserving the law and all microscopic Hamiltonians. -/
def centered : FiniteDisorderEnsemble (H := H) (Ω := Ω) where
  baseHamiltonian := ⟨ensemble.baseHamiltonian.1 + ensemble.meanPotential.1,
    ensemble.baseHamiltonian.2.add ensemble.meanPotential.2⟩
  impurityPotential ω := ⟨(ensemble.impurityPotential ω).1 - ensemble.meanPotential.1,
    (ensemble.impurityPotential ω).2.sub ensemble.meanPotential.2⟩
  law := ensemble.law

@[simp] theorem centered_isCentered : ensemble.centered.IsCentered := by
  let V := fun ω => (ensemble.impurityPotential ω).1
  change ensemble.average (V - fun _ => ensemble.average V) = 0
  rw [map_sub, average_const, sub_self]

@[simp] theorem centered_configurationHamiltonian (ω : Ω) :
    ensemble.centered.configurationHamiltonian ω = ensemble.configurationHamiltonian ω := by
  apply Subtype.ext
  change ensemble.baseHamiltonian.1 + ensemble.meanPotential.1 +
    ((ensemble.impurityPotential ω).1 - ensemble.meanPotential.1) =
      ensemble.baseHamiltonian.1 + (ensemble.impurityPotential ω).1
  abel

/-- Exact disorder average of a two-operator insertion with a fixed middle vertex. -/
noncomputable def averagedOperatorInsertion
    (left right : Ω → H →L[ℂ] H) (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.average (fun ω => left ω * vertex * right ω)

/-- Connected disorder insertion, centered separately in both operator factors. -/
noncomputable def connectedOperatorInsertion
    (left right : Ω → H →L[ℂ] H) (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.average (fun ω =>
    (left ω - ensemble.average left) * vertex *
      (right ω - ensemble.average right))

/-- Exact two-operator decomposition. The correction is the covariance of the two operator
families, with their noncommutative order and the middle vertex preserved. -/
theorem averagedOperatorInsertion_eq_mean_add_connected
    (left right : Ω → H →L[ℂ] H) (vertex : H →L[ℂ] H) :
    ensemble.averagedOperatorInsertion left right vertex =
      ensemble.average left * vertex * ensemble.average right +
        ensemble.connectedOperatorInsertion left right vertex := by
  let B : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    (LinearMap.mul ℂ (H →L[ℂ] H)).comp
      ((LinearMap.mul ℂ (H →L[ℂ] H)).flip vertex)
  exact LinearMap.finiteWeightedSum_bilinear_eq_mean_add_centered
    (fun ω => (ensemble.law.weights ω : ℂ))
    (by exact_mod_cast ensemble.law.total_of_fintype) B left right

/-- The fluctuation potential contributes the covariance, with the deterministic
mean insertion removed in the original operator order. -/
theorem centered_secondMoment (X : H →L[ℂ] H) :
    ensemble.centered.secondMoment X =
      ensemble.secondMoment X - ensemble.meanPotential.1 * X * ensemble.meanPotential.1 := by
  rw [secondMoment_eq_average, secondMoment_eq_average]
  exact (sub_eq_iff_eq_add'.mpr (ensemble.averagedOperatorInsertion_eq_mean_add_connected
    (fun ω => (ensemble.impurityPotential ω).1) (fun ω => (ensemble.impurityPotential ω).1) X)).symm

/-- Normalized third absolute operator-norm moment of the finite impurity ensemble. -/
noncomputable def impurityThirdNormMoment : ℝ :=
  ∑ ω, ensemble.law.weights ω * ‖(ensemble.impurityPotential ω).1‖ ^ 3

end FiniteDisorderEnsemble

/-- Minimal bounded charge-symmetry interface used by the Ward bridge. Besides commuting
with the clean Hamiltonian, the charge must act equivariantly on both sides of the canonical exact
second moment. Pointwise commutation with each impurity potential is a sufficient, but not required,
condition. -/
structure ChargeSymmetry {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (H₀ : A) (C₂ : A →L[ℂ] A) (charge : A) : Prop where
  baseHamiltonian_commute : Commute H₀ charge
  secondMoment_mul_charge :
    ∀ X, C₂ X * charge = C₂ (X * charge)
  charge_mul_secondMoment :
    ∀ X, charge * C₂ X = C₂ (charge * X)

variable [Fintype Ω]

/-- Pointwise commutation of every impurity potential with the charge is sufficient for the
second-moment equivariance required by `ChargeSymmetry`. -/
theorem ChargeSymmetry.of_impurityPotential_commute
    {ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)}
    {charge : H →L[ℂ] H}
    (hbase : Commute ensemble.baseHamiltonian.1 charge)
    (himpurity : ∀ ω, Commute (ensemble.impurityPotential ω).1 charge) :
    ChargeSymmetry ensemble.baseHamiltonian.1 ensemble.secondMoment charge where
  baseHamiltonian_commute := hbase
  secondMoment_mul_charge := fun kernel =>
    by simpa only [one_mul] using
      ensemble.mul_secondMoment_mul_of_commutes 1 kernel charge (fun _ => Commute.one_right _) himpurity
  charge_mul_secondMoment := fun kernel =>
    by simpa only [mul_one] using
      ensemble.mul_secondMoment_mul_of_commutes charge kernel 1 himpurity (fun _ => Commute.one_right _)

/-- The identity is a charge symmetry for every Hamiltonian and kernel. -/
theorem ChargeSymmetry.one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (H₀ : A) (C₂ : A →L[ℂ] A) :
    ChargeSymmetry H₀ C₂ 1 :=
  ⟨Commute.one_right _, fun _ => by simp, fun _ => by simp⟩

end

end QuantumTheory
