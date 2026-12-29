import Mathlib.Algebra.Order.BigOperators.Group.Finset
import LeanCondensedMatter.Math.LinearAlgebra.FiniteCollision
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Angular kernels and their moments

A finite family of directions carries a weighted kernel. Its zeroth,
first, and traceless second coordinate moments determine the action of the
collision operator on the first two nonconstant angular modes. These moment
identities are explicit hypotheses on the kernel and direction family.

For signed coordinate axes, the dot product takes only three values, and
these weighted moments can be computed exactly in arbitrary finite dimension.
-/

namespace AngularKernel

open scoped BigOperators

/-- Second Legendre polynomial, with the scattering cosine in `[-1,1]`. -/
noncomputable def legendreP2 (μ : ℝ) : ℝ := (3 * μ ^ 2 - 1) / 2

/-- Quadrupole-to-dipole loss ratio. For positive rates this is the ratio of
momentum to quadrupole relaxation times. -/
noncomputable def angularRateRatio (I₁ I₂ : ℝ) (_h₁ : I₁ ≠ 0) : ℝ := I₂ / I₁

variable {Ω : Type*} [Fintype Ω]

/-- If every pair carries at least weight `m`, a symmetric kernel dissipates
the mean-zero angular modes at rate at least `card Ω * m`. This is a uniform
gap estimate, not a claim that the degree-two loss rate bounds every mode. -/
theorem sum_mul_finiteCollision_le_of_lower_bound (kernel : Ω → Ω → ℝ)
    (h : ∀ p q, kernel p q = kernel q p) (f : Ω → ℝ)
    (hmean : (∑ p, f p) = 0) {m : ℝ} (hm : ∀ p q, m ≤ kernel p q) :
    (∑ p, f p * finiteCollision kernel f p) ≤
      -((Fintype.card Ω : ℝ) * m) * ∑ p, f p ^ 2 := by
  let S := ∑ p, f p ^ 2
  have hcross (p : Ω) : (∑ q, 2 * f q * f p) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hmean, mul_zero, zero_mul]
  have hpoint (p : Ω) : (∑ q, (f q - f p) ^ 2) = S + (Fintype.card Ω : ℝ) * f p ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, sub_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have hvariance : (∑ p, ∑ q, (f q - f p) ^ 2) = 2 * (Fintype.card Ω : ℝ) * S := by
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    change (Fintype.card Ω : ℝ) * S + (Fintype.card Ω : ℝ) * S = _
    ring
  have hlo : m * (∑ p, ∑ q, (f q - f p) ^ 2) ≤
      ∑ p, ∑ q, kernel p q * (f q - f p) ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_right (hm p q) (sq_nonneg _)
  rw [hvariance] at hlo
  have hd := two_mul_sum_mul_finiteCollision_eq_neg_sum_sq kernel h f
  change _ ≤ -((Fintype.card Ω : ℝ) * m) * S
  nlinarith


/-- Traceless coordinate-quadratic mode, the finite analogue of degree two. -/
noncomputable def quadrupoleMode
    (direction : Ω → Fin 3 → ℝ) (i j : Fin 3) (p : Ω) : ℝ :=
  direction p i * direction p j - (if i = j then (1 / 3 : ℝ) else 0)

/-- Moment data for a finite angular kernel. Rotationally invariant scattering
is expected to produce these identities; they are assumed, not inferred from
the kernel alone. `firstCoefficient` and `secondCoefficient` are gain moments. -/
structure AngularKernelMoments (Ω : Type*) [Fintype Ω] where
  /-- Unit direction associated with each finite index. -/
  direction : Ω → Fin 3 → ℝ
  /-- Every direction has unit Euclidean norm. -/
  unit_direction : ∀ p, ∑ i, direction p i ^ 2 = 1
  /-- Nonnegative transition weight from one direction to another. -/
  kernel : Ω → Ω → ℝ
  /-- The transition weights are nonnegative. -/
  kernel_nonneg : ∀ p q, 0 ≤ kernel p q
  /-- Zeroth angular gain moment. -/
  totalRate : ℝ
  /-- Coordinate-linear angular gain coefficient. -/
  firstCoefficient : ℝ
  /-- Coordinate-quadratic angular gain coefficient. -/
  secondCoefficient : ℝ
  total_moment : ∀ p, ∑ q, kernel p q = totalRate
  first_moment : ∀ p i,
    ∑ q, kernel p q * direction q i = firstCoefficient * direction p i
  second_moment : ∀ p i j,
    ∑ q, kernel p q * (direction q i * direction q j) =
      (totalRate - secondCoefficient) / 3 * (if i = j then (1 : ℝ) else 0) +
        secondCoefficient * (direction p i * direction p j)

namespace AngularKernelMoments

variable (data : AngularKernelMoments Ω)

/-- Loss rate of the coordinate mode. -/
def momentumRate : ℝ := data.totalRate - data.firstCoefficient

/-- Loss rate of the traceless quadratic mode. -/
def degreeTwoRate : ℝ := data.totalRate - data.secondCoefficient

/-- The coordinate mode is an eigenfunction of the collision action. -/
theorem collision_coordinate (p : Ω) (i : Fin 3) :
    finiteCollision data.kernel (fun q => data.direction q i) p =
      -data.momentumRate * data.direction p i := by
  rw [finiteCollision_eq, data.first_moment, data.total_moment, momentumRate, neg_sub, sub_mul]

/-- The traceless quadratic mode is an eigenfunction of the collision action. -/
theorem collision_quadrupole (p : Ω) (i j : Fin 3) :
    finiteCollision data.kernel (quadrupoleMode data.direction i j) p =
      -data.degreeTwoRate * quadrupoleMode data.direction i j p := by
  rw [finiteCollision_eq, data.total_moment, degreeTwoRate, neg_sub]
  simp only [quadrupoleMode, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, data.second_moment p i j, data.total_moment p]
  split_ifs <;> ring

/-- Under a symmetric kernel the quadrupole test function has the same rate
in the dual equation for an arbitrary angular density. Symmetry is not part
of the moment assumptions: it is needed to transfer the collision action. -/
theorem sum_collision_quadrupole (h : ∀ p q, data.kernel p q = data.kernel q p)
    (f : Ω → ℝ) (i j : Fin 3) :
    (∑ p, quadrupoleMode data.direction i j p * finiteCollision data.kernel f p) =
      -data.degreeTwoRate * ∑ p, quadrupoleMode data.direction i j p * f p := by
  rw [sum_mul_finiteCollision_eq_sum_finiteCollision_mul data.kernel h]
  simp_rw [data.collision_quadrupole, mul_assoc, ← Finset.mul_sum]

/-- Legendre losses for any grid satisfying the moment equations. In particular
the weights need not be a function of the scattering cosine. -/
theorem lossRates_eq_legendre (p : Ω) :
    data.momentumRate = ∑ q, data.kernel p q *
      (1 - ∑ k, data.direction p k * data.direction q k) ∧
    data.degreeTwoRate = ∑ q, data.kernel p q *
      (1 - legendreP2 (∑ k, data.direction p k * data.direction q k)) := by
  let μ (q : Ω) := ∑ k, data.direction p k * data.direction q k
  have proj (f : Ω → ℝ) :
      ∑ q, data.kernel p q * (f q * μ q) =
        ∑ k, data.direction p k * ∑ q, data.kernel p q * (f q * data.direction q k) := by
    simp only [μ, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have unit (a : ℝ) : ∑ k, data.direction p k * (a * data.direction p k) = a := by
    simp_rw [mul_left_comm (data.direction p _) a, ← sq, ← Finset.mul_sum, data.unit_direction, mul_one]
  have h₁ := proj (fun _ => 1)
  simp only [one_mul, data.first_moment, unit] at h₁
  have cross (k : Fin 3) :
      ∑ q, data.kernel p q * (μ q * data.direction q k) =
        (data.degreeTwoRate / 3 + data.secondCoefficient) * data.direction p k := by
    simp_rw [mul_comm (μ _) (data.direction _ k)]
    rw [proj (fun q => data.direction q k)]
    simp only [data.second_moment, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [← mul_assoc data.secondCoefficient, unit]
    unfold AngularKernelMoments.degreeTwoRate
    ring
  have h₂ := proj μ
  simp_rw [cross, unit] at h₂
  constructor
  · simp only [momentumRate, mul_sub, mul_one, Finset.sum_sub_distrib, data.total_moment]
    exact congrArg (data.totalRate - ·) h₁.symm
  · have h (q : Ω) : data.kernel p q * (1 - legendreP2 (μ q)) =
        3 / 2 * (data.kernel p q - data.kernel p q * (μ q * μ q)) := by unfold legendreP2; ring
    change _ = ∑ q, data.kernel p q * (1 - legendreP2 (μ q))
    simp_rw [h, ← Finset.mul_sum, Finset.sum_sub_distrib, h₂, data.total_moment]
    unfold degreeTwoRate
    ring

/-- The strict upper bound follows from the squared forward-scattering gap. -/
theorem momentumRate_pos_and_degreeTwoRate_lt (p : Ω) (h₂pos : 0 < data.degreeTwoRate) :
    0 < data.momentumRate ∧ data.degreeTwoRate < 3 * data.momentumRate := by
  let μ (q : Ω) := ∑ k, data.direction p k * data.direction q k
  obtain ⟨h₁, h₂⟩ := data.lossRates_eq_legendre p
  have gap : 0 < ∑ q, data.kernel p q * (1 - μ q) ^ 2 := by
    have hn (q : Ω) (_ : q ∈ Finset.univ) := mul_nonneg (data.kernel_nonneg p q) (sq_nonneg (1 - μ q))
    refine lt_of_le_of_ne (Finset.sum_nonneg hn) fun hz => h₂pos.ne (h₂.trans ?_).symm
    refine Finset.sum_eq_zero fun q hq => ?_
    change data.kernel p q * (1 - legendreP2 (μ q)) = 0
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz.symm q hq) with h | h
    · rw [h, zero_mul]
    · rw [← sub_eq_zero.mp (sq_eq_zero_iff.mp h)]
      norm_num [legendreP2]
  have bound : data.degreeTwoRate < 3 * data.momentumRate := by
    rw [h₁, h₂, ← sub_pos, Finset.mul_sum, ← Finset.sum_sub_distrib]
    convert mul_pos (by norm_num : (0 : ℝ) < 3 / 2) gap using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp [μ, legendreP2]; ring
  exact ⟨by linarith, bound⟩

/-- The ratio of loss rates is strictly between zero and three whenever the
degree-two mode relaxes on a nonempty angular grid. -/
theorem momentumRate_pos_and_angularRateRatio_mem_Ioo (p : Ω) (h₂pos : 0 < data.degreeTwoRate) :
    0 < data.momentumRate ∧
      angularRateRatio data.momentumRate data.degreeTwoRate
        (data.momentumRate_pos_and_degreeTwoRate_lt p h₂pos).1.ne' ∈ Set.Ioo 0 3 := by
  obtain ⟨hpos, bound⟩ := data.momentumRate_pos_and_degreeTwoRate_lt p h₂pos
  exact ⟨hpos, div_pos h₂pos hpos, (div_lt_iff₀ hpos).mpr bound⟩

end AngularKernelMoments

/-! ## Signed coordinate-axis kernels -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed unit coordinate vector associated with an axis and a sign. -/
def signedAxisDirection (p : ι × Fin 2) (i : ι) : ℝ :=
  if p.1 = i then (if p.2 = 0 then 1 else -1) else 0

/-- Dot product between two signed coordinate vectors. -/
def signedAxisCosine (p q : ι × Fin 2) : ℝ :=
  ∑ i, signedAxisDirection p i * signedAxisDirection q i

theorem signedAxisCosine_eq (p q : ι × Fin 2) :
    signedAxisCosine p q = if p.1 = q.1 then
      (if p.2 = q.2 then 1 else -1) else 0 := by
  rcases p with ⟨a, s⟩
  rcases q with ⟨b, t⟩
  rw [signedAxisCosine, Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst b
      fin_cases s <;> fin_cases t <;> simp [signedAxisDirection]
    · simp [signedAxisDirection, hab, Ne.symm hab]
  · intro i _ hi
    simp [signedAxisDirection, Ne.symm hi]
  · simp

theorem signedAxis_unit (p : ι × Fin 2) :
    ∑ i, signedAxisDirection p i ^ 2 = 1 := by
  simpa [signedAxisCosine, pow_two] using signedAxisCosine_eq p p

omit [Fintype ι] in
theorem signedAxisDirection_rev (p : ι × Fin 2) (i : ι) :
    signedAxisDirection (p.1, p.2.rev) i = -signedAxisDirection p i := by
  rcases p with ⟨a, s⟩
  fin_cases s <;> by_cases h : a = i <;>
    norm_num [signedAxisDirection, Fin.rev, h]

/-- Every weighted sum decomposes into the orthogonal-channel background and corrections
at the parallel and antiparallel vectors. -/
theorem signedAxis_sum_weighted (W : ℝ → ℝ) (p : ι × Fin 2) (f : ι × Fin 2 → ℝ) :
    (∑ q, W (signedAxisCosine p q) * f q) =
      W 0 * (∑ q, f q) + (W 1 - W 0) * f p +
        (W (-1) - W 0) * f (p.1, p.2.rev) := by
  have h (q : ι × Fin 2) :
      W (signedAxisCosine p q) * f q =
        W 0 * f q + (if q = p then (W 1 - W 0) * f q else 0) +
          (if q = (p.1, p.2.rev) then (W (-1) - W 0) * f q else 0) := by
    rcases p with ⟨a, s⟩
    rcases q with ⟨b, t⟩
    by_cases hab : a = b
    · subst b
      fin_cases s <;> fin_cases t <;>
        norm_num [signedAxisCosine_eq, Fin.rev] <;> ring
    · simp [signedAxisCosine_eq, hab, Ne.symm hab]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem signedAxis_sum_direction (i : ι) :
    ∑ q : ι × Fin 2, signedAxisDirection q i = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro a _
  by_cases h : a = i <;> simp [Fin.sum_univ_two, signedAxisDirection, h]

theorem signedAxis_sum_direction_mul (i j : ι) :
    ∑ q : ι × Fin 2, signedAxisDirection q i * signedAxisDirection q j =
      if i = j then 2 else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · by_cases hij : i = j <;>
      norm_num [Fin.sum_univ_two, signedAxisDirection, hij]
  · intro a _ ha
    simp [signedAxisDirection, ha]
  · simp

/-- The total gain rate in any finite dimension. -/
theorem signedAxis_total_moment (W : ℝ → ℝ) (p : ι × Fin 2) :
    ∑ q, W (signedAxisCosine p q) =
      W 1 + W (-1) + (2 * (Fintype.card ι : ℝ) - 2) * W 0 := by
  have h := signedAxis_sum_weighted W p (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [h]
  ring

/-- First coordinate gain moment. -/
theorem signedAxis_first_moment (W : ℝ → ℝ) (p : ι × Fin 2) (i : ι) :
    ∑ q, W (signedAxisCosine p q) * signedAxisDirection q i =
      (W 1 - W (-1)) * signedAxisDirection p i := by
  rw [signedAxis_sum_weighted W p (fun q => signedAxisDirection q i),
    signedAxis_sum_direction, mul_zero, zero_add, signedAxisDirection_rev]
  ring

/-- Second coordinate gain moment, without any division by dimension. -/
theorem signedAxis_second_moment (W : ℝ → ℝ) (p : ι × Fin 2) (i j : ι) :
    ∑ q, W (signedAxisCosine p q) * (signedAxisDirection q i * signedAxisDirection q j) =
      2 * W 0 * (if i = j then 1 else 0) +
        (W 1 + W (-1) - 2 * W 0) * (signedAxisDirection p i * signedAxisDirection p j) := by
  rw [signedAxis_sum_weighted W p
    (fun q => signedAxisDirection q i * signedAxisDirection q j),
    signedAxis_sum_direction_mul, signedAxisDirection_rev, signedAxisDirection_rev]
  split_ifs <;> ring

end AngularKernel
