import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Finite angular kernels and their moments

A finite family of directions carries a weighted kernel. Its zeroth,
first, and traceless second coordinate moments determine the action of the
collision operator on the first two nonconstant angular modes. These moment
identities are explicit hypotheses on the kernel and direction family.

For signed coordinate axes, the dot product takes only three values, and
these weighted moments can be computed exactly in arbitrary finite dimension.
-/

namespace FiniteAngularKernel

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- Gain-minus-loss action of a finite angular scattering kernel. -/
def angularCollision (kernel : Ω → Ω → ℝ) (f : Ω → ℝ) (p : Ω) : ℝ :=
  ∑ q, kernel p q * (f q - f p)

theorem angularCollision_eq (kernel : Ω → Ω → ℝ) (f : Ω → ℝ) (p : Ω) :
    angularCollision kernel f p =
      (∑ q, kernel p q * f q) - (∑ q, kernel p q) * f p := by
  simp [angularCollision, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- Multiplying an angular mode by a constant commutes with finite scattering. -/
theorem angularCollision_const_mul
    (kernel : Ω → Ω → ℝ) (c : ℝ) (f : Ω → ℝ) (p : Ω) :
    angularCollision kernel (fun q => c * f q) p =
      c * angularCollision kernel f p := by
  simp only [angularCollision, ← mul_sub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- If a finite kernel has constant row sum and the gain operator acts by a scalar,
the gain-minus-loss operator acts by the difference of the two coefficients. -/
theorem angularCollision_of_gain (kernel : Ω → Ω → ℝ) (f : Ω → ℝ)
    (total gain : ℝ) (p : Ω)
    (htotal : ∑ q, kernel p q = total)
    (hgain : ∑ q, kernel p q * f q = gain * f p) :
    angularCollision kernel f p = (gain - total) * f p := by
  rw [angularCollision_eq, htotal, hgain]
  ring

/-- A coordinate-linear gain moment identifies the transport-weighted loss
rate in any finite dimension. The kernel includes any angular quadrature
weights; no second moment or positivity hypothesis is needed for this identity. -/
theorem transport_weight_sum_eq {ι : Type*} [Fintype ι]
    (direction : Ω → ι → ℝ) (kernel : Ω → Ω → ℝ) (p : Ω)
    (total gain : ℝ)
    (hunit : ∑ i, direction p i ^ 2 = 1)
    (htotal : ∑ q, kernel p q = total)
    (hfirst : ∀ i, ∑ q, kernel p q * direction q i = gain * direction p i) :
    (∑ q, kernel p q * (1 - ∑ i, direction p i * direction q i)) =
      total - gain := by
  have hdot :
      (∑ q, kernel p q * (∑ i, direction p i * direction q i)) = gain := by
    calc
      _ = ∑ q, ∑ i, direction p i * (kernel p q * direction q i) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, ∑ q, direction p i * (kernel p q * direction q i) :=
        Finset.sum_comm
      _ = ∑ i, gain * direction p i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, hfirst i]
        ring
      _ = gain := by rw [← Finset.mul_sum, hunit, mul_one]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, htotal, hdot]

/-- For unit directions and nonnegative scattering weights, the transport
rate is nonnegative. Forward scattering contributes zero to this sum. -/
theorem transport_weight_sum_nonneg {ι : Type*} [Fintype ι]
    (direction : Ω → ι → ℝ) (kernel : Ω → Ω → ℝ) (p : Ω)
    (hunit : ∀ q, ∑ i, direction q i ^ 2 = 1)
    (hkernel : ∀ q, 0 ≤ kernel p q) :
    0 ≤ ∑ q, kernel p q * (1 - ∑ i, direction p i * direction q i) := by
  apply Finset.sum_nonneg
  intro q _
  apply mul_nonneg (hkernel q)
  have hs : 0 ≤ ∑ i, (direction p i - direction q i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have he : (∑ i, (direction p i - direction q i) ^ 2) =
      2 - 2 * (∑ i, direction p i * direction q i) := by
    calc
      _ = ∑ i, (direction p i ^ 2 + direction q i ^ 2 -
          2 * (direction p i * direction q i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hunit p, hunit q]
        ring
  rw [he] at hs
  linarith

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

/-- The coordinate collision eigenvalue is the transport-weighted scattering
rate, rather than the total outgoing rate. -/
theorem momentumRate_eq_transport (p : Ω) :
    data.momentumRate =
      ∑ q, data.kernel p q * (1 - ∑ i, data.direction p i * data.direction q i) :=
  (transport_weight_sum_eq data.direction data.kernel p data.totalRate data.firstCoefficient
    (data.unit_direction p) (data.total_moment p) (data.first_moment p)).symm

/-- The momentum loss rate is nonnegative for a nonempty angular grid. -/
theorem momentumRate_nonneg [Nonempty Ω] : 0 ≤ data.momentumRate := by
  obtain ⟨p⟩ := ‹Nonempty Ω›
  rw [data.momentumRate_eq_transport p]
  exact transport_weight_sum_nonneg data.direction data.kernel p
    data.unit_direction (data.kernel_nonneg p)

/-- Loss rate of the traceless quadratic mode. -/
def degreeTwoRate : ℝ := data.totalRate - data.secondCoefficient

/-- The coordinate mode is an eigenfunction of the collision action. -/
theorem collision_coordinate (p : Ω) (i : Fin 3) :
    angularCollision data.kernel (fun q => data.direction q i) p =
      -data.momentumRate * data.direction p i := by
  have h := angularCollision_of_gain data.kernel (fun q => data.direction q i)
    data.totalRate data.firstCoefficient p (data.total_moment p)
    (data.first_moment p i)
  rw [h]
  unfold momentumRate
  ring

private theorem quadrupole_gain (p : Ω) (i j : Fin 3) :
    (∑ q, data.kernel p q * quadrupoleMode data.direction i j q) =
      data.secondCoefficient * quadrupoleMode data.direction i j p := by
  simp only [quadrupoleMode, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, data.second_moment p i j, data.total_moment p]
  split_ifs <;> ring

/-- The traceless quadratic mode is an eigenfunction of the collision action. -/
theorem collision_quadrupole (p : Ω) (i j : Fin 3) :
    angularCollision data.kernel (quadrupoleMode data.direction i j) p =
      -data.degreeTwoRate * quadrupoleMode data.direction i j p := by
  rw [angularCollision_of_gain data.kernel _ data.totalRate data.secondCoefficient p
    (data.total_moment p) (data.quadrupole_gain p i j)]
  unfold degreeTwoRate
  ring

end AngularKernelMoments

end FiniteAngularKernel

/-! ## Signed coordinate-axis kernels -/

namespace FiniteAngularKernel

open scoped BigOperators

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

end FiniteAngularKernel
