import LeanCondensedMatter.Models.OrbitalRelaxation.MicroscopicReduction
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianProjectors
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Axes-and-corners angular scattering

The six axial directions and eight cube corners are represented by 120
equally weighted labels. Their matrix-valued angular feedback is centered
without restricting the relative magnitudes of the orbital couplings.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open AngularKernel
open scoped BigOperators Matrix

/-- Six axes, each repeated eight times, and eight signed cube corners, each
repeated nine times. All labels carry equal weight. -/
abbrev AxesCornersLabel :=
  ((Fin 3 × Fin 2) × Fin 8) ⊕ ((Fin 2 × Fin 2 × Fin 2) × Fin 9)

private def cornerSign (s : Fin 2) : ℝ := if s = 0 then 1 else -1

private def cornerSigns (s : Fin 2 × Fin 2 × Fin 2) : Fin 3 → ℝ :=
  ![cornerSign s.1, cornerSign s.2.1, cornerSign s.2.2]

private noncomputable def cornerDirection (s : Fin 2 × Fin 2 × Fin 2) (i : Fin 3) : ℝ :=
  cornerSigns s i / Real.sqrt 3

/-- Unit directions for the axes-and-corners angular quadrature. -/
noncomputable def axesCornersDirection : AxesCornersLabel → Fin 3 → ℝ
  | Sum.inl a => signedAxisDirection a.1
  | Sum.inr s => cornerDirection s.1

private lemma sqrtThreeSq : (Real.sqrt 3) ^ 2 = (3 : ℝ) :=
  Real.sq_sqrt (by norm_num)

private lemma corner_signs_sq (s : Fin 2 × Fin 2 × Fin 2) (i : Fin 3) :
    cornerSigns s i ^ 2 = 1 := by
  rcases s with ⟨a,b,c⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [cornerSigns, cornerSign]

private lemma corner_direction_sq (s : Fin 2 × Fin 2 × Fin 2) (i : Fin 3) :
    cornerDirection s i ^ 2 = 1 / 3 := by
  rw [cornerDirection, div_pow, corner_signs_sq, sqrtThreeSq]

/-- The test directions are on the unit sphere. -/
theorem axesCornersDirection_unit (p : AxesCornersLabel) :
    ∑ i, axesCornersDirection p i ^ 2 = 1 := by
  rcases p with ⟨a,n⟩ | ⟨s,n⟩
  · exact signedAxis_unit a
  · norm_num [axesCornersDirection, corner_direction_sq, Fin.sum_univ_three]

private theorem axesCorners_sum_first (i : Fin 3) :
    ∑ p, axesCornersDirection p i = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [axesCornersDirection, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  fin_cases i <;> norm_num [Fin.sum_univ_two, Fin.sum_univ_three, cornerDirection,
    cornerSigns, cornerSign, signedAxisDirection, div_eq_mul_inv]

private theorem axesCorners_sum_second (i j : Fin 3) :
    ∑ p, axesCornersDirection p i * axesCornersDirection p j = if i = j then 40 else 0 := by
  have h : (Real.sqrt 3) ≠ 0 := by positivity
  rw [Fintype.sum_sum_type]
  simp only [axesCornersDirection, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, Fin.sum_univ_three, cornerDirection,
      cornerSigns, cornerSign, signedAxisDirection, div_eq_mul_inv] <;>
    field_simp [h, ← pow_two] <;> norm_num [sqrtThreeSq]

/-- A constant nonnegative rate gives explicit zeroth, first, and second
collision moments on the equally weighted 120-label angular grid. -/
noncomputable def axesCornersConstantMoments (m : ℝ) (hm : 0 ≤ m) :
    AngularKernelMoments AxesCornersLabel where
  direction := axesCornersDirection
  unit_direction := axesCornersDirection_unit
  kernel := fun _ _ => m
  kernel_nonneg := fun _ _ => hm
  totalRate := 120 * m
  firstCoefficient := 0
  secondCoefficient := 0
  total_moment := by intro p; norm_num [AxesCornersLabel, Finset.sum_const, nsmul_eq_mul]
  first_moment := by intro p i; rw [← Finset.mul_sum, axesCorners_sum_first]; ring
  second_moment := by
    intro p i j
    rw [← Finset.mul_sum, axesCorners_sum_second]
    split_ifs <;> ring

private noncomputable def directionProjector (n : Fin 3 → ℝ) : ComplexOrbitalMatrix :=
  Matrix.vecMulVec (fun i => (n i : ℂ)) (fun i => (n i : ℂ))

private lemma shellHamiltonian_entry (data : AngularKernelMoments AxesCornersLabel)
    (c₁ c₂ r : ℝ) (p : AxesCornersLabel) (i j : Fin 3) :
    fixedRadiusOrbitalHamiltonian data c₁ c₂ r p i j =
      if i = j then ((c₁ * r ^ 2 * (1 - data.direction p i ^ 2) : ℝ) : ℂ)
      else ((-c₂ * r ^ 2 * (data.direction p i * data.direction p j) : ℝ) : ℂ) := by
  have hu := data.unit_direction p
  rw [Fin.sum_univ_three] at hu
  rw [← hu]
  fin_cases i <;> fin_cases j <;>
    simp [fixedRadiusOrbitalHamiltonian, orbitalHamiltonian] <;> ring

private lemma axisHamiltonian (data : AngularKernelMoments AxesCornersLabel)
    (hd : data.direction = axesCornersDirection) (c₁ c₂ r : ℝ) (a : (Fin 3 × Fin 2) × Fin 8) :
    fixedRadiusOrbitalHamiltonian data c₁ c₂ r (.inl a) =
      ((c₁ * r ^ 2 : ℝ) : ℂ) • (1 : ComplexOrbitalMatrix) -
        ((c₁ * r ^ 2 : ℝ) : ℂ) • directionProjector (axesCornersDirection (.inl a)) := by
  ext i j
  rw [shellHamiltonian_entry, hd]
  simp only [axesCornersDirection, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, directionProjector, Matrix.vecMulVec_apply]
  by_cases hij : i = j
  · subst j; simp <;> ring
  · by_cases ha : a.1.1 = i <;> simp [signedAxisDirection, ha, hij]

private lemma cornerHamiltonian (data : AngularKernelMoments AxesCornersLabel)
    (hd : data.direction = axesCornersDirection) (c₁ c₂ r : ℝ)
    (s : (Fin 2 × Fin 2 × Fin 2) × Fin 9) :
    fixedRadiusOrbitalHamiltonian data c₁ c₂ r (.inr s) =
      (((2 * c₁ + c₂) * r ^ 2 / 3 : ℝ) : ℂ) • (1 : ComplexOrbitalMatrix) -
        ((c₂ * r ^ 2 : ℝ) : ℂ) • directionProjector (axesCornersDirection (.inr s)) := by
  ext i j
  rw [shellHamiltonian_entry, hd]
  simp only [axesCornersDirection, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, directionProjector, Matrix.vecMulVec_apply, ← Complex.ofReal_mul]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, ← sq, corner_direction_sq, mul_one]
    push_cast
    ring
  · simp [hij] <;> ring

private lemma sum_axisProjector :
    (∑ a : (Fin 3 × Fin 2) × Fin 8, directionProjector (axesCornersDirection (.inl a))) =
      (16 : ℂ) • (1 : ComplexOrbitalMatrix) := by
  ext i j
  simp only [Matrix.sum_apply, directionProjector, Matrix.vecMulVec_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, axesCornersDirection]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, signedAxis_sum_direction_mul]
  by_cases h : i = j <;> norm_num [Matrix.one_apply, h]

private lemma sum_cornerProjector :
    (∑ s : (Fin 2 × Fin 2 × Fin 2) × Fin 9, directionProjector (axesCornersDirection (.inr s))) =
      (24 : ℂ) • (1 : ComplexOrbitalMatrix) := by
  have h : (∑ p, directionProjector (axesCornersDirection p)) =
      (40 : ℂ) • (1 : ComplexOrbitalMatrix) := by
    ext i j
    simp only [Matrix.sum_apply, directionProjector, Matrix.vecMulVec_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, axesCorners_sum_second]
    by_cases hij : i = j <;> norm_num [Matrix.one_apply, hij]
  rw [Fintype.sum_sum_type, sum_axisProjector] at h
  rw [eq_sub_of_add_eq' h, ← sub_smul]
  norm_num

/-- Each family of directions with a scalar projector sum contributes a
scalar multiple of the dipole. The scalar part of the Hamiltonian drops out. -/
private theorem sum_neg_precession_twice {σ : Type*} [Fintype σ]
    (data : AngularKernelMoments AxesCornersLabel) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) [NeZero ℏ] (p : σ → AxesCornersLabel) (a b t : ℂ)
    (hH : ∀ q, fixedRadiusOrbitalHamiltonian data c₁ c₂ r (p q) =
      a • (1 : ComplexOrbitalMatrix) - b • directionProjector (axesCornersDirection (p q)))
    (hs : ∑ q, directionProjector (axesCornersDirection (p q)) =
      t • (1 : ComplexOrbitalMatrix)) :
    (∑ q, -orbitalPrecession ℏ (fixedRadiusOrbitalHamiltonian data c₁ c₂ r (p q))
      (orbitalDipolePrecessionProbe data axis ℏ c₁ c₂ r (p q))) =
      (2 * t * (b / (ℏ : ℂ)) ^ 2) • cartesianAngularMomentum 1 axis := by
  let L := cartesianAngularMomentum 1 axis
  have hL : Lᵀ = -L := by
    unfold L
    rw [cartesianAngularMomentum_eq, Matrix.transpose_smul,
      Matrix.cartesianRotationGenerator, Matrix.crossProduct_matrix_transpose, smul_neg]
  have step (P X : ComplexOrbitalMatrix) :
      orbitalPrecession ℏ (a • 1 - b • P) X =
        (Complex.I * (b / (ℏ : ℂ))) • (P * X - X * P) := by
    simp only [orbitalPrecession, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_inv_rev, Complex.inv_I, div_eq_mul_inv]
    module
  have twice (q : σ) :
      -orbitalPrecession ℏ (fixedRadiusOrbitalHamiltonian data c₁ c₂ r (p q))
        (orbitalDipolePrecessionProbe data axis ℏ c₁ c₂ r (p q)) =
      (b / (ℏ : ℂ)) ^ 2 • (directionProjector (axesCornersDirection (p q)) * L +
        L * directionProjector (axesCornersDirection (p q))) := by
    let k := fun i => (axesCornersDirection (p q) i : ℂ)
    have hk : k ⬝ᵥ k = 1 := by
      simp only [k, dotProduct, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [show (∑ i, axesCornersDirection (p q) i * axesCornersDirection (p q) i) = 1 by
        simpa only [sq] using axesCornersDirection_unit (p q), Complex.ofReal_one]
    rw [orbitalDipolePrecessionProbe, hH, step, step, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, smul_smul, ← sq, mul_pow, Complex.I_sq, neg_one_mul, neg_smul, neg_neg]
    exact congrArg ((b / (ℏ : ℂ)) ^ 2 • ·)
      (CartesianProjectors.outer_double_commutator k hk L hL)
  simp_rw [twice]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hs, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  unfold L
  module

/-- The exact matrix feedback is centered for the 120 equally weighted labels
of the axes-and-corners quadrature, independently of the collision weights. -/
theorem axesCorners_sum_shellFeedbackProbe (data : AngularKernelMoments AxesCornersLabel)
    (hd : data.direction = axesCornersDirection) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ] :
    ∑ p, shellFeedbackProbe data axis ℏ c₁ c₂ r p = 0 := by
  unfold shellFeedbackProbe
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.sum_sum_type,
    sum_neg_precession_twice data axis ℏ c₁ c₂ r Sum.inl _ _ _
      (axisHamiltonian data hd c₁ c₂ r) sum_axisProjector,
    sum_neg_precession_twice data axis ℏ c₁ c₂ r Sum.inr _ _ _
      (cornerHamiltonian data hd c₁ c₂ r) sum_cornerProjector,
    sub_eq_zero, ← add_smul, ← Nat.cast_smul_eq_nsmul ℂ, ← Complex.coe_smul, smul_smul]
  congr 1
  norm_num [AxesCornersLabel, orbitalRate_eq, div_eq_mul_inv]
  ring

/-- A concrete positive constant-rate shell has the exact matrix centering
needed by the two-mode energy-drop estimate. -/
theorem axesCornersConstant_sum_shellFeedbackProbe (m : ℝ) (hm : 0 ≤ m)
    (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ] :
    ∑ p, shellFeedbackProbe (axesCornersConstantMoments m hm) axis ℏ c₁ c₂ r p = 0 :=
  axesCorners_sum_shellFeedbackProbe _ rfl axis ℏ c₁ c₂ r

/-- The 120-label matrix equation tracks the dipole exponential at rate
`A/(120m)` within an explicit error, for arbitrary orbital couplings with
positive `A`. No matrix centering or two-mode closure is assumed. -/
theorem axesCornersConstant_shellDipole_exp_error_sq_le
    (m : ℝ) (hm : 0 < m) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hA : 0 < orbitalRate axis ℏ 1 c₁ c₂ r) (ρ : ℝ → AxesCornersLabel → ComplexOrbitalMatrix)
    {a t : ℝ} (hat : a ≤ t)
    (hρ : ∀ s ∈ Set.Icc a t, ∀ p i j, HasDerivAt (fun z => ρ z p i j)
      (orbitalKineticRHS ℏ (axesCornersConstantMoments m hm.le)
        (fixedRadiusOrbitalHamiltonian (axesCornersConstantMoments m hm.le) c₁ c₂ r)
        (ρ s) p i j) s) :
    let data := axesCornersConstantMoments m hm.le
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let d := 120 * m
    let hd : 0 < d := mul_pos (by norm_num : (0 : ℝ) < 120) hm
    let _hden : 2 * 120 ^ 3 * A * d * m ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA.ne') hd.ne') hm.ne'
    let P s := shellDipoleMoment axis (ρ s)
    let Q s := shellQuadrupoleMoment data axis ℏ c₁ c₂ r hA.ne' (ρ s)
    let B := shellFeedbackProbe data axis ℏ c₁ c₂ r
    (P t - P a * Real.exp (-(A / d) * (t - a))) ^ 2 ≤
      A * (Q a - P a / d) ^ 2 + orbitalKineticEnergy B / (2 * 120 ^ 3 * A * d * m) *
        (orbitalKineticEnergy (ρ a) - orbitalKineticEnergy (ρ t)) +
      (A / d ^ 2) ^ 2 / 2 * (P a) ^ 2 := by
  intro data A d hpos _hden P Q B
  have hd : (axesCornersConstantMoments m hm.le).degreeTwoRate = 120 * m := by
    simp [AngularKernelMoments.degreeTwoRate, axesCornersConstantMoments]
  have hrate : 0 < (axesCornersConstantMoments m hm.le).degreeTwoRate := by
    rw [hd]
    exact hpos
  have _hrate_ne : (axesCornersConstantMoments m hm.le).degreeTwoRate ≠ 0 := hrate.ne'
  have _hd_ne : 120 * m ≠ 0 := hpos.ne'
  have hcard : (Fintype.card AxesCornersLabel : ℝ) = 120 := by norm_num [AxesCornersLabel]
  have _hden_grid : 2 * (Fintype.card AxesCornersLabel : ℝ) ^ 3 * A *
      (axesCornersConstantMoments m hm.le).degreeTwoRate * m ≠ 0 := by
    rw [hcard, hd]
    exact _hden
  simpa only [hd, hcard] using
    shellDipole_exp_error_sq_le (axesCornersConstantMoments m hm.le) axis ℏ c₁ c₂ r hA hrate
      (axesCornersConstant_sum_shellFeedbackProbe m hm.le axis ℏ c₁ c₂ r)
      (fun _ _ => rfl) hm (fun _ _ => le_rfl) ρ hat hρ

end QuantumTheory.Models.OrbitalRelaxation
