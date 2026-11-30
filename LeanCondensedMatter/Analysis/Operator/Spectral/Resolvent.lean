module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

set_option linter.style.header false

/-!
# Generic spectral facts for bounded resolvents

This module owns representation-independent facts about the resolvent of a bounded complex operator.
It contains no retarded/advanced convention, broadening parameter, transport observable, or concrete
Hamiltonian model. It also establishes invertibility of a nonreal shift with a dissipative
self-energy, under a sign condition on its imaginary quadratic form.
-/

namespace QuantumTheory

noncomputable section

/-! ## Dissipative spectral shifts -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator that is bounded below and whose adjoint is injective is a unit. -/
theorem isUnit_of_antilipschitz_of_star_injective
    (A : H →L[ℂ] H) {c : NNReal} (hA : AntilipschitzWith c A)
    (hstar : Function.Injective (star A : H →L[ℂ] H)) : IsUnit A := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  apply (ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz A).2
  refine ⟨?_, c, hA⟩
  calc
    A.range.topologicalClosure = (star A).kerᗮ := by
      simpa only [← ContinuousLinearMap.star_eq_adjoint, star_star] using
        (ContinuousLinearMap.orthogonal_ker (star A)).symm
    _ = ⊤ := by rw [LinearMap.ker_eq_bot.mpr hstar]; simp

omit [CompleteSpace H] in
/-- A nonzero uniform lower bound on the absolute imaginary quadratic form
gives an inverse Lipschitz bound. -/
private theorem antilipschitz_of_abs_im_inner_lower
    (A : H →L[ℂ] H) (c : ℝ) (hc : 0 < c)
    (hA : ∀ ψ : H, c * ‖ψ‖ ^ 2 ≤ |(inner ℂ ψ (A ψ)).im|) :
    AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ A := by
  apply ContinuousLinearMap.antilipschitz_of_bound A
  intro ψ
  change ‖ψ‖ ≤ c⁻¹ * ‖A ψ‖
  by_cases hψ : ψ = 0
  · simp [hψ]
  have h := (hA ψ).trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _))
  have hbound : c * ‖ψ‖ ≤ ‖A ψ‖ := by
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hψ)).mp
    calc
      ‖ψ‖ * (c * ‖ψ‖) = c * ‖ψ‖ ^ 2 := by ring
      _ ≤ ‖ψ‖ * ‖A ψ‖ := h
  calc
    ‖ψ‖ = c⁻¹ * (c * ‖ψ‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * ‖A ψ‖ := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc.le)

/-- Imaginary quadratic form of a shifted self-adjoint operator with an arbitrary correction. -/
theorem im_inner_spectralShift_sub_apply
    (hamiltonian selfEnergy : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (z : ℂ) (ψ : H) :
    (inner ℂ ψ ((algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) ψ)).im =
      z.im * ‖ψ‖ ^ 2 - (inner ℂ ψ (selfEnergy ψ)).im := by
  have happly : (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) ψ =
      z • ψ - hamiltonian ψ - selfEnergy ψ := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [happly, inner_sub_right, inner_sub_right, inner_smul_right]
  have hH : (inner ℂ ψ (hamiltonian ψ)).im = 0 :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself).im_inner_self_apply ψ
  have hre : (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) ψ).symm
  have hzero : (inner ℂ ψ ψ).im = 0 := inner_self_im (𝕜 := ℂ) ψ
  simp only [Complex.sub_im, Complex.mul_im, hre, hzero, hH, mul_zero, zero_add, sub_zero]

/-- Imaginary quadratic form of a right inverse of a shifted self-adjoint operator. -/
theorem im_inner_rightInverse_apply_self
    (hamiltonian selfEnergy G : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (z : ℂ) (hG : (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) * G = 1)
    (ψ : H) :
    (inner ℂ (G ψ) ψ).im =
      z.im * ‖G ψ‖ ^ 2 - (inner ℂ (G ψ) (selfEnergy (G ψ))).im := by
  have happly : (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) (G ψ) = ψ := by
    simpa using congrArg (fun A : H →L[ℂ] H => A ψ) hG
  have him := im_inner_spectralShift_sub_apply hamiltonian selfEnergy hself z (G ψ)
  rw [happly] at him
  exact him

/-- A right inverse of a dissipative nonreal shift has the opposite imaginary sign. -/
theorem signed_im_inner_rightInverse_nonpos
    (hamiltonian selfEnergy G : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (z : ℂ) (hdiss : ∀ ψ : H, z.im * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0)
    (hG : (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) * G = 1)
    (ψ : H) : z.im * (inner ℂ ψ (G ψ)).im ≤ 0 := by
  have hsymm : (inner ℂ ψ (G ψ)).im = -(inner ℂ (G ψ) ψ).im :=
    inner_im_symm (𝕜 := ℂ) ψ (G ψ)
  rw [hsymm, im_inner_rightInverse_apply_self hamiltonian selfEnergy G hself z hG ψ]
  nlinarith only [hdiss (G ψ), mul_nonneg (sq_nonneg z.im) (sq_nonneg ‖G ψ‖)]

/-- A nonreal dissipative shift has a uniform lower bound on its imaginary quadratic form. -/
private theorem dissipativeSpectralShift_abs_im_inner_lower
    (hamiltonian selfEnergy : H →L[ℂ] H)
    (hself : IsSelfAdjoint hamiltonian) (z : ℂ) (hz : z.im ≠ 0)
    (hdiss : ∀ ψ : H, z.im * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0)
    (ψ : H) :
    |z.im| * ‖ψ‖ ^ 2 ≤
      |(inner ℂ ψ ((algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) ψ)).im| := by
  let S := algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy
  change |z.im| * ‖ψ‖ ^ 2 ≤ |(inner ℂ ψ (S ψ)).im|
  have him := im_inner_spectralShift_sub_apply hamiltonian selfEnergy hself z ψ
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr hz)).mp
  calc
    |z.im| * (|z.im| * ‖ψ‖ ^ 2) = z.im ^ 2 * ‖ψ‖ ^ 2 := by
      rw [← mul_assoc, abs_mul_abs_self, ← pow_two]
    _ ≤ z.im * (inner ℂ ψ (S ψ)).im := by
      rw [show (inner ℂ ψ (S ψ)).im = _ from him]
      nlinarith only [hdiss ψ]
    _ ≤ |z.im| * |(inner ℂ ψ (S ψ)).im| := by
      simpa only [abs_mul] using le_abs_self (z.im * (inner ℂ ψ (S ψ)).im)

/-- A dissipative nonreal spectral shift is a unit on any complex Hilbert space.
The absolute imaginary quadratic form bounds both the shift and its adjoint
from below, so the shift has closed and dense range. -/
theorem dissipativeSpectralShift_isUnit
    (hamiltonian selfEnergy : H →L[ℂ] H)
    (hself : IsSelfAdjoint hamiltonian) (z : ℂ) (hz : z.im ≠ 0)
    (hdiss : ∀ ψ : H, z.im * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0) :
    IsUnit (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) := by
  let S := algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy
  have hcoercive := dissipativeSpectralShift_abs_im_inner_lower
    hamiltonian selfEnergy hself z hz hdiss
  have hstar (ψ : H) : |z.im| * ‖ψ‖ ^ 2 ≤ |(inner ℂ ψ ((star S) ψ)).im| := by
    have hsymm : (inner ℂ (S ψ) ψ).im = -(inner ℂ ψ (S ψ)).im :=
      inner_im_symm (𝕜 := ℂ) (S ψ) ψ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      hsymm, abs_neg]
    exact hcoercive ψ
  exact isUnit_of_antilipschitz_of_star_injective S
    (antilipschitz_of_abs_im_inner_lower S _ (abs_pos.mpr hz) hcoercive)
    (antilipschitz_of_abs_im_inner_lower (star S) _ (abs_pos.mpr hz) hstar).injective

/-- Every right inverse of a dissipative nonreal shift satisfies the uniform resolvent norm bound. -/
theorem norm_le_inv_abs_im_of_dissipativeSpectralShift_mul_eq_one
    (hamiltonian selfEnergy G : H →L[ℂ] H)
    (hself : IsSelfAdjoint hamiltonian) (z : ℂ) (hz : z.im ≠ 0)
    (hdiss : ∀ ψ : H, z.im * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0)
    (hG : (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) * G = 1) :
    ‖G‖ ≤ |z.im|⁻¹ := by
  let S := algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy
  have hanti := antilipschitz_of_abs_im_inner_lower S _ (abs_pos.mpr hz)
    (dissipativeSpectralShift_abs_im_inner_lower hamiltonian selfEnergy hself z hz hdiss)
  apply ContinuousLinearMap.opNorm_le_bound G (inv_nonneg.mpr (abs_nonneg _))
  intro v
  have happly : S (G v) = v := by
    have h := congrArg (fun A : H →L[ℂ] H => A v) hG
    simpa [S] using h
  have h := hanti.le_mul_dist (G v) 0
  simp only [dist_zero_right, map_zero, happly] at h
  change ‖G v‖ ≤ |z.im|⁻¹ * ‖v‖ at h
  exact h

/-- A self-adjoint Hamiltonian and a self-energy with the opposite signed
imaginary quadratic form cannot cancel a nonreal spectral shift. -/
theorem dissipativeSpectralShift_injective
    (hamiltonian selfEnergy : H →L[ℂ] H)
    (hself : IsSelfAdjoint hamiltonian) (z : ℂ) (hz : z.im ≠ 0)
    (hdiss : ∀ ψ : H, z.im * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0) :
    Function.Injective
      (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) :=
  (ContinuousLinearMap.isUnit_iff_bijective.mp
    (dissipativeSpectralShift_isUnit hamiltonian selfEnergy hself z hz hdiss)).1

omit [CompleteSpace H] in
/-- Signed imaginary quadratic-form nonpositivity is preserved by addition. -/
theorem signed_im_inner_add_nonpos
    (γ : ℝ) (A B : H →L[ℂ] H) (ψ : H)
    (hA : γ * (inner ℂ ψ (A ψ)).im ≤ 0)
    (hB : γ * (inner ℂ ψ (B ψ)).im ≤ 0) :
    γ * (inner ℂ ψ ((A + B) ψ)).im ≤ 0 := by
  simp only [add_apply, inner_add_right, Complex.add_im, mul_add]
  exact add_nonpos hA hB

omit [CompleteSpace H] in
/-- Signed imaginary quadratic-form nonpositivity is preserved by nonnegative real scaling. -/
theorem signed_im_inner_smul_nonpos
    (γ c : ℝ) (A : H →L[ℂ] H) (ψ : H)
    (hc : 0 ≤ c) (hA : γ * (inner ℂ ψ (A ψ)).im ≤ 0) :
    γ * (inner ℂ ψ (((c : ℂ) • A) ψ)).im ≤ 0 := by
  simp only [smul_apply, inner_smul_right, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_nonpos_of_nonneg_of_nonpos hc hA

/-- Signed imaginary quadratic-form nonpositivity is preserved by integration over
a positively oriented interval. -/
theorem signed_im_inner_intervalIntegral_nonpos
    (γ a b : ℝ) (f : ℝ → H →L[ℂ] H) (ψ : H) (hab : a ≤ b)
    (hint : IntervalIntegrable f MeasureTheory.volume a b)
    (hf : ∀ p ∈ Set.Icc a b, γ * (inner ℂ ψ (f p ψ)).im ≤ 0) :
    γ * (inner ℂ ψ ((∫ p in a..b, f p) ψ)).im ≤ 0 := by
  let Q : (H →L[ℂ] H) →L[ℝ] ℝ :=
    Complex.imCLM.comp
      (((innerSL ℂ ψ).comp (ContinuousLinearMap.apply ℂ H ψ)).restrictScalars ℝ)
  have hquad : (inner ℂ ψ ((∫ p in a..b, f p) ψ)).im =
      ∫ p in a..b, (inner ℂ ψ (f p ψ)).im := by
    simpa [Q] using (Q.intervalIntegral_comp_comm hint).symm
  rw [hquad, ← intervalIntegral.integral_const_mul]
  have h : 0 ≤ ∫ p in a..b, -(γ * (inner ℂ ψ (f p ψ)).im) :=
    intervalIntegral.integral_nonneg hab fun p hp => neg_nonneg.mpr (hf p hp)
  simpa only [intervalIntegral.integral_neg, neg_nonneg] using h

/-- A nonreal scalar cannot belong to the spectrum of a self-adjoint bounded operator. -/
theorem not_mem_spectrum_of_isSelfAdjoint_of_im_ne_zero
    (operator : H →L[ℂ] H) (hself : IsSelfAdjoint operator)
    (z : ℂ) (hz : z.im ≠ 0) :
    z ∉ spectrum ℂ operator := by
  intro hmem
  exact hz (IsSelfAdjoint.im_eq_zero_of_mem_spectrum
    (A := H →L[ℂ] H) hself hmem)

omit [CompleteSpace H] in
/-- Outside the spectrum, the shifted operator multiplied by the resolvent is the identity. -/
theorem spectralShift_mul_resolvent_of_not_mem
    (operator : H →L[ℂ] H) (z : ℂ) (hz : z ∉ spectrum ℂ operator) :
    (algebraMap ℂ (H →L[ℂ] H) z - operator) * resolvent operator z = 1 := by
  have hres : z ∈ resolventSet ℂ operator := spectrum.notMem_iff.mp hz
  rw [spectrum.resolvent_eq hres]
  exact hres.mul_val_inv

omit [CompleteSpace H] in
/-- Outside the spectrum, the resolvent multiplied by the shifted operator is the identity. -/
theorem resolvent_mul_spectralShift_of_not_mem
    (operator : H →L[ℂ] H) (z : ℂ) (hz : z ∉ spectrum ℂ operator) :
    resolvent operator z * (algebraMap ℂ (H →L[ℂ] H) z - operator) = 1 := by
  have hres : z ∈ resolventSet ℂ operator := spectrum.notMem_iff.mp hz
  rw [spectrum.resolvent_eq hres]
  exact hres.val_inv_mul

omit [CompleteSpace H] in
/-- Outside the spectrum, any right inverse of the spectral shift equals the canonical resolvent. -/
theorem resolvent_eq_of_spectralShift_mul_eq_one_of_not_mem
    (operator candidate : H →L[ℂ] H) (z : ℂ)
    (hz : z ∉ spectrum ℂ operator)
    (hleft : (algebraMap ℂ (H →L[ℂ] H) z - operator) * candidate = 1) :
    resolvent operator z = candidate := by
  exact left_inv_eq_right_inv (resolvent_mul_spectralShift_of_not_mem operator z hz) hleft

/-- A finite family of diagonal action identities gives a right inverse when the
corresponding projectors resolve the identity and all eigenvalues are nonzero. -/
theorem mul_sum_inv_smul_eq_one_of_diagonal_action
    {A ι : Type*} [Semiring A] [Algebra ℂ A] [Fintype ι]
    (S : A) (P : ι → A) (d : ι → ℂ)
    (hcomplete : ∑ i, P i = 1)
    (haction : ∀ i, S * P i = d i • P i)
    (hne : ∀ i, d i ≠ 0) :
    S * (∑ i, (d i)⁻¹ • P i) = 1 := by
  calc
    S * (∑ i, (d i)⁻¹ • P i) = ∑ i, P i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul_comm, haction i, smul_smul]
      simp [hne i]
    _ = 1 := hcomplete

/-- Squaring a finite linear combination of orthogonal idempotents squares its coefficients. -/
theorem sum_smul_sq_of_orthogonalIdempotents
    {A ι : Type*} [Semiring A] [Algebra ℂ A] [Fintype ι]
    (P : ι → A) (hP : OrthogonalIdempotents P) (c : ι → ℂ) :
    (∑ i, c i • P i) ^ 2 = ∑ i, c i ^ 2 • P i := by
  classical
  simp [pow_two, Finset.sum_mul, Finset.mul_sum, smul_smul, hP.mul_eq]

omit [CompleteSpace H] in
/-- A finite resolution of the identity by eigenoperators gives the canonical resolvent.
Orthogonality is not needed: completeness and the diagonal action suffice. -/
theorem resolvent_eq_sum_inv_smul_of_diagonal_action
    {ι : Type*} [Fintype ι]
    (operator : H →L[ℂ] H) (P : ι → H →L[ℂ] H) (eigenvalue : ι → ℂ)
    (hcomplete : ∑ i, P i = 1)
    (haction : ∀ i, operator * P i = eigenvalue i • P i)
    (z : ℂ) (hz : z ∉ spectrum ℂ operator)
    (hne : ∀ i, z - eigenvalue i ≠ 0) :
    resolvent operator z = ∑ i, (z - eigenvalue i)⁻¹ • P i := by
  apply resolvent_eq_of_spectralShift_mul_eq_one_of_not_mem operator _ z hz
  apply mul_sum_inv_smul_eq_one_of_diagonal_action
      (algebraMap ℂ (H →L[ℂ] H) z - operator) P
      (fun i => z - eigenvalue i) hcomplete
  · intro i
    rw [sub_mul, haction i]
    simp [Algebra.algebraMap_eq_smul_one, sub_smul]
  · exact hne

omit [CompleteSpace H] in
/-- A resolvent acts on an eigenvector by the scalar resolvent factor. No self-adjointness is needed;
only exclusion of the spectral parameter from the spectrum and the corresponding nonzero scalar
shift. -/
theorem resolvent_apply_eigenvector
    (operator : H →L[ℂ] H) (z eigenvalue : ℂ) {v : H}
    (hz : z ∉ spectrum ℂ operator) (hshift : z - eigenvalue ≠ 0)
    (hv : operator v = eigenvalue • v) :
    resolvent operator z v = (z - eigenvalue)⁻¹ • v := by
  let S : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - operator
  let G : H →L[ℂ] H := resolvent operator z
  have hGS : G * S = 1 := by
    simpa [S, G] using resolvent_mul_spectralShift_of_not_mem operator z hz
  have hS_v : S v = (z - eigenvalue) • v := by
    change z • v - operator v = _
    rw [hv]
    exact (sub_smul z eigenvalue v).symm
  have hscalar : (z - eigenvalue) • G v = v := by
    calc
      (z - eigenvalue) • G v = G ((z - eigenvalue) • v) :=
        (map_smul G (z - eigenvalue) v).symm
      _ = G (S v) := congrArg G hS_v.symm
      _ = (G * S) v := rfl
      _ = v := by rw [hGS]; simp
  calc
    G v = (z - eigenvalue)⁻¹ • ((z - eigenvalue) • G v) := by
      rw [smul_smul, inv_mul_cancel₀ hshift, one_smul]
    _ = (z - eigenvalue)⁻¹ • v := by rw [hscalar]

end

end QuantumTheory
