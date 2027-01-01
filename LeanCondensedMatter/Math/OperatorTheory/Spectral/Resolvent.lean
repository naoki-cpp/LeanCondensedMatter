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

/-- Ordered resolvent identity with an inserted operator. Only the indicated
one-sided inverse products are needed; the inserted operator need not commute with either shift. -/
theorem resolvent_intertwining_defect_eq {R : Type*} [Ring R]
    (Q : R) {L M S T : R} (hL : L * S = 1) (hM : T * M = 1) :
    L * (Q * T - S * Q) * M = L * Q - Q * M := by
  simp only [mul_sub, sub_mul, ← mul_assoc]
  rw [mul_assoc (L * Q), hM, mul_one, hL, one_mul]

/-- When the square of an algebra element is scalar, the opposite shift gives a
right inverse after division by the scalar difference of squares. -/
theorem spectralShift_mul_inverse_of_mul_self_eq_smul_one
    {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    (H : A) (z s : 𝕜) (hH : H * H = s • (1 : A)) (hne : z ^ 2 - s ≠ 0) :
    (algebraMap 𝕜 A z - H) * ((z ^ 2 - s)⁻¹ • (algebraMap 𝕜 A z + H)) = 1 := by
  rw [mul_smul_comm, sub_mul, mul_add, mul_add, Algebra.commutes z H,
    add_comm (H * algebraMap 𝕜 A z) (H * H), add_sub_add_right_eq_sub,
    ← map_mul, ← pow_two, hH, Algebra.algebraMap_eq_smul_one, ← sub_smul,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-! ## Dissipative spectral shifts -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A nonzero uniform lower bound on the absolute imaginary quadratic form
gives an inverse Lipschitz bound. -/
theorem antilipschitz_of_abs_im_inner_lower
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

/-- Signed imaginary quadratic-form nonpositivity is preserved by addition. -/
theorem signed_im_inner_add_nonpos
    (γ : ℝ) (A B : H →L[ℂ] H) (ψ : H)
    (hA : γ * (inner ℂ ψ (A ψ)).im ≤ 0)
    (hB : γ * (inner ℂ ψ (B ψ)).im ≤ 0) :
    γ * (inner ℂ ψ ((A + B) ψ)).im ≤ 0 := by
  simp only [add_apply, inner_add_right, Complex.add_im, mul_add]
  exact add_nonpos hA hB

/-- Signed imaginary quadratic-form nonpositivity is preserved by nonnegative real scaling. -/
theorem signed_im_inner_smul_nonpos
    (γ c : ℝ) (A : H →L[ℂ] H) (ψ : H)
    (hc : 0 ≤ c) (hA : γ * (inner ℂ ψ (A ψ)).im ≤ 0) :
    γ * (inner ℂ ψ (((c : ℂ) • A) ψ)).im ≤ 0 := by
  simp only [smul_apply, inner_smul_right, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_nonpos_of_nonneg_of_nonpos hc hA

/-- A resolvent acts on an eigenvector by the scalar resolvent factor. No self-adjointness is needed;
only exclusion of the spectral parameter from the spectrum and the corresponding nonzero scalar
shift. -/
theorem resolvent_apply_eigenvector
    (operator : H →L[ℂ] H) (z eigenvalue : ℂ) {v : H}
    (hz : z ∉ spectrum ℂ operator) (hshift : z - eigenvalue ≠ 0)
    (hv : operator v = eigenvalue • v) :
    resolvent operator z v = (z - eigenvalue)⁻¹ • v := by
  apply (eq_inv_smul_iff₀ hshift).mpr
  rw [← map_smul, sub_smul, ← hv]
  change (resolvent operator z * (algebraMap ℂ (H →L[ℂ] H) z - operator)) v = v
  exact congrArg (fun T : H →L[ℂ] H => T v)
    (Ring.inverse_mul_cancel _ (spectrum.notMem_iff.mp hz))

variable [CompleteSpace H]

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
theorem im_inner_self_rightInverse_apply
    (hamiltonian selfEnergy G : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (z : ℂ) (hG : (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) * G = 1)
    (ψ : H) :
    (inner ℂ ψ (G ψ)).im =
      (inner ℂ (G ψ) (selfEnergy (G ψ))).im - z.im * ‖G ψ‖ ^ 2 := by
  have happly : (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) (G ψ) = ψ := by
    simpa using congrArg (fun A : H →L[ℂ] H => A ψ) hG
  have him := im_inner_spectralShift_sub_apply hamiltonian selfEnergy hself z (G ψ)
  rw [happly] at him
  have hsymm : (inner ℂ ψ (G ψ)).im = -(inner ℂ (G ψ) ψ).im :=
    inner_im_symm (𝕜 := ℂ) ψ (G ψ)
  rw [hsymm, him]
  ring

/-- A right inverse of a dissipative nonreal shift has the opposite imaginary sign. -/
theorem signed_im_inner_rightInverse_nonpos
    (hamiltonian selfEnergy G : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (z : ℂ) (hdiss : ∀ ψ : H, z.im * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0)
    (hG : (algebraMap ℂ (H →L[ℂ] H) z - hamiltonian - selfEnergy) * G = 1)
    (ψ : H) : z.im * (inner ℂ ψ (G ψ)).im ≤ 0 := by
  rw [im_inner_self_rightInverse_apply hamiltonian selfEnergy G hself z hG ψ]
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

/-- Right inverses of dissipative shifts are Lipschitz in the perturbation
at each fixed nonreal spectral parameter. -/
theorem norm_sub_le_of_dissipativeSpectralShift_mul_eq_one
    {A S₁ S₂ G₁ G₂ : H →L[ℂ] H} (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (hdiss₁ : ∀ ψ : H, z.im * (inner ℂ ψ (S₁ ψ)).im ≤ 0)
    (hdiss₂ : ∀ ψ : H, z.im * (inner ℂ ψ (S₂ ψ)).im ≤ 0)
    (h₁ : (algebraMap ℂ (H →L[ℂ] H) z - A - S₁) * G₁ = 1)
    (h₂ : (algebraMap ℂ (H →L[ℂ] H) z - A - S₂) * G₂ = 1) :
    ‖G₁ - G₂‖ ≤ |z.im|⁻¹ ^ 2 * ‖S₁ - S₂‖ := by
  have hG₁ := norm_le_inv_abs_im_of_dissipativeSpectralShift_mul_eq_one A S₁ G₁ hA z hz hdiss₁ h₁
  have hG₂ := norm_le_inv_abs_im_of_dissipativeSpectralShift_mul_eq_one A S₂ G₂ hA z hz hdiss₂ h₂
  have hu₁ := dissipativeSpectralShift_isUnit A S₁ hA z hz hdiss₁
  have hleft : G₁ * (algebraMap ℂ (H →L[ℂ] H) z - A - S₁) = 1 :=
    hu₁.mul_left_cancel (by rw [← mul_assoc, h₁, one_mul, mul_one])
  have hdiff : G₁ - G₂ = G₁ * (S₁ - S₂) * G₂ := by
    simpa only [one_mul, mul_one, sub_sub_sub_cancel_left] using
      (resolvent_intertwining_defect_eq (1 : H →L[ℂ] H) hleft h₂).symm
  rw [hdiff]
  exact (norm_mul_le_of_le (norm_mul_le_of_le hG₁ (le_refl ‖S₁ - S₂‖))
    hG₂).trans_eq (by ring)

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
  have hQ : IntervalIntegrable (fun p => Q (f p)) MeasureTheory.volume a b :=
    ⟨Q.integrable_comp hint.1, Q.integrable_comp hint.2⟩
  have hq : IntervalIntegrable (fun p => (inner ℂ ψ (f p ψ)).im) MeasureTheory.volume a b := hQ
  have _hγ := hq.const_mul γ
  have _hneg := _hγ.neg
  have hquad : (inner ℂ ψ ((∫ p in a..b, f p) ψ)).im =
      ∫ p in a..b, (inner ℂ ψ (f p ψ)).im := by
    exact (Q.intervalIntegral_comp_comm hint).symm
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


/-- Imaginary part of the resolvent quadratic form in the convention
`G(z) = (z - A)⁻¹`. For self-adjoint `A` and nonreal `z`,
the negative of this quadratic form has nonnegative imaginary part in the upper half-plane.
The identity is the sign-reversed version of Teschl, *Mathematical Methods in Quantum Mechanics*,
first ed., Eq. (3.45), whose resolvent is `(A - z)⁻¹`. -/
theorem im_inner_self_resolvent_apply
    (operator : H →L[ℂ] H) (hself : IsSelfAdjoint operator)
    (z : ℂ) (hz : z.im ≠ 0) (v : H) :
    (inner ℂ v (resolvent operator z v)).im =
      -z.im * ‖resolvent operator z v‖ ^ 2 := by
  have hres : z ∈ resolventSet ℂ operator :=
    spectrum.notMem_iff.mp (not_mem_spectrum_of_isSelfAdjoint_of_im_ne_zero operator hself z hz)
  have hG : (algebraMap ℂ (H →L[ℂ] H) z - operator - 0) * resolvent operator z = 1 := by
    simpa only [sub_zero, resolvent] using Ring.mul_inverse_cancel _ hres
  simpa only [zero_apply, inner_zero_right, Complex.zero_im, zero_sub, neg_mul] using
    im_inner_self_rightInverse_apply operator 0 (resolvent operator z) hself z hG v

end

end QuantumTheory

namespace spectrum

/-- A continuous Banach-algebra family sharing one resolvent point on a compact
set shares an open ball around that point. No self-adjointness, eigenvectors,
or finite-dimensionality are required. -/
theorem exists_ball_subset_resolventSet_of_isCompact
    {𝕜 A X : Type*} [NontriviallyNormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] [TopologicalSpace X]
    {S : Set X} {f : X → A} (hS : IsCompact S) (hf : Continuous f)
    (z : 𝕜) (hz : ∀ x ∈ S, z ∉ spectrum 𝕜 (f x)) :
    ∃ δ > 0, ∀ x ∈ S, Metric.ball z δ ⊆ resolventSet 𝕜 (f x) := by
  have hU : IsOpen {p : 𝕜 × X | p.1 ∈ resolventSet 𝕜 (f p.2)} :=
    Units.isOpen.preimage (((continuous_algebraMap 𝕜 A).comp continuous_fst).sub
      (hf.comp continuous_snd))
  have h := hS.eventually_forall_of_forall_eventually (x₀ := z)
    (P := fun w x => w ∈ resolventSet 𝕜 (f x))
    (fun x hx => hU.mem_nhds (spectrum.notMem_iff.mp (hz x hx)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨δ, hδ, fun x hx _ hw => hball hw x hx⟩

end spectrum
