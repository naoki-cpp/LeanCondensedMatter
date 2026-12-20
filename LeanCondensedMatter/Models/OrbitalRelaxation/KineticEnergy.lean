import LeanCondensedMatter.Models.OrbitalRelaxation.KineticProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false

/-!
# Energy estimate for the finite orbital kinetic equation

The coherent term preserves the squared Frobenius norm; a symmetric gain-minus-loss
kernel dissipates it. This controls trajectories of the supplied finite matrix
equation independently of any two-mode approximation.
-/

open scoped BigOperators Matrix

variable {n : Type*} [Fintype n]

private theorem kineticTrace_eq_entrySum (X Y : Matrix n n ℂ) :
    (Xᴴ * Y).trace = ∑ i, ∑ j, star (X i j) * Y i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private theorem precessionTrace_re_eq_zero (ℏ : ℝ) (H X : Matrix n n ℂ) (hH : Hᴴ = H) :
    ((Xᴴ * ((Complex.I * (ℏ : ℂ))⁻¹ • (H * X - X * H))).trace).re = 0 := by
  have hA : star (Xᴴ * (H * X)).trace = (Xᴴ * (H * X)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  have hB : star (Xᴴ * (X * H)).trace = (Xᴴ * (X * H)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm H, Matrix.mul_assoc]
  have imA : (Xᴴ * (H * X)).trace.im = 0 := by
    have h := congrArg Complex.im hA
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have imB : (Xᴴ * (X * H)).trace.im = 0 := by
    have h := congrArg Complex.im hB
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul,
    Complex.mul_re, Complex.inv_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.sub_im, imA, imB]
  simp

private theorem hasDerivAt_kineticNormSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => Complex.normSq (f s))
      (2 * (star (f t) * f').re) t := by
  have hre : HasDerivAt (fun s => (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have him : HasDerivAt (fun s => (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  convert (hre.mul hre).add (him.mul him) using 1
  · ext s
    exact Complex.normSq_apply (f s)
  · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

namespace QuantumTheory.Models.OrbitalRelaxation

open AngularKernel

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- The total squared Frobenius norm of an angular matrix density. -/
def orbitalKineticEnergy (X : Ω → ComplexOrbitalMatrix) : ℝ :=
  ∑ p, ∑ i, ∑ j, Complex.normSq (X p i j)

/-- Each entry is bounded by the square root of the total squared Frobenius norm. -/
theorem norm_matrixEntry_le_sqrt_orbitalKineticEnergy
    (X : Ω → ComplexOrbitalMatrix) (p : Ω) (i j : Fin 3) :
    ‖X p i j‖ ≤ Real.sqrt (orbitalKineticEnergy X) := by
  apply Real.le_sqrt_of_sq_le
  rw [← Complex.normSq_eq_norm_sq]
  calc
    Complex.normSq (X p i j) ≤ ∑ b, Complex.normSq (X p i b) :=
      Finset.single_le_sum (fun b _ => Complex.normSq_nonneg (X p i b)) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ b, Complex.normSq (X p a b) :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ =>
        Complex.normSq_nonneg (X p a b)) (Finset.mem_univ i)
    _ ≤ orbitalKineticEnergy X :=
      Finset.single_le_sum (fun q _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        Complex.normSq_nonneg (X q a b)) (Finset.mem_univ p)

private theorem scalarCollision_nonpos (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) (f : Ω → ℝ) :
    (∑ p, f p * finiteCollision data.kernel f p) ≤ 0 := by
  have hnonneg : 0 ≤ ∑ p, ∑ q, data.kernel p q * (f q - f p)^2 :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (data.kernel_nonneg p q) (sq_nonneg _)
  linarith [two_mul_sum_mul_finiteCollision_eq_neg_sum_sq data.kernel hK f]

private theorem matrixCollisionRe_eq (data : AngularKernelMoments Ω)
    (X : Ω → ComplexOrbitalMatrix) (p : Ω) (i j : Fin 3) :
    (matrixAngularCollision data X p i j).re =
      finiteCollision data.kernel (fun q => (X q i j).re) p := by
  rw [matrixAngularCollision, Matrix.sum_apply, finiteCollision_eq]
  change Complex.reCLM (∑ q, (data.kernel p q • (X q - X p)) i j) = _
  simp only [map_sum, Complex.reCLM_apply, Matrix.smul_apply, Complex.smul_re,
    Matrix.sub_apply, Complex.sub_re, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem matrixCollisionIm_eq (data : AngularKernelMoments Ω)
    (X : Ω → ComplexOrbitalMatrix) (p : Ω) (i j : Fin 3) :
    (matrixAngularCollision data X p i j).im =
      finiteCollision data.kernel (fun q => (X q i j).im) p := by
  rw [matrixAngularCollision, Matrix.sum_apply, finiteCollision_eq]
  change Complex.imCLM (∑ q, (data.kernel p q • (X q - X p)) i j) = _
  simp only [map_sum, Complex.imCLM_apply, Matrix.smul_apply, Complex.smul_im,
    Matrix.sub_apply, Complex.sub_im, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem finiteCollisionEnergy_nonpos (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) (X : Ω → ComplexOrbitalMatrix) :
    (∑ p, ∑ i, ∑ j, (star (X p i j) * matrixAngularCollision data X p i j).re) ≤ 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro j _
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, matrixCollisionRe_eq, matrixCollisionIm_eq, Finset.sum_add_distrib]
  exact add_nonpos (scalarCollision_nonpos data hK (fun p => (X p i j).re))
    (scalarCollision_nonpos data hK (fun p => (X p i j).im))

private theorem orbitalKineticRHS_energyPair_nonpos (ℏ : ℝ) (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) (H X : Ω → ComplexOrbitalMatrix)
    (hH : ∀ p, (H p)ᴴ = H p) :
    (∑ p, ∑ i, ∑ j, (star (X p i j) * orbitalKineticRHS ℏ data H X p i j).re) ≤ 0 := by
  have hzero (p : Ω) :
      (∑ i, ∑ j, (star (X p i j) * orbitalPrecession ℏ (H p) (X p) i j).re) = 0 := by
    have hd := precessionTrace_re_eq_zero ℏ (H p) (X p) (hH p)
    rw [← orbitalPrecession, kineticTrace_eq_entrySum] at hd
    change Complex.reCLM (∑ i, ∑ j, star (X p i j) *
      orbitalPrecession ℏ (H p) (X p) i j) = 0 at hd
    simpa only [map_sum, Complex.reCLM_apply] using hd
  simp only [orbitalKineticRHS, Matrix.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib,
    hzero, zero_add]
  exact finiteCollisionEnergy_nonpos data hK X

/-- Under symmetric nonnegative angular scattering and Hermitian precession Hamiltonians,
the supplied kinetic trajectory cannot increase its total squared Frobenius norm.
Hermiticity of the evolving matrices is not required. -/
theorem orbitalKineticEnergy_antitoneOn_Icc (ℏ : ℝ) (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) (H : Ω → ComplexOrbitalMatrix)
    (hH : ∀ p, (H p)ᴴ = H p) (ρ : ℝ → Ω → ComplexOrbitalMatrix) {a b : ℝ}
    (hρ : ∀ t ∈ Set.Icc a b, ∀ p i j, HasDerivAt (fun s => ρ s p i j)
      (orbitalKineticRHS ℏ data H (ρ t) p i j) t) :
    AntitoneOn (fun t => orbitalKineticEnergy (ρ t)) (Set.Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun s => orbitalKineticEnergy (ρ s))
        (2 * ∑ p, ∑ i, ∑ j, (star (ρ t p i j) * orbitalKineticRHS ℏ data H (ρ t) p i j).re) t := by
    unfold orbitalKineticEnergy
    simp only [Finset.mul_sum]
    exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => hasDerivAt_kineticNormSq (hρ t ht p i j)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt) (fun t ht =>
    (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (orbitalKineticRHS_energyPair_nonpos ℏ data hK H (ρ t) hH)

end
end QuantumTheory.Models.OrbitalRelaxation
