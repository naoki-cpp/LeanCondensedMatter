import LeanCondensedMatter.Models.OrbitalRelaxation.KineticProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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

private theorem precessionTrace_re_eq_zero (ℏ : ℝ) [_hbar_ne : NeZero ℏ]
    (H X : Matrix n n ℂ) (hH : Hᴴ = H) :
    ((Xᴴ * ((Complex.I * (ℏ : ℂ))⁻¹ • (H * X - X * H))).trace).re = 0 := by
  have hA : star (Xᴴ * (H * X)).trace = (Xᴴ * (H * X)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
  have hB : star (Xᴴ * (X * H)).trace = (Xᴴ * (X * H)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm H, Matrix.mul_assoc]
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul,
    Complex.mul_re, Complex.inv_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.sub_im, Complex.conj_eq_iff_im.mp hA, Complex.conj_eq_iff_im.mp hB]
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

theorem orbitalKineticEnergy_nonneg (X : Ω → ComplexOrbitalMatrix) :
    0 ≤ orbitalKineticEnergy X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem orderedDiffProduct (b x : Ω → ℂ) (hb : ∑ p, b p = 0) :
    ∑ p, ∑ q, (b q - b p) * (x q - x p) =
      2 * (Fintype.card Ω : ℂ) * ∑ p, b p * x p := by
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hb, zero_mul, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

private theorem orderedDiffNorm (b : Ω → ℂ) (hb : ∑ p, b p = 0) :
    ∑ p, ∑ q, Complex.normSq (b q - b p) =
      2 * (Fintype.card Ω : ℝ) * ∑ p, Complex.normSq (b p) := by
  have h := congrArg Complex.re (orderedDiffProduct b (fun p => star (b p)) hb)
  simp only [Complex.star_def] at h
  simp only [← map_sub (starRingEnd ℂ)] at h
  simpa only [Complex.mul_conj, Complex.star_def, Complex.re_sum,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero, Complex.mul_im, add_zero, zero_add] using h

/-- The squared trace pairing against a centered angular matrix field sees only
the pairwise spread of the density. The spread sums ordered pairs; the energy
of the probe is an unnormalized sum. -/
theorem angularTraceMoment_sq_le_of_centered [Nonempty Ω] (B X : Ω → ComplexOrbitalMatrix)
    (hB : ∑ p, B p = 0) :
    2 * (Fintype.card Ω : ℝ) ^ 3 * angularTraceMoment B X ^ 2 ≤
      orbitalKineticEnergy B * (∑ i, ∑ j, ∑ p, ∑ q, Complex.normSq (X q i j - X p i j)) := by
  classical
  let I := Fin 3 × Fin 3 × Ω × Ω
  let b (k : I) := B k.2.2.2 k.1 k.2.1 - B k.2.2.1 k.1 k.2.1
  let x (k : I) := X k.2.2.2 k.2.1 k.1 - X k.2.2.1 k.2.1 k.1
  have hc (i j : Fin 3) : ∑ p, B p i j = 0 := by
    simpa only [Matrix.sum_apply, Matrix.zero_apply] using
      congrArg (fun M : ComplexOrbitalMatrix => M i j) hB
  have hab (i j : Fin 3) := congrArg Complex.re
    (orderedDiffProduct (fun p => B p i j) (fun p => X p j i) (hc i j))
  simp only [Complex.re_sum, Complex.mul_re (2 * _), Complex.mul_re 2, Complex.mul_im 2,
    Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero,
    zero_mul, sub_zero, add_zero] at hab
  have hb : ∑ k, Complex.normSq (b k) = 2 * (Fintype.card Ω : ℝ) * orbitalKineticEnergy B := by
    simp only [I, b, Fintype.sum_prod_type, orderedDiffNorm _ (hc _ _), ← Finset.mul_sum]
    unfold orbitalKineticEnergy
    congr 1
    rw [Finset.sum_comm (f := fun p i => ∑ j, Complex.normSq (B p i j))]
    simp_rw [Finset.sum_comm (f := fun p j => Complex.normSq (B p _ j))]
  have hx : ∑ k, Complex.normSq (x k) = ∑ i, ∑ j, ∑ p, ∑ q, Complex.normSq (X q i j - X p i j) := by
    simp only [I, x, Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun i j => ∑ p, ∑ q, Complex.normSq (X q j i - X p j i))]
  have hz : ∑ k, (b k * x k).re = 2 * (Fintype.card Ω : ℝ) ^ 2 * angularTraceMoment B X := by
    simp only [I, b, x, Fintype.sum_prod_type, hab, ← Finset.mul_sum, angularTraceMoment,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [Finset.sum_comm (f := fun p i => ∑ j, (B p i j * X p j i).re)]
    simp_rw [Finset.sum_comm (f := fun p j => (B p _ j * X p j _).re)]
    field_simp
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun k _ => Complex.normSq_nonneg (b k)) (fun k _ => Complex.normSq_nonneg (x k))
    (r := fun k => (b k * x k).re) (fun k _ => by
      rw [← Complex.normSq_mul, Complex.normSq_apply]
      nlinarith only [sq_nonneg (b k * x k).im])
  rw [hz, hb, hx] at h
  have hN : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (le_of_mul_le_mul_left (a := 2 * (Fintype.card Ω : ℝ)) _ (by positivity))
  linarith only [h]

/-- Each entry is bounded by the square root of the total squared Frobenius norm. -/
theorem norm_matrixEntry_le_sqrt_orbitalKineticEnergy
    (X : Ω → ComplexOrbitalMatrix) (p : Ω) (i j : Fin 3) :
    ‖X p i j‖ ≤ Real.sqrt (orbitalKineticEnergy X) := by
  have _he := orbitalKineticEnergy_nonneg X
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

/-- Weighted angular differences of the full matrix density. The gain-minus-loss
generator uses an unnormalized sum, so both orientations of each pair occur here.
No moment projection or degree-two rate enters this quadratic form. -/
def orbitalAngularDissipation (data : AngularKernelMoments Ω) (X : Ω → ComplexOrbitalMatrix) : ℝ :=
  ∑ i, ∑ j, ∑ p, ∑ q, data.kernel p q * Complex.normSq (X q i j - X p i j)

private theorem entry_collision_dissipation (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) (X : Ω → ComplexOrbitalMatrix)
    (i j : Fin 3) :
    2 * (∑ p, (star (X p i j) * matrixAngularCollision data X p i j).re) =
      - ∑ p, ∑ q, data.kernel p q * Complex.normSq (X q i j - X p i j) := by
  let u (p : Ω) := (X p i j).re
  let v (p : Ω) := (X p i j).im
  calc
    _ = 2 * (∑ p, u p * finiteCollision data.kernel u p) +
        2 * (∑ p, v p * finiteCollision data.kernel v p) := by
      simp [u, v, matrixAngularCollision_apply, finiteCollision,
        Complex.mul_re, Finset.sum_add_distrib, mul_add]
    _ = _ := by
      rw [two_mul_sum_mul_finiteCollision_eq_neg_sum_sq data.kernel hK u,
        two_mul_sum_mul_finiteCollision_eq_neg_sum_sq data.kernel hK v]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, u, v, mul_add,
        Finset.sum_add_distrib, sq, neg_add_rev]
      ring

private theorem orbitalKineticRHS_energyPair (ℏ : ℝ) [_hbar_ne : NeZero ℏ]
    (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) (H X : Ω → ComplexOrbitalMatrix)
    (hH : ∀ p, (H p)ᴴ = H p) :
    2 * (∑ p, ∑ i, ∑ j, (star (X p i j) * orbitalKineticRHS ℏ data H X p i j).re) =
      -orbitalAngularDissipation data X := by
  have hzero (p : Ω) :
      (∑ i, ∑ j, (star (X p i j) * orbitalPrecession ℏ (H p) (X p) i j).re) = 0 := by
    have hd := precessionTrace_re_eq_zero ℏ (H p) (X p) (hH p)
    rw [← orbitalPrecession, kineticTrace_eq_entrySum] at hd
    change Complex.reCLM (∑ i, ∑ j, star (X p i j) *
      orbitalPrecession ℏ (H p) (X p) i j) = 0 at hd
    simpa only [map_sum, Complex.reCLM_apply] using hd
  simp only [orbitalKineticRHS, Matrix.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib,
    hzero, zero_add]
  rw [Finset.sum_comm (f := fun p i =>
    ∑ j, (star (X p i j) * matrixAngularCollision data X p i j).re)]
  simp_rw [Finset.sum_comm (f := fun p j =>
    (star (X p _ j) * matrixAngularCollision data X p _ j).re)]
  calc
    _ = ∑ i, ∑ j, 2 * (∑ p, (star (X p i j) * matrixAngularCollision data X p i j).re) := by
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, -∑ p, ∑ q, data.kernel p q * Complex.normSq (X q i j - X p i j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        entry_collision_dissipation data hK X i j
    _ = _ := by simp only [orbitalAngularDissipation, Finset.sum_neg_distrib]

/-- Exact dissipation of the full squared Frobenius norm. Hermitian precession is
energy-neutral even when its Hamiltonian varies across the angular grid. -/
theorem hasDerivAt_orbitalKineticEnergy (ℏ : ℝ) [_hbar_ne : NeZero ℏ]
    (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) (H : Ω → ComplexOrbitalMatrix)
    (hH : ∀ p, (H p)ᴴ = H p) (ρ : ℝ → Ω → ComplexOrbitalMatrix) (t : ℝ)
    (hρ : ∀ p i j, HasDerivAt (fun s => ρ s p i j)
      (orbitalKineticRHS ℏ data H (ρ t) p i j) t) :
    HasDerivAt (fun s => orbitalKineticEnergy (ρ s)) (-orbitalAngularDissipation data (ρ t)) t := by
  rw [← orbitalKineticRHS_energyPair ℏ data hK H (ρ t) hH]
  unfold orbitalKineticEnergy
  simp only [Finset.mul_sum]
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun i _ =>
    HasDerivAt.fun_sum fun j _ => hasDerivAt_kineticNormSq (hρ p i j)

/-- On a finite time window the entire cost of angular differences is paid by the
initial-to-final energy drop, with no assumption that the density stays mean-zero. -/
theorem integral_orbitalAngularDissipation (ℏ : ℝ) [_hbar_ne : NeZero ℏ]
    (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) (H : Ω → ComplexOrbitalMatrix)
    (hH : ∀ p, (H p)ᴴ = H p) (ρ : ℝ → Ω → ComplexOrbitalMatrix) {a b : ℝ} (hab : a ≤ b)
    (hρ : ∀ t ∈ Set.Icc a b, ∀ p i j, HasDerivAt (fun s => ρ s p i j)
      (orbitalKineticRHS ℏ data H (ρ t) p i j) t) :
    (∫ s in a..b, orbitalAngularDissipation data (ρ s)) =
      orbitalKineticEnergy (ρ a) - orbitalKineticEnergy (ρ b) := by
  have hc (p : Ω) (i j : Fin 3) : ContinuousOn (fun s => ρ s p i j) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => (hρ t ht p i j).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun s => orbitalAngularDissipation data (ρ s)) (Set.uIcc a b) := by
    unfold orbitalAngularDissipation
    fun_prop (disch := assumption)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun t ht => hasDerivAt_orbitalKineticEnergy ℏ data hK H hH ρ t
      (hρ t (by simpa [Set.uIcc_of_le hab] using ht))) hD.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- A uniform lower bound on the symmetric rates controls the time integral of the
unweighted angular spread of the full density. For positive `m` the resulting
bound is independent of the length of the time window; it does not supply a
pointwise smallness estimate for discarded modes. -/
theorem angularSpread_integral_le_energy_drop (ℏ : ℝ) [_hbar_ne : NeZero ℏ]
    (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) {m : ℝ} (hm : ∀ p q, m ≤ data.kernel p q)
    (H : Ω → ComplexOrbitalMatrix) (hH : ∀ p, (H p)ᴴ = H p)
    (ρ : ℝ → Ω → ComplexOrbitalMatrix) {a b : ℝ} (hab : a ≤ b)
    (hρ : ∀ t ∈ Set.Icc a b, ∀ p i j, HasDerivAt (fun s => ρ s p i j)
      (orbitalKineticRHS ℏ data H (ρ t) p i j) t) :
    m * (∫ s in a..b, ∑ i, ∑ j, ∑ p, ∑ q, Complex.normSq (ρ s q i j - ρ s p i j)) ≤
      orbitalKineticEnergy (ρ a) - orbitalKineticEnergy (ρ b) := by
  have hc (p : Ω) (i j : Fin 3) : ContinuousOn (fun s => ρ s p i j) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => (hρ t ht p i j).continuousAt.continuousWithinAt
  have _hD : IntervalIntegrable (fun s => orbitalAngularDissipation data (ρ s)) MeasureTheory.volume a b := by
    unfold orbitalAngularDissipation
    apply ContinuousOn.intervalIntegrable
    fun_prop (disch := assumption)
  rw [← integral_orbitalAngularDissipation ℏ data hK H hH ρ hab hρ,
    ← intervalIntegral.integral_const_mul]
  unfold orbitalAngularDissipation
  apply intervalIntegral.integral_mono_on hab
  · apply ContinuousOn.intervalIntegrable
    fun_prop (disch := assumption)
  · apply ContinuousOn.intervalIntegrable
    fun_prop (disch := assumption)
  · intro t _
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_right (hm p q) (Complex.normSq_nonneg _)

/-- Under symmetric nonnegative angular scattering and Hermitian precession Hamiltonians,
the supplied kinetic trajectory cannot increase its total squared Frobenius norm.
Hermiticity of the evolving matrices is not required. -/
theorem orbitalKineticEnergy_antitoneOn_Icc (ℏ : ℝ) [_hbar_ne : NeZero ℏ]
    (data : AngularKernelMoments Ω)
    (hK : ∀ p q, data.kernel p q = data.kernel q p) (H : Ω → ComplexOrbitalMatrix)
    (hH : ∀ p, (H p)ᴴ = H p) (ρ : ℝ → Ω → ComplexOrbitalMatrix) {a b : ℝ}
    (hρ : ∀ t ∈ Set.Icc a b, ∀ p i j, HasDerivAt (fun s => ρ s p i j)
      (orbitalKineticRHS ℏ data H (ρ t) p i j) t) :
    AntitoneOn (fun t => orbitalKineticEnergy (ρ t)) (Set.Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :=
    hasDerivAt_orbitalKineticEnergy ℏ data hK H hH ρ t (hρ t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt) (fun t ht =>
    (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  apply neg_nonpos.mpr
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg (data.kernel_nonneg p q) (Complex.normSq_nonneg _)

end
end QuantumTheory.Models.OrbitalRelaxation
