import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.CurrentInPlaneResolvent
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundaryWeakDisorder
import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Bessel

set_option linter.style.header false

/-!
# The leading crossed current on a radial axis

The shell mass and the ladder factor combine to give a single denominator.
The longitudinal and transverse Pauli coefficients see opposite second harmonics.
-/

namespace QuantumTheory.Models.MassiveDirac
noncomputable section
open Filter MeasureTheory InternalSpace PolarRadialKernels
open scoped Matrix.Norms.Operator Topology

/-- The disorder-weighted radial Fourier current on the clean shell, with
momentum energy `b = v p_F` and dimensionless separation `s = p_F r / ℏ`. -/
def onShellRadialCurrent (m E b s : ℝ) (_hE : 0 < E) (i : Fin 2) : InternalSpace.PauliMatrix :=
  let J (n : ℕ) := Complex.besselJ n (s : ℂ)
  let D := (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2
  if i = 0 then
    (2 * Complex.I * b * E * J 1 / D) • (1 : InternalSpace.PauliMatrix) +
    ((b : ℂ) ^ 2 * (J 0 - J 2) / D) • InternalSpace.pauliX +
    (2 * Complex.I * b * m * J 1 / D) • InternalSpace.pauliZ
  else
    ((b : ℂ) ^ 2 * (J 0 + J 2) / D) • InternalSpace.pauliY

private theorem shell_sandwich (m E b s : ℝ) (i j k : Fin 2) (hb : b ^ 2 = E ^ 2 - m ^ 2) :
    let N := polarPauliMatrix E b m
    (∫ θ in (0 : ℝ)..(2 * Real.pi), polarFourierRadialPhase s θ *
      (N θ * inPlanePauli i * N θ) j k) =
      ((2 * Real.pi : ℝ) : ℂ) *
      (if i = 0 then
        ((2 * Complex.I * b * E * Complex.besselJ 1 s) • (1 : InternalSpace.PauliMatrix) +
        ((b : ℂ) ^ 2 * (Complex.besselJ 0 s - Complex.besselJ 2 s)) • InternalSpace.pauliX +
        (2 * Complex.I * b * m * Complex.besselJ 1 s) • InternalSpace.pauliZ)
      else ((b : ℂ) ^ 2 * (Complex.besselJ 0 s + Complex.besselJ 2 s)) • InternalSpace.pauliY) j k := by
  intro N
  have hN : Continuous N := by unfold N polarPauliMatrix; fun_prop
  have _hi : IntervalIntegrable (fun θ => polarFourierRadialPhase s θ *
      (N θ * inPlanePauli i * N θ) j k) volume 0 (2 * Real.pi) :=
    ((continuous_polarFourierRadialPhase (continuous_const (y := s)) continuous_id).mul
    (((hN.mul (continuous_const (y := inPlanePauli i))).mul hN).matrix_elem j k)).intervalIntegrable
      (μ := volume) 0 (2 * Real.pi)
  let c : Fin 2 → ℂ := fun l => if l = i then 1 else 0
  let H := polarPauliInPlaneHarmonics E b m E b m c
  let e := Matrix.entryLinearMap ℂ ℂ j k
  let a := H.mapRange e (map_zero e)
  have h (θ : ℝ) : (N θ * inPlanePauli i * N θ) j k =
      a.fourierSum AngularHarmonics.quadraticModes θ := by
    have hc : inPlanePauli i = c 0 • pauliX + c 1 • pauliY := by
      fin_cases i <;> simp [c, inPlanePauli, inPlanePauliAxis, pauliBasis]
    rw [hc, polarPauliMatrix_inPlane_sandwich_eq_harmonics]
    simp [a, e, H, Finsupp.fourierSum_mapRange, Matrix.entryLinearMap_apply]
  have hm : (E : ℂ) ^ 2 - (m : ℂ) ^ 2 = (b : ℂ) ^ 2 := by exact_mod_cast hb.symm
  simp_rw [h]
  have hf := integral_polarFourierRadialPhase_fourierSum AngularHarmonics.quadraticModes a s 0
  simp only [sub_zero] at hf
  rw [hf, polarFourierSum_quadratic]
  fin_cases i <;>
    simp [polarFourierAngularKernel_eq_besselJ, Complex.I_sq,
      a, H, c, e, Finsupp.cosMode_mapRange, Finsupp.sinMode_mapRange, Finsupp.mapRange_apply,
      Matrix.entryLinearMap_apply, polarPauliInPlaneHarmonics, pauliSandwichInPlaneCoefficients,
      ← pow_two, hm, Matrix.add_apply, Matrix.smul_apply, InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ] <;> ring

/-- Both Cartesian source currents at fixed signed radius, including their first and
second angular harmonics. The two limits are ordered at fixed metallic cutoff. -/
theorem tendsto_weightedRadialCurrent_ordered (v m E ℏ P r : ℝ) (i : Fin 2)
    (hv : v ≠ 0) (hh : ℏ ≠ 0) (hP : 0 ≤ P) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let p := √((E ^ 2 - m ^ 2) / v ^ 2)
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ) •
      finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock (_hbar_ne := ⟨hh⟩)
        i v m E q.2 q.1 ℏ P r) (l.curry l)
      (𝓝 (onShellRadialCurrent m E (v * p) (p * r / ℏ) ((abs_nonneg m).trans_lt hmetal) i)) := by
  letI : NeZero v := ⟨hv⟩
  letI : NeZero ℏ := ⟨hh⟩
  intro p l
  let b := v * p
  let s := p * r / ℏ
  let N := polarPauliMatrix E b m
  let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal)
  have ha : 0 < E ^ 2 - m ^ 2 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
  have hb : b ^ 2 = E ^ 2 - m ^ 2 := by
    rw [show b = v * p from rfl, mul_pow, Real.sq_sqrt (div_nonneg ha.le (sq_nonneg v)),
      mul_div_cancel₀ _ (pow_ne_zero 2 hv)]
  have _hk : 1 - κ ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  have _hD : (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2 ≠ 0 := by
    have hE := (abs_nonneg m).trans_lt hmetal
    exact_mod_cast (show E ^ 2 + 3 * m ^ 2 ≠ 0 by positivity)
  have hc : ((((2 * (E ^ 2 + m ^ 2))⁻¹ / (2 * Real.pi) : ℝ) : ℂ) *
      (1 - κ)⁻¹) * ((2 * Real.pi : ℝ) : ℂ) = ((E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2)⁻¹ := by
    have hE := (abs_nonneg m).trans_lt hmetal
    have hd : 1 - continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal) =
        (E ^ 2 + 3 * m ^ 2) / (2 * (E ^ 2 + m ^ 2)) := by
      unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      field_simp
      ring
    have _hd : ((1 - continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
        m E (sq_add_sq_ne_zero_of_metallic hmetal) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      exact _hk
    unfold κ
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hd]
    norm_cast
    field_simp
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro k
  have hn (θ : ℝ) : (E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ +
      (((v * p * Real.cos θ : ℝ) : ℂ) • InternalSpace.pauliX + ((v * p * Real.sin θ : ℝ) : ℂ) • InternalSpace.pauliY) =
      N θ := by
    simp only [N, polarPauliMatrix, b, InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ, Complex.ofReal_mul]
    module
  have hph (θ : ℝ) : Complex.exp (Complex.I *
      ((dotProduct (polarPoint2D p θ) (polarPoint2D r 0) / ℏ : ℝ) : ℂ)) =
      polarFourierRadialPhase s θ := by
    rw [dotProduct_polarPoint2D, sub_zero, polarFourierRadialPhase, mul_div_right_comm]
  have hN : Continuous N := by unfold N polarPauliMatrix; fun_prop
  have hphase := continuous_polarFourierRadialPhase (continuous_const (y := s)) continuous_id
  have hi (M : InternalSpace.PauliMatrix) : IntervalIntegrable (fun θ => polarFourierRadialPhase s θ *
      (N θ * M * N θ) j k) volume 0 (2 * Real.pi) :=
    (hphase.mul (((hN.mul (continuous_const (y := M))).mul hN).matrix_elem j k)).intervalIntegrable _ _
  have _hi := hi (inPlanePauli i)
  have _hκ := hi ((1 - κ)⁻¹ • inPlanePauli i)
  have _hscaled := _hi.const_mul (1 - κ)⁻¹
  have _hshell : IntervalIntegrable (fun θ =>
      Complex.exp (Complex.I * ((dotProduct (polarPoint2D p θ) (polarPoint2D r 0) / ℏ : ℝ) : ℂ)) *
      (((E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ +
          (((v * p * Real.cos θ : ℝ) : ℂ) • InternalSpace.pauliX + ((v * p * Real.sin θ : ℝ) : ℂ) • InternalSpace.pauliY)) *
        ((1 - κ)⁻¹ • inPlanePauli i) *
        ((E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ +
          (((v * p * Real.cos θ : ℝ) : ℂ) • InternalSpace.pauliX + ((v * p * Real.sin θ : ℝ) : ℂ) • InternalSpace.pauliY))) j k)
      volume 0 (2 * Real.pi) := by
    simp_rw [hph, hn]
    exact _hκ
  have ht := tendsto_weightedFourier_current_onShell_ordered v m E ℏ P i j k .advanced
    (polarPoint2D r 0) hv hh hP hmetal hcut
  dsimp only at ht
  change Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ) *
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock i v m E q.2 q.1 ℏ P r j k)
    _ (𝓝 (onShellRadialCurrent m E b s ((abs_nonneg m).trans_lt hmetal) i j k))
  simp_rw [← finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_radialAxis_eq]
  have heq (θ : ℝ) : polarFourierRadialPhase s θ *
      (N θ * ((1 - κ)⁻¹ • inPlanePauli i) * N θ) j k =
      (1 - κ)⁻¹ * (polarFourierRadialPhase s θ * (N θ * inPlanePauli i * N θ) j k) := by
    rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  simp only [show √((E ^ 2 - m ^ 2) / v ^ 2) = p from rfl,
    show (↑(continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal)) : ℂ) =
      κ from rfl] at ht
  have entry (θ : ℝ) :
      Complex.exp (Complex.I * ((dotProduct (polarPoint2D p θ) (polarPoint2D r 0) / ℏ : ℝ) : ℂ)) *
      (((E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ +
          (((v * p * Real.cos θ : ℝ) : ℂ) • InternalSpace.pauliX + ((v * p * Real.sin θ : ℝ) : ℂ) • InternalSpace.pauliY)) *
        ((1 - κ)⁻¹ • inPlanePauli i) *
        ((E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ +
          (((v * p * Real.cos θ : ℝ) : ℂ) • InternalSpace.pauliX + ((v * p * Real.sin θ : ℝ) : ℂ) • InternalSpace.pauliY))) j k =
      (1 - κ)⁻¹ * (polarFourierRadialPhase s θ * (N θ * inPlanePauli i * N θ) j k) := by
    rw [hph, hn, heq]
  simp_rw [entry] at ht
  rw [intervalIntegral.integral_const_mul, shell_sandwich m E b s i j k hb,
    ← mul_assoc, ← mul_assoc, hc] at ht
  convert ht using 2
  · congr 1
  unfold onShellRadialCurrent
  split <;> simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, div_eq_mul_inv] <;>
    generalize ((E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2)⁻¹ = prefactor <;> ring

end
end QuantumTheory.Models.MassiveDirac
