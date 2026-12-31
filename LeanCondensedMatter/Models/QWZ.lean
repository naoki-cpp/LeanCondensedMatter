import LeanCondensedMatter.Transport.Topology
import LeanCondensedMatter.Transport.Topology.PeriodicFrame
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Math.Analysis.Calculus.MidpointRule
import LeanCondensedMatter.Math.Analysis.Calculus.PeriodicIntegral
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp
import LeanCondensedMatter.Transport.Topology.TimeReversal
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.Euclidean
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Qi–Wu–Zhang square-lattice Hamiltonian

Use dimensionless angles on [0,2π)². The Chern integral is −∫ Ω dkₓ dkᵧ / (2π),
not a cell average with normalized measure dkₓ dkᵧ / (2π)². In Qi, Wu and Zhang,
[arXiv:cond-mat/0505308](https://arxiv.org/abs/cond-mat/0505308), Eqs. (1), (7),
drop the scalar dispersion, set V = 1, c = −1, eₛ = m + 2 and rotate the Pauli
coefficient vector by +π/2 about z. This changes (sin kᵧ, −sin kₓ) to (sin kₓ, sin kᵧ).
At fixed `eₛ = m + 2`, the reflection of the third Pauli component from the paper's positive
`c` case reverses the degree in Eq. (6); the signed table in Eq. (8) cannot be copied without
that sign change. Removing the scalar dispersion leaves the band projectors but need not
preserve a common chemical-potential gap (Eq. (5)). The zero-Fermi-energy gap proved here is
for the traceless model, not a Hall quantization result.
-/

namespace QuantumTheory.Models.QWZ

open Real InternalSpace Transport.Topology

noncomputable section

/-- Reciprocal translations of the unit square lattice in angle coordinates. -/
def reciprocalLattice : Submodule ℤ (ℝ × ℝ) :=
  (ℤ ∙ (2 * π)).prod (ℤ ∙ (2 * π))

/-- Real coefficients of the traceless Bloch matrix in the Pauli basis (Qi–Wu–Zhang Eq. (7), convention above). -/
def coefficients (m : ℝ) (k : ℝ × ℝ) (a : PauliAxis) : ℝ :=
  pauliAxisComponent a (sin k.1) (sin k.2) (m + cos k.1 + cos k.2)

/-- The QWZ Hamiltonian with dimensionless mass parameter `m`. -/
def blochHamiltonian (m : ℝ) :
    PeriodicBlochHamiltonian (H := EuclideanSpace ℂ (Fin 2)) reciprocalLattice where
  hamiltonian k :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (pauliCombination (fun a => (coefficients m k a : ℂ)))
  selfAdjoint k := (pauliCombination_ofReal_isHermitian (coefficients m k)).isSelfAdjoint.map
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  periodic := by
    rintro ⟨⟨x, y⟩, h⟩ ⟨kx, ky⟩
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp h
    obtain ⟨i, rfl⟩ := Submodule.mem_span_singleton.mp (show x ∈ ℤ ∙ (2 * π) from hx)
    obtain ⟨j, rfl⟩ := Submodule.mem_span_singleton.mp (show y ∈ ℤ ∙ (2 * π) from hy)
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (pauliCombination (fun a =>
      (coefficients m (i • (2 * π) + kx, j • (2 * π) + ky) a : ℂ))) = _
    simp only [coefficients, zsmul_eq_mul, add_comm _ kx, add_comm _ ky,
      sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  smooth := by
    simp only [pauliCombination_eq_components, coefficients, pauliAxisComponent,
      map_add, map_smul]
    simp only [Complex.coe_smul]
    fun_prop

/-- Square of the positive branch energy, extended across band touchings. -/
def energySq (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  sin k.1 ^ 2 + sin k.2 ^ 2 + (m + cos k.1 + cos k.2) ^ 2

/-- Smallest squared positive-branch energy, obtained at one of Γ, X, or M. -/
def minimumEnergySq (m : ℝ) : ℝ :=
  min ((m + 2) ^ 2) (min (m ^ 2) ((m - 2) ^ 2))

/-- The squared dispersion is bounded below by its smallest high-symmetry value.
In the two cosines it is bilinear, with nonnegative interpolation weights
on [−1,1]². No gap hypothesis is needed for this bound. -/
theorem minimumEnergySq_le (m : ℝ) (k : ℝ × ℝ) : minimumEnergySq m ≤ energySq m k := by
  let x := cos k.1
  let y := cos k.2
  let L := minimumEnergySq m
  have hx₁ : 0 ≤ 1 + x := by linarith [Real.neg_one_le_cos k.1]
  have hx₂ : 0 ≤ 1 - x := by linarith [Real.cos_le_one k.1]
  have hy₁ : 0 ≤ 1 + y := by linarith [Real.neg_one_le_cos k.2]
  have hy₂ : 0 ≤ 1 - y := by linarith [Real.cos_le_one k.2]
  have hm₁ : 0 ≤ (m + 2) ^ 2 - L := sub_nonneg.mpr (min_le_left _ _)
  have hm₂ : 0 ≤ m ^ 2 - L := sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _))
  have hm₃ : 0 ≤ (m - 2) ^ 2 - L := sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _))
  have he : energySq m k = m ^ 2 + 2 + 2 * m * (x + y) + 2 * x * y := by
    dsimp [energySq, x, y]
    nlinarith [Real.sin_sq_add_cos_sq k.1, Real.sin_sq_add_cos_sq k.2]
  have h : 0 ≤ (1 + x) * (1 + y) * ((m + 2) ^ 2 - L) +
      ((1 + x) * (1 - y) + (1 - x) * (1 + y)) * (m ^ 2 - L) +
      (1 - x) * (1 - y) * ((m - 2) ^ 2 - L) := by
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hx₁ hy₁) hm₁)
      (mul_nonneg (add_nonneg (mul_nonneg hx₁ hy₂) (mul_nonneg hx₂ hy₁)) hm₂))
      (mul_nonneg (mul_nonneg hx₂ hy₂) hm₃)
  have hid : (1 + x) * (1 + y) * ((m + 2) ^ 2 - L) +
      ((1 + x) * (1 - y) + (1 - x) * (1 + y)) * (m ^ 2 - L) +
      (1 - x) * (1 - y) * ((m - 2) ^ 2 - L) = 4 * (energySq m k - L) := by
    rw [he]
    ring
  change L ≤ energySq m k
  linarith only [h, hid]

/-- The minimum is attained on the momentum torus, even at critical masses.
The least direct splitting of the two branches is twice the square root of this value. -/
theorem isLeast_energySq (m : ℝ) : IsLeast (Set.range (energySq m)) (minimumEnergySq m) := by
  refine ⟨?_, ?_⟩
  · unfold minimumEnergySq
    rcases min_choice ((m + 2) ^ 2) (min (m ^ 2) ((m - 2) ^ 2)) with h | h
    · rw [h]
      refine ⟨(0, 0), ?_⟩
      simp only [energySq, Real.sin_zero, Real.cos_zero]
      ring
    · rw [h]
      rcases min_choice (m ^ 2) ((m - 2) ^ 2) with h' | h'
      · rw [h']
        refine ⟨(π, 0), ?_⟩
        simp only [energySq, Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero]
        ring
      · rw [h']
        refine ⟨(π, π), ?_⟩
        simp only [energySq, Real.sin_pi, Real.cos_pi]
        ring
  · rintro z ⟨k, rfl⟩
    exact minimumEnergySq_le m k

/-- Operator dispersion identity on the whole covering space. -/
theorem hamiltonian_sq (m : ℝ) (k : ℝ × ℝ) :
    (blochHamiltonian m).hamiltonian k ^ 2 =
      (energySq m k : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  simp only [blochHamiltonian, sq, ← map_mul, pauliCombination_mul_self,
    dotProduct_pauliAxis, map_smul, map_one, coefficients, pauliAxisComponent,
    energySq, Complex.ofReal_add, Complex.ofReal_mul]

private theorem energySq_nonneg (m : ℝ) (k : ℝ × ℝ) : 0 ≤ energySq m k :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private theorem zero_mem_spectrum_iff_energySq_eq_zero (m : ℝ) (k : ℝ × ℝ) :
    0 ∈ spectrum ℂ ((blochHamiltonian m).hamiltonian k) ↔ energySq m k = 0 := by
  rw [spectrum.zero_mem_iff, ← isUnit_pow_iff (by decide : 2 ≠ 0),
    hamiltonian_sq, ← Algebra.algebraMap_eq_smul_one, isUnit_map_iff, isUnit_iff_ne_zero,
    not_not, Complex.ofReal_eq_zero]

/-- At a given momentum zero energy occurs exactly where all three Pauli
components vanish. At zero mass both X and Y are nodes. -/
theorem zero_mem_spectrum_iff (m : ℝ) (k : ℝ × ℝ) :
    0 ∈ spectrum ℂ ((blochHamiltonian m).hamiltonian k) ↔
      sin k.1 = 0 ∧ sin k.2 = 0 ∧ m + cos k.1 + cos k.2 = 0 := by
  rw [zero_mem_spectrum_iff_energySq_eq_zero, energySq,
    add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    sq_add_sq_eq_zero, sq_eq_zero_iff, and_assoc]

/-- The Fermi level at zero avoids both bands everywhere precisely away from the three
critical masses. The three witnesses are Γ, X and M, respectively. -/
theorem isFermiGapped_iff (m : ℝ) :
    (blochHamiltonian m).IsFermiGapped 0 ↔ m ≠ -2 ∧ m ≠ 0 ∧ m ≠ 2 := by
  simp only [PeriodicBlochHamiltonian.IsFermiGapped, Complex.ofReal_zero, zero_mem_spectrum_iff]
  constructor
  · intro h
    refine ⟨fun hm => h (0, 0) ?_, fun hm => h (π, 0) ?_, fun hm => h (π, π) ?_⟩ <;>
      norm_num [hm]
  · rintro ⟨h₁, h₂, h₃⟩ ⟨x, y⟩ ⟨hx, hy, hz⟩
    rcases sin_eq_zero_iff_cos_eq.mp hx with hcx | hcx <;>
      rcases sin_eq_zero_iff_cos_eq.mp hy with hcy | hcy
    · exact h₁ (by linarith)
    · exact h₂ (by linarith)
    · exact h₂ (by linarith)
    · exact h₃ (by linarith)

/-- The traceless model at `m=1` is gapped at zero. But an allowed scalar
dispersion in Qi–Wu–Zhang Eq. (1) destroys the indirect gap of Eq. (5):
the upper branch at Γ is −1, below the lower branch at M, which is 3.
This changes filling, not the same-momentum Pauli projectors. -/
theorem scalarDispersion_can_destroy_indirectGap :
    (blochHamiltonian 1).IsFermiGapped 0 ∧
      ¬ ∃ μ : ℝ, ∀ k : ℝ × ℝ,
        let ε := -2 * (cos k.1 + cos k.2)
        ε - √(energySq 1 k) < μ ∧ μ < ε + √(energySq 1 k) := by
  refine ⟨(isFermiGapped_iff 1).mpr (by norm_num), ?_⟩
  rintro ⟨μ, hμ⟩
  have hΓ := (hμ (0, 0)).2
  have hM := (hμ (π, π)).1
  have h9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [energySq, h9] at hΓ hM
  linarith

variable {m : ℝ}

/-- The band splitting is twice this strictly positive energy. -/
theorem energy_pos (hgap : (blochHamiltonian m).IsFermiGapped 0) (k : ℝ × ℝ) : 0 < √(energySq m k) := by
  apply sqrt_pos.mpr
  refine (energySq_nonneg m k).lt_of_ne fun h => hgap k ?_
  rw [Complex.ofReal_zero, zero_mem_spectrum_iff_energySq_eq_zero]
  exact h.symm

/-- The two smooth spectral projectors `P± = (1 ± H / |d|) / 2`, without a choice
of eigenvector gauge. See [Qi–Wu–Zhang, Eq. (A1)](https://arxiv.org/pdf/cond-mat/0505308#page=7). -/
def bandProjector (hgap : (blochHamiltonian m).IsFermiGapped 0) (band : TwoBand) :
    PeriodicBlochProjector (H := EuclideanSpace ℂ (Fin 2)) reciprocalLattice where
  projector k :=
    have _hE := (energy_pos hgap k).ne'
    (1 / 2 : ℂ) • (1 + ((band.bandSign / √(energySq m k) : ℝ) : ℂ) •
      (blochHamiltonian m).hamiltonian k)
  isStarProjection k := by
    refine ⟨(TwoBand.quadraticProjector_completeOrthogonalIdempotents
      ((blochHamiltonian m).hamiltonian k) _ (energy_pos hgap k).ne' ?_).idem band, ?_⟩
    · rw [Real.sq_sqrt (energySq_nonneg m k), ← sq, hamiltonian_sq]
    · simp [isSelfAdjoint_iff, star_smul, ((blochHamiltonian m).selfAdjoint k).star_eq]
  periodic G k := by
    have h := hamiltonian_sq m (G +ᵥ k)
    rw [(blochHamiltonian m).periodic G k, hamiltonian_sq] at h
    simp only [(blochHamiltonian m).periodic G k,
      Complex.ofReal_injective (smul_left_injective ℂ one_ne_zero h.symm)]
  smooth := by
    have hs : ContDiff ℝ ⊤ (energySq m) := by unfold energySq; fun_prop
    have he := hs.sqrt fun k => (sqrt_pos.mp (energy_pos hgap k)).ne'
    simp only [Complex.coe_smul]
    have hratio := (contDiff_const (c := band.bandSign)).div he fun k => (energy_pos hgap k).ne'
    exact (contDiff_const (c := (1 / 2 : ℂ))).smul
      (contDiff_const.add ((hratio.of_le le_top).smul (blochHamiltonian m).smooth))

section PointwiseCurvature

open ContinuousLinearMap

private abbrev BlochOperator := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

private def pauliMatrixCoefficients (x y z : ℂ) : PauliMatrix :=
  pauliCombination fun a => pauliAxisComponent a x y z

private def pauliOperatorCoefficients (x y z : ℂ) : BlochOperator :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (pauliMatrixCoefficients x y z)

private theorem hamiltonian_eq_pauliOperator (m : ℝ) (k : ℝ × ℝ) :
    (blochHamiltonian m).hamiltonian k =
      pauliOperatorCoefficients (sin k.1) (sin k.2) ((m + cos k.1 + cos k.2 : ℝ) : ℂ) := by
  simp only [blochHamiltonian, pauliOperatorCoefficients, pauliMatrixCoefficients,
    pauliCombination_eq_components, coefficients, pauliAxisComponent]

private def hamiltonianDirectional (k u : ℝ × ℝ) : BlochOperator :=
  pauliOperatorCoefficients ((cos k.1 * u.1 : ℝ) : ℂ) ((cos k.2 * u.2 : ℝ) : ℂ)
    ((-(sin k.1 * u.1) + -(sin k.2 * u.2) : ℝ) : ℂ)

private theorem hasDerivAt_hamiltonian_line (m : ℝ) (k u : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => (blochHamiltonian m).hamiltonian (k + t • u))
      (hamiltonianDirectional k u) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => k.1 + t * u.1) u.1 0 := by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id (0 : ℝ)).mul_const u.1).const_add k.1
  have h₂ : HasDerivAt (fun t : ℝ => k.2 + t * u.2) u.2 0 := by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id (0 : ℝ)).mul_const u.2).const_add k.2
  have hx := h₁.sin.ofReal_comp
  have hy := h₂.sin.ofReal_comp
  have hz := ((h₁.cos.const_add m).fun_add h₂.cos).ofReal_comp
  simp_rw [hamiltonian_eq_pauliOperator]
  change HasDerivAt (fun t : ℝ => pauliOperatorCoefficients (sin (k.1 + t * u.1)) (sin (k.2 + t * u.2))
    ((m + cos (k.1 + t * u.1) + cos (k.2 + t * u.2) : ℝ) : ℂ)) (hamiltonianDirectional k u) 0
  simpa only [hamiltonianDirectional, pauliOperatorCoefficients, pauliMatrixCoefficients,
    pauliCombination_eq_components, pauliAxisComponent,
    map_add, map_smul, zero_mul, add_zero, neg_mul] using
    ((hx.smul_const ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) pauliX)).fun_add
      (hy.smul_const ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) pauliY))).fun_add
      (hz.smul_const ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) pauliZ))

private theorem bandProjector_derivative_has_pauli_form
    (hgap : (blochHamiltonian m).IsFermiGapped 0) (b : TwoBand) (k u : ℝ × ℝ) :
    ∃ r : ℂ, (bandProjector hgap b).directionalDerivative k u =
      (1 / 2 : ℂ) • (((b.bandSign / √(energySq m k) : ℝ) : ℂ) • hamiltonianDirectional k u +
        r • (blochHamiltonian m).hamiltonian k) := by
  let c (q : ℝ × ℝ) := b.bandSign / √(energySq m q)
  have hs : ContDiff ℝ ⊤ (energySq m) := by unfold energySq; fun_prop
  have hr : ContDiff ℝ ⊤ c := (contDiff_const (c := b.bandSign)).div
    (hs.sqrt fun q => (sqrt_pos.mp (energy_pos hgap q)).ne') (fun q => (energy_pos hgap q).ne')
  have hline : HasDerivAt (fun t : ℝ => k + t • u) u 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add k
  have hc : DifferentiableAt ℝ c (k + (0 : ℝ) • u) := hr.differentiable (by simp) _
  have _hc : DifferentiableAt ℝ (fun q => b.bandSign / √(energySq m q)) k :=
    hr.differentiable (by simp) k
  have hc' := (hc.hasFDerivAt.comp_hasDerivAt 0 hline).ofReal_comp
  have hb := ((hc'.fun_smul (hasDerivAt_hamiltonian_line m k u)).const_add (1 : BlochOperator)).fun_const_smul (1 / 2 : ℂ)
  have hd : DifferentiableAt ℝ (bandProjector hgap b).projector k :=
    (bandProjector hgap b).smooth.differentiable (by simp) k
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)
  let r : ℂ := ((fderiv ℝ c (k + (0 : ℝ) • u)) u : ℝ)
  refine ⟨r, h.unique ?_⟩
  simpa only [Function.comp_def, bandProjector, c, r, zero_smul, add_zero] using hb

/-- Terms from differentiating the scalar Pauli normalization cancel by trace cyclicity. -/
private theorem projectorCurvatureComplex_smul_pauli_form
    (H X Y : BlochOperator) (c r s : ℂ) :
    BerryGeometry.projectorCurvatureComplex ((1 / 2 : ℂ) • (1 + c • H))
      ((1 / 2 : ℂ) • (c • X + r • H)) ((1 / 2 : ℂ) • (c • Y + s • H)) =
      (c ^ 3 / 8) * (Complex.I * finiteDimensionalOperatorTrace (H * (X * Y - Y * X))) := by
  have hX : finiteDimensionalOperatorTrace (H * (X * H)) = finiteDimensionalOperatorTrace (H * (H * X)) := by
    rw [← mul_assoc H X H, finiteDimensionalOperatorTrace_mul_comm (H * X) H]
  have hY : finiteDimensionalOperatorTrace (H * (Y * H)) = finiteDimensionalOperatorTrace (H * (H * Y)) := by
    rw [← mul_assoc H Y H, finiteDimensionalOperatorTrace_mul_comm (H * Y) H]
  simp only [BerryGeometry.projectorCurvatureComplex, mul_sub, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, map_sub, map_add, map_smul, smul_eq_mul, one_mul,
    finiteDimensionalOperatorTrace_mul_comm X Y, finiteDimensionalOperatorTrace_mul_comm X H,
    finiteDimensionalOperatorTrace_mul_comm Y H, hX, hY]
  ring

/-- The two Pauli-axis derivatives give the unnormalized scalar triple product. -/
private theorem trace_pauli_xy_commutator (sx sy cx cy z : ℂ) :
    Complex.I * Matrix.trace (pauliMatrixCoefficients sx sy z *
      (pauliMatrixCoefficients cx 0 (-sx) * pauliMatrixCoefficients 0 cy (-sy) -
        pauliMatrixCoefficients 0 cy (-sy) * pauliMatrixCoefficients cx 0 (-sx))) =
      -4 * (cx * sy ^ 2 + cy * sx ^ 2 + cx * cy * z) := by
  simp [pauliMatrixCoefficients, pauliCombination_commutator,
    Matrix.trace_smul, smul_eq_mul, trace_pauliCombination_mul_pauliCombination,
    pauliCross, cross_apply, pauliAxisComponent, dotProduct_pauliAxis]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The signed Cartesian Berry-curvature integrand of the existing smooth gapped
QWZ band projector. The sign is for `Ω=i Tr(P[∂ₓP,∂ᵧP])`, and the lower band
has positive prefactor. Compare [Qi–Wu–Zhang, Eqs. (6)–(7)](https://arxiv.org/pdf/cond-mat/0505308#page=3)
and [Mitscherling et al., Eq. (19)](https://arxiv.org/pdf/2412.03637#page=5).
The gap keeps the denominator nonzero; this is not a Chern-integral evaluation. -/
theorem berryCurvature_xy_eq
    (hgap : (blochHamiltonian m).IsFermiGapped 0) (b : TwoBand) (k : ℝ × ℝ) :
    (bandProjector hgap b).berryCurvature k (1, 0) (0, 1) =
      -(b.bandSign * (cos k.1 + cos k.2 + m * cos k.1 * cos k.2)) /
        (2 * √(energySq m k) ^ 3) := by
  obtain ⟨r, hr⟩ := bandProjector_derivative_has_pauli_form hgap b k (1, 0)
  obtain ⟨s, hs⟩ := bandProjector_derivative_has_pauli_form hgap b k (0, 1)
  apply Complex.ofReal_injective
  rw [PeriodicBlochProjector.coe_berryCurvature, hr, hs]
  change BerryGeometry.projectorCurvatureComplex
    ((1 / 2 : ℂ) • (1 + ((b.bandSign / √(energySq m k) : ℝ) : ℂ) • (blochHamiltonian m).hamiltonian k))
    _ _ = _
  rw [projectorCurvatureComplex_smul_pauli_form]
  simp only [hamiltonian_eq_pauliOperator, hamiltonianDirectional,
    mul_zero, mul_one, neg_zero, zero_add, add_zero, Complex.ofReal_zero, Complex.ofReal_neg,
    pauliOperatorCoefficients, ← map_mul, ← map_sub, finiteDimensionalOperatorTrace_toEuclideanCLM]
  rw [trace_pauli_xy_commutator]
  have h := show cos k.1 * sin k.2 ^ 2 + cos k.2 * sin k.1 ^ 2 +
      cos k.1 * cos k.2 * (m + cos k.1 + cos k.2) =
      cos k.1 + cos k.2 + m * cos k.1 * cos k.2 by
    nlinarith [congrArg (fun x : ℝ => cos k.2 * x) (Real.sin_sq_add_cos_sq k.1),
      congrArg (fun x : ℝ => cos k.1 * x) (Real.sin_sq_add_cos_sq k.2)]
  norm_cast
  rw [h]
  have hE := (energy_pos hgap k).ne'
  cases b <;> simp only [TwoBand.bandSign_lower, TwoBand.bandSign_upper] <;>
    field_simp [hE]
  all_goals
    rw [show ((Int.negSucc 3 : ℤ) : ℝ) = -4 by norm_num]
    ring

end PointwiseCurvature

variable (hgap : (blochHamiltonian m).IsFermiGapped 0)

/-- Both spectral branches occur: neither trace-one projector can vanish. -/
theorem trace_bandProjector (band : TwoBand) (k : ℝ × ℝ) :
    ContinuousLinearMap.finiteDimensionalOperatorTrace ((bandProjector hgap band).projector k) = 1 := by
  have _hE := (energy_pos hgap k).ne'
  simp only [bandProjector, blochHamiltonian]
  rw [← map_one (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)), ← map_smul, ← map_add,
    ← map_smul, ContinuousLinearMap.finiteDimensionalOperatorTrace_toEuclideanCLM, ← map_smul]
  exact trace_half_one_add_pauliCombination _

/-- The two projectors resolve the bands of energy `±|d|` pointwise. -/
theorem hamiltonian_mul_bandProjector (band : TwoBand) (k : ℝ × ℝ) :
    (blochHamiltonian m).hamiltonian k * (bandProjector hgap band).projector k =
      ((band.bandSign * √(energySq m k) : ℝ) : ℂ) • (bandProjector hgap band).projector k := by
  simpa [bandProjector] using TwoBand.shifted_mul_quadraticProjector ((blochHamiltonian m).hamiltonian k)
    0 (√(energySq m k)) band (energy_pos hgap k).ne'
    (by rw [Real.sq_sqrt (energySq_nonneg m k), ← sq, hamiltonian_sq])

private theorem bandProjector_oppositeBand_eq_complement (band : TwoBand) :
    bandProjector hgap band.oppositeBand = (bandProjector hgap band).complement := by
  unfold PeriodicBlochProjector.complement bandProjector
  congr 1
  funext k
  have h := TwoBand.sum_quadraticProjector_eq_one ((blochHamiltonian m).hamiltonian k)
    √(energySq m k) (energy_pos hgap k).ne'
  rw [TwoBand.sum_band_eq_add_oppositeBand _ band] at h
  exact eq_sub_of_add_eq' h

/-- Clean half-filled QWZ system. For zero in the gap, the lower projector
selects precisely the negative-energy states (Qi–Wu–Zhang, Eqs. (5)–(6)). -/
def gappedBlochSystem : GappedBlochSystem (H := EuclideanSpace ℂ (Fin 2)) reciprocalLattice where
  blochHamiltonian := blochHamiltonian m
  fermiLevel := 0
  fermiGap := hgap
  occupiedProjector := bandProjector hgap .lower
  occupiedProjector_apply_eigenvector k E x hx := by
    have vanish (b : TwoBand) (hne : E ≠ b.bandSign * √(energySq m k)) :
        (bandProjector hgap b).projector k x = 0 := by
      have h := DFunLike.congr_fun (congrArg star (hamiltonian_mul_bandProjector hgap b k)) x
      rw [star_mul, star_smul, ((blochHamiltonian m).selfAdjoint k).star_eq,
        ((bandProjector hgap b).isStarProjection k).isSelfAdjoint.star_eq, Complex.star_def,
        Complex.conj_ofReal, mul_apply_eq_comp, hx, map_smul, smul_apply] at h
      by_contra hn
      exact hne (Complex.ofReal_injective (smul_left_injective ℂ hn h))
    have hpos := energy_pos hgap k
    by_cases hneg : E < 0
    · rw [ite_eq_left hneg, ← TwoBand.oppositeBand_upper, bandProjector_oppositeBand_eq_complement]
      change x - (bandProjector hgap .upper).projector k x = x
      rw [vanish .upper (by simpa using (hneg.trans hpos).ne), sub_zero]
    · rw [ite_eq_right hneg]
      exact vanish .lower (by simpa using ((neg_lt_zero.mpr hpos).trans_le (not_lt.mp hneg)).ne')

open MeasureTheory

private def reciprocalTranslationEquiv : ℤ × ℤ ≃ reciprocalLattice :=
  let e : ℤ ≃ (ℤ ∙ (2 * π) : Submodule ℤ ℝ) :=
    (LinearEquiv.toSpanNonzeroSingleton ℤ ℝ (2 * π) Real.two_pi_pos.ne').toEquiv
  (e.prodCongr e).trans (Submodule.prodEquiv _ _).symm.toEquiv

private theorem fundamentalDomain_angleCell (a b : ℝ) :
    IsAddFundamentalDomain reciprocalLattice (Set.Ico a (a + 2 * π) ×ˢ Set.Ico b (b + 2 * π)) volume := by
  refine IsAddFundamentalDomain.mk' (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet
    fun ⟨x, y⟩ => reciprocalTranslationEquiv.bijective.existsUnique_iff.mpr ?_
  obtain ⟨i, hi, hi'⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x a
  obtain ⟨j, hj, hj'⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos y b
  change ∃! n : ℤ × ℤ, (n.1 • (2 * π) + x, n.2 • (2 * π) + y) ∈ _
  simp only [Set.mem_prod, add_comm _ x, add_comm _ y]
  exact ⟨(i, j), ⟨hi, hj⟩, fun n hn => Prod.ext (hi' n.1 hn.1) (hj' n.2 hn.2)⟩

private def interbandCurrentTrace (k u v : ℝ × ℝ) : ℂ :=
  let H := (blochHamiltonian m).hamiltonian
  have _hd : DifferentiableAt ℝ H k := (blochHamiltonian m).smooth.differentiable (by simp) k
  let X := fderiv ℝ H k u
  let Y := fderiv ℝ H k v
  let P := (bandProjector hgap .lower).projector k
  let Q := (bandProjector hgap .upper).projector k
  ContinuousLinearMap.finiteDimensionalOperatorTrace (P * X * Q * Y)

/-- The two interband terms of the half-filled current correlator, at complex
energy transfer `z` (retarded for `0 < z.im`). The minus sign on the reversed
transition is its occupation difference; cyclicity puts both traces in
occupied-projector-first order. Each term is extended by zero at its own pole. See Qi–Wu–Zhang Eq. (A2). -/
def interbandCurrentCorrelator (k u v : ℝ × ℝ) (z : ℂ) : ℂ :=
  let d : ℂ := ((2 * √(energySq m k) : ℝ) : ℂ)
  (if z - d = 0 then 0 else interbandCurrentTrace hgap k u v / (z - d)) -
    (if z + d = 0 then 0 else interbandCurrentTrace hgap k v u / (z + d))

/-- Dimensionless clean interband dc Hall weight at half filling, with measured
direction `u` first. The two Hamiltonian derivatives are the current vertices
without the external charge/Planck prefactor. This is the spectral dc expression
of [Qi–Wu–Zhang, Eqs. (3), (A2)](https://arxiv.org/pdf/cond-mat/0505308#page=7),
not a definition in terms of projector curvature. -/
def interbandHallWeight (k u v : ℝ × ℝ) : ℂ :=
  have _hE := (energy_pos hgap k).ne'
  let H := (blochHamiltonian m).hamiltonian
  have _hd : DifferentiableAt ℝ H k := (blochHamiltonian m).smooth.differentiable (by simp) k
  let X := fderiv ℝ H k u
  let Y := fderiv ℝ H k v
  let P := (bandProjector hgap .lower).projector k
  let Q := (bandProjector hgap .upper).projector k
  (-Complex.I) * ContinuousLinearMap.finiteDimensionalOperatorTrace
    (P * X * Q * Y - P * Y * Q * X) / ((2 * √(energySq m k) : ℝ) : ℂ) ^ 2

/-- For a filled lower band and empty upper band, the two oriented current
insertions over the squared interband gap give minus the occupied projector curvature. -/
theorem interbandHallWeight_eq_neg_berryCurvature (k u v : ℝ × ℝ) :
    interbandHallWeight hgap k u v = -((bandProjector hgap .lower).berryCurvature k u v : ℂ) := by
  have hd (w : ℝ × ℝ) :
      fderiv ℝ (blochHamiltonian m).hamiltonian k w = hamiltonianDirectional k w := by
    have hl : HasDerivAt (fun t : ℝ => k + t • w) w 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add k
    exact (((blochHamiltonian m).smooth.differentiable (by simp) k).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hl (by simp)).unique (hasDerivAt_hamiltonian_line m k w)
  have hQ : (bandProjector hgap .upper).projector k = 1 - (bandProjector hgap .lower).projector k :=
    congrArg (fun P => PeriodicBlochProjector.projector P k)
      (bandProjector_oppositeBand_eq_complement hgap .lower)
  obtain ⟨r, hr⟩ := bandProjector_derivative_has_pauli_form hgap .lower k u
  obtain ⟨s, hs⟩ := bandProjector_derivative_has_pauli_form hgap .lower k v
  rw [interbandHallWeight, hd, hd, hQ,
    ContinuousLinearMap.finiteDimensionalOperatorTrace_insert_one_sub,
    PeriodicBlochProjector.coe_berryCurvature, hr, hs]
  change _ = -(BerryGeometry.projectorCurvatureComplex
    ((1 / 2 : ℂ) • (1 + ((TwoBand.lower.bandSign / √(energySq m k) : ℝ) : ℂ) • (blochHamiltonian m).hamiltonian k))
    _ _)
  rw [projectorCurvatureComplex_smul_pauli_form]
  simp only [bandProjector, TwoBand.bandSign_lower, smul_mul_assoc, add_mul, one_mul,
    map_smul, map_add, map_sub, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    ContinuousLinearMap.finiteDimensionalOperatorTrace_mul_comm (hamiltonianDirectional k u) (hamiltonianDirectional k v)]
  have hE : (√(energySq m k) : ℂ) ≠ 0 := by exact_mod_cast (energy_pos hgap k).ne'
  field_simp [hE]
  ring

/-- Complementary bands of this single Hamiltonian have opposite Chern integrals.
This is not cancellation between time-reversed blocks. -/
theorem chernIntegral_oppositeBand (band : TwoBand) :
    (bandProjector hgap band.oppositeBand).chernIntegral (Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)) =
      -(bandProjector hgap band).chernIntegral (Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)) := by
  have _hopposite : Integrable
      (fun k => (bandProjector hgap band.oppositeBand).berryCurvature k (1, 0) (0, 1))
      (volume.restrict (Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π))) :=
    (bandProjector hgap band.oppositeBand).integrableOn_berryCurvature_Ico
  have hi := (bandProjector hgap band).integrableOn_berryCurvature_Ico
    (a := 0) (b := 2 * π) (c := 0) (d := 2 * π)
  have _hneg : IntegrableOn (fun k => -(bandProjector hgap band).berryCurvature k (1, 0) (0, 1))
      (Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)) := hi.neg
  simp only [PeriodicBlochProjector.chernIntegral, bandProjector_oppositeBand_eq_complement,
    PeriodicBlochProjector.berryCurvature_complement, integral_neg, neg_div, neg_neg]

private def halfShift (k : ℝ × ℝ) : ℝ × ℝ := (k.1 + π, k.2 + π)

private theorem energy_halfShift (m : ℝ) (k : ℝ × ℝ) :
    energySq (-m) (halfShift k) = energySq m k := by
  simp only [halfShift, energySq, sin_add_pi, cos_add_pi]
  ring

private theorem hamiltonian_neg_mass_halfShift (m : ℝ) (k : ℝ × ℝ) :
    (blochHamiltonian (-m)).hamiltonian ((π, π) + k) = -(blochHamiltonian m).hamiltonian k := by
  rcases k with ⟨x, y⟩
  simp only [blochHamiltonian]
  rw [← map_neg, ← map_neg]
  apply congrArg (fun c => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (pauliCombination c))
  funext a
  change (coefficients (-m) (π + x, π + y) a : ℂ) = -(coefficients m (x, y) a : ℂ)
  rw [add_comm π x, add_comm π y]
  cases a
  · simp [coefficients, pauliAxisComponent]
  · simp [coefficients, pauliAxisComponent]
  · simp only [coefficients, pauliAxisComponent, Real.cos_add_pi,
      Complex.ofReal_add, Complex.ofReal_neg]
    ring

private theorem projector_neg_mass_halfShift
    (hneg : (blochHamiltonian (-m)).IsFermiGapped 0) (k : ℝ × ℝ) :
    (bandProjector hneg .lower).projector ((π, π) + k) = (bandProjector hgap .upper).projector k := by
  have he : energySq (-m) ((π, π) + k) = energySq m k := by
    rw [add_comm (π, π) k]
    exact energy_halfShift m k
  simp only [bandProjector, he, hamiltonian_neg_mass_halfShift,
    TwoBand.bandSign_lower, TwoBand.bandSign_upper, neg_div, Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]

/-- For gapped masses `m` and `−m`, the centered-cell occupied Chern integrals
are opposite. Translation by `(π, π)` preserves area and orientation and swaps
the occupied band with its complement. This proves the relative sign, not the
integer on either side. Compare the model and phase intervals in
[Qi–Wu–Zhang, Eqs. (7)–(8)](https://arxiv.org/pdf/cond-mat/0505308#page=3). -/
theorem chernIntegral_neg_mass (hneg : (blochHamiltonian (-m)).IsFermiGapped 0) :
    let F := Set.Ico (-π) π ×ˢ Set.Ico (-π) π
    (bandProjector hneg .lower).chernIntegral F = -(bandProjector hgap .lower).chernIntegral F := by
  letI : Countable reciprocalLattice := reciprocalTranslationEquiv.symm.injective.countable
  let c : ℝ × ℝ := (π, π)
  let P := bandProjector hneg .lower
  let Q := bandProjector hgap .upper
  let F := Set.Ico (-π) π ×ˢ Set.Ico (-π) π
  change P.chernIntegral F = -(bandProjector hgap .lower).chernIntegral F
  have hp (k : ℝ × ℝ) : P.projector (c + k) = Q.projector k :=
    projector_neg_mass_halfShift hgap hneg k
  have hd (k u : ℝ × ℝ) :
      P.directionalDerivative (c + k) u = Q.directionalDerivative k u := by
    have _hp : DifferentiableAt ℝ P.projector (c + k) :=
      P.smooth.differentiable (by simp) _
    have _hq : DifferentiableAt ℝ Q.projector k := Q.smooth.differentiable (by simp) _
    have _ht : DifferentiableAt ℝ (fun x => P.projector (c + x)) k :=
      _hp.comp k (by fun_prop : DifferentiableAt ℝ (fun x => c + x) k)
    unfold PeriodicBlochProjector.directionalDerivative
    rw [← fderiv_comp_add_left]
    exact DFunLike.congr_fun (congrArg (fun f => fderiv ℝ f k) (funext hp)) u
  have hc (k : ℝ × ℝ) : P.berryCurvature (c + k) (1, 0) (0, 1) = Q.berryCurvature k (1, 0) (0, 1) := by
    apply Complex.ofReal_injective
    simp only [PeriodicBlochProjector.coe_berryCurvature, hp, hd]
  have hF : IsAddFundamentalDomain reciprocalLattice F volume := by
    simpa only [F, show -π + 2 * π = π by ring] using fundamentalDomain_angleCell (-π) (-π)
  have hm : MeasurePreserving (fun k : ℝ × ℝ => c + k) volume volume :=
    measurePreserving_add_left ((volume : Measure ℝ).prod (volume : Measure ℝ)) c
  have hpre : IsAddFundamentalDomain reciprocalLattice ((fun k => c + k) ⁻¹' F) volume :=
    hF.preimage_of_equiv hm.quasiMeasurePreserving (Equiv.refl reciprocalLattice).bijective
      (fun g k => show c + ((g : ℝ × ℝ) + k) = (g : ℝ × ℝ) + (c + k) by rw [add_left_comm])
  have _hP : Integrable (fun k => P.berryCurvature k (1, 0) (0, 1)) (volume.restrict F) :=
    P.integrableOn_berryCurvature_Ico
  have hQ := Q.integrableOn_berryCurvature_of_isAddFundamentalDomain hF hpre
    Q.integrableOn_berryCurvature_Ico
  have _htranslated : IntegrableOn (fun k => P.berryCurvature (c + k) (1, 0) (0, 1))
      ((fun k => c + k) ⁻¹' F) :=
    hQ.congr_fun (fun k _ => (hc k).symm)
      ((measurableSet_Ico.prod measurableSet_Ico).preimage (by fun_prop))
  have _hneg : IntegrableOn (fun k => -(bandProjector hgap .lower).berryCurvature k (1, 0) (0, 1))
      F := (bandProjector hgap .lower).integrableOn_berryCurvature_Ico.neg
  have hi := hm.setIntegral_preimage_emb (MeasurableEquiv.addLeft c).measurableEmbedding
    (fun k => P.berryCurvature k (1, 0) (0, 1)) F
  simp only [hc] at hi
  calc
    _ = Q.chernIntegral ((fun k => c + k) ⁻¹' F)
        hQ := by simp only [PeriodicBlochProjector.chernIntegral, hi]
    _ = Q.chernIntegral F := Q.chernIntegral_eq_of_isAddFundamentalDomain hpre hF
      Q.integrableOn_berryCurvature_Ico
    _ = _ := by
      change (bandProjector hgap TwoBand.lower.oppositeBand).chernIntegral F = _
      simp only [PeriodicBlochProjector.chernIntegral, bandProjector_oppositeBand_eq_complement,
        PeriodicBlochProjector.berryCurvature_complement, integral_neg, neg_div, neg_neg]

section NorthernChart

/-- The northern chart is regular everywhere if the third Pauli coefficient is positive. -/
private def northMass (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  m + cos k.1 + cos k.2

private theorem northMass_pos (hm : 2 < m) (k : ℝ × ℝ) : 0 < northMass m k := by
  unfold northMass
  linarith [Real.neg_one_le_cos k.1, Real.neg_one_le_cos k.2]

-- Extend a local chart expression by zero off its chart. Differentiation
-- and continuity below are asserted only where the denominator is nonzero.
private def chartQuotient (a d : ℝ) : ℝ := if d = 0 then 0 else a / d

private theorem chartQuotient_eq {a d : ℝ} (hd : d ≠ 0) : chartQuotient a d = a / d :=
  ite_eq_right hd

@[simp] private theorem zero_chartQuotient (d : ℝ) : chartQuotient 0 d = 0 := by
  by_cases hd : d = 0
  · exact ite_eq_left hd
  · rw [chartQuotient_eq hd, zero_div]

private theorem continuousOn_chartQuotient {X : Type*} [TopologicalSpace X]
    {s : Set X} {f g : X → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hn : ∀ x ∈ s, g x ≠ 0) : ContinuousOn (fun x => chartQuotient (f x) (g x)) s :=
  (hf.div hg hn).congr fun x hx => chartQuotient_eq (hn x hx)

private theorem hasDerivAt_chartQuotient {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) (hn : g x ≠ 0) :
    HasDerivAt (fun t => chartQuotient (f t) (g t))
      ((a * g x - f x * b) / g x ^ 2) x := by
  have hne : Filter.Eventually (fun y => g y ≠ 0) (nhds x) := hg.continuousAt.eventually_ne hn
  apply (hf.div hg hn).congr_of_eventuallyEq
  exact hne.mono fun _ ht => chartQuotient_eq ht

/-- The y component of the northern-chart connection. Its x component is the
negative of this function at exchanged coordinates. -/
def northConnectionY (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  let e := √(energySq m k)
  chartQuotient (sin k.1 * cos k.2) (2 * e * (e + northMass m k))

/-- The y component of the occupied southern connection, with x component
`-southConnectionY m k.swap`. Its denominator is nonzero at M for `m < 2`. -/
def southConnectionY (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  let e := √(energySq m k)
  chartQuotient (-(sin k.1 * cos k.2)) (2 * e * (e - northMass m k))

/-- On the chart overlap, the difference of the occupied connection forms is the
angular differential in the transverse coordinates `(sin k.1, sin k.2)`.
In particular the transition form does not depend on the mass. -/
theorem northConnectionY_sub_southConnectionY (m : ℝ) (k : ℝ × ℝ)
    (h : sin k.1 ^ 2 + sin k.2 ^ 2 ≠ 0) :
    northConnectionY m k - southConnectionY m k =
      sin k.1 * cos k.2 / (sin k.1 ^ 2 + sin k.2 ^ 2) := by
  have _henergy : 0 ≤ energySq m k := energySq_nonneg m k
  let e := √(energySq m k)
  let z := northMass m k
  have he : e ^ 2 = sin k.1 ^ 2 + sin k.2 ^ 2 + z ^ 2 := by
    exact Real.sq_sqrt (energySq_nonneg m k)
  have ht : 0 < sin k.1 ^ 2 + sin k.2 ^ 2 :=
    lt_of_le_of_ne (by positivity) h.symm
  have he0 : e ≠ 0 := by
    intro hh
    rw [hh] at he
    nlinarith [sq_nonneg z]
  have hplus : e + z ≠ 0 := by
    intro hh
    rw [eq_neg_of_add_eq_zero_left hh] at he
    nlinarith
  have hminus : e - z ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh] at he
    linarith
  rw [northConnectionY, southConnectionY,
    chartQuotient_eq (mul_ne_zero (mul_ne_zero two_ne_zero he0) hplus),
    chartQuotient_eq (mul_ne_zero (mul_ne_zero two_ne_zero he0) hminus)]
  change sin k.1 * cos k.2 / (2 * e * (e + z)) -
    -(sin k.1 * cos k.2) / (2 * e * (e - z)) = _
  have hfactor : (e + z) * (e - z) = sin k.1 ^ 2 + sin k.2 ^ 2 := by
    rw [show (e + z) * (e - z) = e ^ 2 - z ^ 2 by ring, he]
    ring
  rw [← hfactor]
  field_simp
  ring

/-- The transition 1-form evaluates to one on the lift of the positive angular
velocity of a circle in transverse sine coordinates. The inequalities exclude
the chart pole and coordinate folds. This is a local winding ingredient, not
a Stokes formula for the punctured Brillouin torus. -/
theorem gaugeTransition_apply_sineAngularVelocity (m : ℝ) (k : ℝ × ℝ)
    (h : sin k.1 ^ 2 + sin k.2 ^ 2 ≠ 0)
    (hx : cos k.1 ≠ 0) (hy : cos k.2 ≠ 0) :
    -(northConnectionY m k.swap - southConnectionY m k.swap) * (-sin k.2 / cos k.1) +
      (northConnectionY m k - southConnectionY m k) * (sin k.1 / cos k.2) = 1 := by
  have hs : sin k.swap.1 ^ 2 + sin k.swap.2 ^ 2 ≠ 0 := by
    simpa [add_comm] using h
  have _hs : sin k.2 ^ 2 + sin k.1 ^ 2 ≠ 0 := hs
  rw [northConnectionY_sub_southConnectionY m k.swap hs,
    northConnectionY_sub_southConnectionY m k h]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm (sin k.2 ^ 2) (sin k.1 ^ 2)]
  field_simp
  ring

/-- Counterclockwise transverse sine circle lifted to the chart near M. -/
def mSineCircle (r t : ℝ) : ℝ × ℝ :=
  (π - arcsin (r * cos t), π - arcsin (r * sin t))

private theorem hasDerivAt_pi_sub_arcsin {g : ℝ → ℝ} {t d : ℝ}
    (hg : HasDerivAt g d t) (h₁ : -1 < g t) (h₂ : g t < 1) :
    have _hr : 0 < 1 - (g t) ^ 2 := sub_pos.mpr (by simpa using sq_lt_sq' h₁ h₂)
    have _hn : 0 < √(1 - (g t) ^ 2) := Real.sqrt_pos.mpr _hr
    HasDerivAt (fun u => π - arcsin (g u)) (-(1 / √(1 - (g t) ^ 2) * d)) t := by
  intro hr hn
  have ha : HasDerivAt Real.arcsin (1 / √(1 - (g t) ^ 2)) (g t) :=
    Real.hasDerivAt_arcsin h₁.ne' h₂.ne
  simpa only [Function.comp_apply] using (ha.comp t hg).const_sub π

private theorem differentiableAt_mSineCircle_fst (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (t : ℝ) : DifferentiableAt ℝ (fun u => (mSineCircle r u).1) t := by
  have hc : |r * cos t| < 1 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (abs_cos_le_one t)).trans_lt hr'
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hc
  exact ((Real.differentiableAt_arcsin.mpr ⟨h₁.ne', h₂.ne⟩).comp t
    ((Real.hasDerivAt_cos t).const_mul r).differentiableAt).const_sub π

private theorem differentiableAt_mSineCircle_snd (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (t : ℝ) : DifferentiableAt ℝ (fun u => (mSineCircle r u).2) t := by
  have hs : |r * sin t| < 1 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (abs_sin_le_one t)).trans_lt hr'
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hs
  exact ((Real.differentiableAt_arcsin.mpr ⟨h₁.ne', h₂.ne⟩).comp t
    ((Real.hasDerivAt_sin t).const_mul r).differentiableAt).const_sub π

set_option maxHeartbeats 400000 in
-- Both inverse-sine chain rules and the lifted tangent comparison share this local budget.
private theorem mSineCircle_transition_density (m r t : ℝ) (hr : 0 < r) (hr' : r < 1) :
    have _hdx := differentiableAt_mSineCircle_fst r hr hr' t
    have _hdy := differentiableAt_mSineCircle_snd r hr hr' t
    let k := mSineCircle r t;
    -(northConnectionY m k.swap - southConnectionY m k.swap) *
        deriv (fun u => (mSineCircle r u).1) t +
      (northConnectionY m k - southConnectionY m k) *
        deriv (fun u => (mSineCircle r u).2) t = 1 := by
  intro _hdx _hdy
  dsimp only
  have hc : |r * cos t| < 1 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (abs_cos_le_one t)).trans_lt hr'
  have hs : |r * sin t| < 1 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (abs_sin_le_one t)).trans_lt hr'
  obtain ⟨hc₁, hc₂⟩ := abs_lt.mp hc
  obtain ⟨hs₁, hs₂⟩ := abs_lt.mp hs
  have hcpos : 0 < 1 - r ^ 2 * cos t ^ 2 := by
    rw [← mul_pow]
    exact sub_pos.mpr (by simpa using sq_lt_sq' hc₁ hc₂)
  have hspos : 0 < 1 - r ^ 2 * sin t ^ 2 := by
    rw [← mul_pow]
    exact sub_pos.mpr (by simpa using sq_lt_sq' hs₁ hs₂)
  have _hc : √(1 - r ^ 2 * cos t ^ 2) ≠ 0 := by
    exact (Real.sqrt_pos.2 hcpos).ne'
  have _hs : √(1 - r ^ 2 * sin t ^ 2) ≠ 0 := by
    exact (Real.sqrt_pos.2 hspos).ne'
  have hxc : sin (mSineCircle r t).1 = r * cos t := by
    simp [mSineCircle, sin_pi_sub, sin_arcsin hc₁.le hc₂.le]
  have hys : sin (mSineCircle r t).2 = r * sin t := by
    simp [mSineCircle, sin_pi_sub, sin_arcsin hs₁.le hs₂.le]
  have hc' : 0 < 1 - (r * cos t) ^ 2 := by rwa [mul_pow]
  have hs' : 0 < 1 - (r * sin t) ^ 2 := by rwa [mul_pow]
  have hcs := Real.sqrt_pos.2 hc'
  have hss := Real.sqrt_pos.2 hs'
  have hcosx : cos (mSineCircle r t).1 = -√(1 - (r * cos t) ^ 2) := by
    simp [mSineCircle, cos_pi_sub, cos_arcsin]
  have hcosy : cos (mSineCircle r t).2 = -√(1 - (r * sin t) ^ 2) := by
    simp [mSineCircle, cos_pi_sub, cos_arcsin]
  have _hx : cos (mSineCircle r t).1 ≠ 0 := by rw [hcosx]; exact neg_ne_zero.mpr hcs.ne'
  have _hy : cos (mSineCircle r t).2 ≠ 0 := by rw [hcosy]; exact neg_ne_zero.mpr hss.ne'
  have hdx : HasDerivAt (fun u : ℝ => r * cos u) (r * -sin t) t :=
    (Real.hasDerivAt_cos t).const_mul r
  have hdy : HasDerivAt (fun u : ℝ => r * sin u) (r * cos t) t :=
    (Real.hasDerivAt_sin t).const_mul r
  have hx : HasDerivAt (fun u : ℝ => π - arcsin (r * cos u))
      (-((1 / √(1 - (r * cos t) ^ 2)) * (r * -sin t))) t :=
    hasDerivAt_pi_sub_arcsin hdx hc₁ hc₂
  have hy : HasDerivAt (fun u : ℝ => π - arcsin (r * sin u))
      (-((1 / √(1 - (r * sin t) ^ 2)) * (r * cos t))) t :=
    hasDerivAt_pi_sub_arcsin hdy hs₁ hs₂
  have hd₁ : deriv (fun u => (mSineCircle r u).1) t =
      -sin (mSineCircle r t).2 / cos (mSineCircle r t).1 := by
    rw [hys, hcosx]
    change deriv (fun u => π - arcsin (r * cos u)) t = _
    rw [hx.deriv]
    field_simp [hcs.ne']
  have hd₂ : deriv (fun u => (mSineCircle r u).2) t =
      sin (mSineCircle r t).1 / cos (mSineCircle r t).2 := by
    rw [hxc, hcosy]
    change deriv (fun u => π - arcsin (r * sin u)) t = _
    rw [hy.deriv]
    field_simp [hss.ne']
  rw [hd₁, hd₂]
  apply gaugeTransition_apply_sineAngularVelocity
  · rw [hxc, hys, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    exact pow_ne_zero _ hr.ne'
  · rw [hcosx]
    exact neg_ne_zero.mpr hcs.ne'
  · rw [hcosy]
    exact neg_ne_zero.mpr hss.ne'

/-- On the counterclockwise sine-coordinate circle lifted around M, the north
minus south connection has circulation `2π`. This does not integrate the
curvature on the punctured torus or evaluate the Chern integral. -/
theorem gaugeTransition_circulation_M (m r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    have _hdx (t : ℝ) := differentiableAt_mSineCircle_fst r hr hr' t
    have _hdy (t : ℝ) := differentiableAt_mSineCircle_snd r hr hr' t
    (∫ t in (0 : ℝ)..(2 * π),
      let k := mSineCircle r t;
      -(northConnectionY m k.swap - southConnectionY m k.swap) *
          deriv (fun u => (mSineCircle r u).1) t +
        (northConnectionY m k - southConnectionY m k) *
          deriv (fun u => (mSineCircle r u).2) t) = 2 * π := by
  intro _hdx _hdy
  have _hi : IntervalIntegrable (fun t =>
      let k := mSineCircle r t;
      -(northConnectionY m k.swap - southConnectionY m k.swap) *
          deriv (fun u => (mSineCircle r u).1) t +
        (northConnectionY m k - southConnectionY m k) *
          deriv (fun u => (mSineCircle r u).2) t) volume 0 (2 * π) := by
    simp_rw [mSineCircle_transition_density m r _ hr hr']
    exact intervalIntegrable_const
  simp_rw [mSineCircle_transition_density m r _ hr hr']
  simp [intervalIntegral.integral_const]

private def northConnectionDerivativeX (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  let e := √(energySq m k)
  let z := northMass m k
  chartQuotient (cos k.1 * cos k.2 * e ^ 2 * (e + z) +
      sin k.1 ^ 2 * cos k.2 * ((2 * e + z) * (m + cos k.2) + e ^ 2))
    (2 * e ^ 3 * (e + z) ^ 2)

private theorem hasDerivAt_northConnectionY
    (hg : (blochHamiltonian m).IsFermiGapped 0) (x y : ℝ)
    (hchart : √(energySq m (x, y)) + northMass m (x, y) ≠ 0) :
    HasDerivAt (fun t => northConnectionY m (t, y)) (northConnectionDerivativeX m (x, y)) x := by
  let e := √(energySq m (x, y))
  let z := northMass m (x, y)
  let r := -(sin x * (m + cos y)) / e
  have he : 0 < e := energy_pos hg (x, y)
  have hp : e + z ≠ 0 := hchart
  have hz : HasDerivAt (fun t => northMass m (t, y)) (-sin x) x := by
    simpa only [northMass, zero_add, add_zero] using
      (((hasDerivAt_const x m).fun_add (Real.hasDerivAt_cos x)).fun_add
        (hasDerivAt_const x (cos y)))
  have hs : HasDerivAt (fun t => energySq m (t, y)) (-(2 * sin x * (m + cos y))) x := by
    convert (((Real.hasDerivAt_sin x).fun_pow 2).fun_add
      (hasDerivAt_const x (sin y ^ 2))).fun_add (hz.fun_pow 2) using 1
    · rfl
    · dsimp [northMass]
      ring
  have hEr : HasDerivAt (fun t => √(energySq m (t, y))) r x := by
    convert hs.sqrt (Real.sqrt_pos.mp he).ne' using 1
    change -(sin x * (m + cos y)) / e = -(2 * sin x * (m + cos y)) / (2 * e)
    field_simp [he.ne']
  have hD : HasDerivAt (fun t => 2 * √(energySq m (t, y)) *
        (√(energySq m (t, y)) + northMass m (t, y)))
      (2 * (r * (e + z) + e * (r - sin x))) x := by
    convert (((hasDerivAt_const x (2 : ℝ)).fun_mul hEr).fun_mul (hEr.fun_add hz)) using 1
    change _ = (0 * e + 2 * r) * (e + z) + 2 * e * (r + -sin x)
    ring
  have hN : HasDerivAt (fun t => sin t * cos y) (cos x * cos y) x := by
    simpa only [mul_zero, add_zero] using
      (Real.hasDerivAt_sin x).fun_mul (hasDerivAt_const x (cos y))
  have hDnz : 2 * e * (e + z) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero he.ne') hp
  rw [northConnectionDerivativeX,
    chartQuotient_eq (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 he.ne')) (pow_ne_zero 2 hp))]
  convert hasDerivAt_chartQuotient hN hD hDnz using 1
  · rfl
  · change (cos x * cos y * e ^ 2 * (e + z) +
          sin x ^ 2 * cos y * ((2 * e + z) * (m + cos y) + e ^ 2)) /
        (2 * e ^ 3 * (e + z) ^ 2) =
      (cos x * cos y * (2 * e * (e + z)) -
        sin x * cos y * (2 * (r * (e + z) + e * (r - sin x)))) / (2 * e * (e + z)) ^ 2
    dsimp only [r]
    field_simp [he.ne', hp]
    ring

private theorem continuous_northConnectionDerivativeX
    (hg : (blochHamiltonian m).IsFermiGapped 0) (hm : 2 < m) :
    Continuous (northConnectionDerivativeX m) := by
  let E := fun k : ℝ × ℝ => √(energySq m k)
  let Z := northMass m
  have hE : Continuous E := by
    dsimp only [E, energySq]
    fun_prop
  have hZ : Continuous Z := by
    change Continuous (fun k : ℝ × ℝ => m + cos k.1 + cos k.2)
    fun_prop
  have hnum : Continuous (fun k : ℝ × ℝ =>
      cos k.1 * cos k.2 * E k ^ 2 * (E k + Z k) +
        sin k.1 ^ 2 * cos k.2 * ((2 * E k + Z k) * (m + cos k.2) + E k ^ 2)) := by
    fun_prop
  have hden : Continuous (fun k : ℝ × ℝ => 2 * E k ^ 3 * (E k + Z k) ^ 2) := by
    fun_prop
  apply continuousOn_univ.mp
  refine continuousOn_chartQuotient hnum.continuousOn hden.continuousOn fun k _ => ?_
  have he := energy_pos hg k
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ he.ne'))
    (pow_ne_zero _ (add_pos he (northMass_pos hm k)).ne')

/-- In the northern chart the occupied curvature is the curl of the connection.
Reflection across the coordinate diagonal expresses the second term with the
same derivative of the y component (the x component has a minus sign). -/
private theorem berryCurvature_lower_eq_northCurl
    (k : ℝ × ℝ) (hchart : √(energySq m k) + northMass m k ≠ 0) :
    (bandProjector hgap .lower).berryCurvature k (1, 0) (0, 1) =
      northConnectionDerivativeX m k + northConnectionDerivativeX m k.swap := by
  rw [berryCurvature_xy_eq]
  simp only [TwoBand.bandSign_lower, neg_mul, one_mul, neg_neg]
  have hswapE : energySq m k.swap = energySq m k := by
    unfold energySq
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  have hswapZ : northMass m k.swap = northMass m k := by
    unfold northMass
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  simp only [northConnectionDerivativeX, hswapE, hswapZ, Prod.fst_swap, Prod.snd_swap]
  have hd : 2 * √(energySq m k) ^ 3 * (√(energySq m k) + northMass m k) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 (energy_pos hgap k).ne')) (pow_ne_zero 2 hchart)
  rw [chartQuotient_eq hd, chartQuotient_eq hd, ← add_div]
  let e := √(energySq m k)
  let z := northMass m k
  let s := sin k.1
  let t := sin k.2
  let c := cos k.1
  let d := cos k.2
  have he : 0 < e := energy_pos hgap k
  have hp : e + z ≠ 0 := hchart
  have he₂ : e ^ 2 = s ^ 2 + t ^ 2 + z ^ 2 := Real.sq_sqrt (energySq_nonneg m k)
  have hT : d * s ^ 2 + c * t ^ 2 + c * d * z = c + d + m * c * d := by
    dsimp [c, d, s, t, z, northMass]
    nlinarith only [
      congrArg (fun u : ℝ => cos k.2 * u) (Real.sin_sq_add_cos_sq k.1),
      congrArg (fun u : ℝ => cos k.1 * u) (Real.sin_sq_add_cos_sq k.2)]
  change (c + d + m * c * d) / (2 * e ^ 3) =
    ((c * d * e ^ 2 * (e + z) + s ^ 2 * d * ((2 * e + z) * (m + d) + e ^ 2)) +
      (d * c * e ^ 2 * (e + z) + t ^ 2 * c * ((2 * e + z) * (m + c) + e ^ 2))) /
      (2 * e ^ 3 * (e + z) ^ 2)
  have hid :
      (c * d * e ^ 2 * (e + z) + s ^ 2 * d * ((2 * e + z) * (m + d) + e ^ 2)) +
      (d * c * e ^ 2 * (e + z) + t ^ 2 * c * ((2 * e + z) * (m + c) + e ^ 2)) =
        (c + d + m * c * d) * (e + z) ^ 2 := by
    rw [show m + d = z - c by dsimp [z, northMass, c, d]; ring,
      show m + c = z - d by dsimp [z, northMass, c, d]; ring, ← hT]
    calc
      _ = (d * s ^ 2 + c * t ^ 2) * (e + z) ^ 2 +
          c * d * ((2 * e + z) * (e ^ 2 - s ^ 2 - t ^ 2) + e ^ 2 * z) := by ring
      _ = _ := by rw [show e ^ 2 - s ^ 2 - t ^ 2 = z ^ 2 by linarith only [he₂]]; ring
  rw [hid]
  field_simp [he.ne', hp]

private theorem eq_zero_or_pi_of_sin_eq_zero {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * π))
    (hs : sin x = 0) : x = 0 ∨ x = π := by
  rcases lt_or_ge x π with h | h
  · exact Or.inl ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hx.1, Real.pi_pos]) h).mp hs)
  · have hsin : sin (x - π) = 0 := by simp [Real.sin_sub, hs]
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos] : -π < x - π)
      (by linarith [hx.2])).mp hsin
    exact Or.inr (sub_eq_zero.mp this)

private theorem energy_at_M (m : ℝ) (hm : m < 2) :
    √(energySq m (π, π)) = 2 - m := by
  simp only [energySq, Real.sin_pi, Real.cos_pi, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq_eq_abs]
  rw [abs_of_neg (by linarith : m + -1 + -1 < 0)]
  ring

/-- In the positive inner phase, M is the unique south-pole preimage in the
half-open angle cell: exactly there the northern gauge denominator vanishes.
The band gap itself stays open. -/
theorem northChart_singular_iff (hm₀ : 0 < m) (hm₂ : m < 2) {k : ℝ × ℝ}
    (hk : k ∈ Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)) :
    √(energySq m k) + coefficients m k .z = 0 ↔ k = (π, π) := by
  rcases k with ⟨x, y⟩
  change √(energySq m (x, y)) + (m + cos x + cos y) = 0 ↔ _
  constructor
  · intro hzero
    have hs := Real.sq_sqrt (energySq_nonneg m (x, y))
    change √(energySq m (x, y)) ^ 2 = sin x ^ 2 + sin y ^ 2 + (m + cos x + cos y) ^ 2 at hs
    rw [eq_neg_of_add_eq_zero_left hzero] at hs
    have hxy : sin x = 0 ∧ sin y = 0 := by
      constructor <;> nlinarith [sq_nonneg (sin x), sq_nonneg (sin y)]
    have hz := Real.sqrt_nonneg (energySq m (x, y))
    rcases eq_zero_or_pi_of_sin_eq_zero hk.1 hxy.1 with rfl | rfl <;>
      rcases eq_zero_or_pi_of_sin_eq_zero hk.2 hxy.2 with rfl | rfl <;>
      first | rfl | simp only [Real.cos_zero, Real.cos_pi] at hzero; linarith
  · intro hM
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hM
    rw [energy_at_M m hm₂]
    simp only [Real.cos_pi]
    ring

/-- At M the transverse components of the normalized Pauli vector have
linearization −I/(2−m). Only the local normalization identity is required,
so a gap closing elsewhere does not affect this result. -/
theorem hasFDerivAt_transverse_at_M (m : ℝ) (hm : m < 2)
    {F : ℝ × ℝ → ℝ × ℝ}
    (hnorm : Filter.Eventually (fun k : ℝ × ℝ =>
      √(energySq m k) • F k = (sin k.1, sin k.2)) (nhds (π, π))) :
    HasFDerivAt F ((-(2 - m)⁻¹) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (π, π) := by
  have hE := energy_at_M m hm
  have hgapM : 0 < 2 - m := sub_pos.mpr hm
  have he : 0 < energySq m (π, π) := Real.sqrt_pos.mp (hE.symm ▸ hgapM)
  have hd : DifferentiableAt ℝ (fun k : ℝ × ℝ => √(energySq m k)) (π, π) := by
    apply DifferentiableAt.sqrt _ he.ne'
    unfold energySq
    fun_prop
  -- This positive denominator coincides with the actual energy near M.
  let e (k : ℝ × ℝ) := max ((2 - m) / 2) (√(energySq m k))
  have hpos (k : ℝ × ℝ) : 0 < e k :=
    (half_pos hgapM).trans_le (le_max_left _ _)
  have heq : Filter.EventuallyEq (nhds (π, π)) e (fun k => √(energySq m k)) := by
    have hlt : (2 - m) / 2 < √(energySq m (π, π)) := by rw [hE]; exact half_lt_self hgapM
    exact (hd.continuousAt.tendsto.eventually (lt_mem_nhds hlt)).mono fun _ h => max_eq_right h.le
  have heM : e (π, π) = 2 - m := heq.eq_of_nhds.trans hE
  have hinv := (hd.congr_of_eventuallyEq heq).inv (hpos _).ne'
  have hs := (Real.hasDerivAt_sin π).hasFDerivAt.prodMap (p := (π, π))
    (Real.hasDerivAt_sin π).hasFDerivAt
  have hlocal : Filter.EventuallyEq (nhds (π, π)) F
      (fun k => (e k)⁻¹ • (sin k.1, sin k.2)) := by
    filter_upwards [heq, hnorm] with k hk hn
    rw [← hn, ← hk, inv_smul_smul₀ (hpos k).ne']
  apply HasFDerivAt.congr_of_eventuallyEq _ hlocal
  apply (hinv.hasFDerivAt.smul hs).congr_fderiv
  ext <;> simp [Prod.map, heM, ContinuousLinearMap.smulRight_apply]

/-- Away from M in the positive inner phase, the occupied projector curvature is
the curl of the northern connection, with Aₓ(x,y) = −Aᵧ(y,x). No globally
smooth gauge or evaluation of the curvature integral is assumed. -/
theorem berryCurvature_lower_eq_northCurl_of_ne_M (hm₀ : 0 < m) (hm₂ : m < 2)
    {k : ℝ × ℝ} (hk : k ∈ Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)) (hM : k ≠ (π, π)) :
    have h := (northChart_singular_iff hm₀ hm₂ hk).not.mpr hM
    have hs := (northChart_singular_iff hm₀ hm₂ (k := k.swap) ⟨hk.2, hk.1⟩).not.mpr
      (fun he => hM (by simpa using congrArg Prod.swap he))
    have _hx := hasDerivAt_northConnectionY hgap k.1 k.2 h
    have _hy := hasDerivAt_northConnectionY hgap k.2 k.1 hs
    (bandProjector hgap .lower).berryCurvature k (1, 0) (0, 1) =
      deriv (fun x => northConnectionY m (x, k.2)) k.1 +
      deriv (fun y => northConnectionY m (y, k.1)) k.2 := by
  intro h hs hx hy
  rw [hx.deriv, hy.deriv]
  exact berryCurvature_lower_eq_northCurl hgap k h

private theorem chernIntegral_eq_zero_of_two_lt (hm : 2 < m) :
    (bandProjector hgap .lower).chernIntegral (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) = 0 := by
  let B := northConnectionY m
  let g := northConnectionDerivativeX m
  have hreg (k : ℝ × ℝ) : √(energySq m k) + northMass m k ≠ 0 :=
    (add_pos (energy_pos hgap k) (northMass_pos hm k)).ne'
  have hgd : Continuous g := continuous_northConnectionDerivativeX hgap hm
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have _hi : IntegrableOn (fun k => g k + g k.swap) (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) :=
    (hgd.add (hgd.comp continuous_swap)).continuousOn.integrableOn_Ico_prod_Ico
  have _hfaces : IntervalIntegrable (fun y => B (π, y) - B (-π, y)) volume (-π) π := by
    simp [B, northConnectionY]
  have _hfaces' : IntervalIntegrable (fun x => B (x, π).swap - B (x, -π).swap)
      volume (-π) π := _hfaces
  have hboundary := setIntegral_prod_Ico_deriv_add_eq_boundary
    (A := B) (B := fun k => B k.swap) (f := g) (g := fun k => g k.swap) hπ hπ
    hgd.continuousOn (hgd.comp continuous_swap).continuousOn
    (fun x _ y _ => hasDerivAt_northConnectionY hgap x y (hreg _))
    (fun x _ y _ => hasDerivAt_northConnectionY hgap y x (hreg _))
  unfold PeriodicBlochProjector.chernIntegral
  simp_rw [fun k => berryCurvature_lower_eq_northCurl hgap k (hreg k)]
  change -(∫ k in Set.Ico (-π) π ×ˢ Set.Ico (-π) π, g k + g k.swap) / (2 * π) = 0
  rw [hboundary]
  simp [B, northConnectionY, Real.sin_pi]

/-- The occupied QWZ Chern integral is zero in both outer gapped phases.
For `m > 2` the third Pauli component stays positive, so the northern-chart
connection is globally regular and the two partial derivatives integrate to
zero on the centered angle cell. Mass reversal gives the case `m < −2`.
This proves the zero branch of [Qi–Wu–Zhang Eq. (8)](https://arxiv.org/pdf/cond-mat/0505308#page=3)
in this model's convention, not the nontrivial phases or Kubo quantization. -/
theorem chernIntegral_eq_zero_of_two_lt_abs (hm : 2 < |m|) :
    (bandProjector hgap .lower).chernIntegral (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) = 0 := by
  by_cases h : 0 ≤ m
  · exact chernIntegral_eq_zero_of_two_lt hgap (by simpa only [abs_of_nonneg h] using hm)
  · have hm' : 2 < -m := by simpa only [abs_of_neg (lt_of_not_ge h)] using hm
    have hg : (blochHamiltonian (-m)).IsFermiGapped 0 := (isFermiGapped_iff _).2
      ⟨by linarith, by linarith, by linarith⟩
    apply neg_eq_zero.mp
    exact (chernIntegral_neg_mass hgap hg).symm.trans (chernIntegral_eq_zero_of_two_lt hg hm')

private theorem mass_halfShift (m : ℝ) (k : ℝ × ℝ) :
    northMass (-m) (halfShift k) = -northMass m k := by
  simp only [halfShift, northMass, cos_add_pi]
  ring

private theorem south_via_north (m : ℝ) (k : ℝ × ℝ) :
    southConnectionY m k = -northConnectionY (-m) (halfShift k) := by
  simp only [southConnectionY, northConnectionY, energy_halfShift, mass_halfShift]
  simp only [halfShift, sin_add_pi, cos_add_pi, neg_mul_neg, ← sub_eq_add_neg]
  unfold chartQuotient
  split <;> simp [neg_div]

private theorem regular_north_quarter (hm₀ : 0 < m) (hm₂ : m < 2)
    {k : ℝ × ℝ} (hx : k.1 ∈ Set.Icc 0 π) (hy : k.2 ∈ Set.Icc 0 π)
    (h : k.1 ≤ π / 2 ∨ k.2 ≤ π / 2) :
    √(energySq m k) + northMass m k ≠ 0 := by
  apply (northChart_singular_iff hm₀ hm₂ (k := k)
    ⟨⟨hx.1, by linarith [hx.2, pi_pos]⟩, ⟨hy.1, by linarith [hy.2, pi_pos]⟩⟩).not.mpr
  rintro rfl
  rcases h with h | h <;> dsimp at h <;> linarith [pi_pos]

private theorem regular_south_quarter (hm₂ : m < 2) {k : ℝ × ℝ}
    (hx : k.1 ∈ Set.Icc (π / 2) π) (hy : k.2 ∈ Set.Icc (π / 2) π) :
    √(energySq m k) - northMass m k ≠ 0 := by
  intro hz
  have he := Real.sq_sqrt (energySq_nonneg m k)
  have he' := sub_eq_zero.mp hz
  rw [he'] at he
  change northMass m k ^ 2 = sin k.1 ^ 2 + sin k.2 ^ 2 + northMass m k ^ 2 at he
  have s₁ : sin k.1 = 0 := by nlinarith [sq_nonneg (sin k.2)]
  have s₂ : sin k.2 = 0 := by nlinarith [sq_nonneg (sin k.1)]
  have v (x : ℝ) (hx : x ∈ Set.Icc (π / 2) π) (hs : sin x = 0) : x = π := by
    rcases eq_zero_or_pi_of_sin_eq_zero (show x ∈ Set.Ico 0 (2 * π) from
      ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩) hs with h | h
    · linarith [hx.1, pi_pos]
    · exact h
  have hn := Real.sqrt_nonneg (energySq m k)
  rw [he'] at hn
  simp only [northMass, v _ hx s₁, v _ hy s₂, cos_pi] at hn
  linarith

include hgap in
private theorem continuousOn_northDx {s : Set (ℝ × ℝ)}
    (h : ∀ k ∈ s, √(energySq m k) + northMass m k ≠ 0) :
    ContinuousOn (northConnectionDerivativeX m) s := by
  let E (k : ℝ × ℝ) := √(energySq m k)
  let Z := northMass m
  let A (k : ℝ × ℝ) := cos k.1 * cos k.2 * E k ^ 2 * (E k + Z k) +
    sin k.1 ^ 2 * cos k.2 * ((2 * E k + Z k) * (m + cos k.2) + E k ^ 2)
  let D (k : ℝ × ℝ) := 2 * E k ^ 3 * (E k + Z k) ^ 2
  have hA : Continuous A := by dsimp [A, E, Z, energySq, northMass]; fun_prop
  have hD : Continuous D := by dsimp [D, E, Z, energySq, northMass]; fun_prop
  exact continuousOn_chartQuotient hA.continuousOn hD.continuousOn fun k hk =>
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 (energy_pos hgap k).ne'))
      (pow_ne_zero 2 (h k hk))

private def southDx (m : ℝ) (k : ℝ × ℝ) := -northConnectionDerivativeX (-m) (halfShift k)

private theorem hasDerivAt_southY (hn : (blochHamiltonian (-m)).IsFermiGapped 0)
    (x y : ℝ) (h : √(energySq m (x, y)) - northMass m (x, y) ≠ 0) :
    HasDerivAt (fun t => southConnectionY m (t, y)) (southDx m (x, y)) x := by
  have hz : √(energySq (-m) (halfShift (x, y))) + northMass (-m) (halfShift (x, y)) ≠ 0 := by
    simpa only [energy_halfShift, mass_halfShift, ← sub_eq_add_neg] using h
  have hd := ((hasDerivAt_northConnectionY hn (x + π) (y + π) hz).comp x
    ((hasDerivAt_id x).add_const π)).neg
  simpa only [south_via_north, halfShift, southDx, Function.comp_def, Pi.neg_def, id_eq, mul_one] using hd

private theorem lower_eq_southCurl (hn : (blochHamiltonian (-m)).IsFermiGapped 0) (k : ℝ × ℝ)
    (h : √(energySq m k) - northMass m k ≠ 0) :
    (bandProjector hgap .lower).berryCurvature k (1, 0) (0, 1) =
      southDx m k + southDx m k.swap := by
  have hc := berryCurvature_lower_eq_northCurl hn (halfShift k) (by
    simpa only [energy_halfShift, mass_halfShift, ← sub_eq_add_neg] using h)
  have _he := energy_pos hgap k
  rw [berryCurvature_xy_eq] at hc ⊢
  rw [energy_halfShift] at hc
  change _ = -northConnectionDerivativeX (-m) (halfShift k) +
    -northConnectionDerivativeX (-m) (halfShift k).swap
  rw [← neg_add, ← hc]
  simp only [halfShift, cos_add_pi, TwoBand.bandSign_lower]
  ring

private theorem continuous_cellSlice {f : ℝ × ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Continuous (fun y => f (x, y)) :=
  hf.comp (continuous_const.prodMk continuous_id)

private theorem continuous_cellIntegral {f : ℝ × ℝ → ℝ} (hf : Continuous f) (c d : ℝ) :
    Continuous (fun x => ∫ y in c..d, f (x, y)) := by
  have _hi (x : ℝ) := (continuous_cellSlice hf x).intervalIntegrable (μ := volume) c d
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => f (x, y)) hf _ _

/-- The curvature is continuous even across the common edges of the gauge charts. -/
private def cell (f : ℝ × ℝ → ℝ) (a b c d : ℝ) (hf : Continuous f) : ℝ :=
  have _hs (x : ℝ) := (continuous_cellSlice hf x).intervalIntegrable (μ := volume) c d
  have _hi := (continuous_cellIntegral hf c d).intervalIntegrable (μ := volume) a b
  ∫ x in a..b, ∫ y in c..d, f (x, y)

private theorem cell_eq_set {f : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : Continuous f) :
    cell f a b c d hf = ∫ k in Set.Ico a b ×ˢ Set.Ico c d, f k := by
  have _hs (x : ℝ) := (continuous_cellSlice hf x).intervalIntegrable (μ := volume) c d
  have _hi := (continuous_cellIntegral hf c d).intervalIntegrable (μ := volume) a b
  have _hrect : IntegrableOn f (Set.Ico a b ×ˢ Set.Ico c d) := hf.continuousOn.integrableOn_Ico_prod_Ico
  exact (setIntegral_prod_Ico_eq_intervalIntegral hab hcd hf.continuousOn).symm

/-- A connection only needs to be integrable along the edge being traversed. -/
private def edge (B : ℝ × ℝ → ℝ) (x c d : ℝ)
    (_hi : IntervalIntegrable (fun y => B (x, y)) volume c d) : ℝ :=
  ∫ y in c..d, B (x, y)

private theorem intervalIntegrable_edge {B : ℝ × ℝ → ℝ} {a b c d x : ℝ} (hcd : c ≤ d)
    (hB : ContinuousOn B (Set.Icc a b ×ˢ Set.Icc c d)) (hx : x ∈ Set.Icc a b) :
    IntervalIntegrable (fun y => B (x, y)) volume c d :=
  (hB.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hcd

private def edgeDifference (B : ℝ × ℝ → ℝ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hB : ContinuousOn B (Set.Icc a b ×ˢ Set.Icc c d)) : ℝ :=
  edge B b c d (intervalIntegrable_edge hcd hB ⟨hab, le_rfl⟩) -
    edge B a c d (intervalIntegrable_edge hcd hB ⟨le_rfl, hab⟩)

private theorem intervalIntegrable_edge_sub {B : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hB : ContinuousOn B (Set.Icc a b ×ˢ Set.Icc c d)) :
    IntervalIntegrable (fun y => B (b, y) - B (a, y)) volume c d :=
  (intervalIntegrable_edge hcd hB ⟨hab, le_rfl⟩).sub
    (intervalIntegrable_edge hcd hB ⟨le_rfl, hab⟩)

private theorem integral_edge_sub {B : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hB : ContinuousOn B (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ y in c..d, B (b, y) - B (a, y)) = edgeDifference B hab hcd hB := by
  have _hi := intervalIntegrable_edge_sub hab hcd hB
  exact intervalIntegral.integral_sub (intervalIntegrable_edge hcd hB ⟨hab, le_rfl⟩)
    (intervalIntegrable_edge hcd hB ⟨le_rfl, hab⟩)

private theorem green_cell {f B g : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : Continuous f)
    (h : ∀ k ∈ Set.Icc a b ×ˢ Set.Icc c d, f k = g k + g k.swap)
    (hc : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc c d))
    (hc' : ContinuousOn g (Set.Icc c d ×ˢ Set.Icc a b))
    (hB : ContinuousOn B (Set.Icc a b ×ˢ Set.Icc c d))
    (hB' : ContinuousOn B (Set.Icc c d ×ˢ Set.Icc a b))
    (hx : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun t => B (t, y)) (g (x, y)) x)
    (hy : ∀ y ∈ Set.Icc c d, ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => B (t, x)) (g (y, x)) y) :
    cell f a b c d hf = edgeDifference B hab hcd hB + edgeDifference B hcd hab hB' := by
  have hs : ContinuousOn (fun k : ℝ × ℝ => g k.swap) (Set.Icc a b ×ˢ Set.Icc c d) :=
    hc'.comp continuous_swap.continuousOn (fun _ h => ⟨h.2, h.1⟩)
  have _hf : Integrable (fun k => f k) (volume.restrict (Set.Ico a b ×ˢ Set.Ico c d)) :=
    hf.continuousOn.integrableOn_Ico_prod_Ico
  have _hi := (hc.add hs).integrableOn_Ico_prod_Ico
  have _hx := intervalIntegrable_edge_sub hab hcd hB
  have _hy := intervalIntegrable_edge_sub hcd hab hB'
  rw [cell_eq_set hab hcd hf]
  calc
    _ = ∫ k in Set.Ico a b ×ˢ Set.Ico c d, g k + g k.swap :=
      setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun k hk =>
        h k ⟨Set.Ico_subset_Icc_self hk.1, Set.Ico_subset_Icc_self hk.2⟩
    _ = _ := by
      rw [setIntegral_prod_Ico_deriv_add_eq_boundary (A := B) (B := fun k => B k.swap)
        (f := g) (g := fun k => g k.swap) hab hcd hc hs hx (fun x hx' y hy' => hy y hy' x hx'),
        integral_edge_sub hab hcd hB]
      exact congrArg (edgeDifference B hab hcd hB + ·) (integral_edge_sub hcd hab hB')

include hgap in
private theorem continuousOn_northY {s : Set (ℝ × ℝ)}
    (h : ∀ k ∈ s, √(energySq m k) + northMass m k ≠ 0) :
    ContinuousOn (northConnectionY m) s := by
  have hN : Continuous (fun k : ℝ × ℝ => sin k.1 * cos k.2) := by fun_prop
  have hD : Continuous (fun k : ℝ × ℝ =>
      2 * √(energySq m k) * (√(energySq m k) + northMass m k)) := by
    unfold energySq northMass
    fun_prop
  exact continuousOn_chartQuotient hN.continuousOn hD.continuousOn fun k hk =>
    mul_ne_zero (mul_ne_zero two_ne_zero (energy_pos hgap k).ne') (h k hk)

private abbrev curv (hgap : (blochHamiltonian m).IsFermiGapped 0) :=
  fun k => (bandProjector hgap .lower).berryCurvature k (1, 0) (0, 1)

private theorem continuous_curv (hgap : (blochHamiltonian m).IsFermiGapped 0) :
    Continuous (curv hgap) :=
  (bandProjector hgap .lower).continuous_berryCurvature (1, 0) (0, 1)

private theorem north_regular_swap {a b c d : ℝ}
    (h : ∀ k ∈ Set.Icc a b ×ˢ Set.Icc c d, √(energySq m k) + northMass m k ≠ 0) :
    ∀ k ∈ Set.Icc c d ×ˢ Set.Icc a b, √(energySq m k) + northMass m k ≠ 0 := by
  intro k hk
  convert h k.swap ⟨hk.2, hk.1⟩ using 1
  simp [energySq, northMass, add_comm, add_left_comm, add_assoc]

private theorem north_rectangle {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ k ∈ Set.Icc a b ×ˢ Set.Icc c d, √(energySq m k) + northMass m k ≠ 0) :
    cell (curv hgap) a b c d (continuous_curv hgap) =
      edgeDifference (northConnectionY m) hab hcd (continuousOn_northY hgap h) +
      edgeDifference (northConnectionY m) hcd hab (continuousOn_northY hgap (north_regular_swap h)) := by
  have hs := north_regular_swap h
  exact green_cell hab hcd (continuous_curv hgap)
    (fun k hk => berryCurvature_lower_eq_northCurl hgap k (h k hk))
    (continuousOn_northDx hgap h) (continuousOn_northDx hgap hs)
    (continuousOn_northY hgap h) (continuousOn_northY hgap hs)
    (fun x hx y hy => hasDerivAt_northConnectionY hgap x y (h _ ⟨hx, hy⟩))
    (fun y hy x hx => hasDerivAt_northConnectionY hgap y x (hs _ ⟨hy, hx⟩))

include hgap in
private theorem continuousOn_southY {s : Set (ℝ × ℝ)}
    (h : ∀ k ∈ s, √(energySq m k) - northMass m k ≠ 0) :
    ContinuousOn (southConnectionY m) s := by
  have hN : Continuous (fun k : ℝ × ℝ => -(sin k.1 * cos k.2)) := by fun_prop
  have hD : Continuous (fun k : ℝ × ℝ =>
      2 * √(energySq m k) * (√(energySq m k) - northMass m k)) := by
    unfold energySq northMass
    fun_prop
  exact continuousOn_chartQuotient hN.continuousOn hD.continuousOn fun k hk =>
    mul_ne_zero (mul_ne_zero two_ne_zero (energy_pos hgap k).ne') (h k hk)

private theorem south_square {a b : ℝ} (hab : a ≤ b)
    (hn : (blochHamiltonian (-m)).IsFermiGapped 0)
    (h : ∀ k ∈ Set.Icc a b ×ˢ Set.Icc a b, √(energySq m k) - northMass m k ≠ 0) :
    cell (curv hgap) a b a b (continuous_curv hgap) =
      2 * edgeDifference (southConnectionY m) hab hab (continuousOn_southY hgap h) := by
  let K := Set.Icc a b ×ˢ Set.Icc a b
  have hj : ∀ q ∈ halfShift '' K, √(energySq (-m) q) + northMass (-m) q ≠ 0 := by
    rintro _ ⟨k, hk, rfl⟩
    simpa only [energy_halfShift, mass_halfShift, ← sub_eq_add_neg] using h k hk
  have cont : Continuous halfShift := by unfold halfShift; fun_prop
  have hg : ContinuousOn (southDx m) K :=
    ((continuousOn_northDx hn hj).comp cont.continuousOn (Set.mapsTo_image _ _)).neg
  have hB := continuousOn_southY hgap h
  have hd := fun x (hx : x ∈ Set.Icc a b) y (hy : y ∈ Set.Icc a b) =>
    hasDerivAt_southY hn x y (h _ ⟨hx, hy⟩)
  rw [green_cell hab hab (continuous_curv hgap) (fun k hk => lower_eq_southCurl hgap hn k (h k hk)) hg hg hB hB hd hd]
  ring

private theorem cell_split {f : ℝ × ℝ → ℝ} (hf : Continuous f) (a u b c v d : ℝ) :
    cell f a b c d hf = cell f a u c v hf + cell f a u v d hf +
      cell f u b c v hf + cell f u b v d hf := by
  have hi := continuous_cellIntegral hf
  have hj := continuous_cellSlice hf
  have _hs (x p q : ℝ) := (hj x).intervalIntegrable (μ := volume) p q
  have _ho (u v p q : ℝ) := (hi p q).intervalIntegrable (μ := volume) u v
  have sp (p q : ℝ) : cell f p q c d hf = cell f p q c v hf + cell f p q v d hf := by
    unfold cell
    rw [← intervalIntegral.integral_add ((hi c v).intervalIntegrable _ _)
      ((hi v d).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun x _ =>
      (intervalIntegral.integral_add_adjacent_intervals ((hj x).intervalIntegrable _ _)
        ((hj x).intervalIntegrable _ _)).symm)
  calc
    _ = cell f a u c d hf + cell f u b c d hf :=
      (intervalIntegral.integral_add_adjacent_intervals ((hi c d).intervalIntegrable _ _)
        ((hi c d).intervalIntegrable _ _)).symm
    _ = _ := by rw [sp a u, sp u b]; ring

private theorem symm_cell_four {f : ℝ × ℝ → ℝ} (hf : Continuous f) (b : ℝ)
    (he₁ : ∀ x y, f (-x, y) = f (x, y)) (he₂ : ∀ x y, f (x, -y) = f (x, y)) :
    cell f (-b) b (-b) b hf = 4 * cell f 0 b 0 b hf := by
  have _hs (x c d : ℝ) := (continuous_cellSlice hf x).intervalIntegrable (μ := volume) c d
  have _ho (a b c d : ℝ) := (continuous_cellIntegral hf c d).intervalIntegrable (μ := volume) a b
  have even_int (g : ℝ → ℝ) (hg : Continuous g) (he : ∀ x, g (-x) = g x) :
      (∫ x in (-b)..b, g x) = 2 * ∫ x in 0..b, g x := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := b) g
    simp only [neg_zero, he] at h
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-b) 0) (hg.intervalIntegrable 0 b), ← h]
    ring
  unfold cell
  simp_rw [fun x => even_int (fun y => f (x, y)) (hf.comp (continuous_const.prodMk continuous_id))
    (he₂ x), intervalIntegral.integral_const_mul]
  rw [even_int _ (continuous_cellIntegral hf 0 b)
    (fun x => by simp only [he₁])]
  ring

include hgap in
private theorem chart_edge_integrable (hm₂ : m < 2) (hm₀ : 0 < m) :
    IntervalIntegrable (fun y => northConnectionY m (π / 2, y)) volume (π / 2) π ∧
    IntervalIntegrable (fun y => southConnectionY m (π / 2, y)) volume (π / 2) π := by
  let p := π / 2
  have hp : p ≤ π := by dsimp [p]; linarith [pi_pos]
  have hreg : ∀ k ∈ Set.Icc p p ×ˢ Set.Icc p π, √(energySq m k) + northMass m k ≠ 0 := by
    intro k hk
    apply regular_north_quarter hm₀ hm₂
    · exact ⟨le_trans (by dsimp [p]; positivity) hk.1.1, le_trans hk.1.2 hp⟩
    · exact ⟨le_trans (by dsimp [p]; positivity) hk.2.1, hk.2.2⟩
    · exact Or.inl hk.1.2
  have hs : ∀ k ∈ Set.Icc p p ×ˢ Set.Icc p π, √(energySq m k) - northMass m k ≠ 0 :=
    fun k hk => regular_south_quarter hm₂ ⟨hk.1.1, hk.1.2.trans hp⟩ hk.2
  exact ⟨intervalIntegrable_edge hp (continuousOn_northY hgap hreg) ⟨le_rfl, le_rfl⟩,
    intervalIntegrable_edge hp (continuousOn_southY hgap hs) ⟨le_rfl, le_rfl⟩⟩

private theorem chart_edge_jump (hm₂ : m < 2) (hm₀ : 0 < m) :
    edge (northConnectionY m) (π / 2) (π / 2) π (chart_edge_integrable hgap hm₂ hm₀).1 -
      edge (southConnectionY m) (π / 2) (π / 2) π (chart_edge_integrable hgap hm₂ hm₀).2 =
        -(π / 4) := by
  obtain ⟨hN, hS⟩ := chart_edge_integrable hgap hm₂ hm₀
  have _hi := hN.sub hS
  unfold edge
  rw [← intervalIntegral.integral_sub hN hS]
  have eqn (y : ℝ) : northConnectionY m (π / 2, y) - southConnectionY m (π / 2, y) =
      cos y / (1 + sin y ^ 2) := by
    have htr : sin (π / 2) ^ 2 + sin y ^ 2 ≠ 0 := by
      simp only [sin_pi_div_two, one_pow]
      positivity
    rw [northConnectionY_sub_southConnectionY m (π / 2, y) htr]
    simp
  change (∫ y in (π / 2)..π, northConnectionY m (π / 2, y) - southConnectionY m (π / 2, y)) = _
  simp_rw [eqn]
  have hc : Continuous (fun y : ℝ => cos y / (1 + sin y ^ 2)) :=
    continuous_cos.div (continuous_const.add (continuous_sin.pow 2)) (fun _ => by positivity)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := π / 2) (b := π)
    (f := fun y : ℝ => arctan (sin y)) (f' := fun y => cos y / (1 + sin y ^ 2))
    (fun y _ => by simpa only [Function.comp_def, one_div, div_eq_mul_inv, one_mul, mul_comm] using
      ((hasDerivAt_arctan (sin y)).comp y (hasDerivAt_sin y))) (hc.intervalIntegrable _ _)
  simpa only [sin_pi, sin_pi_div_two, arctan_zero, arctan_one, zero_sub] using he

/-- Occupied QWZ Chern integral in the positive inner gapped phase. On one
quarter of the centered cell, use the southern chart only on the rectangle
touching M. The other three use the northern chart. Common edges cancel;
the transition along the remaining two edges integrates to minus π / 2.
Coordinate reflections multiply this by four before the occupied −1/(2π)
normalization. No globally smooth periodic eigenvector is assumed. -/
theorem chernIntegral_eq_one_of_pos_of_lt_two (hm₀ : 0 < m) (hm₂ : m < 2) :
    (bandProjector hgap .lower).chernIntegral (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) = 1 := by
  let p := π / 2
  have h0 : 0 ≤ p := by dsimp [p]; positivity
  have hp : p ≤ π := by dsimp [p]; linarith [pi_pos]
  have hn : (blochHamiltonian (-m)).IsFermiGapped 0 := (isFermiGapped_iff _).2
    ⟨by linarith, by linarith, by linarith⟩
  have hb₀ : ∀ c d hi, edge (northConnectionY m) 0 c d hi = 0 := by
    intro c d hi
    simp [edge, northConnectionY]
  have hbπ : ∀ c d hi, edge (northConnectionY m) π c d hi = 0 := by
    intro c d hi
    simp [edge, northConnectionY]
  have hsπ : ∀ c d hi, edge (southConnectionY m) π c d hi = 0 := by
    intro c d hi
    simp [edge, southConnectionY]
  have hcont := (bandProjector hgap .lower).continuous_berryCurvature (1, 0) (0, 1)
  have hll := north_rectangle hgap (a := 0) (c := 0) h0 h0 (fun k hk =>
    regular_north_quarter hm₀ hm₂ ⟨hk.1.1, hk.1.2.trans hp⟩ ⟨hk.2.1, hk.2.2.trans hp⟩ (Or.inl hk.1.2))
  have hlh := north_rectangle hgap (a := 0) (c := p) h0 hp (fun k hk =>
    regular_north_quarter hm₀ hm₂ ⟨hk.1.1, hk.1.2.trans hp⟩ ⟨h0.trans hk.2.1, hk.2.2⟩ (Or.inl hk.1.2))
  have hhl := north_rectangle hgap (a := p) (c := 0) hp h0 (fun k hk =>
    regular_north_quarter hm₀ hm₂ ⟨h0.trans hk.1.1, hk.1.2⟩ ⟨hk.2.1, hk.2.2.trans hp⟩ (Or.inr hk.2.2))
  have hhh := south_square hgap hp hn (fun k hk => regular_south_quarter hm₂ hk.1 hk.2)
  have hQ : cell (curv hgap) 0 π 0 π hcont = -(π / 2) := by
    rw [cell_split hcont 0 p π 0 p π, hll, hlh, hhl, hhh]
    simp only [edgeDifference, hb₀, hbπ, hsπ, sub_zero, zero_sub]
    have hj := chart_edge_jump hgap hm₂ hm₀
    linarith only [hj]
  have _he (x y : ℝ) : 0 < √(sin x ^ 2 + sin y ^ 2 + (m + cos x + cos y) ^ 2) :=
    energy_pos hgap (x, y)
  have e₁ (x y : ℝ) : curv hgap (-x, y) = curv hgap (x, y) := by
    simp only [curv, berryCurvature_xy_eq, energySq, sin_neg, cos_neg, even_two.neg_pow]
  have e₂ (x y : ℝ) : curv hgap (x, -y) = curv hgap (x, y) := by
    simp only [curv, berryCurvature_xy_eq, energySq, sin_neg, cos_neg, even_two.neg_pow]
  have hπ : -π ≤ π := by linarith [pi_pos]
  change -(∫ k in Set.Ico (-π) π ×ˢ Set.Ico (-π) π, curv hgap k) / (2 * π) = 1
  rw [← cell_eq_set hπ hπ hcont, symm_cell_four hcont π e₁ e₂, hQ]
  field_simp [pi_ne_zero]
  ring

/-- The negative inner phase has the opposite occupied Chern integral by
mass reversal, in the same oriented cell and with the same normalization. -/
theorem chernIntegral_eq_neg_one_of_neg_of_neg_two_lt (hm₀ : m < 0) (hm₂ : -2 < m) :
    (bandProjector hgap .lower).chernIntegral (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) = -1 := by
  have hn : (blochHamiltonian (-m)).IsFermiGapped 0 := (isFermiGapped_iff _).2
    ⟨by linarith, by linarith, by linarith⟩
  have h := chernIntegral_neg_mass hgap hn
  dsimp only at h
  rw [chernIntegral_eq_one_of_pos_of_lt_two hn (by linarith) (by linarith)] at h
  linarith

/-- In either nontrivial inner phase the lower-band projector cannot be represented
by a single normalized `C²` frame periodic under the reciprocal lattice. A globally
defined frame on the covering plane without that periodicity is not excluded. -/
theorem not_exists_periodic_lowerFrame (hinner : m ∈ Set.Ioo (-2) 0 ∪ Set.Ioo 0 2) :
    ¬ ∃ ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin 2),
      ContDiff ℝ 2 ψ ∧ (∀ k, ‖ψ k‖ = 1) ∧
      (∀ (G : reciprocalLattice) k, ψ (G +ᵥ k) = ψ k) ∧
      ∀ k, (bandProjector hgap .lower).projector k =
        InnerProductSpace.rankOne ℂ (ψ k) (ψ k) := by
  rintro ⟨ψ, hψ, hnorm, hper, heq⟩
  have hπ : -π ≤ π := by linarith [pi_pos]
  have h₂ : π - (-π) = 2 * π := by ring
  have hx : ((π - (-π), 0) : ℝ × ℝ) ∈ reciprocalLattice := by
    rw [h₂]
    exact Submodule.mem_prod.mpr ⟨Submodule.mem_span_singleton_self _, Submodule.zero_mem _⟩
  have hy : ((0, π - (-π)) : ℝ × ℝ) ∈ reciprocalLattice := by
    rw [h₂]
    exact Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, Submodule.mem_span_singleton_self _⟩
  have hz := (bandProjector hgap .lower).chernIntegral_eq_zero_of_periodicFrame
    hπ hπ hx hy ψ hψ hnorm hper heq
  rcases hinner with h | h
  · rw [chernIntegral_eq_neg_one_of_neg_of_neg_two_lt hgap h.2 h.1] at hz
    norm_num at hz
  · rw [chernIntegral_eq_one_of_pos_of_lt_two hgap h.1 h.2] at hz
    norm_num at hz

include hgap in
/-- At a transverse crossing the normalization contributes a positive scalar
to each tangent axis. Thus the sign of the planar Jacobian is exactly the
sign of cos x cos y, without differentiating a singular eigenvector. -/
theorem fderiv_transverse_at_crossing (x y : ℝ) (hx : sin x = 0) (hy : sin y = 0)
    (v : ℝ × ℝ) :
    fderiv ℝ (fun k : ℝ × ℝ => (√(energySq m k))⁻¹ • (sin k.1, sin k.2)) (x, y) v =
      (√(energySq m (x, y)))⁻¹ • (cos x * v.1, cos y * v.2) := by
  have hd : DifferentiableAt ℝ (fun k : ℝ × ℝ => (√(energySq m k))⁻¹) (x, y) := by
    apply DifferentiableAt.inv
    · apply DifferentiableAt.sqrt _ (sqrt_pos.mp (energy_pos hgap _)).ne'
      unfold energySq
      fun_prop
    · exact (energy_pos hgap _).ne'
  have hs := (hasDerivAt_sin x).hasFDerivAt.prodMap (p := (x, y)) (hasDerivAt_sin y).hasFDerivAt
  have _htrans : DifferentiableAt ℝ
      (fun k : ℝ × ℝ => (√(energySq m k))⁻¹ • (sin k.1, sin k.2)) (x, y) :=
    (hd.hasFDerivAt.smul hs).differentiableAt
  have H := congrArg (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => A v) (hd.hasFDerivAt.smul hs).fderiv
  change (fderiv ℝ ((fun k : ℝ × ℝ => (√(energySq m k))⁻¹) • Prod.map sin sin) (x, y)) v = _
  simpa [Prod.map, hx, hy, ContinuousLinearMap.smulRight_apply, mul_comm] using H

/-- In the angle cell, the two transverse components vanish only at Γ, X,
Y and M. At such points the third component selects the north or south pole. -/
private theorem transverse_zero_iff_corner {k : ℝ × ℝ}
    (hk : k ∈ Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)) :
    (sin k.1 = 0 ∧ sin k.2 = 0) ↔
      k.1 ∈ ({0, π} : Finset ℝ) ∧ k.2 ∈ ({0, π} : Finset ℝ) := by
  have h (x : ℝ) (hx : x ∈ Set.Ico 0 (2 * π)) : sin x = 0 ↔ x = 0 ∨ x = π :=
    ⟨eq_zero_or_pi_of_sin_eq_zero hx, by rintro (rfl | rfl) <;> simp⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using (h k.1 hk.1).and (h k.2 hk.2)

include hgap in
/-- Preimages of the south pole of the normalized Pauli vector are exactly
the negative-mass corners of the half-open Brillouin cell. -/
theorem normalized_south_iff_corner_negative {k : ℝ × ℝ}
    (hk : k ∈ Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)) :
    (coefficients m k .x / √(energySq m k) = 0 ∧
      coefficients m k .y / √(energySq m k) = 0 ∧
      coefficients m k .z / √(energySq m k) = -1) ↔
      k.1 ∈ ({0, π} : Finset ℝ) ∧ k.2 ∈ ({0, π} : Finset ℝ) ∧ coefficients m k .z < 0 := by
  have he := energy_pos hgap k
  change (sin k.1 / _ = 0 ∧ sin k.2 / _ = 0 ∧ northMass m k / _ = -1) ↔
    _ ∧ _ ∧ northMass m k < 0
  simp only [div_eq_iff he.ne', zero_mul, neg_one_mul]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hc := (transverse_zero_iff_corner hk).mp ⟨hx, hy⟩
    exact ⟨hc.1, hc.2, by linarith⟩
  · rintro ⟨hx, hy, hz⟩
    obtain ⟨h₁, h₂⟩ := (transverse_zero_iff_corner hk).mpr ⟨hx, hy⟩
    refine ⟨h₁, h₂, ?_⟩
    have hE : √(energySq m k) = -northMass m k := by
      change √(sin k.1 ^ 2 + sin k.2 ^ 2 + northMass m k ^ 2) = _
      simp [h₁, h₂, Real.sqrt_sq_eq_abs, abs_of_neg hz]
    linarith

/-- The occupied Chern integral equals minus the oriented south-pole preimage
count of this normalized QWZ Pauli vector. In the south chart the outward
sphere orientation contributes a minus sign to the transverse cos x cos y
Jacobian; the occupied normalization contributes the second minus. The sum
includes only crossings with negative mass, not all four crossings. -/
theorem chernIntegral_eq_neg_southPoleDegree :
    (bandProjector hgap .lower).chernIntegral (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) =
      -(∑ x ∈ ({0, π} : Finset ℝ), ∑ y ∈ ({0, π} : Finset ℝ),
        if coefficients m (x, y) .z < 0 then -(cos x * cos y) else 0) := by
  have hg := (isFermiGapped_iff _).mp hgap
  have hπ : (0 : ℝ) ≠ π := pi_pos.ne
  have hn : (0 : ℝ) ∉ ({π} : Finset ℝ) := by simpa using hπ
  simp only [Finset.sum_insert hn, Finset.sum_singleton, coefficients,
    pauliAxisComponent, cos_zero, cos_pi, one_mul, mul_one, neg_mul, neg_neg]
  rcases lt_or_gt_of_ne hg.1 with h | h
  · rw [chernIntegral_eq_zero_of_two_lt_abs hgap (by rw [abs_of_neg (by linarith)]; linarith)]
    repeat' split_ifs <;> norm_num <;> linarith
  rcases lt_or_gt_of_ne hg.2.1 with h' | h'
  · rw [chernIntegral_eq_neg_one_of_neg_of_neg_two_lt hgap h' h]
    repeat' split_ifs <;> norm_num <;> linarith
  rcases lt_or_gt_of_ne hg.2.2 with h'' | h''
  · rw [chernIntegral_eq_one_of_pos_of_lt_two hgap h' h'']
    repeat' split_ifs <;> norm_num <;> linarith
  · rw [chernIntegral_eq_zero_of_two_lt_abs hgap (by rw [abs_of_pos h']; exact h'')]
    repeat' split_ifs <;> norm_num <;> linarith

end NorthernChart

/-- The two decoupled, half-filled blocks of the Bernevig–Hughes–Zhang
lattice model, [Eq. (2)](https://arxiv.org/pdf/cond-mat/0611399#page=4) and
[Eq. (5)](https://arxiv.org/pdf/cond-mat/0611399#page=6),
with `A = 1`, `B = 1/2`, `M = m + 2` and vanishing scalar dispersion.
The second block is the entrywise conjugate at reversed momentum. -/
def bhzBlocks :
    GappedBlochSystem (H := EuclideanSpace ℂ (Fin 2)) reciprocalLattice ×
    GappedBlochSystem (H := EuclideanSpace ℂ (Fin 2)) reciprocalLattice :=
  (gappedBlochSystem hgap,
    (gappedBlochSystem hgap).timeReversed (EuclideanSpace.coordinateConjugation (Fin 2)))

/-- At the common Fermi level zero, the charge combination of occupied
Chern integrals cancels while the block difference doubles the first one.
This neither computes its value nor identifies it with a spin current. -/
theorem bhz_chernIntegrals :
    let F := Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)
    let C := (bhzBlocks hgap).1.occupiedProjector.chernIntegral F
    let C' := (bhzBlocks hgap).2.occupiedProjector.chernIntegral F
    C + C' = 0 ∧ C - C' = 2 * C := by
  letI : Countable reciprocalLattice := reciprocalTranslationEquiv.symm.injective.countable
  intro F C C'
  have h : C' = -C := (gappedBlochSystem hgap).occupiedProjector.chernIntegral_timeReversed
    (EuclideanSpace.coordinateConjugation (Fin 2)) (by
      simpa only [F, zero_add] using fundamentalDomain_angleCell 0 0)
    (by apply PeriodicBlochProjector.integrableOn_berryCurvature_Ico)
    (by apply PeriodicBlochProjector.integrableOn_berryCurvature_Ico)
  rw [h]
  constructor <;> ring

section FiniteHall

open QuantumTheory.Transport
open scoped BigOperators

/-- Square Brillouin-zone midpoint grid in the centered fundamental cell `[-π,π)²`.
The first index belongs to the measured x axis, the second to y. -/
def midpointMomentum {n : ℕ} (ij : Fin n × Fin n) : ℝ × ℝ :=
  (MidpointRule.node (-π) π ij.1, MidpointRule.node (-π) π ij.2)

/-- Every midpoint is inside the centered cell, for any nonempty grid. -/
theorem midpointMomentum_mem_cell {n : ℕ} (ij : Fin n × Fin n) :
    midpointMomentum ij ∈ Set.Ico (-π) π ×ˢ Set.Ico (-π) π := by
  have hp : -π < π := by linarith [Real.pi_pos]
  exact ⟨Set.Ioo_subset_Ico_self (MidpointRule.node_mem_Ioo hp ij.1),
    Set.Ioo_subset_Ico_self (MidpointRule.node_mem_Ioo hp ij.2)⟩

private theorem midpoint_rev {n : ℕ} (i : Fin n) :
    MidpointRule.node (-π) π i.rev = -MidpointRule.node (-π) π i := by
  have hn : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
  have hi : (i.rev.val : ℝ) = (n : ℝ) - (i.val + 1 : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt i.isLt), Nat.cast_succ]
  simp only [MidpointRule.node, hi]
  field_simp [hn]
  ring

/-- Plaquette area in dimensionless wave-vector angles, with zero weight on the empty grid. -/
def midpointCellArea (n : ℕ) : ℝ :=
  MidpointRule.squareCellArea (2 * π) n

variable (P : PeriodicBlochProjector (H := EuclideanSpace ℂ (Fin 2)) reciprocalLattice)

/-- Raw midpoint quadrature for the occupied xy Berry-curvature integral. -/
def midpointCurvatureIntegral (n : ℕ) : ℝ :=
  midpointCellArea n * ∑ ij : Fin n × Fin n, P.berryCurvature (midpointMomentum ij) (1, 0) (0, 1)

private theorem midpointCurvatureIntegral_eq_squareSum (n : ℕ) :
    midpointCurvatureIntegral P n =
      MidpointRule.squareSum (-π) π (fun k => P.berryCurvature k (1, 0) (0, 1)) n := by
  unfold midpointCurvatureIntegral MidpointRule.squareSum midpointMomentum midpointCellArea
  rw [show π - -π = 2 * π by ring]

/-- Finite-grid approximation to the signed Chern integral, not a discretized integer
Chern invariant. It uses the same sign as `PeriodicBlochProjector.chernIntegral`. -/
def midpointChernSum (n : ℕ) : ℝ :=
  -midpointCurvatureIntegral P n / (2 * π)

/-- Fixed-grid clean Berry contribution to the charge Hall benchmark, with measure
`d²k/(2π)²` and the x–y response ordered measured first. This is the midpoint
quadrature of the occupied formula in [Qi–Wu–Zhang, Eqs. (4), (6)](https://arxiv.org/pdf/cond-mat/0505308#page=2),
not a many-body Kubo derivation. -/
def midpointHallValue (e hbar : ℝ) (_hhbar : hbar ≠ 0) (n : ℕ) : ℝ :=
  -(e ^ 2 / hbar) * (midpointCurvatureIntegral P n / (2 * π) ^ 2)

/-- Embed only the antisymmetric Hall contribution into the common conductivity tensor.
The zero diagonal of this tensor says nothing about the longitudinal Kubo response. -/
def midpointHallTensor (e hbar : ℝ) (hhbar : hbar ≠ 0) (n : ℕ) : ConductivityTensor (Fin 2) where
  component i j := if i = j then 0 else
    if i = 0 then (midpointHallValue P e hbar hhbar n : ℂ) else -(midpointHallValue P e hbar hhbar n : ℂ)

/-- The common x–y Hall projection recovers the grid result in units of `e²/h`. -/
theorem midpointHallTensor_hallComponent (e hbar : ℝ) (n : ℕ) (hhbar : 0 < hbar) :
    (midpointHallTensor P e hbar hhbar.ne' n).hallComponent 0 1 =
      ((e ^ 2 / planckConstantFromReduced hbar * midpointChernSum P n : ℝ) : ℂ) := by
  have h : midpointHallValue P e hbar hhbar.ne' n = e ^ 2 / planckConstantFromReduced hbar * midpointChernSum P n := by
    unfold midpointHallValue planckConstantFromReduced midpointChernSum
    field_simp [Real.pi_ne_zero, hhbar.ne']
  have hp : (midpointHallTensor P e hbar hhbar.ne' n).hallComponent 0 1 =
      (midpointHallValue P e hbar hhbar.ne' n : ℂ) := by
    simp [ConductivityTensor.hallComponent, midpointHallTensor]
  rw [hp, h]

private theorem midpointCurvatureIntegral_timeReversed (n : ℕ) :
    midpointCurvatureIntegral (P.timeReversed (EuclideanSpace.coordinateConjugation (Fin 2))) n =
      -midpointCurvatureIntegral P n := by
  unfold midpointCurvatureIntegral
  simp only [PeriodicBlochProjector.berryCurvature_timeReversed, Finset.sum_neg_distrib, mul_neg]
  congr 1
  congr 1
  let rev : Fin n × Fin n ≃ Fin n × Fin n := Fin.revPerm.prodCongr Fin.revPerm
  refine Fintype.sum_equiv rev _ _ ?_
  intro ij
  have h : midpointMomentum (rev ij) = -midpointMomentum ij := by
    apply Prod.ext <;> exact midpoint_rev _
  rw [h]

/-- Half-filled gapped QWZ block evaluated using the finite centered midpoint rule. -/
def finiteCleanHall (e hbar : ℝ) (hhbar : hbar ≠ 0) (n : ℕ) : ConductivityTensor (Fin 2) :=
  midpointHallTensor (gappedBlochSystem hgap).occupiedProjector e hbar hhbar n

/-- The finite Hall benchmark equals the midpoint quadrature of the independently
formed dc interband weight, with measure `d²k/(2π)²` and prefactor `e²/ℏ`.
This identifies the spectral formula, not a thermodynamic or adiabatic limit. -/
theorem finiteCleanHall_hallComponent_eq_interbandSum (e hbar : ℝ) (hhbar : hbar ≠ 0) (n : ℕ) :
    (finiteCleanHall hgap e hbar hhbar n).hallComponent 0 1 =
      (((e ^ 2 / hbar) * (midpointCellArea n / (2 * π) ^ 2) : ℝ) : ℂ) *
        ∑ ij : Fin n × Fin n, interbandHallWeight hgap (midpointMomentum ij) (1, 0) (0, 1) := by
  simp only [interbandHallWeight_eq_neg_berryCurvature, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  simp [finiteCleanHall, ConductivityTensor.hallComponent, midpointHallTensor, midpointHallValue,
    midpointCurvatureIntegral, gappedBlochSystem]
  ring

/-- The charge Hall projection of the two occupied BHZ blocks cancels on every common
midpoint grid. Their ordered block difference doubles the first block's projection;
no spin-current interpretation is assumed. -/
theorem bhz_midpointHallComponents (e hbar : ℝ) (n : ℕ) (hhbar : 0 < hbar) :
    let σ := (finiteCleanHall hgap e hbar hhbar.ne' n).hallComponent 0 1
    let σ' := (midpointHallTensor (bhzBlocks hgap).2.occupiedProjector e hbar hhbar.ne' n).hallComponent 0 1
    σ + σ' = 0 ∧ σ - σ' = 2 * σ := by
  intro σ σ'
  have h : σ' = -σ := by
    dsimp only [σ, σ', finiteCleanHall]
    rw [midpointHallTensor_hallComponent _ _ _ _ hhbar, midpointHallTensor_hallComponent _ _ _ _ hhbar]
    change (((e ^ 2 / planckConstantFromReduced hbar) *
      midpointChernSum ((gappedBlochSystem hgap).occupiedProjector.timeReversed
        (EuclideanSpace.coordinateConjugation (Fin 2))) n : ℝ) : ℂ) =
      -(((e ^ 2 / planckConstantFromReduced hbar) *
        midpointChernSum (gappedBlochSystem hgap).occupiedProjector n : ℝ) : ℂ)
    rw [← Complex.ofReal_neg]
    apply congrArg Complex.ofReal
    unfold midpointChernSum
    rw [midpointCurvatureIntegral_timeReversed]
    ring
  rw [h]
  constructor <;> ring

open Filter
open scoped Topology

/-- The actual finite sums converge to the existing signed Chern integral with fixed
smooth projector and centered reciprocal cell. This is geometric quadrature, not a
quantization result or a limit of a many-body Kubo response. -/
theorem tendsto_midpointChernSum :
    Tendsto (midpointChernSum P) atTop
      (𝓝 (P.chernIntegral (Set.Ico (-π) π ×ˢ Set.Ico (-π) π))) := by
  have hpi : -π < π := by linarith [Real.pi_pos]
  have h := MidpointRule.tendsto_squareSum hpi _
    (P.continuous_berryCurvature (1, 0) (0, 1)).continuousOn
  change Tendsto (fun n : ℕ => -midpointCurvatureIntegral P n / (2 * π)) atTop
    (𝓝 (-(∫ k in Set.Ico (-π) π ×ˢ Set.Ico (-π) π, P.berryCurvature k (1, 0) (0, 1)) / (2 * π)))
  simp_rw [midpointCurvatureIntegral_eq_squareSum]
  exact h.neg.div_const (2 * π)

/-- Refining the momentum grid in the fixed gapped QWZ model converges to the occupied
coordinate-ordered Chern integral in charge units of `e²/h`. This keeps the spectral
gap hypothesis and the same measured/source axes at every grid size. -/
theorem tendsto_finiteCleanHall_hallComponent (e hbar : ℝ) (hhbar : 0 < hbar) :
    Tendsto (fun n => (finiteCleanHall hgap e hbar hhbar.ne' n).hallComponent 0 1) atTop
      (𝓝 (((e ^ 2 / planckConstantFromReduced hbar) *
        (gappedBlochSystem hgap).occupiedProjector.chernIntegral
          (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) : ℝ) : ℂ)) := by
  simp only [finiteCleanHall, midpointHallTensor_hallComponent _ _ _ _ hhbar]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_midpointChernSum (gappedBlochSystem hgap).occupiedProjector).const_mul _)

/-- In the outer gapped phases, the finite clean Hall benchmark converges to zero
under midpoint refinement. At any fixed grid size the quadrature need not vanish. -/
theorem tendsto_finiteCleanHall_hallComponent_zero_of_two_lt_abs
    (hm : 2 < |m|) (e hbar : ℝ) (hhbar : 0 < hbar) :
    Tendsto (fun n => (finiteCleanHall hgap e hbar hhbar.ne' n).hallComponent 0 1) atTop (𝓝 0) := by
  simpa only [gappedBlochSystem, chernIntegral_eq_zero_of_two_lt_abs hgap hm,
    mul_zero, Complex.ofReal_zero] using tendsto_finiteCleanHall_hallComponent hgap e hbar hhbar

/-- Midpoint sum of the antisymmetric half-filled interband current formula,
at complex energy transfer `z`. For a retarded regulator take `0 < z.im`.
It uses the vertices in Qi–Wu–Zhang [Eq. (A2)](https://arxiv.org/pdf/cond-mat/0505308#page=7)
and the same charge and wave-vector measure as the dc grid benchmark.
At zero transfer we use the removable dc value. -/
def regularizedFiniteInterbandHall (e hbar : ℝ) (hhbar : hbar ≠ 0) (n : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then (finiteCleanHall hgap e hbar hhbar n).hallComponent 0 1 else
  (((e ^ 2 / hbar) * (midpointCellArea n / (2 * π) ^ 2) : ℝ) : ℂ) *
    ∑ ij : Fin n × Fin n, Complex.I / (2 * z) *
      (interbandCurrentCorrelator hgap (midpointMomentum ij) (1, 0) (0, 1) z -
       interbandCurrentCorrelator hgap (midpointMomentum ij) (0, 1) (1, 0) z)

private theorem pole_sub_dc (A B d z : ℂ)
    (hd : d ≠ 0) (hz : z ≠ 0) (hden : d ^ 2 - z ^ 2 ≠ 0) :
    Complex.I / (2 * z) *
      ((A / (z - d) - B / (z + d)) - (B / (z - d) - A / (z + d))) -
      (-Complex.I * (A - B) / d ^ 2) =
      (-Complex.I * (A - B) / d ^ 2) * (z ^ 2 / (d ^ 2 - z ^ 2)) := by
  have hminus : z - d ≠ 0 := by
    intro h; apply hden; rw [sub_eq_zero.mp h, sub_self]
  have hplus : z + d ≠ 0 := by
    intro h
    have he : z = -d := eq_neg_of_add_eq_zero_left h
    apply hden
    rw [he]
    ring
  field_simp [hd, hz, hminus, hplus, hden]
  ring

private theorem interband_sub_dc (k u v : ℝ × ℝ) (z : ℂ)
    (hz : z ≠ 0) (hden : (((2 * √(energySq m k) : ℝ) : ℂ) ^ 2 - z ^ 2) ≠ 0) :
    Complex.I / (2 * z) *
      (interbandCurrentCorrelator hgap k u v z - interbandCurrentCorrelator hgap k v u z) -
      interbandHallWeight hgap k u v =
      interbandHallWeight hgap k u v *
        (z ^ 2 / (((2 * √(energySq m k) : ℝ) : ℂ) ^ 2 - z ^ 2)) := by
  have hd : ((2 * √(energySq m k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos zero_lt_two (energy_pos hgap k)).ne'
  let d := ((2 * √(energySq m k) : ℝ) : ℂ)
  have hminus : z - d ≠ 0 := by
    intro h
    apply hden
    rw [sub_eq_zero.mp h]
    exact sub_self _
  have hplus : z + d ≠ 0 := by
    intro h
    apply hden
    rw [eq_neg_of_add_eq_zero_left h, neg_sq]
    exact sub_self _
  dsimp only [d] at hminus hplus
  simp only [interbandHallWeight, map_sub, interbandCurrentCorrelator, ite_eq_right hminus, ite_eq_right hplus]
  exact pole_sub_dc _ _ _ z hd hz hden

/-- Quadratic regulator error uniform over the grid size, including the empty grid.
The condition `‖z‖² ≤ 2 minimumEnergySq m` leaves the two-pole denominator bounded
below by half the least squared interband splitting. No bound uniform in the mass
as the gap closes is asserted. -/
theorem exists_norm_regularizedFiniteInterbandHall_sub_le (e hbar : ℝ) (hhbar : hbar ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : ℂ), z ≠ 0 → ‖z‖ ^ 2 ≤ 2 * minimumEnergySq m →
      ‖regularizedFiniteInterbandHall hgap e hbar hhbar n z -
        (finiteCleanHall hgap e hbar hhbar n).hallComponent 0 1‖ ≤ C * ‖z‖ ^ 2 := by
  have hL : 0 < minimumEnergySq m := by
    obtain ⟨k, hk⟩ := (isLeast_energySq m).1
    rw [← hk]
    exact Real.sqrt_pos.mp (energy_pos hgap k)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -π) (b := π)).prod
    (isCompact_Icc (a := -π) (b := π))).exists_bound_of_continuousOn
    ((bandProjector hgap .lower).continuous_berryCurvature (1, 0) (0, 1)).continuousOn
  let L := 2 * minimumEnergySq m
  have hLp : 0 < L := mul_pos zero_lt_two hL
  let C := |e ^ 2 / hbar| * (max B 0 / L)
  refine ⟨C, mul_nonneg (abs_nonneg _) (div_nonneg (le_max_right _ _) hLp.le), ?_⟩
  intro n z hz hzL
  cases n with
  | zero =>
    rw [regularizedFiniteInterbandHall, ite_eq_right hz, finiteCleanHall_hallComponent_eq_interbandSum]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_self, norm_zero]
    positivity
  | succ n =>
    let N := n + 1
    change ‖regularizedFiniteInterbandHall hgap e hbar hhbar N z -
      (finiteCleanHall hgap e hbar hhbar N).hallComponent 0 1‖ ≤ C * ‖z‖ ^ 2
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [regularizedFiniteInterbandHall, ite_eq_right hz, finiteCleanHall_hallComponent_eq_interbandSum,
      ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
    have hcoef : (e ^ 2 / hbar) * (midpointCellArea N / (2 * π) ^ 2) =
        (e ^ 2 / hbar) / (N : ℝ) ^ 2 := by
      rw [midpointCellArea, MidpointRule.squareCellArea, ite_eq_right (show N ≠ 0 from Nat.succ_ne_zero n)]
      field_simp [Real.pi_ne_zero, hN]
    rw [Complex.norm_real, Real.norm_eq_abs, hcoef, abs_div, abs_of_nonneg (sq_nonneg (N : ℝ))]
    let F (ij : Fin N × Fin N) : ℂ :=
      Complex.I / (2 * z) *
        (interbandCurrentCorrelator hgap (midpointMomentum ij) (1, 0) (0, 1) z -
          interbandCurrentCorrelator hgap (midpointMomentum ij) (0, 1) (1, 0) z) -
      interbandHallWeight hgap (midpointMomentum ij) (1, 0) (0, 1)
    let D := max B 0 * (‖z‖ ^ 2 / L)
    have hpoint (ij : Fin N × Fin N) : ‖F ij‖ ≤ D := by
      let k := midpointMomentum ij
      let d : ℂ := ((2 * √(energySq m k) : ℝ) : ℂ)
      have hgapL : 4 * minimumEnergySq m ≤ ‖d‖ ^ 2 := by
        rw [show ‖d‖ ^ 2 = 4 * energySq m k by
          dsimp [d]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
            Real.sq_sqrt (Real.sqrt_pos.mp (energy_pos hgap k)).le]
          norm_num]
        exact mul_le_mul_of_nonneg_left (minimumEnergySq_le m k) (by norm_num)
      have hlower : L ≤ ‖d ^ 2 - z ^ 2‖ := by
        have h := norm_sub_norm_le (d ^ 2) (z ^ 2)
        rw [norm_pow, norm_pow] at h
        dsimp [L] at hzL ⊢
        linarith
      have hne : d ^ 2 - z ^ 2 ≠ 0 := fun he => by
        rw [he, norm_zero] at hlower
        exact (not_le_of_gt hLp) hlower
      have hW : ‖interbandHallWeight hgap k (1, 0) (0, 1)‖ ≤ max B 0 := by
        rw [interbandHallWeight_eq_neg_berryCurvature, norm_neg, Complex.norm_real]
        have hk := midpointMomentum_mem_cell ij
        exact (hB k ⟨Set.Ico_subset_Icc_self hk.1, Set.Ico_subset_Icc_self hk.2⟩).trans (le_max_left _ _)
      change ‖Complex.I / (2 * z) *
        (interbandCurrentCorrelator hgap k (1, 0) (0, 1) z -
         interbandCurrentCorrelator hgap k (0, 1) (1, 0) z) -
        interbandHallWeight hgap k (1, 0) (0, 1)‖ ≤ D
      rw [interband_sub_dc hgap k _ _ z hz hne, norm_mul, norm_div, norm_pow]
      exact mul_le_mul hW (div_le_div_of_nonneg_left (sq_nonneg _) hLp hlower)
        (div_nonneg (sq_nonneg _) (norm_nonneg _)) (le_max_right _ _)
    have hsum : ‖∑ ij, F ij‖ ≤ (N : ℝ) ^ 2 * D :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun ij _ => hpoint ij).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, pow_two])
    change (|e ^ 2 / hbar| / (N : ℝ) ^ 2) * ‖∑ ij, F ij‖ ≤ C * ‖z‖ ^ 2
    refine (mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans_eq ?_
    dsimp [C, D]
    field_simp

private theorem tendsto_regularizedFiniteInterbandHall_sub_dc {α : Type*} {l : Filter α}
    (e hbar : ℝ) (hhbar : hbar ≠ 0) (n : α → ℕ) {z : α → ℂ} (hz : Tendsto z l (𝓝[≠] 0)) :
    Tendsto (fun x => regularizedFiniteInterbandHall hgap e hbar hhbar (n x) (z x) -
      (finiteCleanHall hgap e hbar hhbar (n x)).hallComponent 0 1) l (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_regularizedFiniteInterbandHall_sub_le hgap e hbar hhbar
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hz0 := hz.mono_right nhdsWithin_le_nhds
  have hnorm : Tendsto (fun x => ‖z x‖ ^ 2) l (𝓝 0) := by simpa using hz0.norm.pow 2
  have hbound : Tendsto (fun x => C * ‖z x‖ ^ 2) l (𝓝 0) := by
    simpa using hnorm.const_mul C
  have hp : 0 < 2 * minimumEnergySq m := by
    obtain ⟨k, hk⟩ := (isLeast_energySq m).1
    rw [← hk]
    exact mul_pos zero_lt_two (Real.sqrt_pos.mp (energy_pos hgap k))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [hz.eventually self_mem_nhdsWithin, hnorm.eventually_le_const hp] with x hzx hxs
  exact hC (n x) (z x) hzx hxs

/-- Removal of the complex energy regulator at fixed grid size in the gapped, half-filled
two-band model. This includes approach from the upper half-plane. -/
theorem tendsto_interbandCurrentCorrelator_sum (e hbar : ℝ) (hhbar : hbar ≠ 0) (n : ℕ) :
    Tendsto (fun z : ℂ => (((e ^ 2 / hbar) * (midpointCellArea n / (2 * π) ^ 2) : ℝ) : ℂ) *
      ∑ ij : Fin n × Fin n, Complex.I / (2 * z) *
        (interbandCurrentCorrelator hgap (midpointMomentum ij) (1, 0) (0, 1) z -
         interbandCurrentCorrelator hgap (midpointMomentum ij) (0, 1) (1, 0) z))
      (𝓝[≠] 0) (𝓝 ((finiteCleanHall hgap e hbar hhbar n).hallComponent 0 1)) := by
  suffices ht : Tendsto (regularizedFiniteInterbandHall hgap e hbar hhbar n) (𝓝[≠] 0)
      (𝓝 ((finiteCleanHall hgap e hbar hhbar n).hallComponent 0 1)) by
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [regularizedFiniteInterbandHall, ite_eq_right (show z ≠ 0 from hz)]
  have hc : Tendsto (fun _ : ℂ => (finiteCleanHall hgap e hbar hhbar n).hallComponent 0 1)
      (𝓝[≠] 0) (𝓝 ((finiteCleanHall hgap e hbar hhbar n).hallComponent 0 1)) := tendsto_const_nhds
  have h := (tendsto_regularizedFiniteInterbandHall_sub_dc hgap e hbar hhbar
    (fun _ : ℂ => n) (z := id) tendsto_id).add hc
  simpa only [id_eq, sub_add_cancel, zero_add] using h

/-- The interband response converges as the grid is refined and the complex energy
regulator tends to zero through nonzero values, along any common filter. This is
a statement about the clean half-filled two-band interband formula, not general
many-body Kubo transport or a gap-closing limit. -/
theorem tendsto_regularizedFiniteInterbandHall {α : Type*} {l : Filter α}
    (e hbar : ℝ) (hhbar : 0 < hbar) {n : α → ℕ} (hn : Tendsto n l atTop)
    {z : α → ℂ} (hz : Tendsto z l (𝓝[≠] 0)) :
    Tendsto (fun x => regularizedFiniteInterbandHall hgap e hbar hhbar.ne' (n x) (z x)) l
      (𝓝 (((e ^ 2 / planckConstantFromReduced hbar) *
        (gappedBlochSystem hgap).occupiedProjector.chernIntegral
          (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) : ℝ) : ℂ)) := by
  have h := (tendsto_regularizedFiniteInterbandHall_sub_dc hgap e hbar hhbar.ne' n hz).add
    ((tendsto_finiteCleanHall_hallComponent hgap e hbar hhbar).comp hn)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using h

/-- In the two inner QWZ phases the clean interband Hall limit is `e²/h`
times the sign of the mass. The ordered response is x measured, y source. -/
theorem tendsto_regularizedFiniteInterbandHall_inner {α : Type*} {l : Filter α}
    (hm : |m| < 2) (e hbar : ℝ) (hhbar : 0 < hbar) {n : α → ℕ} (hn : Tendsto n l atTop)
    {z : α → ℂ} (hz : Tendsto z l (𝓝[≠] 0)) :
    Tendsto (fun x => regularizedFiniteInterbandHall hgap e hbar hhbar.ne' (n x) (z x)) l
      (𝓝 ((e ^ 2 / planckConstantFromReduced hbar * (if 0 < m then 1 else -1) : ℝ) : ℂ)) := by
  have hg := (isFermiGapped_iff m).mp hgap
  have hc : (gappedBlochSystem hgap).occupiedProjector.chernIntegral
      (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) = if 0 < m then 1 else -1 := by
    obtain ⟨hmlo, hmhi⟩ := abs_lt.mp hm
    split_ifs with h
    · exact chernIntegral_eq_one_of_pos_of_lt_two hgap h hmhi
    · have hm0 : m ≠ 0 := hg.2.1
      exact chernIntegral_eq_neg_one_of_neg_of_neg_two_lt hgap
        (lt_of_le_of_ne (le_of_not_gt h) hm0) hmlo
  rw [← hc]
  exact tendsto_regularizedFiniteInterbandHall hgap e hbar hhbar hn hz

end FiniteHall

end

end QuantumTheory.Models.QWZ
