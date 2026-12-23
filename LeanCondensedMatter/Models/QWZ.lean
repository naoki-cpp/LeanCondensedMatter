import LeanCondensedMatter.Transport.Topology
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
  projector k := (1 / 2 : ℂ) • (1 + ((band.bandSign / √(energySq m k) : ℝ) : ℂ) •
    (blochHamiltonian m).hamiltonian k)
  isStarProjection k := by
    refine ⟨(TwoBand.quadraticProjector_completeOrthogonalIdempotents
      ((blochHamiltonian m).hamiltonian k) _ (energy_pos hgap k).ne' ?_).idem band, ?_⟩
    · rw [Real.sq_sqrt (energySq_nonneg m k), ← sq, hamiltonian_sq]
    · simp [isSelfAdjoint_iff, star_smul, ((blochHamiltonian m).selfAdjoint k).star_eq]
  periodic G k := by
    have h := hamiltonian_sq m (G +ᵥ k)
    rw [(blochHamiltonian m).periodic G k, hamiltonian_sq] at h
    rw [(blochHamiltonian m).periodic G k,
      Complex.ofReal_injective (smul_left_injective ℂ one_ne_zero h.symm)]
  smooth := by
    have hs : ContDiff ℝ ⊤ (energySq m) := by unfold energySq; fun_prop
    have he := hs.sqrt fun k => (sqrt_pos.mp (energy_pos hgap k)).ne'
    simp only [Complex.coe_smul]
    have hratio := (contDiff_const (c := band.bandSign)).div he fun k => (energy_pos hgap k).ne'
    exact (contDiff_const (c := (1 / 2 : ℂ))).smul
      (contDiff_const.add (hratio.smul (blochHamiltonian m).smooth))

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
  have hc' := (hc.hasFDerivAt.comp_hasDerivAt 0 hline).ofReal_comp
  have hb := ((hc'.fun_smul (hasDerivAt_hamiltonian_line m k u)).const_add (1 : BlochOperator)).fun_const_smul (1 / 2 : ℂ)
  have h := ((bandProjector hgap b).smooth.differentiable (by simp) k).hasFDerivAt.comp_hasDerivAt_of_eq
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

/-- Clean half-filled QWZ system. For zero in the gap, the lower projector
selects precisely the negative-energy states (Qi–Wu–Zhang, Eqs. (5)–(6)). -/
def gappedBlochSystem : GappedBlochSystem (H := EuclideanSpace ℂ (Fin 2)) reciprocalLattice where
  blochHamiltonian := blochHamiltonian m
  fermiLevel := 0
  fermiGap := hgap
  occupiedProjector := bandProjector hgap .lower
  occupiedProjector_apply_eigenvector k E x hx := by
    by_cases hx0 : x = 0
    · simp [hx0]
    have h := DFunLike.congr_fun (hamiltonian_sq m k) x
    rw [sq, mul_apply_eq_comp, hx, map_smul, hx, smul_smul,
      smul_apply, one_apply_eq_self, ← Complex.ofReal_mul] at h
    have he : E ^ 2 = energySq m k := by
      rw [sq]
      exact Complex.ofReal_injective (smul_left_injective ℂ hx0 h)
    simp only [bandProjector, TwoBand.bandSign_lower, smul_apply,
      add_apply, one_apply_eq_self, hx, smul_smul,
      ← Complex.ofReal_mul, ← he, Real.sqrt_sq_eq_abs]
    by_cases hneg : E < 0
    · rw [ite_eq_left hneg, abs_of_neg hneg, neg_div_neg_eq, div_mul_cancel₀ _ hneg.ne,
        Complex.ofReal_one, one_smul, ← two_smul ℂ x, smul_smul]
      norm_num
    · have hpos := energy_pos hgap k
      rw [← he, Real.sqrt_sq_eq_abs, abs_of_nonneg (not_lt.mp hneg)] at hpos
      rw [ite_eq_right hneg, abs_of_nonneg hpos.le, div_mul_cancel₀ _ hpos.ne']
      simp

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

/-- The curvature is integrable on the half-open angle cell; the cover need
not admit a global periodic eigenvector. -/
theorem integrableOn_berryCurvature (band : TwoBand) :
    IntegrableOn (fun k => (bandProjector hgap band).berryCurvature k (1, 0) (0, 1))
      (Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)) := by
  have h := (bandProjector hgap band).continuous_berryCurvature (1, 0) (0, 1)
  exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

private theorem bandProjector_oppositeBand_eq_complement (band : TwoBand) :
    bandProjector hgap band.oppositeBand = (bandProjector hgap band).complement := by
  unfold PeriodicBlochProjector.complement bandProjector
  congr 1
  funext k
  have h := TwoBand.sum_quadraticProjector_eq_one ((blochHamiltonian m).hamiltonian k)
    √(energySq m k)
  rw [TwoBand.sum_band_eq_add_oppositeBand _ band] at h
  exact eq_sub_of_add_eq' h

private def interbandCurrentTrace (k u v : ℝ × ℝ) : ℂ :=
  let H := (blochHamiltonian m).hamiltonian
  let X := fderiv ℝ H k u
  let Y := fderiv ℝ H k v
  let P := (bandProjector hgap .lower).projector k
  let Q := (bandProjector hgap .upper).projector k
  ContinuousLinearMap.finiteDimensionalOperatorTrace (P * X * Q * Y)

/-- The two interband terms of the half-filled current correlator, at complex
energy transfer `z` (retarded for `0 < z.im`). The minus sign on the reversed
transition is its occupation difference; cyclicity puts both traces in
occupied-projector-first order. See Qi–Wu–Zhang Eq. (A2). -/
def interbandCurrentCorrelator (k u v : ℝ × ℝ) (z : ℂ) : ℂ :=
  let d : ℂ := ((2 * √(energySq m k) : ℝ) : ℂ)
  interbandCurrentTrace hgap k u v / (z - d) - interbandCurrentTrace hgap k v u / (z + d)

/-- Dimensionless clean interband dc Hall weight at half filling, with measured
direction `u` first. The two Hamiltonian derivatives are the current vertices
without the external charge/Planck prefactor. This is the spectral dc expression
of [Qi–Wu–Zhang, Eqs. (3), (A2)](https://arxiv.org/pdf/cond-mat/0505308#page=7),
not a definition in terms of projector curvature. -/
def interbandHallWeight (k u v : ℝ × ℝ) : ℂ :=
  let H := (blochHamiltonian m).hamiltonian
  let X := fderiv ℝ H k u
  let Y := fderiv ℝ H k v
  let P := (bandProjector hgap .lower).projector k
  let Q := (bandProjector hgap .upper).projector k
  (-Complex.I) * ContinuousLinearMap.finiteDimensionalOperatorTrace
    (P * X * Q * Y - P * Y * Q * X) / ((2 * √(energySq m k) : ℝ) : ℂ) ^ 2

/-- The omitted intraband term in the antisymmetric numerator is a trace commutator. -/
private theorem interband_trace_sub (P X Y : BlochOperator) :
    ContinuousLinearMap.finiteDimensionalOperatorTrace
      (P * X * (1 - P) * Y - P * Y * (1 - P) * X) =
    ContinuousLinearMap.finiteDimensionalOperatorTrace (P * (X * Y - Y * X)) := by
  have h := ContinuousLinearMap.finiteDimensionalOperatorTrace_mul_comm (P * X) (P * Y)
  simp only [← mul_assoc] at h
  simp only [mul_sub, sub_mul, mul_one, map_sub, ← mul_assoc]
  linear_combination -h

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
  rw [interbandHallWeight, hd, hd, hQ, interband_trace_sub, PeriodicBlochProjector.coe_berryCurvature, hr, hs]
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
  simp only [PeriodicBlochProjector.chernIntegral, bandProjector_oppositeBand_eq_complement,
    PeriodicBlochProjector.berryCurvature_complement, integral_neg, neg_div, neg_neg]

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
  have h := hamiltonian_sq (-m) ((π, π) + k)
  rw [hamiltonian_neg_mass_halfShift, neg_sq, hamiltonian_sq m k] at h
  have he : energySq (-m) ((π, π) + k) = energySq m k :=
    Complex.ofReal_injective (smul_left_injective ℂ one_ne_zero h.symm)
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
  have hi := hm.setIntegral_preimage_emb (MeasurableEquiv.addLeft c).measurableEmbedding
    (fun k => P.berryCurvature k (1, 0) (0, 1)) F
  simp only [hc] at hi
  calc
    _ = Q.chernIntegral ((fun k => c + k) ⁻¹' F) := by simp only [PeriodicBlochProjector.chernIntegral, hi]
    _ = Q.chernIntegral F := Q.chernIntegral_eq_of_isAddFundamentalDomain hpre hF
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

/-- The y component of the northern-chart connection. Its x component is the
negative of this function at exchanged coordinates. -/
def northConnectionY (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  let e := √(energySq m k)
  sin k.1 * cos k.2 / (2 * e * (e + northMass m k))

/-- The y component of the occupied southern connection, with x component
`-southConnectionY m k.swap`. Its denominator is nonzero at M for `m < 2`. -/
def southConnectionY (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  let e := √(energySq m k)
  (-(sin k.1 * cos k.2) / (2 * e * (e - northMass m k)))

/-- On the chart overlap, the difference of the occupied connection forms is the
angular differential in the transverse coordinates `(sin k.1, sin k.2)`.
In particular the transition form does not depend on the mass. -/
theorem northConnectionY_sub_southConnectionY (m : ℝ) (k : ℝ × ℝ)
    (h : sin k.1 ^ 2 + sin k.2 ^ 2 ≠ 0) :
    northConnectionY m k - southConnectionY m k =
      sin k.1 * cos k.2 / (sin k.1 ^ 2 + sin k.2 ^ 2) := by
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
    (hg : HasDerivAt g d t) (h₁ : g t ≠ -1) (h₂ : g t ≠ 1) :
    HasDerivAt (fun u => π - arcsin (g u)) (-(1 / √(1 - (g t) ^ 2) * d)) t := by
  have ha : HasDerivAt Real.arcsin (1 / √(1 - (g t) ^ 2)) (g t) :=
    Real.hasDerivAt_arcsin h₁ h₂
  simpa only [Function.comp_apply] using (ha.comp t hg).const_sub π

set_option maxHeartbeats 400000 in
-- Both inverse-sine chain rules and the lifted tangent comparison share this local budget.
private theorem mSineCircle_transition_density (m r t : ℝ) (hr : 0 < r) (hr' : r < 1) :
    let k := mSineCircle r t;
    -(northConnectionY m k.swap - southConnectionY m k.swap) *
        deriv (fun u => (mSineCircle r u).1) t +
      (northConnectionY m k - southConnectionY m k) *
        deriv (fun u => (mSineCircle r u).2) t = 1 := by
  dsimp only
  have hc : |r * cos t| < 1 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (abs_cos_le_one t)).trans_lt hr'
  have hs : |r * sin t| < 1 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (abs_sin_le_one t)).trans_lt hr'
  obtain ⟨hc₁, hc₂⟩ := abs_lt.mp hc
  obtain ⟨hs₁, hs₂⟩ := abs_lt.mp hs
  have hxc : sin (mSineCircle r t).1 = r * cos t := by
    simp [mSineCircle, sin_pi_sub, sin_arcsin hc₁.le hc₂.le]
  have hys : sin (mSineCircle r t).2 = r * sin t := by
    simp [mSineCircle, sin_pi_sub, sin_arcsin hs₁.le hs₂.le]
  have hcs : 0 < √(1 - (r * cos t) ^ 2) := Real.sqrt_pos.2 (sub_pos.mpr (by simpa using sq_lt_sq' hc₁ hc₂))
  have hss : 0 < √(1 - (r * sin t) ^ 2) := Real.sqrt_pos.2 (sub_pos.mpr (by simpa using sq_lt_sq' hs₁ hs₂))
  have hcosx : cos (mSineCircle r t).1 = -√(1 - (r * cos t) ^ 2) := by
    simp [mSineCircle, cos_pi_sub, cos_arcsin]
  have hcosy : cos (mSineCircle r t).2 = -√(1 - (r * sin t) ^ 2) := by
    simp [mSineCircle, cos_pi_sub, cos_arcsin]
  have hdx : HasDerivAt (fun u : ℝ => r * cos u) (r * -sin t) t :=
    (Real.hasDerivAt_cos t).const_mul r
  have hdy : HasDerivAt (fun u : ℝ => r * sin u) (r * cos t) t :=
    (Real.hasDerivAt_sin t).const_mul r
  have hx : HasDerivAt (fun u : ℝ => π - arcsin (r * cos u))
      (-((1 / √(1 - (r * cos t) ^ 2)) * (r * -sin t))) t :=
    hasDerivAt_pi_sub_arcsin hdx hc₁.ne' hc₂.ne
  have hy : HasDerivAt (fun u : ℝ => π - arcsin (r * sin u))
      (-((1 / √(1 - (r * sin t) ^ 2)) * (r * cos t))) t :=
    hasDerivAt_pi_sub_arcsin hdy hs₁.ne' hs₂.ne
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
    (∫ t in (0 : ℝ)..(2 * π),
      let k := mSineCircle r t;
      -(northConnectionY m k.swap - southConnectionY m k.swap) *
          deriv (fun u => (mSineCircle r u).1) t +
        (northConnectionY m k - southConnectionY m k) *
          deriv (fun u => (mSineCircle r u).2) t) = 2 * π := by
  simp_rw [mSineCircle_transition_density m r _ hr hr']
  simp [intervalIntegral.integral_const]

private def northConnectionDerivativeX (m : ℝ) (k : ℝ × ℝ) : ℝ :=
  let e := √(energySq m k)
  let z := northMass m k
  (cos k.1 * cos k.2 * e ^ 2 * (e + z) +
      sin k.1 ^ 2 * cos k.2 * ((2 * e + z) * (m + cos k.2) + e ^ 2)) /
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
  convert hN.fun_div hD hDnz using 1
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
  refine hnum.div hden fun k => ?_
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
  rw [← add_div]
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
    simp only [energySq, Real.sin_pi, Real.cos_pi, zero_pow (by decide : 2 ≠ 0),
      zero_add, Real.sqrt_sq_eq_abs]
    rw [abs_of_neg (by linarith : m + -1 + -1 < 0)]
    ring

/-- The transverse components of the normalized Pauli vector have linearization
−I/(2−m) at M. Its planar determinant is positive; the south-pole chart has
the opposite orientation on the sphere. This is local data, not quantization. -/
theorem hasFDerivAt_transverse_at_M (m : ℝ) (hm : m < 2) :
    HasFDerivAt (fun k : ℝ × ℝ => (√(energySq m k))⁻¹ • (sin k.1, sin k.2))
      ((-(2 - m)⁻¹) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (π, π) := by
  have hE : √(energySq m (π, π)) = 2 - m := by
    simp only [energySq, Real.sin_pi, Real.cos_pi, zero_pow (by decide : 2 ≠ 0), zero_add,
      Real.sqrt_sq_eq_abs]
    rw [abs_of_neg (by linarith : m + -1 + -1 < 0)]
    ring
  have he : energySq m (π, π) ≠ 0 := by
    intro h
    rw [h, Real.sqrt_zero] at hE
    linarith
  have hd : DifferentiableAt ℝ (fun k : ℝ × ℝ => (√(energySq m k))⁻¹) (π, π) := by
    apply DifferentiableAt.inv
    · apply DifferentiableAt.sqrt _ he
      unfold energySq
      fun_prop
    · rw [hE]; linarith
  have hs := (Real.hasDerivAt_sin π).hasFDerivAt.prodMap (p := (π, π)) (Real.hasDerivAt_sin π).hasFDerivAt
  apply (hd.hasFDerivAt.smul hs).congr_fderiv
  ext <;> simp [Prod.map, hE, ContinuousLinearMap.smulRight_apply]

/-- Away from M in the positive inner phase, the occupied projector curvature is
the curl of the northern connection, with Aₓ(x,y) = −Aᵧ(y,x). No globally
smooth gauge or evaluation of the curvature integral is assumed. -/
theorem berryCurvature_lower_eq_northCurl_of_ne_M (hm₀ : 0 < m) (hm₂ : m < 2)
    {k : ℝ × ℝ} (hk : k ∈ Set.Ico 0 (2 * π) ×ˢ Set.Ico 0 (2 * π)) (hM : k ≠ (π, π)) :
    (bandProjector hgap .lower).berryCurvature k (1, 0) (0, 1) =
      deriv (fun x => northConnectionY m (x, k.2)) k.1 +
      deriv (fun y => northConnectionY m (y, k.1)) k.2 := by
  have h := (northChart_singular_iff hm₀ hm₂ hk).not.mpr hM
  have hs := (northChart_singular_iff hm₀ hm₂ (k := k.swap) ⟨hk.2, hk.1⟩).not.mpr
    (fun he => hM (by simpa using congrArg Prod.swap he))
  rw [(hasDerivAt_northConnectionY hgap k.1 k.2 h).deriv,
      (hasDerivAt_northConnectionY hgap k.2 k.1 hs).deriv]
  exact berryCurvature_lower_eq_northCurl hgap k h

private theorem chernIntegral_eq_zero_of_two_lt (hm : 2 < m) :
    (bandProjector hgap .lower).chernIntegral (Set.Ico (-π) π ×ˢ Set.Ico (-π) π) = 0 := by
  let I := Set.Ico (-π) π
  let B := northConnectionY m
  let g := northConnectionDerivativeX m
  have hgd : Continuous g := continuous_northConnectionDerivativeX hgap hm
  have hgds : Continuous fun k : ℝ × ℝ => g k.swap := hgd.comp continuous_swap
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have hsw : (∫ k in I ×ˢ I, g k.swap) = ∫ k in I ×ˢ I, g k := by
    rw [Measure.volume_eq_prod, setIntegral_prod_swap I I g]
  have hi : (∫ k in I ×ˢ I, g k.swap) = 0 := by
    apply setIntegral_prod_Ico_eq_zero_of_hasDerivAt_snd hπ (fun k => B k.swap) _ hgds
    · exact fun x y => hasDerivAt_northConnectionY hgap y x
        (add_pos (energy_pos hgap _) (northMass_pos hm _)).ne'
    · intro x
      change northConnectionY m (π, x) = northConnectionY m (-π, x)
      simp only [northConnectionY, Real.sin_pi, Real.sin_neg, neg_zero, zero_mul, zero_div]
  have hgi {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (I ×ˢ I) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have hc : (∫ k in I ×ˢ I, (bandProjector hgap .lower).berryCurvature k (1, 0) (0, 1)) = 0 := by
    simp_rw [fun k => berryCurvature_lower_eq_northCurl hgap k
      (add_pos (energy_pos hgap _) (northMass_pos hm _)).ne']
    change (∫ k in I ×ˢ I, g k + g k.swap) = 0
    rw [integral_add (hgi hgd) (hgi hgds), ← hsw, hi, add_zero]
  change -(∫ k in I ×ˢ I, (bandProjector hgap .lower).berryCurvature k (1, 0) (0, 1)) / (2 * π) = 0
  simp only [hc, neg_zero, zero_div]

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

/-- One plaquette area in dimensionless wave-vector angles, not the normalized
Brillouin-zone weight. The empty grid has no sampled momenta. -/
def midpointCellArea (n : ℕ) : ℝ :=
  (2 * π / n) ^ 2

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
def midpointHallValue (e hbar : ℝ) (n : ℕ) : ℝ :=
  -(e ^ 2 / hbar) * (midpointCurvatureIntegral P n / (2 * π) ^ 2)

/-- Embed only the antisymmetric Hall contribution into the common conductivity tensor.
The zero diagonal of this tensor says nothing about the longitudinal Kubo response. -/
def midpointHallTensor (e hbar : ℝ) (n : ℕ) : ConductivityTensor (Fin 2) where
  component i j := if i = j then 0 else
    if i = 0 then (midpointHallValue P e hbar n : ℂ) else -(midpointHallValue P e hbar n : ℂ)

/-- The common x–y Hall projection recovers the grid result in units of `e²/h`. -/
theorem midpointHallTensor_hallComponent (e hbar : ℝ) (n : ℕ) (hhbar : 0 < hbar) :
    (midpointHallTensor P e hbar n).hallComponent 0 1 =
      ((e ^ 2 / planckConstantFromReduced hbar * midpointChernSum P n : ℝ) : ℂ) := by
  have h : midpointHallValue P e hbar n = e ^ 2 / planckConstantFromReduced hbar * midpointChernSum P n := by
    unfold midpointHallValue planckConstantFromReduced midpointChernSum
    field_simp [Real.pi_ne_zero, hhbar.ne']
  have hp : (midpointHallTensor P e hbar n).hallComponent 0 1 = (midpointHallValue P e hbar n : ℂ) := by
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
def finiteCleanHall (e hbar : ℝ) (n : ℕ) : ConductivityTensor (Fin 2) :=
  midpointHallTensor (gappedBlochSystem hgap).occupiedProjector e hbar n

/-- The finite Hall benchmark equals the midpoint quadrature of the independently
formed dc interband weight, with measure `d²k/(2π)²` and prefactor `e²/ℏ`.
This identifies the spectral formula, not a thermodynamic or adiabatic limit. -/
theorem finiteCleanHall_hallComponent_eq_interbandSum (e hbar : ℝ) (n : ℕ) :
    (finiteCleanHall hgap e hbar n).hallComponent 0 1 =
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
    let σ := (finiteCleanHall hgap e hbar n).hallComponent 0 1
    let σ' := (midpointHallTensor (bhzBlocks hgap).2.occupiedProjector e hbar n).hallComponent 0 1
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

private theorem tendsto_antisymm_twoPoles (A B d : ℂ) (hd : d ≠ 0) :
    Tendsto (fun z : ℂ => Complex.I / (2 * z) *
      ((A / (z - d) - B / (z + d)) - (B / (z - d) - A / (z + d))))
      (𝓝[≠] 0) (𝓝 (-Complex.I * (A - B) / d ^ 2)) := by
  have hc : ContinuousAt (fun z : ℂ => Complex.I * (A - B) / ((z - d) * (z + d))) 0 := by
    have hn : ContinuousAt (fun _ : ℂ => Complex.I * (A - B)) 0 := continuousAt_const
    have hden : ContinuousAt (fun z : ℂ => (z - d) * (z + d)) 0 := by fun_prop
    exact hn.div hden (by simpa using mul_ne_zero (neg_ne_zero.mpr hd) hd)
  have hm : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ d := continuousAt_id.eventually_ne hd.symm
  have hp : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ -d := continuousAt_id.eventually_ne (neg_ne_zero.mpr hd).symm
  apply Tendsto.congr' (f₁ := fun z : ℂ => Complex.I * (A - B) / ((z - d) * (z + d)))
  · filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds,
      hp.filter_mono nhdsWithin_le_nhds] with z hz h1 h2
    have hz' : z ≠ 0 := hz
    have h2' : z + d ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr h2
    field_simp [hz', sub_ne_zero.mpr h1, h2']
    ring
  · simpa [pow_two, div_neg, neg_div] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))

/-- Removal of the complex energy regulator at fixed grid size in the gapped, half-filled
two-band model. This includes approach from the upper half-plane, without exchanging it
with grid refinement or invoking a many-body Kubo identity. -/
theorem tendsto_interbandCurrentCorrelator_sum (e hbar : ℝ) (n : ℕ) :
    Tendsto (fun z : ℂ => (((e ^ 2 / hbar) * (midpointCellArea n / (2 * π) ^ 2) : ℝ) : ℂ) *
      ∑ ij : Fin n × Fin n, Complex.I / (2 * z) *
        (interbandCurrentCorrelator hgap (midpointMomentum ij) (1, 0) (0, 1) z -
         interbandCurrentCorrelator hgap (midpointMomentum ij) (0, 1) (1, 0) z))
      (𝓝[≠] 0) (𝓝 ((finiteCleanHall hgap e hbar n).hallComponent 0 1)) := by
  rw [finiteCleanHall_hallComponent_eq_interbandSum]
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro ij _
  let k := midpointMomentum ij
  have hd : ((2 * √(energySq m k) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos zero_lt_two (energy_pos hgap k)).ne'
  simpa only [interbandCurrentCorrelator, interbandHallWeight, interbandCurrentTrace,
    map_sub, k] using tendsto_antisymm_twoPoles
      (interbandCurrentTrace hgap k (1, 0) (0, 1))
      (interbandCurrentTrace hgap k (0, 1) (1, 0)) _ hd

/-- The actual finite sums converge to the existing signed Chern integral with fixed
smooth projector and centered reciprocal cell. This is geometric quadrature, not a
quantization result or a limit of a many-body Kubo response. -/
theorem tendsto_midpointChernSum :
    Tendsto (midpointChernSum P) atTop
      (𝓝 (P.chernIntegral (Set.Ico (-π) π ×ˢ Set.Ico (-π) π))) := by
  have hpi : -π < π := by linarith [Real.pi_pos]
  have h := MidpointRule.tendsto_squareSum hpi _ (P.continuous_berryCurvature (1, 0) (0, 1))
  change Tendsto (fun n : ℕ => -midpointCurvatureIntegral P n / (2 * π)) atTop
    (𝓝 (-(∫ k in Set.Ico (-π) π ×ˢ Set.Ico (-π) π, P.berryCurvature k (1, 0) (0, 1)) / (2 * π)))
  simp_rw [midpointCurvatureIntegral_eq_squareSum]
  exact h.neg.div_const (2 * π)

/-- Refining the momentum grid in the fixed gapped QWZ model converges to the occupied
coordinate-ordered Chern integral in charge units of `e²/h`. This keeps the spectral
gap hypothesis and the same measured/source axes at every grid size. -/
theorem tendsto_finiteCleanHall_hallComponent (e hbar : ℝ) (hhbar : 0 < hbar) :
    Tendsto (fun n => (finiteCleanHall hgap e hbar n).hallComponent 0 1) atTop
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
    Tendsto (fun n => (finiteCleanHall hgap e hbar n).hallComponent 0 1) atTop (𝓝 0) := by
  simpa only [gappedBlochSystem, chernIntegral_eq_zero_of_two_lt_abs hgap hm,
    mul_zero, Complex.ofReal_zero] using tendsto_finiteCleanHall_hallComponent hgap e hbar hhbar

end FiniteHall

end

end QuantumTheory.Models.QWZ
