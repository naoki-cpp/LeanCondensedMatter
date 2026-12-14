import LeanCondensedMatter.Transport.Topology
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Qi–Wu–Zhang square-lattice Hamiltonian

Use dimensionless angles in the ordered (x,y) plane, with fundamental cell [0,2π)²
(normalized cell measure dkₓ dkᵧ / (2π)²). In Qi, Wu and Zhang,
[arXiv:cond-mat/0505308](https://arxiv.org/abs/cond-mat/0505308), Eqs. (1), (7),
drop the scalar dispersion, set V = 1, c = −1, eₛ = m + 2 and rotate the Pauli
coefficient vector by +π/2 about z. This changes (sin kᵧ, −sin kₓ) to (sin kₓ, sin kᵧ).
The result concerns the clean spectrum at zero Fermi energy, not Hall quantization.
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

/-- Operator dispersion identity on the whole covering space. -/
theorem hamiltonian_sq (m : ℝ) (k : ℝ × ℝ) :
    (blochHamiltonian m).hamiltonian k ^ 2 =
      (energySq m k : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  simp only [blochHamiltonian, sq, ← map_mul, pauliCombination_mul_self,
    dotProduct_pauliAxis, map_smul, map_one, coefficients, pauliAxisComponent,
    energySq, Complex.ofReal_add, Complex.ofReal_mul]

private theorem zero_notMem_spectrum_iff (m : ℝ) (k : ℝ × ℝ) :
    0 ∉ spectrum ℂ ((blochHamiltonian m).hamiltonian k) ↔ energySq m k ≠ 0 := by
  rw [spectrum.zero_notMem_iff, ← isUnit_pow_iff (by decide : 2 ≠ 0),
    hamiltonian_sq, ← Algebra.algebraMap_eq_smul_one]
  constructor
  · rintro h hz
    simp [hz] at h
  · intro h
    exact (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h)).map _

private theorem cos_sign_of_sin_zero {x : ℝ} (h : sin x = 0) :
    cos x = 1 ∨ cos x = -1 := by
  apply sq_eq_one_iff.mp
  simpa [h] using sin_sq_add_cos_sq x

/-- The Fermi level at zero avoids both bands everywhere precisely away from the three
critical masses. The three witnesses are Γ, X and M, respectively. -/
theorem isFermiGapped_iff (m : ℝ) :
    (blochHamiltonian m).IsFermiGapped 0 ↔ m ≠ -2 ∧ m ≠ 0 ∧ m ≠ 2 := by
  simp only [PeriodicBlochHamiltonian.IsFermiGapped, Complex.ofReal_zero, zero_notMem_spectrum_iff]
  constructor
  · intro h
    refine ⟨fun hm => h (0, 0) ?_, fun hm => h (π, 0) ?_, fun hm => h (π, π) ?_⟩ <;>
      norm_num [energySq, hm]
  · rintro ⟨h₁, h₂, h₃⟩ ⟨x, y⟩ h
    simp only [energySq] at h
    have hx : sin x = 0 := by nlinarith [sq_nonneg (sin y), sq_nonneg (m + cos x + cos y)]
    have hy : sin y = 0 := by nlinarith [sq_nonneg (sin x), sq_nonneg (m + cos x + cos y)]
    have hz : m + cos x + cos y = 0 := by simpa [hx, hy] using h
    rcases cos_sign_of_sin_zero hx with hcx | hcx <;>
      rcases cos_sign_of_sin_zero hy with hcy | hcy
    · exact h₁ (by linarith)
    · exact h₂ (by linarith)
    · exact h₂ (by linarith)
    · exact h₃ (by linarith)

end

end QuantumTheory.Models.QWZ
