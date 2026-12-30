import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.TMatrix
import LeanCondensedMatter.Transport.Disorder.TMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Exchange of scattering amplitudes in the surface ladder

[Onoda, Sugimoto and Nagaosa, Eq. (14)](https://arxiv.org/pdf/cond-mat/0605580#page=2).
Hold the two propagators fixed and exchange the T matrices only. The two
circular components of an in-plane insertion have conjugate weights.
-/

namespace QuantumTheory.Models.RashbaExchange.Keldysh

noncomputable section

open InternalSpace (PauliMatrix PauliOperator pauliZ)
open QuantumTheory.Transport

local notation "toOp" => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

/-- Circular Pauli component (σₓ + iσᵧ)/2. -/
def raising : PauliOperator := toOp !![0, 1; 0, 0]

/-- Circular Pauli component (σₓ − iσᵧ)/2. -/
def lowering : PauliOperator := toOp !![0, 0; 1, 0]

namespace FieldResponse

variable (D : FieldResponse) {E : ℝ}

/-- Product of the upper retarded and lower advanced scattering amplitudes.
The self-energies contain one power of density each. Extend by zero at
zero density, where their ratio does not determine the amplitudes. -/
def weight (E : ℝ) : ℂ :=
  if D.density ≠ 0 then
    ((D.scalar E + D.axial E) / D.density) * star ((D.scalar E - D.axial E) / D.density)
  else 0

/-- The antisymmetric part requires a relative phase between the two
components of the axial self-energy. -/
theorem weight_sub_star (E : ℝ) (hn : 0 < D.density) :
    D.weight E - star (D.weight E) =
      2 * (D.axial E * star (D.scalar E) - D.scalar E * star (D.axial E)) /
        (D.density : ℂ) ^ 2 := by
  rw [weight, ite_eq_left hn.ne', star_mul, star_star]
  simp only [star_div₀, star_add, star_sub, show star (D.density : ℂ) = D.density by simp]
  simp only [div_eq_mul_inv]
  ring

private theorem amplitude_eq (sol : D.SolvesAt E) (hn : 0 < D.density) (s : SpectralSide) :
    D.amplitude sol s = (D.density : ℂ)⁻¹ • toOp (D.selfEnergy s E) := by
  have h : (D.density : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  rw [← D.density_smul_amplitude sol s, inv_smul_smul₀ h]

private theorem scatter_axial (n : ℝ) (_hn : (n : ℂ) ≠ 0) (s z t u a b : ℂ) :
    ((n : ℂ)⁻¹ • toOp (s • (1 : PauliMatrix) + z • pauliZ)) *
      (a • raising + b • lowering) *
      ((n : ℂ)⁻¹ • toOp (t • (1 : PauliMatrix) + u • pauliZ)) =
    ((s + z) / n * ((t - u) / n) * a) • raising +
      ((s - z) / n * ((t + u) / n) * b) • lowering := by
  simp only [raising, lowering, ← map_smul, ← map_add, ← map_mul]
  apply congrArg (fun M : PauliMatrix => toOp M)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

/-- Exact eigenvalues of the ordered collision operator on both circular
components at positive density, including the scalar mean potential. -/
theorem scatter (sol : D.SolvesAt E) (hn : 0 < D.density) (a b : ℂ) :
    D.amplitude sol .retarded * (a • raising + b • lowering) * D.amplitude sol .advanced =
      (D.weight E * a) • raising + (star (D.weight E) * b) • lowering := by
  rw [D.amplitude_eq sol hn, D.amplitude_eq sol hn]
  rw [weight, ite_eq_left hn.ne', star_mul, star_star]
  simpa only [selfEnergy, star_div₀, star_add, star_sub,
    show star (D.density : ℂ) = D.density by simp] using
    scatter_axial D.density (Complex.ofReal_ne_zero.mpr hn.ne') (D.scalar E) (D.axial E)
      (star (D.scalar E)) (star (D.axial E)) a b

/-- Under exchange of retarded and advanced amplitudes the same two weights
trade places. The propagators in the insertion stay in their original order. -/
theorem scatter_reverse (sol : D.SolvesAt E) (hn : 0 < D.density) (a b : ℂ) :
    D.amplitude sol .advanced * (a • raising + b • lowering) * D.amplitude sol .retarded =
      (star (D.weight E) * a) • raising + (D.weight E * b) • lowering := by
  rw [D.amplitude_eq sol hn, D.amplitude_eq sol hn]
  have h := scatter_axial D.density (Complex.ofReal_ne_zero.mpr hn.ne')
    (star (D.scalar E)) (star (D.axial E)) (D.scalar E) (D.axial E) a b
  rw [mul_comm (_ / _) (_ / _), mul_comm ((star _ - star _) / _) (_ / _)] at h
  rw [weight, ite_eq_left hn.ne', star_mul, star_star]
  simpa only [selfEnergy, star_div₀, star_add, star_sub,
    show star (D.density : ℂ) = D.density by simp] using h

open scoped Classical in
/-- Solution coefficient for a circular channel with scattering weight w,
density-scaled source b and density-scaled propagation integral k.
At a pole we extend by zero without asserting a solution there. -/
def dressed (w b k : ℂ) : ℂ :=
  if 1 - w * k ≠ 0 then w * b / (1 - w * k) else 0

/-- The circular solution away from a ladder pole. -/
theorem dressed_of_ne_zero {w k : ℂ} (b : ℂ) (hk : 1 - w * k ≠ 0) :
    dressed w b k = w * b / (1 - w * k) := by
  rw [dressed, ite_eq_left hk]

/-- The regular coefficient satisfies the scalar ladder equation. -/
theorem dressed_mul {w k : ℂ} (b : ℂ) (hk : 1 - w * k ≠ 0) :
    dressed w b k * (1 - w * k) = w * b := by
  rw [dressed_of_ne_zero b hk, div_mul_cancel₀ _ hk]

/-- Exchanging the amplitudes in the entire ladder gives two denominators.
The odd part of the dressed response is half this difference. -/
theorem dressed_sub (w v b k : ℂ) (hw : 1 - w * k ≠ 0) (hv : 1 - v * k ≠ 0) :
    dressed w b k - dressed v b k =
      (w - v) * b / ((1 - w * k) * (1 - v * k)) := by
  rw [dressed_of_ne_zero b hw, dressed_of_ne_zero b hv, div_sub_div _ _ hw hv]
  apply congrArg (fun a : ℂ => a / ((1 - w * k) * (1 - v * k)))
  ring

end FieldResponse
end
end QuantumTheory.Models.RashbaExchange.Keldysh
