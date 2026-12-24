import LeanCondensedMatter.Models.RashbaExchange.RealSpaceHopping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

set_option linter.style.header false

/-!
# Opposite local spin densities on the two edges of a finite Rashba strip

The x direction is periodic; the y direction has exactly two rows, with just
one bond and its adjoint between them. Work at fixed x Bloch momentum with
unit lattice spacing, ordinary hopping and spin-orbit hopping, and no
exchange field. Both selected momenta occur on a periodic ring of length 12.
A constant spin-independent onsite energy is omitted.

This is a local one-particle spin-density benchmark for opposite momentum
occupations, not a driven response, a spin-current calculation, or a claim
about macroscopic hard-wall accumulation. The distinction between the local
spin density and the bulk spin current is emphasized in
[Sonin, Phys. Rev. B 81, 113304 (2010)](https://doi.org/10.1103/PhysRevB.81.113304).
-/

namespace QuantumTheory.Models.RashbaExchange.EdgeSpinDensity

open InternalSpace Matrix
open scoped ComplexOrder

noncomputable section

/-- Transverse row and internal spin, in that order. -/
abbrev Mode := Fin 2 × Fin 2

private def blochBlock (k : ℝ) : PauliMatrix :=
  let z : ℂ := (Real.cos k : ℂ) - Complex.I * (Real.sin k : ℂ)
  z • rashbaBondBlock 1 1 1 0 + star z • (rashbaBondBlock 1 1 1 0).conjTranspose

/-- Fixed-momentum fiber of a periodic-x, open-y strip. The sign of the
phase is for the `exp(i k x)` convention and target-minus-source bonds. -/
def hamiltonian (k : ℝ) : Matrix Mode Mode ℂ := fun a b =>
  if a.1 = b.1 then blochBlock k a.2 b.2
  else if a.1 = 1 then rashbaBondBlock 1 1 0 1 a.2 b.2
  else (rashbaBondBlock 1 1 0 1).conjTranspose a.2 b.2

/-- The periodic phase and the reversed transverse bond enter by adjoint. -/
theorem hamiltonian_isHermitian (k : ℝ) : (hamiltonian k).IsHermitian := by
  have hB : (blochBlock k).IsHermitian := by
    apply IsSelfAdjoint.isHermitian
    let z : ℂ := (Real.cos k : ℂ) - Complex.I * (Real.sin k : ℂ)
    change IsSelfAdjoint (z • rashbaBondBlock 1 1 1 0 + star z • star (rashbaBondBlock 1 1 1 0))
    rw [← star_smul]
    exact IsSelfAdjoint.add_star_self _
  apply Matrix.IsHermitian.ext
  rintro ⟨u, a⟩ ⟨v, b⟩
  by_cases h : u = v
  · subst v
    simpa [hamiltonian] using hB.apply a b
  · fin_cases u <;> fin_cases v <;> simp_all [hamiltonian, Matrix.conjTranspose_apply]

/-- Two opposite Bloch momenta, `-π/6` and `π/6`. -/
def momentum (s : Fin 2) : ℝ :=
  if s = 0 then -(Real.pi / 6) else Real.pi / 6

private def state (s : Fin 2) (a : Mode) : ℂ :=
  if a = (0, s) then 1
  else if a = (1, Fin.rev s) then Complex.I
  else 0

/-- The rank-one state projector; the unnormalized state has squared norm two. -/
def density (s : Fin 2) : Matrix Mode Mode ℂ :=
  (1 / 2 : ℂ) • vecMulVec (state s) (fun a => star (state s a))

/-- The z component of spin measured only on the chosen transverse row. -/
def localSpin (ℏ : ℝ) (row : Fin 2) : Matrix Mode Mode ℂ := fun a b =>
  if a.1 = row ∧ b.1 = row then SpinHalf.spinMatrix ℏ (SpinHalf.cartesianBasisVector .z) a.2 b.2 else 0

private theorem state_eigenvector (s : Fin 2) :
    hamiltonian (momentum s) *ᵥ state s =
      ((1 - 2 * (Real.cos (momentum s) : ℂ)) : ℂ) • state s := by
  funext ⟨row, spin⟩
  fin_cases s <;> fin_cases row <;> fin_cases spin <;>
    norm_num [hamiltonian, blochBlock, momentum, state, rashbaBondBlock, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Matrix.conjTranspose_apply,
      pauliX, pauliY, Fin.rev, Real.sin_pi_div_six] <;> ring_nf <;> simp

theorem density_trace (s : Fin 2) : (density s).trace = 1 := by
  fin_cases s <;>
    norm_num [density, Matrix.trace_smul, Matrix.trace_vecMulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, state, Fin.rev, Complex.I_mul_I]

theorem density_posSemidef (s : Fin 2) : (density s).PosSemidef := by
  have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [density, h]
  exact (Matrix.posSemidef_vecMulVec_self_star (state s)).smul (α := ℝ) (by norm_num : 0 ≤ (1 / 2 : ℝ))

/-- The two separate momentum sectors have the same eigenvalue. Each normalized
rank-one density is supported on that eigenspace. -/
theorem hamiltonian_mul_density (s : Fin 2) :
    hamiltonian (momentum s) * density s =
      (1 - 2 * (Real.cos (Real.pi / 6) : ℂ)) • density s := by
  have hk : Real.cos (momentum s) = Real.cos (Real.pi / 6) := by
    fin_cases s <;> simp [momentum]
  have he := state_eigenvector s
  rw [hk] at he
  ext i j
  have hi := congrFun he i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  simp only [density, Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp_rw [show ∀ k : Mode,
    hamiltonian (momentum s) i k * ((1 / 2 : ℂ) * (state s k * star (state s j))) =
      (hamiltonian (momentum s) i k * state s k) * ((1 / 2 : ℂ) * star (state s j)) from fun k => by ring]
  rw [← Finset.sum_mul, hi]
  ring

/-- In each single occupied sector the edges carry opposite, nonzero local spin.
The opposite sector reverses both values; hence equal occupations cancel the
spin density pointwise, not just after the sum over the two edges. -/
theorem localSpin_expectation (ℏ : ℝ) (s row : Fin 2) :
    (density s * localSpin ℏ row).trace =
      if s = row then (ℏ : ℂ) / 4 else -(ℏ : ℂ) / 4 := by
  fin_cases s <;> fin_cases row <;>
    norm_num [density, localSpin, SpinHalf.spinMatrix_cartesianBasisVector, pauliBasis, pauliZ,
      Matrix.trace, Matrix.mul_apply, vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      state, Fin.rev, Complex.I_mul_I] <;> ring

/-- For probabilities `nMinus, nPlus` in the two sectors, the row expectation is
proportional to the occupation difference. In particular, equal occupations
give zero on each row. This formula does not model how the occupations arise. -/
theorem localSpin_weighted (ℏ nMinus nPlus : ℝ) (row : Fin 2) :
    ((((nMinus : ℂ) • density 0 + (nPlus : ℂ) • density 1) * localSpin ℏ row).trace) =
      ((nMinus : ℂ) - (nPlus : ℂ)) * (if row = 0 then (ℏ : ℂ) / 4 else -(ℏ : ℂ) / 4) := by
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    localSpin_expectation]
  fin_cases row <;> norm_num <;> ring

end

end QuantumTheory.Models.RashbaExchange.EdgeSpinDensity
