import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Skew
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Transport.Keldysh.Disk
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# The two circular channels of the surface vertex

[Onoda, Sugimoto and Nagaosa, Eqs. (14), (16)](https://arxiv.org/pdf/cond-mat/0605580#page=2).
First integrate the bare source and the RA pair on the two matrix units.
Each channel then has a scalar denominator even when the full ladder has
a conserved mode. The RR and AA terms stay in the source.
-/

namespace QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse

noncomputable section

open InternalSpace (PauliMatrix PauliOperator)
open MeasureTheory

open QuantumTheory.Transport.Keldysh
open QuantumTheory.Transport ContinuousLinearMap
open Complex (I)

variable (D : FieldResponse) (j : Fin 2) (E : ℝ)

/-- Surface coefficient evaluated with a trial local vertex. -/
def surface (U : PauliOperator) (x y : ℝ) : PauliOperator :=
  surfaceGreen (D.response.green .retarded (x, y) E) (D.response.green .advanced (x, y) E)
    (D.response.current j (x, y)) U

/-- RA part linear in the trial vertex. -/
def pair (V : PauliOperator) (x y : ℝ) : PauliOperator :=
  D.response.green .retarded (x, y) E * V * D.response.green .advanced (x, y) E

private theorem surface_eq (a b : ℂ) :
    D.surface j E (a • raising + b • lowering) = fun x y =>
      D.surface j E 0 x y + a • D.pair E raising x y + b • D.pair E lowering x y := by
  funext x y
  unfold surface pair
  rw [surfaceGreen_eq_zero_add]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_assoc]

/-- The factor of density in the local impurity insertion is included here
so the resonant radial integrals can have finite limits on dilution. -/
def moment (f : ℝ → ℝ → PauliOperator) : PauliOperator :=
  (D.density : ℂ) • ((momentumMeasurePrefactor D.hbar : ℂ) • diskIntegral D.cutoff f)

/-- The three integrals needed before solving the surface equation.
The coefficients b and c describe the bare source, k and l the two RA modes. -/
structure CircularMoments (b c k l : ℂ) : Prop where
  source_integrable : DiskIntegrable D.cutoff (D.surface j E 0)
  raising_integrable : DiskIntegrable D.cutoff (D.pair E raising)
  lowering_integrable : DiskIntegrable D.cutoff (D.pair E lowering)
  source : D.moment (D.surface j E 0) = b • raising + c • lowering
  upper : D.moment (D.pair E raising) = k • raising
  lower : D.moment (D.pair E lowering) = l • lowering

variable {D j E} {b c k l : ℂ}

theorem CircularMoments.insertion_eq (h : D.CircularMoments j E b c k l)
    (sol : D.SolvesAt E) (s t : SpectralSide) (a d : ℂ) :
    D.insertion sol s t (D.surface j E (a • raising + d • lowering)) =
      D.amplitude sol s * ((b + a * k) • raising + (c + d * l) • lowering) *
        D.amplitude sol t := by
  have hm : D.moment (D.surface j E (a • raising + d • lowering)) =
      D.moment (D.surface j E 0) + a • D.moment (D.pair E raising) +
        d • D.moment (D.pair E lowering) := by
    unfold moment
    rw [surface_eq, diskIntegral_affine h.source_integrable h.raising_integrable
      h.lowering_integrable]
    module
  have hm' : D.moment (D.surface j E (a • raising + d • lowering)) =
      (b + a * k) • raising + (c + d * l) • lowering := by
    rw [hm, h.source, h.upper, h.lower]
    module
  rw [← hm']
  simp only [moment, insertion, mul_smul_comm, smul_mul_assoc]

private theorem dressed_eq {w k : ℂ} (b : ℂ) (hw : 1 - w * k ≠ 0) :
    dressed w b k = w * (b + dressed w b k * k) := by
  have h := dressed_mul b hw
  linear_combination h

/-- The two components of the local field at scattering weight w. -/
def vertex (w b c k l : ℂ) : PauliOperator :=
  dressed w b k • raising + dressed (star w) c l • lowering

/-- A solution of the original momentum integral equation on the disk.
No inverse on the scalar or axial subspace is required. -/
theorem CircularMoments.solve (h : D.CircularMoments j E b c k l)
    (sol : D.SolvesAt E) (hn : 0 < D.density)
    (hk : 1 - D.weight E * k ≠ 0) (hl : 1 - star (D.weight E) * l ≠ 0) :
    vertex (D.weight E) b c k l =
      D.insertion sol .retarded .advanced (D.surface j E (vertex (D.weight E) b c k l)) := by
  rw [vertex, h.insertion_eq, D.scatter sol hn, ← dressed_eq b hk, ← dressed_eq c hl]

/-- Any supplied in-plane solution of the physical field equation has
the same surface vertex. Uniqueness on other modes is not needed. -/
theorem CircularMoments.surfaceSelfEnergy_eq (h : D.CircularMoments j E b c k l)
    {sol : D.SolvesAt E} (hr : D.IsResponseAt sol j) (hn : 0 < D.density)
    (hk : 1 - D.weight E * k ≠ 0) (hl : 1 - star (D.weight E) * l ≠ 0)
    (hu : ∃ a d : ℂ, D.surfaceSelfEnergy j E = a • raising + d • lowering) :
    D.surfaceSelfEnergy j E = vertex (D.weight E) b c k l := by
  obtain ⟨a, d, hU⟩ := hu
  have he : D.surfaceSelfEnergy j E = D.insertion sol .retarded .advanced
      (D.surface j E (D.surfaceSelfEnergy j E)) := hr.surface
  rw [hU, h.insertion_eq, D.scatter sol hn] at he
  simp only [raising, lowering, ← map_smul, ← map_add] at he
  have hm := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective he
  have ha : a = D.weight E * (b + a * k) := by
    simpa using congrArg (fun M : PauliMatrix => M 0 1) hm
  have hd : d = star (D.weight E) * (c + d * l) := by
    simpa using congrArg (fun M : PauliMatrix => M 1 0) hm
  have h₁ : a = dressed (D.weight E) b k := by
    rw [dressed_of_ne_zero b hk, eq_div_iff hk]
    linear_combination ha
  have h₂ : d = dressed (star (D.weight E)) c l := by
    rw [dressed_of_ne_zero c hl, eq_div_iff hl]
    linear_combination hd
  rw [hU, h₁, h₂, vertex]

/-- Exchange only the T matrices. The same bare source, RA propagation
and physical disk measure enter the reversed solution. -/
theorem CircularMoments.solve_reverse (h : D.CircularMoments j E b c k l)
    (sol : D.SolvesAt E) (hn : 0 < D.density)
    (hk : 1 - star (D.weight E) * k ≠ 0) (hl : 1 - D.weight E * l ≠ 0) :
    vertex (star (D.weight E)) b c k l =
      D.insertion sol .advanced .retarded
        (D.surface j E (vertex (star (D.weight E)) b c k l)) := by
  rw [vertex, star_star, h.insertion_eq, D.scatter_reverse sol hn, ← dressed_eq b hk,
    ← dressed_eq c hl]

variable (D) (i : Fin 2)

/-- Measured surface trace, including the sign from the Fermi step. -/
def measured (f : ℝ → ℝ → PauliOperator) (x y : ℝ) : ℂ :=
  I * finiteDimensionalOperatorTrace (D.response.current i (x, y) * f x y)

/-- Normalized surface contribution for a matrix-valued integrand. -/
def responseIntegral (f : ℝ → ℝ → PauliOperator) : ℂ :=
  diskConductivity D.hbar D.cutoff (D.measured i f)

/-- The two scalar RA readouts give the entire vertex correction. -/
theorem responseIntegral_surface
    (hf : DiskIntegrable D.cutoff (D.measured i (D.surface j E 0)))
    (hg : DiskIntegrable D.cutoff (D.measured i (D.pair E raising)))
    (hh : DiskIntegrable D.cutoff (D.measured i (D.pair E lowering))) (a d : ℂ) :
    D.responseIntegral i (D.surface j E (a • raising + d • lowering)) =
      D.responseIntegral i (D.surface j E 0) +
        a * D.responseIntegral i (D.pair E raising) +
        d * D.responseIntegral i (D.pair E lowering) := by
  have he : D.measured i (D.surface j E (a • raising + d • lowering)) = fun x y =>
      D.measured i (D.surface j E 0) x y + a • D.measured i (D.pair E raising) x y +
        d • D.measured i (D.pair E lowering) x y := by
    funext x y
    rw [surface_eq]
    simp only [measured, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
    ring
  unfold responseIntegral diskConductivity
  rw [he, diskIntegral_affine hf hg hh]
  simp only [smul_eq_mul]
  ring

/-- Difference between the two solved surface conductivities. The odd part
is half this expression. In particular it vanishes for a real weight even
when the bare surface has a Hall component. -/
theorem responseIntegral_exchange
    (hf : DiskIntegrable D.cutoff (D.measured i (D.surface j E 0)))
    (hg : DiskIntegrable D.cutoff (D.measured i (D.pair E raising)))
    (hh : DiskIntegrable D.cutoff (D.measured i (D.pair E lowering)))
    (b c k l : ℂ) (hk : 1 - D.weight E * k ≠ 0) (hl : 1 - star (D.weight E) * l ≠ 0)
    (hk' : 1 - star (D.weight E) * k ≠ 0) (hl' : 1 - D.weight E * l ≠ 0) :
    let w := D.weight E
    D.responseIntegral i (D.surface j E (vertex w b c k l)) -
      D.responseIntegral i (D.surface j E (vertex (star w) b c k l)) =
    (w - star w) * b / ((1 - w * k) * (1 - star w * k)) *
      D.responseIntegral i (D.pair E raising) +
    (star w - w) * c / ((1 - star w * l) * (1 - w * l)) *
      D.responseIntegral i (D.pair E lowering) := by
  intro w
  rw [vertex, vertex, star_star, D.responseIntegral_surface i hf hg hh,
    D.responseIntegral_surface i hf hg hh, ← dressed_sub _ _ _ _ hk hk',
    ← dressed_sub _ _ _ _ hl hl']
  unfold w
  ring

end
end QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse
