import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.QuantumTheory.TwoBand
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# An anisotropic Weyl node

Use wave vectors in a right-handed frame and measure energy from the crossing.
Take one cone of [Yang, Pan and Zhang, Eq. (1)](https://arxiv.org/pdf/1504.00732#page=1),
set the scalar offset to zero and allow arbitrary node position and signed slopes.
In their convention the slopes are τ ℏ vᵢ after restoring ℏ. This local model
has neither a partner node nor a periodic Brillouin zone.
-/

namespace QuantumTheory.Models.Weyl

open InternalSpace TwoBand

noncomputable section

/-- Untilted diagonal cone. Every direction must disperse to isolate the crossing. -/
structure Node where
  /-- Crossing wave vector k₀ in the chosen right-handed frame. -/
  position : PauliAxis → ℝ
  /-- Signed Pauli slopes aᵢ (energy times length), not velocities. -/
  slope : PauliAxis → ℝ
  slope_ne_zero : ∀ i, slope i ≠ 0

namespace Node

variable (n : Node)

/-- Orientation of the map from wave vector to Pauli coefficients:
[Steiner, Andreev and Pesin, Eq. (3) and p. 2](https://arxiv.org/pdf/1704.04258#page=2),
for zero tilt and a diagonal velocity matrix. -/
def chirality : SignType :=
  SignType.sign (n.slope .x * n.slope .y * n.slope .z)

/-- Pauli coefficients of the translated linear cone. -/
def coefficients (k : PauliAxis → ℝ) (i : PauliAxis) : ℝ :=
  n.slope i * (k i - n.position i)

/-- Two-level Hamiltonian in the fixed Pauli basis. -/
def hamiltonian (k : PauliAxis → ℝ) : PauliMatrix :=
  pauliCombination fun i => (n.coefficients k i : ℂ)

/-- Magnitude of either branch energy, zero at the node. -/
def energy (k : PauliAxis → ℝ) : ℝ :=
  Real.sqrt (n.coefficients k .x ^ 2 + n.coefficients k .y ^ 2 + n.coefficients k .z ^ 2)

/-- Conduction and valence energies relative to the node. -/
def bandEnergy (k : PauliAxis → ℝ) (b : TwoBand) : ℝ :=
  bandSign b * n.energy k

/-- Nonzero slopes make the specified position the only degeneracy. -/
theorem energy_eq_zero_iff (k : PauliAxis → ℝ) : n.energy k = 0 ↔ k = n.position := by
  rw [energy, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    sq_add_sq_eq_zero, sq_eq_zero_iff]
  simp only [coefficients, mul_eq_zero, n.slope_ne_zero, false_or, sub_eq_zero]
  refine ⟨fun ⟨⟨hx, hy⟩, hz⟩ => funext fun i => ?_, fun h => h ▸ ⟨⟨rfl, rfl⟩, rfl⟩⟩
  cases i <;> assumption

/-- Quadratic dispersion identity, also valid at the node. -/
theorem hamiltonian_mul_self (k : PauliAxis → ℝ) :
    n.hamiltonian k * n.hamiltonian k = ((n.energy k ^ 2 : ℝ) : ℂ) • (1 : PauliMatrix) := by
  rw [hamiltonian, pauliCombination_mul_self, dotProduct_pauliAxis, energy,
    Real.sq_sqrt (by positivity)]
  simp only [sq, Complex.ofReal_add, Complex.ofReal_mul]

theorem energy_ne_zero (k : {k // k ≠ n.position}) : n.energy k ≠ 0 :=
  mt (n.energy_eq_zero_iff k).mp k.property

private theorem gap_ne_zero (k : {k // k ≠ n.position}) (b : TwoBand) :
    n.bandEnergy k b - n.bandEnergy k (oppositeBand b) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  apply ne_oppositeBand b
  apply shiftedEnergy_injective 0 (n.energy k) (n.energy_ne_zero k)
  simpa only [bandEnergy, zero_add] using he

/-- The signed spectral projectors are defined only where the two energies differ. -/
def bandProjector (k : {k // k ≠ n.position}) (b : TwoBand) : PauliMatrix :=
  have _hE := n.energy_ne_zero k
  (1 / 2 : ℂ) • ((1 : PauliMatrix) + ((bandSign b / n.energy k : ℝ) : ℂ) • n.hamiltonian k)

theorem bandProjector_completeOrthogonalIdempotents (k : {k // k ≠ n.position}) :
    CompleteOrthogonalIdempotents (n.bandProjector k) :=
  quadraticProjector_completeOrthogonalIdempotents _ _
    (mt (n.energy_eq_zero_iff k).mp k.property) (n.hamiltonian_mul_self k)

theorem hamiltonian_mul_bandProjector (k : {k // k ≠ n.position}) (b : TwoBand) :
    n.hamiltonian k * n.bandProjector k b =
      (n.bandEnergy k b : ℂ) • n.bandProjector k b := by
  have _hE := n.energy_ne_zero k
  simpa [bandProjector, bandEnergy] using shifted_mul_quadraticProjector (n.hamiltonian k)
    0 (n.energy k) b (mt (n.energy_eq_zero_iff k).mp k.property) (n.hamiltonian_mul_self k)

/-- Wave-vector derivative, before the factor 1/ℏ in the velocity. -/
def hamiltonianDerivative (i : PauliAxis) : PauliMatrix :=
  (n.slope i : ℂ) • pauliBasis i

private theorem pauliCombination_realSingle (i : PauliAxis) (a : ℝ) :
    pauliCombination (fun j => ((Pi.single (M := fun _ => ℝ) i a j) : ℂ)) = (a : ℂ) • pauliBasis i := by
  rw [show (fun j => ((Pi.single (M := fun _ => ℝ) i a j) : ℂ)) = Pi.single i (a : ℂ) from
    funext (Pi.apply_single (fun _ => Complex.ofReal) (fun _ => Complex.ofReal_zero) i a),
    pauliCombination, Fintype.linearCombination_apply_single]

open scoped Matrix.Norms.L2Operator in
theorem hasDerivAt_hamiltonian (k : PauliAxis → ℝ) (i : PauliAxis) :
    HasDerivAt (fun t : ℝ => n.hamiltonian (k + Pi.single i t))
      (n.hamiltonianDerivative i) 0 := by
  have h (t : ℝ) : n.hamiltonian (k + Pi.single i t) =
      n.hamiltonian k + t • n.hamiltonianDerivative i := by
    simp only [hamiltonian, hamiltonianDerivative, ← pauliCombination_realSingle,
      ← Complex.coe_smul, ← map_smul, ← map_add]
    congr 1
    funext a
    by_cases ha : a = i <;> simp [coefficients, Pi.single_apply, ha]; ring
  simp_rw [h]
  simpa only [one_smul] using HasDerivAt.const_add (n.hamiltonian k)
    ((hasDerivAt_id' (0 : ℝ)).smul_const (n.hamiltonianDerivative i))

private def cyclic (i : PauliAxis) : PauliAxis := pauliAxisComponent i .y .z .x

/-- Components (Ω_yz, Ω_zx, Ω_xy) from the interband force trace for A = i⟨u,∂u⟩.
Putting the opposite projector first gives +2 Im rather than −2 Im
([Xiao, Chang and Niu, Eq. (1.13)](https://doi.org/10.1103/RevModPhys.82.1959)). -/
def berryCurvature (k : {k // k ≠ n.position}) (b : TwoBand) (i : PauliAxis) : ℝ :=
  have _hgap := n.gap_ne_zero k b
  2 * (Algebra.projectorBlockTrace Matrix.trace
    (n.bandProjector k (oppositeBand b)) (n.hamiltonianDerivative (cyclic i))
    (n.bandProjector k b) (n.hamiltonianDerivative (cyclic (cyclic i)))).im /
    (n.bandEnergy k b - n.bandEnergy k (oppositeBand b)) ^ 2

/-- The monopole field reverses with either band or chirality. Compare
[Yang, Pan and Zhang, after Eq. (6)](https://arxiv.org/pdf/1504.00732#page=3),
where the energy in the cubic denominator is signed. -/
theorem berryCurvature_eq (k : {k // k ≠ n.position}) (b : TwoBand) (i : PauliAxis) :
    have _hE := n.energy_ne_zero k
    n.berryCurvature k b i =
      -(bandSign b * ((n.chirality : ℝ) * |n.slope .x * n.slope .y * n.slope .z|) *
        (k.val i - n.position i)) / (2 * n.energy k ^ 3) := by
  intro hE
  have _hgap := n.gap_ne_zero k b
  have _hs : bandSign b ≠ 0 := by cases b <;> simp
  let d (j : PauliAxis) : PauliAxis → ℝ := Pi.single j (n.slope j)
  have hd (j : PauliAxis) : pauliCombination (fun a => (d j a : ℂ)) =
      n.hamiltonianDerivative j := pauliCombination_realSingle j (n.slope j)
  have hu : (fun a => ((bandSign b / n.energy k * n.coefficients k a : ℝ) : ℂ)) =
      ((bandSign b / n.energy k : ℝ) : ℂ) • (fun a => (n.coefficients k a : ℂ)) := by
    funext a
    simp
  have h := BerryGeometry.pauliInterbandBerryWeight_eq (n.coefficients k)
    (d (cyclic i)) (d (cyclic (cyclic i))) (bandSign b) (n.energy k) 0 0 (bandSign_sq b)
    (mt (n.energy_eq_zero_iff k).mp k.property)
  dsimp only at h
  rw [hu, map_smul, hd, hd] at h
  simp only [Complex.ofReal_zero, zero_smul, zero_add] at h
  have hgap : n.bandEnergy k b - n.bandEnergy k (oppositeBand b) =
      2 * bandSign b * n.energy k := by
    simpa only [bandEnergy, zero_add] using shiftedEnergy_sub_oppositeBand b 0 (n.energy k)
  rw [berryCurvature, Algebra.projectorBlockTrace, hgap, chirality, sign_mul_abs]
  simp only [bandProjector, hamiltonian, bandSign_oppositeBand, neg_div,
    Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
  refine h.trans ?_
  cases i <;> simp [cyclic, pauliAxisComponent, d, coefficients] <;> ring

end Node
end
end QuantumTheory.Models.Weyl
