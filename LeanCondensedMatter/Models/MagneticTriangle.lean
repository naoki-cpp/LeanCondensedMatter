import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.Euclidean
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import LeanCondensedMatter.QuantumTheory.LinearResponse.TimeReversal
import LeanCondensedMatter.Transport.KuboSymmetry.FiniteTime
import LeanCondensedMatter.Transport.OnsagerCasimir
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Short-time Hall response of a magnetic triangle

A spinless particle hops around (0,0), (1,0), (0,1) with the same oriented
amplitude `-z` on each edge, in units q = ℏ = 1. With `z = exp(iφ)`, the
Peierls phase around the loop is 3φ. Coordinate conjugation reverses the flux. We choose the
stationary *coherent* uniform vector, not the maximally mixed state.

The Peierls source conjugates H by exp(i A⋅X); the measured current is
Jᵢ = i[H,Xᵢ] and its source variation is i[−Jⱼ,Xᵢ]. Compare Shimizu–Yuge,
arXiv:1101.1585, Eqs. (16)–(18), for the separation of contact and delayed
response. The triangle and its initial state are a finite test model.
-/

namespace QuantumTheory.Models.MagneticTriangle

open QuantumTheory.ConservationLaw QuantumTheory.LinearResponse QuantumTheory.Transport
open scoped Matrix Topology

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev Space := EuclideanSpace ℂ (Fin 3)
private abbrev op := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)

/-- Forward hopping sends site j to j+1 modulo three. -/
def hamiltonian (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -star z, -z; -z, 0, -star z; -star z, -z, 0]

private theorem hermitian (z : ℂ) : (hamiltonian z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hamiltonian]

private def coord (i : Fin 2) : Fin 3 → ℝ :=
  if i = 0 then ![0,1,0] else ![0,0,1]

private def velocity (A : Mat) (i : Fin 2) : Mat :=
  heisenbergDerivation 1 A (Matrix.diagonal (fun x => (coord i x : ℂ)))

private theorem velocity_apply (A : Mat) (i : Fin 2) (x y : Fin 3) :
    velocity A i x y = Complex.I * A x y * ((coord i y : ℂ) - coord i x) := by
  simp only [velocity, heisenbergDerivation_apply, heisenbergScale, Complex.ofReal_one,
    div_one, LieRing.of_associative_ring_bracket, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

private theorem velocity_hermitian {A : Mat} (h : A.IsHermitian) (i : Fin 2) :
    (velocity A i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  rw [velocity_apply, velocity_apply, star_mul, star_mul, h.apply]
  simp only [star_sub, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem hamiltonian_reverse (z : ℂ) (x y : Fin 3) :
    star (hamiltonian z x y) = hamiltonian (star z) x y := by
  fin_cases x <;> fin_cases y <;> simp [hamiltonian]

private theorem current_reverse (z : ℂ) (i : Fin 2) (x y : Fin 3) :
    star (velocity (hamiltonian z) i x y) = -velocity (hamiltonian (star z)) i x y := by
  rw [velocity_apply, velocity_apply, star_mul, star_mul, hamiltonian_reverse]
  simp only [star_sub, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

private def uniformVector : ↥(Metric.sphere (0 : Space) 1) :=
  ⟨WithLp.toLp 2 (fun _ => ((Real.sqrt 3 : ℂ)⁻¹)), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]⟩

private theorem uniform_op :
    (QuantumTheory.pure uniformVector).op = op (Matrix.of fun _ _ => (1 / 3 : ℂ)) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rw [QuantumTheory.pure, InnerProductSpace.rankOne_apply]
  change (∑ j, x j * star ((Real.sqrt 3 : ℂ)⁻¹)) * (Real.sqrt 3 : ℂ)⁻¹ =
    ∑ j, (1 / 3 : ℂ) * x j
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, mul_assoc, ← sq, inv_pow, hs]
  ring

/-- Microscopic time-reversal data for the two Cartesian currents. -/
def reciprocityData : KuboTimeReversalData ℂ (Fin 2) (EuclideanSpace ℂ (Fin 3)) where
  reverse := star
  system z := {
    hamiltonian := ⟨op (hamiltonian z), (hermitian z).isSelfAdjoint.map op⟩
    hbar := 1
    hbar_pos := one_pos }
  hbar := 1
  system_hbar _ := rfl
  density _ := QuantumTheory.pure uniformVector
  density_stationary z := by
    change op (hamiltonian z) * (QuantumTheory.pure uniformVector).op =
      (QuantumTheory.pure uniformVector).op * op (hamiltonian z)
    rw [uniform_op, ← map_mul, ← map_mul]
    apply congrArg op
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hamiltonian] <;> ring
  timeReversal := EuclideanSpace.coordinateConjugation (Fin 3)
  hamiltonian_reverse z := EuclideanSpace.coordinateConjugation_toEuclideanCLM _ _
    (hamiltonian_reverse z)
  density_reverse _ := by
    change (EuclideanSpace.coordinateConjugation (Fin 3)).conjugateOperator
      (QuantumTheory.pure uniformVector).op = (QuantumTheory.pure uniformVector).op
    rw [uniform_op]
    apply EuclideanSpace.coordinateConjugation_toEuclideanCLM
    intros
    simp
  observable z i := ⟨op (velocity (hamiltonian z) i),
    (velocity_hermitian (hermitian z) i).isSelfAdjoint.map op⟩
  parity _ := -1
  parity_sign _ := Or.inr rfl
  observable_reverse z i := by
    change (EuclideanSpace.coordinateConjugation (Fin 3)).conjugateOperator
      (op (velocity (hamiltonian z) i)) =
      ((-1 : ℝ) : ℂ) • op (velocity (hamiltonian (star z)) i)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, ← map_neg]
    exact EuclideanSpace.coordinateConjugation_toEuclideanCLM _ _ (current_reverse z i)

/-- Instantaneous variation of the current in direction i under source j. -/
def contact (z : ℂ) (i j : Fin 2) : Observable (EuclideanSpace ℂ (Fin 3)) :=
  ⟨op (velocity (-velocity (hamiltonian z) j) i),
    (velocity_hermitian (velocity_hermitian (hermitian z) j).neg i).isSelfAdjoint.map op⟩

private theorem contact_reverse (z : ℂ) (i j : Fin 2) :
    reciprocityData.timeReversal.conjugateOperator (contact z i j).1 =
      ((reciprocityData.parity i * reciprocityData.parity j : ℝ) : ℂ) •
        (contact (reciprocityData.reverse z) j i).1 := by
  change (EuclideanSpace.coordinateConjugation (Fin 3)).conjugateOperator
    (op (velocity (-velocity (hamiltonian z) j) i)) =
    ((-1 * -1 : ℝ) : ℂ) • op (velocity (-velocity (hamiltonian (star z)) i) j)
  rw [neg_mul_neg, one_mul, Complex.ofReal_one, one_smul]
  apply EuclideanSpace.coordinateConjugation_toEuclideanCLM
  intro x y
  simp only [velocity_apply, Matrix.neg_apply, star_mul, star_neg, star_sub, hamiltonian_reverse]
  simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- The coherent circulating state detects the difference of the two oriented
two-hop amplitudes. At z = (√3 ± i)/2 this is ±i√3. -/
theorem expectation_current_commutator (z : ℂ) :
    (reciprocityData.density z).expectation
      ⁅(reciprocityData.observable z 0).1, (reciprocityData.observable z 1).1⁆ =
        z ^ 2 - star z ^ 2 := by
  let J := velocity (hamiltonian z)
  change (QuantumTheory.pure uniformVector).expectation ⁅op (J 0), op (J 1)⁆ = _
  rw [DensityOperator.expectation_apply, ContinuousLinearMap.IsTraceClass.trace_eq_linearMap_trace]
  change ContinuousLinearMap.finiteDimensionalOperatorTrace
    ((QuantumTheory.pure uniformVector).op * ⁅op (J 0), op (J 1)⁆) = _
  rw [uniform_op, LieRing.of_associative_ring_bracket, ← map_mul, ← map_mul, ← map_sub,
    ← map_mul, ContinuousLinearMap.finiteDimensionalOperatorTrace_toEuclideanCLM]
  simp [Matrix.trace, J, Fin.sum_univ_three, Matrix.mul_apply, velocity_apply, coord, hamiltonian]
  ring_nf
  simp

/-- The full finite-window conductivity, including its contact and volume
normalization, has odd Hall part under flux reversal at every duration. -/
theorem hallComponent_reverse (volume : PositiveVolume) (ω η T : ℝ) (z : ℂ) :
    let σ := reciprocityData.conductivityFamily contact volume ω η T
    (σ z).hallComponent 0 1 = -(σ (star z)).hallComponent 0 1 := by
  intro σ
  apply ConductivityTensor.hallComponent_reverse σ reciprocityData.reverse
  exact (reciprocityData.conductivityFamily_isOnsagerReciprocal_iff contact
    (reciprocityData.contact_expectation_reverse contact contact_reverse)
    volume ω η T).mpr (fun _ _ _ _ => rfl)

/-- A nontrivial oriented two-hop difference suffices for nonzero Hall
response for all short positive observation windows, not a DC limit. -/
theorem eventually_hallComponent_ne_zero (volume : PositiveVolume) (ω η : ℝ)
    (hrate : ω ≠ 0 ∨ η ≠ 0) (z : ℂ) (hz : z ^ 2 ≠ star z ^ 2) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ),
      (reciprocityData.conductivityFamily contact volume ω η T z).hallComponent 0 1 ≠ 0 :=
  reciprocityData.eventually_hallComponent_ne_zero contact volume ω η hrate z 0 1
    (by rw [expectation_current_commutator]; exact sub_ne_zero.mpr hz)

/-- For a unit hopping phase of π/6 the loop has phase π/2 and the commutator
is i√3. The reverse phase has the opposite sign by the general formula. -/
theorem eventually_hallComponent_ne_zero_pi_div_six (volume : PositiveVolume) (ω η : ℝ)
    (hrate : ω ≠ 0 ∨ η ≠ 0) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), (reciprocityData.conductivityFamily contact volume ω η T
      (((Real.sqrt 3 : ℂ) + Complex.I) / 2)).hallComponent 0 1 ≠ 0 := by
  apply eventually_hallComponent_ne_zero volume ω η hrate
  apply sub_ne_zero.mp
  have h (r : ℝ) : (((r : ℂ) + Complex.I) / 2) ^ 2 -
      star (((r : ℂ) + Complex.I) / 2) ^ 2 = Complex.I * r := by
    simp only [Complex.star_def, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [h]
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne')


/-- At loop phase π/2 the causal Peierls channel has a nonzero Hall coefficient
that changes sign under flux reversal at the same frequency and switching rate.
This is the normalized finite-time `ResponseChannel` evaluation, including
the instantaneous mixed Peierls contact. -/
theorem eventually_causal_hallComponent_ne_zero_and_reverse_pi_div_six
    (volume : PositiveVolume) (ω η : ℝ) (hrate : ω ≠ 0 ∨ η ≠ 0) :
    let z : ℂ := ((Real.sqrt 3 : ℂ) + Complex.I) / 2
    ∀ᶠ T in 𝓝[>] (0 : ℝ),
      let σ := fun w => finiteTimeVectorPotentialConductivityTensor
        (freePropagatorGroup (reciprocityData.system w))
        (fun i => (reciprocityData.observable w i).1)
        (fun j => (reciprocityData.observable w j).1)
        (fun i j => (contact w i j).1)
        volume (reciprocityData.system w).hbar ω η T
        (reciprocityData.density w).toNormalizedFunctional
      (σ z).hallComponent 0 1 ≠ 0 ∧
        (σ z).hallComponent 0 1 = -(σ (star z)).hallComponent 0 1 := by
  intro z
  filter_upwards [self_mem_nhdsWithin,
    eventually_hallComponent_ne_zero_pi_div_six volume ω η hrate] with T (hT : 0 < T) hne
  intro σ
  have h (w : ℂ) :
      (reciprocityData.conductivityFamily contact volume ω η T w).hallComponent 0 1 =
        (σ w).hallComponent 0 1 := by
    simp only [ConductivityTensor.hallComponent, σ, finiteTimeVectorPotentialConductivityTensor,
      reciprocityData.conductivityFamily_component_eq_finiteTimeAdiabaticResponse
        contact volume ω η T hT.le w]
  rw [← h z, ← h (star z)]
  exact ⟨hne, hallComponent_reverse volume ω η T z⟩

end
end QuantumTheory.Models.MagneticTriangle
