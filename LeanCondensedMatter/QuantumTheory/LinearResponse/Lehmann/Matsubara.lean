import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.FrequencyDomain
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

set_option linter.style.header false

/-!
# Finite Gibbs Matsubara response

In energy units for imaginary time, the positive Matsubara energy is
`ν = 2π n / β`. The connected Euclidean correlation with positive sign
has Fourier coefficient equal to the finite complex-energy Lehmann response at `z = iν`.
At positive `hbar` this is the fixed-rate response at `omega = 0, eta = ν / hbar`.
This matches the response convention
`+i / hbar` used in the transition weights. No zero-frequency limit or
analytic continuation of an infinite system is asserted.
-/

namespace QuantumTheory
namespace LinearResponse

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The finite spectral expression for the connected ordered Euclidean
correlation. The imaginary-time coordinate is in inverse-energy units. -/
def finiteLehmannTableConnectedEuclidean
    (table : FiniteLehmannTable ι) (τ : ℝ) : ℂ :=
  (∑ mn : ι × ι,
    (table.probability mn.1 : ℂ) *
      Complex.exp ((table.energy mn.1 - table.energy mn.2 : ℝ) * (τ : ℂ)) *
      table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1) -
    (∑ m, (table.probability m : ℂ) * table.matrixA m m) *
      (∑ n, (table.probability n : ℂ) * table.matrixB n n)

/-- The positive bosonic Matsubara phase returns to one at inverse temperature `β`. -/
theorem exp_bosonicMatsubaraEnergy_mul_beta (β : ℝ) (hβ : β ≠ 0) (n : ℕ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / β : ℝ) : ℂ) * (β : ℂ)) = 1 := by
  rw [show Complex.I * ((2 * Real.pi * (n : ℝ) / β : ℝ) : ℂ) * (β : ℂ) =
    (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast
      field_simp [hβ]]
  exact Complex.exp_nat_mul_two_pi_mul_I n

/-- Integrate an exponential spectral mode at a nonzero bosonic Matsubara energy,
specified by its periodic phase. -/
theorem integral_matsubara_mode (β ν d : ℝ) (hν : ν ≠ 0)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1) :
    (∫ τ in (0 : ℝ)..β,
      Complex.exp (((d : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ))) =
      (Complex.exp ((d : ℂ) * (β : ℂ)) - 1) /
        ((d : ℂ) + Complex.I * (ν : ℂ)) := by
  have hne : (d : ℂ) + Complex.I * (ν : ℂ) ≠ 0 := by
    intro h
    apply hν
    simpa using congrArg Complex.im h
  rw [integral_exp_mul_complex hne]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [add_mul, Complex.exp_add, hphase, mul_one]

/-- At every positive bosonic Matsubara energy the Fourier coefficient of
the connected finite Gibbs spectral correlation agrees with the canonical
complex-energy Lehmann response on the positive imaginary axis. In particular, the constant disconnected term
and all degenerate-energy transitions vanish at these frequencies. -/
theorem integral_finiteLehmannTableConnectedEuclidean_eq_complexEnergyResponse
    (table : FiniteLehmannTable ι) (β : ℝ)
    (hβ : 0 < β) (n : ℕ) (hn : 0 < n)
    (hp : ∀ m, table.probability m = eigenbasisGibbsProbability table.energy β m) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β,
      Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
        finiteLehmannTableConnectedEuclidean table τ) =
      finiteLehmannTableComplexEnergyResponse table (Complex.I * (ν : ℂ)) := by
  classical
  dsimp only
  let ν := 2 * Real.pi * (n : ℝ) / β
  have hν : 0 < ν := div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (by exact_mod_cast hn)) hβ
  have hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1 :=
    exp_bosonicMatsubaraEnergy_mul_beta β hβ.ne' n
  let d (mn : ι × ι) := table.energy mn.1 - table.energy mn.2
  let w (mn : ι × ι) := (table.probability mn.1 : ℂ) *
    table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1
  let c := (∑ m, (table.probability m : ℂ) * table.matrixA m m) *
    (∑ m, (table.probability m : ℂ) * table.matrixB m m)
  let f (mn : ι × ι) (τ : ℝ) :=
    w mn * Complex.exp (((d mn : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ))
  have hf : ∀ mn, Continuous (f mn) := by intro mn; unfold f; fun_prop
  have hconst : Continuous (fun τ : ℝ =>
      c * Complex.exp ((0 + Complex.I * (ν : ℂ)) * (τ : ℂ))) := by fun_prop
  have hfun (τ : ℝ) :
      Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
        finiteLehmannTableConnectedEuclidean table τ =
      (∑ mn, f mn τ) -
        c * Complex.exp ((0 + Complex.I * (ν : ℂ)) * (τ : ℂ)) := by
    unfold finiteLehmannTableConnectedEuclidean
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun mn _ => by
        unfold f w d
        push_cast
        rw [add_mul, Complex.exp_add]
        ring
    · simp [c, mul_comm]
  change (∫ τ in (0 : ℝ)..β,
    Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      finiteLehmannTableConnectedEuclidean table τ) = _
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub
    ((continuous_finsetSum _ fun mn _ => hf mn).intervalIntegrable _ _)
    (hconst.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun mn _ => (hf mn).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hz := integral_matsubara_mode β ν 0 hν.ne' hphase
  push_cast at hz
  simp only [zero_mul, Complex.exp_zero, sub_self, zero_div] at hz
  rw [hz, mul_zero, sub_zero, finiteLehmannTableComplexEnergyResponse]
  apply Finset.sum_congr rfl
  intro mn _
  unfold f
  rw [intervalIntegral.integral_const_mul, integral_matsubara_mode β ν (d mn) hν.ne' hphase]
  have hbalance : (table.probability mn.1 : ℂ) *
      Complex.exp ((d mn : ℂ) * (β : ℂ)) = (table.probability mn.2 : ℂ) := by
    rw [hp mn.1, hp mn.2]
    have h := (eigenbasisGibbsProbability_eq_exp_gap_mul table.energy β mn.1 mn.2).symm
    simpa only [d, Complex.ofReal_mul, Complex.ofReal_exp, mul_comm] using
      congrArg (fun x : ℝ => (x : ℂ)) h
  change _ = ((table.probability mn.2 - table.probability mn.1 : ℝ) : ℂ) *
    table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1 /
      ((d mn : ℂ) + Complex.I * (ν : ℂ))
  unfold w
  rw [show (table.probability mn.1 : ℂ) *
      table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1 *
      ((Complex.exp ((d mn : ℂ) * (β : ℂ)) - 1) /
        ((d mn : ℂ) + Complex.I * (ν : ℂ))) =
      (((table.probability mn.1 : ℂ) *
        Complex.exp ((d mn : ℂ) * (β : ℂ)) -
          (table.probability mn.1 : ℂ)) *
        table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1) /
        ((d mn : ℂ) + Complex.I * (ν : ℂ)) by ring, hbalance]
  simp only [Complex.ofReal_sub]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Imaginary-time evolution in inverse-energy units for a bounded Hamiltonian.
The two exponential factors are the existing functional-calculus heat operators,
evaluated at opposite inverse temperatures. -/
def imaginaryTimeEvolution (hamiltonian : Observable H) (τ : ℝ)
    (A : H →L[ℂ] H) : H →L[ℂ] H :=
  gibbsOp hamiltonian (-τ) * A * gibbsOp hamiltonian τ

/-- The imaginary-time matrix-element law only requires the two energy
eigenvector equations. -/
theorem inner_imaginaryTimeEvolution_of_eigenvectors
    (hamiltonian : Observable H) (initial final : H)
    (energyInitial energyFinal : ℝ)
    (hinitial : hamiltonian.1 initial = (energyInitial : ℂ) • initial)
    (hfinal : hamiltonian.1 final = (energyFinal : ℂ) • final)
    (A : H →L[ℂ] H) (τ : ℝ) :
    inner ℂ final (imaginaryTimeEvolution hamiltonian τ A initial) =
      Complex.exp ((energyFinal - energyInitial : ℝ) * (τ : ℂ)) *
        inner ℂ final (A initial) := by
  unfold imaginaryTimeEvolution
  simp only [mul_apply_eq_comp]
  rw [gibbsOp_apply_eigenvector hamiltonian τ hinitial, map_smul, map_smul,
    inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
    (gibbsOp_isPositive hamiltonian (-τ)).isSelfAdjoint.adjoint_eq,
    gibbsOp_apply_eigenvector hamiltonian (-τ) hfinal, inner_smul_left]
  simp only [starRingEnd_apply]
  rw [show star (Real.exp (-(-τ) * energyFinal) : ℂ) =
      (Real.exp (-(-τ) * energyFinal) : ℂ) from Complex.conj_ofReal _]
  have hphase :
      (Real.exp (-τ * energyInitial) : ℂ) *
        (Real.exp (-(-τ) * energyFinal) : ℂ) =
      Complex.exp ((energyFinal - energyInitial : ℝ) * (τ : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, hphase]

/-- The connected expectation of the actual imaginary-time operator product
equals the finite Euclidean Lehmann table, for any diagonal normalized state.
The diagonal one-point expectation is unchanged by imaginary-time evolution. -/
theorem connectedCorrelation_imaginaryTime_eq_finiteLehmannTable
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    connectedCorrelation (fun X => eigenbasisNormalizedFunctional system data X)
      (imaginaryTimeEvolution system.hamiltonian τ A) B =
      finiteLehmannTableConnectedEuclidean (finiteLehmannTableOfEigenbasis system data A B) τ := by
  have hmean :
      eigenbasisNormalizedFunctional system data (imaginaryTimeEvolution system.hamiltonian τ A) =
        eigenbasisNormalizedFunctional system data A := by
    simp only [eigenbasisNormalizedFunctional_apply]
    apply tsum_congr
    intro i
    rw [inner_imaginaryTimeEvolution_of_eigenvectors _ _ _ _ _
      (data.hamiltonian_apply_basis i) (data.hamiltonian_apply_basis i)]
    simp
  change eigenbasisNormalizedFunctional system data
      (imaginaryTimeEvolution system.hamiltonian τ A * B) -
    eigenbasisNormalizedFunctional system data (imaginaryTimeEvolution system.hamiltonian τ A) *
      eigenbasisNormalizedFunctional system data B = _
  rw [eigenbasisExpectation_mul_eq_tsum, hmean]
  simp only [eigenbasisNormalizedFunctional_apply, tsum_fintype,
    finiteLehmannTableConnectedEuclidean, finiteLehmannTableOfEigenbasis]
  congr 1
  apply Finset.sum_congr rfl
  intro mn _
  unfold eigenbasisForwardWeight
  rw [inner_imaginaryTimeEvolution_of_eigenvectors _ _ _ _ _
    (data.hamiltonian_apply_basis mn.2) (data.hamiltonian_apply_basis mn.1)]
  ring

omit [Fintype ι] in
/-- The positive Matsubara coefficient of the connected operator Gibbs
correlation equals the physical fixed-rate retarded response. The inverse
temperature enters only through the state and the positive Matsubara energy.
Neither a thermodynamic limit nor a zero-frequency limit is taken. -/
theorem integral_gibbs_connectedCorrelation_imaginaryTime_eq_susceptibility
    [Finite ι] [Nonempty ι] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H)
    (β : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 0 < n)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation
        (fun X => (eigenbasisGibbsDensityOperator data.basis data.energy β
          (eigenbasisGibbsSummable_of_finite data.energy β)).expectation X)
        (imaginaryTimeEvolution system.hamiltonian τ A) B) =
      adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data) A B 0 (ν / system.hbar) := by
  letI := Fintype.ofFinite ι
  have hρ : eigenbasisDensityOperator system data =
      eigenbasisGibbsDensityOperator data.basis data.energy β
        (eigenbasisGibbsSummable_of_finite data.energy β) := by
    apply DensityOperator.ext
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr data.basis.dense_span)
    rintro _ ⟨i, rfl⟩
    rw [eigenbasisDensityOperator_apply_basis, eigenbasisGibbsDensityOperator_apply_basis, hp]
  dsimp only
  rw [← hρ]
  change (∫ τ in (0 : ℝ)..β,
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / β : ℝ) : ℂ) * (τ : ℂ)) *
        connectedCorrelation (fun X => eigenbasisNormalizedFunctional system data X)
          (imaginaryTimeEvolution system.hamiltonian τ A) B) = _
  simp_rw [connectedCorrelation_imaginaryTime_eq_finiteLehmannTable system data A B]
  rw [integral_finiteLehmannTableConnectedEuclidean_eq_complexEnergyResponse
    (finiteLehmannTableOfEigenbasis system data A B) β hβ n hn hp]
  let ν := 2 * Real.pi * (n : ℝ) / β
  have hscale : (system.hbar : ℂ) * ((ν / system.hbar : ℝ) : ℂ) = (ν : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ system.hbar_pos.ne']
  have hresponse := finiteLehmannTableResponse_eq_complexEnergyResponse
    system.hbar 0 (ν / system.hbar) (finiteLehmannTableOfEigenbasis system data A B)
    system.hbar_pos.ne'
  rw [Complex.ofReal_zero, mul_zero, zero_add, hscale] at hresponse
  change finiteLehmannTableComplexEnergyResponse
    (finiteLehmannTableOfEigenbasis system data A B) (Complex.I * (ν : ℂ)) = _
  rw [← hresponse, finiteLehmannTableResponse_ofEigenbasis]
  symm
  apply adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
  exact div_pos (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (by exact_mod_cast hn)) hβ) system.hbar_pos

end
end LinearResponse
end QuantumTheory
