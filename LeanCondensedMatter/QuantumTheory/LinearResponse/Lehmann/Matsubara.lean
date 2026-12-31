import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Gibbs
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.FrequencyDomain
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

set_option linter.style.header false

/-!
# Finite Gibbs Matsubara response

For every bosonic Matsubara energy `ν = 2π n / β`, `n : ℤ`, the connected Euclidean Fourier
coefficient equals the finite complex-energy Lehmann response at `z = iν`
plus a static term `β C` only when `ν = 0`. For positive `ν` and `hbar`
this is the fixed-rate response at `omega = 0, eta = ν / hbar`.
This matches the response convention
`+i / hbar` used in the transition weights. The static covariance is excluded from the retarded response
(Watzenböck et al., arXiv:2112.02903, Eq. (27)); no boundary limit is taken.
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

/-- The bosonic phase is periodic for all integer indices (Allen, arXiv:cond-mat/0407777,
after Eq. (6)). This alone does not give a convergent retarded integral. -/
theorem exp_bosonicMatsubaraEnergy_mul_beta (β : ℝ) (hβ : β ≠ 0) (n : ℤ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / β : ℝ) : ℂ) * (β : ℂ)) = 1 := by
  rw [show Complex.I * ((2 * Real.pi * (n : ℝ) / β : ℝ) : ℂ) * (β : ℂ) =
    (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast
      field_simp [hβ]]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- Connected spectral weight of the entire equal-energy block, including
off-diagonal matrix elements within degenerate eigenspaces. See Watzenböck et al.,
arXiv:2112.02903, Eq. (31) and the subtraction immediately following it. -/
def FiniteLehmannTable.zeroModeCovariance (table : FiniteLehmannTable ι) : ℂ :=
  (∑ mn : ι × ι, if table.energy mn.1 = table.energy mn.2 then
    (table.probability mn.1 : ℂ) * table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1
    else 0) -
    (∑ m, (table.probability m : ℂ) * table.matrixA m m) *
      (∑ n, (table.probability n : ℂ) * table.matrixB n n)

/-- An observable vanishing on every equal-energy block removes the static
covariance, on either side of the connected correlation. -/
theorem FiniteLehmannTable.zeroModeCovariance_eq_zero_of_vanishes_on_blocks
    (T : FiniteLehmannTable ι)
    (h : (∀ i j, T.energy i = T.energy j → T.matrixA i j = 0) ∨
         (∀ i j, T.energy i = T.energy j → T.matrixB i j = 0)) :
    T.zeroModeCovariance = 0 := by
  rw [zeroModeCovariance, sub_eq_zero]
  trans 0
  · apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ _
    split
    next he =>
      rcases h with h | h
      · rw [h i j he, mul_zero, zero_mul]
      · rw [h j i he.symm, mul_zero]
    next => rfl
  · rcases h with h | h
    · simp [show ∀ i, T.matrixA i i = 0 from fun i => h i i rfl]
    · simp [show ∀ i, T.matrixB i i = 0 from fun i => h i i rfl]

private theorem intervalIntegrable_finiteLehmannTableConnectedEuclidean
    (table : FiniteLehmannTable ι) (β ν : ℝ) :
    IntervalIntegrable (fun τ : ℝ =>
      Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) * finiteLehmannTableConnectedEuclidean table τ)
      MeasureTheory.volume 0 β := by
  apply Continuous.intervalIntegrable
  unfold finiteLehmannTableConnectedEuclidean
  fun_prop

/-- Finite connected Matsubara decomposition for every periodic bosonic mode.
Only transitions with nonzero vertex product need detailed balance.
The scalar Lehmann response alone omits the static covariance at zero frequency.
This is a finite sum, not a real-frequency boundary limit. See Watzenböck et al.,
arXiv:2112.02903, Eqs. (25), (30)–(31). -/
theorem integral_finiteLehmannTableConnectedEuclidean_eq_response_add_zeroMode
    (table : FiniteLehmannTable ι) (β ν : ℝ)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1)
    (hp : ∀ m n, table.matrixA m n * table.matrixB n m ≠ 0 →
      table.probability n = Real.exp ((table.energy m - table.energy n) * β) *
        table.probability m) :
    (∫ τ in (0 : ℝ)..β,
      Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
        finiteLehmannTableConnectedEuclidean table τ) =
      finiteLehmannTableComplexEnergyResponse table (Complex.I * (ν : ℂ)) +
        (if ν = 0 then (β : ℂ) else 0) * table.zeroModeCovariance := by
  classical
  let d (mn : ι × ι) := table.energy mn.1 - table.energy mn.2
  let w (mn : ι × ι) := (table.probability mn.1 : ℂ) *
    table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1
  let c := (∑ m, (table.probability m : ℂ) * table.matrixA m m) *
    (∑ m, (table.probability m : ℂ) * table.matrixB m m)
  let f (mn : ι × ι) (τ : ℝ) :=
    w mn * Complex.exp (((d mn : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ))
  have hf (mn) : Continuous (f mn) := by unfold f; fun_prop
  have hc : Continuous (fun τ : ℝ => Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ))) := by fun_prop
  have hsum (τ : ℝ) :
      Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
        finiteLehmannTableConnectedEuclidean table τ =
      (∑ mn, f mn τ) - Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) * c := by
    rw [finiteLehmannTableConnectedEuclidean, mul_sub, Finset.mul_sum]
    refine congrArg (· - _ * c) (Finset.sum_congr rfl ?_)
    intro mn _
    unfold f w d
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have hi := intervalIntegrable_finiteLehmannTableConnectedEuclidean table β ν
  have hsplit := ((continuous_finsetSum Finset.univ fun mn _ => hf mn).sub (hc.mul_const c)).intervalIntegrable 0 β
    (μ := MeasureTheory.volume)
  have hphaseInt := hc.intervalIntegrable 0 β (μ := MeasureTheory.volume)
  have hconstant := hphaseInt.mul_const c
  have hfinite := (continuous_finsetSum Finset.univ fun mn _ => hf mn).intervalIntegrable
    0 β (μ := MeasureTheory.volume)
  simp_rw [hsum]
  rw [intervalIntegral.integral_sub hfinite hconstant,
    intervalIntegral.integral_finsetSum (fun mn _ => (hf mn).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const]
  have hz := integral_const_mul_periodic_complex_exp_mode β ν 0 1 0 hphase (by simp)
  simp only [Complex.ofReal_zero, zero_add, one_mul, Complex.simplePoleFinitePart_zero, ite_true, mul_one] at hz
  rw [hz, finiteLehmannTableComplexEnergyResponse,
    FiniteLehmannTable.zeroModeCovariance, mul_sub, ← add_sub_assoc,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro mn _
  have hw : w mn * (Complex.exp ((d mn : ℂ) * (β : ℂ)) - 1) =
      table.transitionNumerator mn.1 mn.2 := by
    unfold FiniteLehmannTable.transitionNumerator
    by_cases hzero : table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1 = 0
    · simp [w, mul_assoc, hzero]
    rw [hp mn.1 mn.2 hzero]
    simp only [w, d, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp]
    ring
  dsimp only [f]
  rw [integral_const_mul_periodic_complex_exp_mode β ν _ _ _ hphase hw]
  simp [d, sub_eq_zero, w]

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
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-- The connected expectation of the actual imaginary-time operator product
equals the finite Euclidean Lehmann table, for any diagonal normalized state.
The diagonal one-point expectation is unchanged by imaginary-time evolution. -/
theorem connectedCorrelation_imaginaryTime_eq_finiteLehmannTable
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (τ : ℝ) :
    connectedCorrelation (fun X => (eigenbasisDensityOperator system data).expectation X)
      (imaginaryTimeEvolution system.hamiltonian τ A) B =
      finiteLehmannTableConnectedEuclidean (finiteLehmannTableOfEigenbasis system data A B) τ := by
  have hmean :
      (eigenbasisDensityOperator system data).expectation (imaginaryTimeEvolution system.hamiltonian τ A) =
        (eigenbasisDensityOperator system data).expectation A := by
    simp only [eigenbasisDensityOperator_expectation_apply]
    apply tsum_congr
    intro i
    rw [inner_imaginaryTimeEvolution_of_eigenvectors _ _ _ _ _
      (data.hamiltonian_apply_basis i) (data.hamiltonian_apply_basis i)]
    simp
  change (eigenbasisDensityOperator system data).expectation
      (imaginaryTimeEvolution system.hamiltonian τ A * B) -
    (eigenbasisDensityOperator system data).expectation (imaginaryTimeEvolution system.hamiltonian τ A) *
      (eigenbasisDensityOperator system data).expectation B = _
  rw [eigenbasisExpectation_mul_eq_tsum, hmean]
  simp only [eigenbasisDensityOperator_expectation_apply, tsum_fintype,
    finiteLehmannTableConnectedEuclidean, finiteLehmannTableOfEigenbasis]
  congr 1
  apply Finset.sum_congr rfl
  intro mn _
  unfold eigenbasisForwardWeight
  rw [inner_imaginaryTimeEvolution_of_eigenvectors _ _ _ _ _
    (data.hamiltonian_apply_basis mn.2) (data.hamiltonian_apply_basis mn.1)]
  ring

omit [Fintype ι] in
private theorem intervalIntegrable_gibbs_connectedCorrelation_imaginaryTime
    [Finite ι] [Nonempty ι] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H) (β ν : ℝ)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    IntervalIntegrable (fun τ : ℝ => Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation
        (fun X => (eigenbasisGibbsDensityOperator data.basis data.energy β
          (eigenbasisGibbsSummable_of_finite data.energy β)).expectation X)
        (imaginaryTimeEvolution system.hamiltonian τ A) B)
      MeasureTheory.volume 0 β := by
  let _ := Fintype.ofFinite ι
  rw [← eigenbasisDensityOperator_eq_eigenbasisGibbsDensityOperator system data β hp]
  simp_rw [connectedCorrelation_imaginaryTime_eq_finiteLehmannTable system data A B]
  exact intervalIntegrable_finiteLehmannTableConnectedEuclidean _ _ _

/-- In the Gibbs state the connected operator correlation splits into the regular
Lehmann response and a static covariance on the full integer grid. At zero index
the covariance includes all equal-energy pairs, not just identical basis vectors
(Watzenböck et al., arXiv:2112.02903, Eqs. (30)–(31)). -/
theorem integral_gibbs_connectedCorrelation_imaginaryTime_eq_response_add_zeroMode
    [Nonempty ι] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H)
    (β : ℝ) (hβ : β ≠ 0) (n : ℤ)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation
        (fun X => (eigenbasisGibbsDensityOperator data.basis data.energy β
          (eigenbasisGibbsSummable_of_finite data.energy β)).expectation X)
        (imaginaryTimeEvolution system.hamiltonian τ A) B) =
      finiteLehmannTableComplexEnergyResponse (finiteLehmannTableOfEigenbasis system data A B)
          (Complex.I * (ν : ℂ)) +
        (if n = 0 then (β : ℂ) else 0) *
          (finiteLehmannTableOfEigenbasis system data A B).zeroModeCovariance := by
  intro ν
  have hi := intervalIntegrable_gibbs_connectedCorrelation_imaginaryTime system data A B β ν hp
  have hdiag : IntervalIntegrable (fun τ => Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation (fun X => (eigenbasisDensityOperator system data).expectation X)
        (imaginaryTimeEvolution system.hamiltonian τ A) B) MeasureTheory.volume 0 β := by
    rwa [eigenbasisDensityOperator_eq_eigenbasisGibbsDensityOperator system data β hp]
  have htable := intervalIntegrable_finiteLehmannTableConnectedEuclidean
    (finiteLehmannTableOfEigenbasis system data A B) β ν
  rw [← eigenbasisDensityOperator_eq_eigenbasisGibbsDensityOperator system data β hp]
  simp_rw [connectedCorrelation_imaginaryTime_eq_finiteLehmannTable system data A B]
  rw [integral_finiteLehmannTableConnectedEuclidean_eq_response_add_zeroMode
    (finiteLehmannTableOfEigenbasis system data A B) β ν
    (exp_bosonicMatsubaraEnergy_mul_beta β hβ n) (fun i j _ => by
      change data.probability j = Real.exp ((data.energy i - data.energy j) * β) * data.probability i
      rw [hp, hp, eigenbasisGibbsProbability_eq_exp_gap_mul data.energy β i j])]
  have hn : ν = 0 ↔ n = 0 := by simp [ν, div_eq_zero_iff, Real.pi_ne_zero, hβ]
  simp only [hn]

omit [Fintype ι] in
/-- The positive Matsubara coefficient of the connected operator Gibbs
correlation equals the physical fixed-rate retarded response. The inverse
temperature enters only through the state and the positive Matsubara energy.
Neither a thermodynamic limit nor a zero-frequency limit is taken. -/
theorem integral_gibbs_connectedCorrelation_imaginaryTime_eq_susceptibility
    [Finite ι] [Nonempty ι] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (A B : H →L[ℂ] H)
    (β : ℝ) (hβ : 0 < β) (n : ℤ) (hn : 0 < n)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation
        (fun X => (eigenbasisGibbsDensityOperator data.basis data.energy β
          (eigenbasisGibbsSummable_of_finite data.energy β)).expectation X)
        (imaginaryTimeEvolution system.hamiltonian τ A) B) =
      adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system) system.hbar
        ((eigenbasisDensityOperator system data).expectation) A B 0 (ν / system.hbar)
        (adiabaticIntegrable_of_bounded_pos system _ _ _ 0 (ν / system.hbar)
          (div_pos (by unfold ν; positivity) system.hbar_pos)).integrable := by
  let _ := Fintype.ofFinite ι
  intro ν
  have hν : 0 < ν := by unfold ν; positivity
  have hi := intervalIntegrable_gibbs_connectedCorrelation_imaginaryTime system data A B β ν hp
  rw [integral_gibbs_connectedCorrelation_imaginaryTime_eq_response_add_zeroMode
    system data A B β hβ.ne' n hp, ite_eq_right hn.ne', zero_mul, add_zero]
  have hresponse := finiteLehmannTableResponse_eq_complexEnergyResponse
    system.hbar 0 (ν / system.hbar) (finiteLehmannTableOfEigenbasis system data A B)
    system.hbar_pos.ne'
  rw [Complex.ofReal_zero, mul_zero, zero_add, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ system.hbar_pos.ne'] at hresponse
  change finiteLehmannTableComplexEnergyResponse
    (finiteLehmannTableOfEigenbasis system data A B) (Complex.I * (ν : ℂ)) = _
  rw [← hresponse, finiteLehmannTableResponse_ofEigenbasis]
  exact (adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
    system data A B 0 _ (div_pos hν system.hbar_pos)).symm

end
end LinearResponse
end QuantumTheory
