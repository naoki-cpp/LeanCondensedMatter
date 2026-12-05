import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Limits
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
has Fourier coefficient equal to the canonical Lehmann response at
`omega = 0, eta = ν / hbar`. This matches the response convention
`+i / hbar` used in the transition weights. The zero Matsubara coefficient additionally contains the connected contribution
of all equal-energy transitions. Both local iterated limits of the finite
retarded table are controlled separately. No infinite-system continuation
or thermodynamic limit is asserted.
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

private theorem integral_matsubara_mode (β ν d : ℝ) (hν : ν ≠ 0)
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
fixed-rate Lehmann response. In particular, the constant disconnected term
and all degenerate-energy transitions vanish at these frequencies. -/
theorem integral_finiteLehmannTableConnectedEuclidean_eq_response
    (table : FiniteLehmannTable ι) (β hbar : ℝ)
    (hβ : 0 < β) (hhbar : 0 < hbar) (n : ℕ) (hn : 0 < n)
    (hp : ∀ m, table.probability m = eigenbasisGibbsProbability table.energy β m) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β,
      Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
        finiteLehmannTableConnectedEuclidean table τ) =
      finiteLehmannTableResponse hbar 0 (ν / hbar) table := by
  classical
  dsimp only
  let ν := 2 * Real.pi * (n : ℝ) / β
  have hν : 0 < ν := div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (by exact_mod_cast hn)) hβ
  have hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1 := by
    rw [show Complex.I * (ν : ℂ) * (β : ℂ) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp [ν]
        push_cast
        field_simp [ne_of_gt hβ]]
    exact Complex.exp_nat_mul_two_pi_mul_I n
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
  rw [hz, mul_zero, sub_zero, finiteLehmannTableResponse]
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
  have hscale : (hbar : ℂ) * ((ν / hbar : ℝ) : ℂ) = (ν : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hhbar.ne']
  rw [finiteLehmannTableTransitionData, orderedLehmannTransitionData_frequencyTerm_eq_energy
    _ _ _ _ _ _ _ _ _ hhbar.ne']
  change _ = ((table.probability mn.2 - table.probability mn.1 : ℝ) : ℂ) *
    table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1 /
      ((d mn : ℂ) + (hbar : ℂ) * (0 : ℂ) +
        Complex.I * ((hbar : ℂ) * ((ν / hbar : ℝ) : ℂ)))
  rw [mul_zero, add_zero, hscale]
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

/-- At zero Matsubara energy the connected Euclidean integral contains the static
Lehmann response plus the covariance of the equal-energy parts of the observables.
In particular, off-diagonal transitions inside degenerate eigenspaces must not be
discarded along with the ordinary disconnected mean. -/
theorem integral_finiteLehmannTableConnectedEuclidean_eq_static_add_degenerate
    (table : FiniteLehmannTable ι) (β hbar : ℝ) (hhbar : hbar ≠ 0)
    (hp : ∀ m, table.probability m = eigenbasisGibbsProbability table.energy β m) :
    (∫ τ in (0 : ℝ)..β, finiteLehmannTableConnectedEuclidean table τ) =
      finiteLehmannTableResponse hbar 0 0 table +
        (β : ℂ) * ((∑ mn : ι × ι,
          if table.energy mn.1 = table.energy mn.2 then
            (table.probability mn.1 : ℂ) * table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1
          else 0) -
          (∑ m, (table.probability m : ℂ) * table.matrixA m m) *
            (∑ m, (table.probability m : ℂ) * table.matrixB m m)) := by
  classical
  let d (mn : ι × ι) := table.energy mn.1 - table.energy mn.2
  let w (mn : ι × ι) := (table.probability mn.1 : ℂ) *
    table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1
  let c := (∑ m, (table.probability m : ℂ) * table.matrixA m m) *
    (∑ m, (table.probability m : ℂ) * table.matrixB m m)
  let f (mn : ι × ι) (τ : ℝ) := w mn * Complex.exp ((d mn : ℂ) * (τ : ℂ))
  have hf : ∀ mn, Continuous (f mn) := by intro mn; unfold f; fun_prop
  have hfun (τ : ℝ) : finiteLehmannTableConnectedEuclidean table τ =
      (∑ mn, f mn τ) - c := by
    unfold finiteLehmannTableConnectedEuclidean
    congr 1
    apply Finset.sum_congr rfl
    intro mn _
    unfold f w d
    ring
  have hbalance (mn : ι × ι) : (table.probability mn.1 : ℂ) *
      Complex.exp ((d mn : ℂ) * (β : ℂ)) = (table.probability mn.2 : ℂ) := by
    rw [hp mn.1, hp mn.2]
    have h := (eigenbasisGibbsProbability_eq_exp_gap_mul table.energy β mn.1 mn.2).symm
    simpa only [d, Complex.ofReal_mul, Complex.ofReal_exp, mul_comm] using
      congrArg (fun x : ℝ => (x : ℂ)) h
  have hterm (mn : ι × ι) :
      (∫ τ in (0 : ℝ)..β, f mn τ) =
        (finiteLehmannTableTransitionData hbar table mn).frequencyTerm 0 0 +
          (β : ℂ) * (if table.energy mn.1 = table.energy mn.2 then w mn else 0) := by
    rw [finiteLehmannTableTransitionData, orderedLehmannTransitionData_frequencyTerm_eq_energy
      _ _ _ _ _ _ _ _ _ hhbar]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    by_cases he : table.energy mn.1 = table.energy mn.2
    · have hprob : table.probability mn.1 = table.probability mn.2 := by
        have h := hbalance mn
        simp only [d, he, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          mul_one] at h
        exact_mod_cast h
      simp [f, d, he, hprob, intervalIntegral.integral_const, Algebra.smul_def]
    · have hd : (d mn : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr he)
      rw [if_neg he, mul_zero, add_zero]
      unfold f
      rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hd]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      change w mn * ((Complex.exp ((d mn : ℂ) * (β : ℂ)) - 1) / (d mn : ℂ)) =
        ((table.probability mn.2 - table.probability mn.1 : ℝ) : ℂ) *
          table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1 / (d mn : ℂ)
      unfold w
      rw [show (table.probability mn.1 : ℂ) * table.matrixA mn.1 mn.2 *
          table.matrixB mn.2 mn.1 *
          ((Complex.exp ((d mn : ℂ) * (β : ℂ)) - 1) / (d mn : ℂ)) =
        (((table.probability mn.1 : ℂ) * Complex.exp ((d mn : ℂ) * (β : ℂ)) -
          (table.probability mn.1 : ℂ)) * table.matrixA mn.1 mn.2 *
          table.matrixB mn.2 mn.1) / (d mn : ℂ) by ring, hbalance mn]
      simp only [Complex.ofReal_sub]
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub
    ((continuous_finsetSum _ fun mn _ => hf mn).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun mn _ => (hf mn).intervalIntegrable _ _)]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← finiteLehmannTableResponse,
    intervalIntegral.integral_const]
  change finiteLehmannTableResponse hbar 0 0 table +
    (β : ℂ) * (∑ mn : ι × ι, if table.energy mn.1 = table.energy mn.2 then w mn else 0) -
      (β - 0 : ℝ) • c = _
  rw [sub_zero]
  change _ - (β : ℂ) * c = _
  change _ = finiteLehmannTableResponse hbar 0 0 table +
    (β : ℂ) * ((∑ mn : ι × ι, if table.energy mn.1 = table.energy mn.2 then w mn else 0) - c)
  ring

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
    connectedCorrelation (fun X => eigenbasisNormalizedExpectation system data X)
      (imaginaryTimeEvolution system.hamiltonian τ A) B =
      finiteLehmannTableConnectedEuclidean (finiteLehmannTableOfEigenbasis system data A B) τ := by
  have hmean :
      eigenbasisNormalizedExpectation system data (imaginaryTimeEvolution system.hamiltonian τ A) =
        eigenbasisNormalizedExpectation system data A := by
    simp only [eigenbasisNormalizedExpectation_apply]
    apply tsum_congr
    intro i
    rw [inner_imaginaryTimeEvolution_of_eigenvectors _ _ _ _ _
      (data.hamiltonian_apply_basis i) (data.hamiltonian_apply_basis i)]
    simp
  change eigenbasisNormalizedExpectation system data
      (imaginaryTimeEvolution system.hamiltonian τ A * B) -
    eigenbasisNormalizedExpectation system data (imaginaryTimeEvolution system.hamiltonian τ A) *
      eigenbasisNormalizedExpectation system data B = _
  rw [eigenbasisExpectation_mul_eq_tsum, hmean]
  simp only [eigenbasisNormalizedExpectation_apply, tsum_fintype,
    finiteLehmannTableConnectedEuclidean, finiteLehmannTableOfEigenbasis]
  congr 1
  apply Finset.sum_congr rfl
  intro mn _
  unfold eigenbasisForwardWeight
  rw [inner_imaginaryTimeEvolution_of_eigenvectors _ _ _ _ _
    (data.hamiltonian_apply_basis mn.2) (data.hamiltonian_apply_basis mn.1)]
  ring

/-- The actual connected imaginary-time correlation of a finite diagonal Gibbs state
determines the long-time static retarded limit only after subtracting the equal-energy
covariance. Both local static/switching limit orders agree after the long-time limit.
This statement uses the canonical operator susceptibility rather than a new response model. -/
theorem finiteTime_gibbsSusceptibility_has_both_local_three_stage_limits_eq_correctedEuclidean
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    (A B : H →L[ℂ] H) (β : ℝ)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let C := (∫ τ in (0 : ℝ)..β,
        connectedCorrelation (fun X => eigenbasisNormalizedExpectation system data X)
          (imaginaryTimeEvolution system.hamiltonian τ A) B) -
      (β : ℂ) * ((∑ mn : ι × ι,
        if data.energy mn.1 = data.energy mn.2 then
          eigenbasisForwardWeight system data A B mn else 0) -
        eigenbasisNormalizedExpectation system data A *
          eigenbasisNormalizedExpectation system data B)
    HasLongTimeThenLocalStaticThenAdiabaticLimit
      (fun T omega eta =>
        finiteTimeAdiabaticFrequencyDomainSusceptibility (freePropagatorGroup system) system.hbar
          (eigenbasisNormalizedExpectation system data) A B omega eta T) C ∧
    HasLongTimeThenLocalAdiabaticThenStaticLimit
      (fun T omega eta =>
        finiteTimeAdiabaticFrequencyDomainSusceptibility (freePropagatorGroup system) system.hbar
          (eigenbasisNormalizedExpectation system data) A B omega eta T) C := by
  classical
  dsimp only
  have hregular : EigenbasisStaticNonresonant system data A B := by
    intro mn
    by_cases he : data.energy mn.1 = data.energy mn.2
    · left
      have hprob : data.probability mn.1 = data.probability mn.2 := by
        rw [hp mn.1, hp mn.2, eigenbasisGibbsProbability_eq_exp_gap_mul data.energy β mn.1 mn.2]
        simp [he]
      simp [eigenbasisTransitionData, hprob]
    · right
      exact sub_ne_zero.mpr he
  have heq :
      (∫ τ in (0 : ℝ)..β,
        connectedCorrelation (fun X => eigenbasisNormalizedExpectation system data X)
          (imaginaryTimeEvolution system.hamiltonian τ A) B) -
        (β : ℂ) * ((∑ mn : ι × ι,
          if data.energy mn.1 = data.energy mn.2 then
            eigenbasisForwardWeight system data A B mn else 0) -
          eigenbasisNormalizedExpectation system data A *
            eigenbasisNormalizedExpectation system data B) =
        ∑ mn : ι × ι, (eigenbasisTransitionData system data A B mn).frequencyTerm 0 0 := by
    simp_rw [connectedCorrelation_imaginaryTime_eq_finiteLehmannTable system data A B]
    rw [integral_finiteLehmannTableConnectedEuclidean_eq_static_add_degenerate
      (finiteLehmannTableOfEigenbasis system data A B) β system.hbar system.hbar_pos.ne' hp]
    simp only [finiteLehmannTableResponse, finiteLehmannTableTransitionData_ofEigenbasis,
      finiteLehmannTableOfEigenbasis, eigenbasisForwardWeight, eigenbasisNormalizedExpectation_apply,
      tsum_fintype, add_sub_cancel_right]
  rw [heq]
  exact finiteTime_eigenbasisPhysicalSusceptibility_has_both_local_three_stage_limits
    system data A B hregular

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
        (eigenbasisNormalizedExpectation system data) A B 0 (ν / system.hbar) := by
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
        connectedCorrelation (fun X => eigenbasisNormalizedExpectation system data X)
          (imaginaryTimeEvolution system.hamiltonian τ A) B) = _
  simp_rw [connectedCorrelation_imaginaryTime_eq_finiteLehmannTable system data A B]
  rw [integral_finiteLehmannTableConnectedEuclidean_eq_response
    (finiteLehmannTableOfEigenbasis system data A B) β system.hbar hβ system.hbar_pos n hn hp,
    finiteLehmannTableResponse_ofEigenbasis]
  symm
  apply adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_lehmannSeries
  exact div_pos (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (by exact_mod_cast hn)) hβ) system.hbar_pos

end
end LinearResponse
end QuantumTheory
