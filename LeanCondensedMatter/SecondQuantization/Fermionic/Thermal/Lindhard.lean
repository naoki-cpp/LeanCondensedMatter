import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.ParticleHoleBubble
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.OneBodyExpectation
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.FermiDirac
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.OneBodyDensity
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable

set_option linter.style.header false

/-!
# Finite free-fermion density response

A permutation σ represents k ↦ k + q on a periodic grid, preserving any spectator
spin label. We use the extensive polarization and energy units of
[Tafuri et al., Eqs. (10.180)–(10.183)](https://arxiv.org/pdf/2507.09229#page=315).
The potential enters with a plus sign, hence the minus sign on the connected
Euclidean correlation. At zero Matsubara energy the equilibrium response
retains the equal-energy block. No retarded boundary limit is taken.
-/

namespace SecondQuantization.Fermionic

open QuantumTheory.LinearResponse AlgebraicFock

noncomputable section

variable {M : Type*} [Fintype M] (ε : M → ℝ) (β μ : ℝ)

/-- Static polarization with the Fermi derivative on the full degenerate block. -/
def staticLindhard (σ : Equiv.Perm M) : ℝ :=
  let f := Common.thermalOccupation .fermion (fun i => ε i - μ) β
  ∑ j, if ε (σ j) = ε j then -(β * f j * (1 - f j))
    else (f (σ j) - f j) / (ε (σ j) - ε j)

theorem staticLindhard_nonpos (σ : Equiv.Perm M) (hβ : 0 ≤ β) :
    staticLindhard ε β μ σ ≤ 0 := by
  let f := Common.thermalOccupation .fermion (fun i => ε i - μ) β
  have hf (i : M) : f i = (Real.exp (β * (ε i - μ)) + 1)⁻¹ := by
    have _hd := (Common.thermalOccupation_den_ne_zero_iff .fermion β (ε i - μ)).mpr (by simp)
    exact congrArg Inv.inv (show Real.exp (β * (ε i - μ)) -
      (Common.Statistics.fermion.zetaInt : ℝ) = Real.exp (β * (ε i - μ)) + 1 by simp)
  have ha (i j : M) (h : ε i ≤ ε j) : f j ≤ f i := by
    rw [hf, hf]
    exact inv_anti₀ (by positivity)
      (add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h μ) hβ)) le_rfl)
  unfold staticLindhard
  dsimp only
  apply Finset.sum_nonpos
  intro j _
  split
  · have h₁ : f j ≤ 1 := by
      rw [hf]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Real.exp_pos _).le)
    have h₀ : 0 ≤ f j := by rw [hf]; positivity
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hβ h₀) (sub_nonneg.mpr h₁))
  next h =>
    rcases lt_or_gt_of_ne h with hl | hl
    · rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha _ _ hl.le)) (sub_nonneg.mpr hl.le)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha _ _ hl.le)) (sub_nonneg.mpr hl.le)

/-- At zero transfer the equilibrium polarization is minus the derivative
of the mean particle number with respect to chemical potential. -/
theorem hasDerivAt_sum_occupation_eq_neg_staticLindhard :
    HasDerivAt (fun x => ∑ i, Common.thermalOccupation .fermion (fun j => ε j - x) β i)
      (-staticLindhard ε β μ (Equiv.refl M)) μ := by
  simp only [staticLindhard, Equiv.refl_apply, ↓reduceIte, ← Finset.sum_neg_distrib, neg_neg]
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hasDerivAt_fermiDiracOccupation β (ε i - μ)).comp μ
    ((hasDerivAt_id' μ).const_sub (ε i))
  apply h.congr_deriv
  simp only [Common.thermalOccupation, Common.Statistics.zetaInt_fermion, Int.cast_neg,
    Int.cast_one, sub_neg_eq_add, fermiDiracDerivativeProfile]
  have hp : 0 < Real.exp (β * (ε i - μ)) + 1 := by positivity
  field_simp
  ring

section

variable [DecidableEq M]

/-- Extensive dynamic density response at complex energy. At a transition pole
the Lehmann table returns the finite part, not a retarded boundary value. -/
def dynamicLindhard (σ : Equiv.Perm M) (z : ℂ) : ℂ :=
  -finiteLehmannTableComplexEnergyResponse
    { energy := ε
      probability := Common.thermalOccupation .fermion (fun k => ε k - μ) β
      matrixA := fun i j => if i = σ j then 1 else 0
      matrixB := fun i j => if i = σ.symm j then 1 else 0 } z

/-- Only transitions selected by the density vertex must be off resonance. -/
theorem dynamicLindhard_eq_sum (σ : Equiv.Perm M) (z : ℂ)
    (hz : ∀ j, ((ε (σ j) - ε j : ℝ) : ℂ) + z ≠ 0) :
    let f := Common.thermalOccupation .fermion (fun i => ε i - μ) β
    dynamicLindhard ε β μ σ z = ∑ j, ((f (σ j) - f j : ℝ) : ℂ) /
      (((ε (σ j) - ε j : ℝ) : ℂ) + z) := by
  intro f
  rw [dynamicLindhard, finiteLehmannTableComplexEnergyResponse, Fintype.sum_prod_type,
    Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (σ j)]
  · rw [Complex.simplePoleFinitePart_eq_div _ _ (hz j)]
    simp only [FiniteLehmannTable.transitionNumerator, Equiv.symm_apply_apply, ↓reduceIte,
      mul_one, ← neg_div, ← Complex.ofReal_neg, neg_sub, f]
  · intro i _ hi
    simp [FiniteLehmannTable.transitionNumerator, hi]
  · simp

open Filter Topology Bornology in
/-- The high-energy density response recovers the finite band f-sum.
The uniform leading weight cancels by permutation of the occupied modes. -/
theorem tendsto_sq_mul_dynamicLindhard (σ : Equiv.Perm M) :
    let f := Common.thermalOccupation .fermion (fun i => ε i - μ) β
    Tendsto (fun z : ℂ => z ^ 2 * dynamicLindhard ε β μ σ z) (cobounded ℂ)
      (𝓝 ((∑ j, f j * (ε (σ j) + ε (σ.symm j) - 2 * ε j) : ℝ) : ℂ)) := by
  intro f
  let t : FiniteLehmannTable M :=
    { energy := ε
      probability := f
      matrixA := fun i j => if i = σ j then 1 else 0
      matrixB := fun i j => if i = σ.symm j then 1 else 0 }
  have hzero : (∑ mn : M × M, t.transitionNumerator mn.1 mn.2) = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    trans ∑ j, ((f j - f (σ j) : ℝ) : ℂ)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (σ j)]
      · simp [FiniteLehmannTable.transitionNumerator, t]
      · intro i _ hi
        simp [FiniteLehmannTable.transitionNumerator, t, hi]
      · simp
    · rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, Equiv.sum_comp σ f, sub_self,
        Complex.ofReal_zero]
  have h := tendsto_finiteLehmannTable_firstMoment t
  rw [hzero, t.firstMoment_densityShift σ (fun _ _ => rfl) (by intro j; simp [t])] at h
  simpa only [zero_sub, mul_neg, sq, mul_assoc, dynamicLindhard, t, f] using h

/-- Conservation of total number kills the uniform response at nonzero energy.
The equilibrium zero mode instead measures the derivative of the mean number. -/
theorem dynamicLindhard_refl (z : ℂ) (hz : z ≠ 0) :
    dynamicLindhard ε β μ (Equiv.refl M) z = 0 := by
  have hgap (j : M) : ((ε ((Equiv.refl M) j) - ε j : ℝ) : ℂ) + z ≠ 0 := by
    simpa using hz
  rw [dynamicLindhard_eq_sum ε β μ _ z hgap]
  apply Finset.sum_eq_zero
  intro j _
  have _hd := hgap j
  simp only [Equiv.refl_apply, sub_self, Complex.ofReal_zero, zero_add, zero_div]

end

variable [LinearOrder M]

/-- The real occupation sum is the expectation of the Fock number operator. -/
theorem expectation_totalNumberOperator_grandCanonical :
    (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation
      (Common.finiteHilbertOperatorAlgEquiv (totalNumberOperator (Mode := M))) =
        ((∑ i, Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℝ) : ℂ) := by
  rw [← trace_oneBodyDensityMatrix, oneBodyDensityMatrix_finiteGrandCanonicalGibbsDensityOperator]
  simp [Matrix.trace]

/-- Fourier component of the number density, ∑ⱼ c†_{σ j} cⱼ. -/
def densityMode (σ : Equiv.Perm M) : Module.End ℂ (OccupationFock M) :=
  occupationDgamma (fun i j => if i = σ j then 1 else 0)

/-- The finite Lindhard sum on the bosonic Matsubara grid, with the static
term evaluated before any limit in momentum or frequency. -/
theorem neg_integral_densityMode_eq_lindhard (σ : Equiv.Perm M) (ν : ℝ)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1) :
    (-(∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation (Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β)
        (imaginaryTimeEvolve ε τ (densityMode σ))
        (imaginaryTimeEvolve ε 0 (densityMode σ.symm)))) =
      if ν = 0 then (staticLindhard ε β μ σ : ℂ)
      else dynamicLindhard ε β μ σ (Complex.I * (ν : ℂ)) := by
  have _hint : IntervalIntegrable (fun τ => Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation (Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β)
        (imaginaryTimeEvolve ε τ (densityMode σ))
        (imaginaryTimeEvolve ε 0 (densityMode σ.symm))) MeasureTheory.volume 0 β :=
    intervalIntegrable_exp_mul_connectedCorrelation ε β μ ν
      (fun i j => if i = σ j then 1 else 0) (fun i j => if i = σ.symm j then 1 else 0)
  unfold densityMode
  rw [integral_connectedCorrelation_bilinearObservableInsertion_eq_response_add_zeroMode ε β μ ν hphase]
  by_cases hn : ν = 0
  · subst ν
    rw [finiteLehmannTableComplexEnergyResponse, Fintype.sum_prod_type,
      freeBilinearZeroModeCovariance, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, FiniteLehmannTable.transitionNumerator,
      ↓reduceIte]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib, staticLindhard]
    simp only [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (σ j)]
    · simp only [Equiv.symm_apply_apply, ↓reduceIte, mul_one, Complex.ofReal_zero, mul_zero, add_zero]
      by_cases he : ε (σ j) = ε j
      · have hocc : Common.thermalOccupation .fermion (fun i => ε i - μ) β (σ j) =
            Common.thermalOccupation .fermion (fun i => ε i - μ) β j :=
          congrArg (fun E => Common.thermalOccupation .fermion (fun _ : Unit => E - μ) β ()) he
        simp [he, hocc]
        ring
      · rw [Complex.simplePoleFinitePart_eq_div _ _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr he))]
        simp [he, ← neg_div, neg_sub]
    · intro i _ hi
      simp [hi]
    · simp
  · simp only [ite_eq_right hn, zero_mul, add_zero, dynamicLindhard]

end
end SecondQuantization.Fermionic
