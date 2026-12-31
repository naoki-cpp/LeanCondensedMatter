import LeanCondensedMatter.QuantumTheory.Dynamics.Free

set_option linter.style.header false

/-! # Free evolution of individual energy eigenvectors

The free phase and matrix-element law require only the two eigenvector equations,
not a complete eigenbasis or a probability distribution over it.
-/
namespace QuantumTheory.LinearResponse
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (system : BoundedFreeSystem H)

/-- A real-energy eigenvector acquires its Schrödinger phase under free evolution. -/
theorem freePropagator_apply_of_eigenvector (vector : H) (energy : ℝ)
    (heigen : system.hamiltonian.1 vector = (energy : ℂ) • vector) (t : ℝ) :
    freePropagator system t vector =
      Complex.exp (-(Complex.I * (((t * energy) / system.hbar : ℝ) : ℂ))) • vector := by
  rw [freePropagator, LinearPMap.boundedEvolution_apply_of_eigenvector
    ((system.hbar : ℂ)⁻¹ • system.hamiltonian.1) vector
    ((system.hbar : ℂ)⁻¹ * (energy : ℂ)) (by
      change (system.hbar : ℂ)⁻¹ • system.hamiltonian.1 vector = _
      rw [heigen, smul_smul])]
  exact congrArg (fun z : ℂ => Complex.exp z • vector) (by push_cast; ring)

/-- A Heisenberg matrix element between two real-energy eigenvectors has their relative phase. -/
theorem inner_heisenbergEvolution_of_eigenvectors
    (initial final : H) (energyInitial energyFinal : ℝ)
    (hinitial : system.hamiltonian.1 initial = (energyInitial : ℂ) • initial)
    (hfinal : system.hamiltonian.1 final = (energyFinal : ℂ) • final)
    (A : H →L[ℂ] H) (t : ℝ) :
    inner ℂ final (heisenbergEvolution (freePropagatorGroup system) t A initial) =
      Complex.exp (Complex.I * ((((energyFinal - energyInitial) * t) /
        system.hbar : ℝ) : ℂ)) * inner ℂ final (A initial) := by
  rw [heisenbergEvolution_freePropagatorGroup_apply]
  simp only [mul_apply_eq_comp]
  rw [freePropagator_apply_of_eigenvector system initial energyInitial hinitial t,
    map_smul, ← star_freePropagator system t, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,
    freePropagator_apply_of_eigenvector system final energyFinal hfinal t]
  simp only [inner_smul_left, inner_smul_right, starRingEnd_apply]
  rw [← mul_assoc]
  simp only [Complex.exp_eq_exp_ℂ, NormedSpace.star_exp]
  rw [← NormedSpace.exp_add]
  congr 2
  simp
  ring

/-- The backward Heisenberg Laplace transform multiplies each matrix element
between energy eigenvectors by the corresponding resolvent denominator.
No eigenbasis completeness, normalization or occupation data is needed. -/
theorem inner_backwardHeisenbergLaplaceTransform_of_eigenvectors
    (initial final : H) (energyInitial energyFinal : ℝ)
    (hinitial : system.hamiltonian.1 initial = (energyInitial : ℂ) • initial)
    (hfinal : system.hamiltonian.1 final = (energyFinal : ℂ) • final)
    (A : H →L[ℂ] H) (η : ℝ) (hη : 0 < η) :
    inner ℂ final (backwardHeisenbergLaplaceTransform system η hη A initial) =
      ((η : ℂ) + Complex.I * (((energyFinal - energyInitial) / system.hbar : ℝ) : ℂ))⁻¹ *
        inner ℂ final (A initial) := by
  let z : ℂ := (η : ℂ) +
    Complex.I * (((energyFinal - energyInitial) / system.hbar : ℝ) : ℂ)
  let f := backwardHeisenbergLaplaceIntegrand system η A
  let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ final).comp (ContinuousLinearMap.apply ℂ H initial)
  have hi : MeasureTheory.IntegrableOn f (Set.Ioi 0) MeasureTheory.volume :=
    integrableOn_backwardHeisenbergLaplaceIntegrand system η hη A
  have hL : MeasureTheory.IntegrableOn (fun τ => L (f τ)) (Set.Ioi 0) MeasureTheory.volume :=
    L.integrableOn_comp hi
  have hz : (-z).re < 0 := by
    simpa [z] using neg_lt_zero.mpr hη
  have hexp := integrableOn_exp_mul_complex_Ioi (a := -z) hz 0
  have hproduct := hexp.mul_const (inner ℂ final (A initial))
  change L (∫ τ in Set.Ioi (0 : ℝ), f τ) = _
  rw [← L.integral_comp_comm hi]
  have hp (τ : ℝ) :
      L (f τ) = Complex.exp (-z * (τ : ℂ)) * inner ℂ final (A initial) := by
    change inner ℂ final ((f τ) initial) = _
    simp only [f, backwardHeisenbergLaplaceIntegrand, smul_apply, inner_smul_right,
      inner_heisenbergEvolution_of_eigenvectors system initial final
        energyInitial energyFinal hinitial hfinal A (-τ)]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp only [z]
    push_cast
    ring
  simp_rw [hp]
  rw [MeasureTheory.integral_mul_const]
  have _hz : z ≠ 0 := fun h => by simp [h] at hz
  have _hne : -z ≠ 0 := fun h => by simp [h] at hz
  rw [show (∫ τ : ℝ in Set.Ioi 0, Complex.exp (-z * (τ : ℂ))) = z⁻¹ by
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div] using
      integral_exp_mul_complex_Ioi (a := -z) hz 0]

end
end QuantumTheory.LinearResponse
