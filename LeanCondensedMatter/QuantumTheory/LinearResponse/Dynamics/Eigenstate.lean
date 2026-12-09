import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Free
import LeanCondensedMatter.Math.OperatorTheory.Exponential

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
  let T : H →L[ℂ] H := (t : ℂ) • schrodingerGenerator system
  let c : ℂ := -(Complex.I * (((t * energy) / system.hbar : ℝ) : ℂ))
  have hT : T vector = c • vector := by
    dsimp [T, c]
    rw [schrodingerGenerator]
    simp only [smul_apply, heigen, smul_smul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t
      ((-(Complex.I / (system.hbar : ℂ)) * (energy : ℂ)) • vector)]
    rw [smul_smul]
    apply congrArg (fun z : ℂ => z • vector)
    push_cast
    simp only [div_eq_mul_inv, neg_mul, mul_neg]
    apply congrArg (fun z : ℂ => -z)
    simp [mul_assoc, mul_left_comm, mul_comm]
  rw [freePropagator_eq_exp, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.exp_apply_of_eigenvector T vector c hT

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
  have hphase :
      star (Complex.exp (-(Complex.I * (((t * energyFinal) / system.hbar : ℝ) : ℂ)))) *
        Complex.exp (-(Complex.I * (((t * energyInitial) / system.hbar : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((((energyFinal - energyInitial) * t) /
        system.hbar : ℝ) : ℂ)) := by
    simp only [Complex.exp_eq_exp_ℂ]
    rw [NormedSpace.star_exp, ← NormedSpace.exp_add]
    congr 1
    simp
    ring
  calc
    _ = (star (Complex.exp (-(Complex.I * (((t * energyFinal) / system.hbar : ℝ) : ℂ)))) *
        Complex.exp (-(Complex.I * (((t * energyInitial) / system.hbar : ℝ) : ℂ)))) *
        inner ℂ final (A initial) := by ring
    _ = _ := by rw [hphase]

/-- The backward Heisenberg Laplace transform multiplies each matrix element
between energy eigenvectors by the corresponding resolvent denominator.
No eigenbasis completeness, normalization or occupation data is needed. -/
theorem inner_backwardHeisenbergLaplaceTransform_of_eigenvectors
    (initial final : H) (energyInitial energyFinal : ℝ)
    (hinitial : system.hamiltonian.1 initial = (energyInitial : ℂ) • initial)
    (hfinal : system.hamiltonian.1 final = (energyFinal : ℂ) • final)
    (A : H →L[ℂ] H) (η : ℝ) (hη : 0 < η) :
    inner ℂ final (backwardHeisenbergLaplaceTransform system η A initial) =
      ((η : ℂ) + Complex.I * (((energyFinal - energyInitial) / system.hbar : ℝ) : ℂ))⁻¹ *
        inner ℂ final (A initial) := by
  let z : ℂ := (η : ℂ) +
    Complex.I * (((energyFinal - energyInitial) / system.hbar : ℝ) : ℂ)
  let f : ℝ → H →L[ℂ] H := fun τ =>
    Complex.exp (-(η : ℂ) * (τ : ℂ)) •
      heisenbergEvolution (freePropagatorGroup system) (-τ) A
  let L : (H →L[ℂ] H) →L[ℂ] ℂ :=
    (innerSL ℂ final).comp (ContinuousLinearMap.apply ℂ H initial)
  have hi : MeasureTheory.IntegrableOn f (Set.Ioi 0) MeasureTheory.volume :=
    integrableOn_backwardHeisenbergLaplaceIntegrand system η hη A
  change L (∫ τ in Set.Ioi (0 : ℝ), f τ) = _
  rw [← L.integral_comp_comm hi]
  have hp (τ : ℝ) :
      L (f τ) = Complex.exp (-z * (τ : ℂ)) * inner ℂ final (A initial) := by
    change inner ℂ final ((f τ) initial) = _
    simp only [f, smul_apply, inner_smul_right,
      inner_heisenbergEvolution_of_eigenvectors system initial final
        energyInitial energyFinal hinitial hfinal A (-τ)]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp only [z]
    push_cast
    ring
  simp_rw [hp]
  rw [MeasureTheory.integral_mul_const]
  have hz : (-z).re < 0 := by
    simpa [z] using neg_lt_zero.mpr hη
  rw [show (∫ τ : ℝ in Set.Ioi 0, Complex.exp (-z * (τ : ℂ))) = z⁻¹ by
    simpa using integral_exp_mul_complex_Ioi (a := -z) hz 0]
  rfl

end
end QuantumTheory.LinearResponse
