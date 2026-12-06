import LeanCondensedMatter.QuantumTheory.Gibbs.FreeEnergy
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.General
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral
import LeanCondensedMatter.QuantumTheory.Gibbs.Variational

/-!
# Uniqueness of the Gibbs minimizer

The equality components supplied by `Gibbs.EqualityComponents` identify a minimizing density
operator with the normalized Gibbs state. Positivity of the Gibbs operator and completeness of a
trace-saturating orthonormal family are proved locally as inputs to the final characterization.
-/

namespace QuantumTheory

open ContinuousLinearMap
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Gibbs trace saturation and completeness -/

/-- The Gibbs operator has a strictly positive diagonal matrix element on every unit vector.

The conclusion uses the complex positive order directly: it asserts both that the matrix element is
real and that its real value is strictly positive, rather than merely projecting it with `.re`. -/
private theorem gibbsOp_inner_pos_of_norm_eq_one (hamiltonian : Observable H) (β : ℝ) (v : H)
    (hv : ‖v‖ = 1) :
    (0 : ℂ) < inner ℂ v (gibbsOp hamiltonian β v) := by
  rw [lt_iff_le_and_ne]
  refine ⟨(gibbsOp_isPositive hamiltonian β).inner_nonneg_right v, ?_⟩
  intro hzero
  have hpb := exp_neg_beta_energy_le_gibbs_diagonal hamiltonian β v hv
  have hdiag_zero :
      diagonalExpectationValue
        (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β).isSelfAdjoint v = 0 := by
    apply Complex.ofReal_injective
    rw [coe_diagonalExpectationValue_right]
    exact hzero.symm
  rw [hdiag_zero] at hpb
  exact (not_le_of_gt (Real.exp_pos _)) (by simpa using hpb)

/-- If an orthonormal family saturates the Gibbs real trace, its span has trivial orthogonal
complement. -/
private theorem gibbsOp_orthogonal_span_eq_bot_of_tsum_eq_realTrace
    [FiniteDimensional ℂ H] (hamiltonian : Observable H) (β : ℝ)
    {ι : Type*} {d : ι → H} (hd : Orthonormal ℂ d)
    (heq : ∑' i, diagonalExpectationValue
        (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β).isSelfAdjoint (d i) =
      ((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint)) :
    (Submodule.span ℂ (Set.range d))ᗮ = ⊥ := by
  let htrace := gibbsOp_isTraceClass hamiltonian β
  have heqNorm : ∑' i, diagonalExpectationValue
      (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β).isSelfAdjoint (d i) =
      htrace.traceNorm := by
    rw [htrace.traceNorm_eq_realTrace (gibbsOp_isPositive hamiltonian β)]
    exact heq
  apply htrace.orthogonal_span_eq_bot_of_sum_diagonalExpectationValue_eq_traceNorm
    (gibbsOp_isPositive hamiltonian β) hd ?_ heqNorm
  intro v hv
  have hpos := gibbsOp_inner_pos_of_norm_eq_one hamiltonian β v hv
  rw [← coe_diagonalExpectationValue_right
    (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β).isSelfAdjoint v] at hpos
  exact_mod_cast hpos

/-! ## Unique Gibbs minimizer -/

/-- For nonzero inverse temperature, the Helmholtz equality case is attained exactly by the
normalized Gibbs state. -/
theorem helmholtzFreeEnergy_eq_iff_eq_gibbsState [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H) (β : ℝ) (hβ : β ≠ 0) :
    hamiltonian.measurementExpectation ρ - (1 / β) * (vonNeumannEntropy ρ).toReal =
        -(1 / β) * Real.log (((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint)) ↔
      ρ = gibbsState hamiltonian β := by
  constructor
  · intro hfree
    let σ := gibbsState hamiltonian β
    set d := eigenvectorFamily ρ.isTraceClass.isCompact with hd_def
    set h : EigenvectorIndex ρ.op → ℝ :=
      fun a => diagonalExpectationValue hamiltonian.1 hamiltonian.2 (d a) with hh_def
    set q : EigenvectorIndex ρ.op → ℝ := fun a =>
      diagonalExpectationValue (gibbsOp hamiltonian β)
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint (d a) with hq_def
    set Z : ℝ := ((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) with hZ_def
    obtain ⟨hqsum, hpq, hpeierls⟩ :=
      helmholtzFreeEnergy_eq_components ρ hamiltonian β hβ hfree
    have hd_orth : Orthonormal ℂ d :=
      orthonormal_eigenvectorFamily ρ.isTraceClass.isCompact ρ.isSymmetric
    have hd_unit : ∀ a, ‖d a‖ = 1 := hd_orth.1
    have hqsum' : ∑' a, q a = Z := by
      simpa [d, q, Z] using hqsum
    have hpq' : ∀ a, a.1.1 = q a / Z := by
      intro a
      simpa [d, q, Z] using hpq a
    have hpeierls' : ∀ a, Real.exp (-β * h a) = q a := by
      intro a
      simpa [d, h, q] using hpeierls a
    have hcomplete : (Submodule.span ℂ (Set.range d))ᗮ = ⊥ := by
      apply gibbsOp_orthogonal_span_eq_bot_of_tsum_eq_realTrace
        hamiltonian β hd_orth
      simpa [q, Z] using hqsum'
    have henergyEigen : ∀ a,
        (hamiltonian.1 : H →ₗ[ℂ] H) (d a) = (h a : ℂ) • d a := by
      intro a
      apply (gibbs_peierls_bogoliubov_eq_iff_eigenvector
        hamiltonian.1 hamiltonian.2 β hβ (d a) (hd_unit a)).mp
      have heqComplex :
          (Real.exp (-β * h a) : ℂ) =
            inner ℂ (gibbsOp hamiltonian β (d a)) (d a) := by
        rw [← coe_diagonalExpectationValue
          (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β).isSelfAdjoint (d a)]
        exact_mod_cast hpeierls' a
      simpa [h, gibbsOp] using heqComplex
    have honFamily : ∀ a, ρ.op (d a) = σ.op (d a) := by
      intro a
      have hρ := apply_eigenvectorFamily ρ.isTraceClass.isCompact a
      have hσ := gibbsState_apply_eigenvector hamiltonian β (henergyEigen a)
      have hcoeffReal : a.1.1 = Z⁻¹ * Real.exp (-β * h a) := by
        rw [hpq' a, hpeierls' a]
        ring
      have hcoeffComplex :
          (a.1.1 : ℂ) = ((Z⁻¹ : ℝ) • (Real.exp (-β * h a) : ℂ)) := by
        rw [Complex.real_smul]
        exact_mod_cast hcoeffReal
      calc
        ρ.op (d a) = (a.1.1 : ℂ) • d a := hρ
        _ = (((Z⁻¹ : ℝ) • (Real.exp (-β * h a) : ℂ)) • d a) := by
          rw [hcoeffComplex]
        _ = σ.op (d a) := by
          simpa [σ, Z] using hσ.symm
    have hspan_top : Submodule.span ℂ (Set.range d) = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp hcomplete
    apply DensityOperator.ext
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (show (Submodule.span ℂ (Set.range d)).topologicalClosure = ⊤ from by simp [hspan_top]))
    rintro _ ⟨a, rfl⟩
    exact honFamily a
  · intro hρ
    rw [hρ]
    exact gibbsState_helmholtzFreeEnergy_eq hamiltonian β hβ

end QuantumTheory
