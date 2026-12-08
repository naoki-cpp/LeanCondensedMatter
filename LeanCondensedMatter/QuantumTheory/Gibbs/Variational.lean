import LeanCondensedMatter.QuantumTheory.Gibbs.HeatOperator
import LeanCondensedMatter.QuantumTheory.Gibbs.EigenbasisEntropy
import LeanCondensedMatter.QuantumTheory.Gibbs.FreeEnergy

/-!
# Gibbs-state variational equality and uniqueness

The normalized Gibbs state attains the Helmholtz lower bound. The bounded-Hamiltonian state is
identified with the pure-point energy-eigenbasis Gibbs state, whose entropy identity supplies
the finite-dimensional result. The equality conditions in the general free-energy bound
then identify every minimizing density operator with the normalized Gibbs state.
-/

namespace QuantumTheory

open ContinuousLinearMap
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Gibbs state has finite entropy and satisfies `S(ρβ) = β E(ρβ) + log Z`. -/
theorem vonNeumannEntropy_gibbsState [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    vonNeumannEntropy (gibbsState hamiltonian β) ≠ ⊤ ∧
      (vonNeumannEntropy (gibbsState hamiltonian β)).toReal =
        β * hamiltonian.measurementExpectation (gibbsState hamiltonian β) +
          Real.log ((gibbsOp_isTraceClass hamiltonian β).realTrace
            (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) := by
  classical
  let E : Fin (Module.finrank ℂ H) → ℝ :=
    hamiltonian.2.isSymmetric.eigenvalues rfl
  let bE : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
    hamiltonian.2.isSymmetric.eigenvectorBasis rfl
  have hEbE (i : Fin (Module.finrank ℂ H)) :
      hamiltonian.1 (bE.toHilbertBasis i) = (E i : ℂ) • bE.toHilbertBasis i := by
    simp only [OrthonormalBasis.coe_toHilbertBasis]
    change (hamiltonian.1 : H →ₗ[ℂ] H) (bE i) = (E i : ℂ) • bE i
    exact hamiltonian.2.isSymmetric.apply_eigenvectorBasis rfl i
  letI : Nonempty (Fin (Module.finrank ℂ H)) :=
    ⟨⟨0, Module.finrank_pos (R := ℂ) (M := H)⟩⟩
  let hsum := eigenbasisGibbsSummable_of_finite E β
  simp only [gibbsState_eq_eigenbasisGibbsDensityOperator hamiltonian β bE.toHilbertBasis E hsum hEbE,
    realTrace_gibbsOp_eq_eigenbasisPartitionFunction hamiltonian β bE.toHilbertBasis E hEbE]
  have h := vonNeumannEntropy_eigenbasisGibbsDensityOperator bE.toHilbertBasis E β hsum
    (by exact Summable.of_finite)
  have hmean := (DensityOperator.hasSum_real_expectation_common_eigenbasis
    (eigenbasisGibbsDensityOperator bE.toHilbertBasis E β hsum) hamiltonian bE.toHilbertBasis
    (eigenbasisGibbsProbability E β) E
    (eigenbasisGibbsDensityOperator_apply_basis bE.toHilbertBasis E β hsum) hEbE).tsum_eq
  change eigenbasisGibbsEnergyExpectation E β = _ at hmean
  rw [hmean] at h
  simpa only [Observable.measurementExpectation_eq_real_expectation] using h

/-- For nonzero inverse temperature, the normalized Gibbs state satisfies the exact Helmholtz
free-energy identity. -/
theorem gibbsState_helmholtzFreeEnergy_eq [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) (hβ : β ≠ 0) :
    hamiltonian.measurementExpectation (gibbsState hamiltonian β) -
        (1 / β) * (vonNeumannEntropy
          (gibbsState hamiltonian β)).toReal =
      -(1 / β) * Real.log ((gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) := by
  rw [(vonNeumannEntropy_gibbsState hamiltonian β).2]
  field_simp [hβ]
  ring

/-- Every density operator has Helmholtz free energy at least that of the normalized Gibbs state. -/
theorem gibbsState_minimizes_helmholtzFreeEnergy [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H)
    (β : ℝ) (hβ : 0 < β) :
    hamiltonian.measurementExpectation (gibbsState hamiltonian β) -
        (1 / β) * (vonNeumannEntropy
          (gibbsState hamiltonian β)).toReal ≤
      hamiltonian.measurementExpectation ρ - (1 / β) * (vonNeumannEntropy ρ).toReal := by
  rw [gibbsState_helmholtzFreeEnergy_eq hamiltonian β hβ.ne']
  exact (helmholtzFreeEnergy_ge_and_entropy_ne_top
    ρ hamiltonian β hβ).2


/-! ## Gibbs trace saturation and completeness -/

/-- If an orthonormal family saturates the Gibbs real trace, its span has trivial orthogonal
complement. -/
private theorem gibbsOp_orthogonal_span_eq_bot_of_tsum_eq_realTrace
    [FiniteDimensional ℂ H] (hamiltonian : Observable H) (β : ℝ)
    {ι : Type*} {d : ι → H} (hd : Orthonormal ℂ d)
    (heq : ∑' i, diagonalExpectationValue
        (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β).isSelfAdjoint (d i) =
      (gibbsOp_isTraceClass hamiltonian β).realTrace
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) :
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
  exact (Real.exp_pos _).trans_le
    (exp_neg_beta_energy_le_gibbs_diagonal hamiltonian β v hv)

/-! ## Unique Gibbs minimizer -/

/-- For nonzero inverse temperature, the Helmholtz equality case is attained exactly by the
normalized Gibbs state. -/
theorem helmholtzFreeEnergy_eq_iff_eq_gibbsState [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H) (β : ℝ) (hβ : β ≠ 0) :
    hamiltonian.measurementExpectation ρ - (1 / β) * (vonNeumannEntropy ρ).toReal =
        -(1 / β) * Real.log ((gibbsOp_isTraceClass hamiltonian β).realTrace
          (gibbsOp_isPositive hamiltonian β).isSelfAdjoint) ↔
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
    set Z : ℝ := (gibbsOp_isTraceClass hamiltonian β).realTrace
      (gibbsOp_isPositive hamiltonian β).isSelfAdjoint with hZ_def
    obtain ⟨hqsum, hpq, hpeierls⟩ :=
      (vonNeumannEntropy_le_gibbs_and_eq_components ρ hamiltonian β).2.2 (by
        field_simp [hβ] at hfree
        linarith)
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
