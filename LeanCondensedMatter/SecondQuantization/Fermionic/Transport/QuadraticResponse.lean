import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaws
import LeanCondensedMatter.QuantumTheory.Dynamics.Eigenstate
import LeanCondensedMatter.QuantumTheory.Dynamics.Unitary
import LeanCondensedMatter.QuantumTheory.Gibbs.Eigenbasis
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.OneBodyDensity
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.OneBodyExpectation
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.FermiDirac
import LeanCondensedMatter.Transport.FiniteConductivityTable
import LeanCondensedMatter.Transport.Core.ConductivityNormalization
import LeanCondensedMatter.Transport.Streda.LehmannLimit
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Quadratic Fock response with diagonal one-particle density

For `H = dΓ(h)`, the commutator of two one-body observables is again one-body.
A diagonal one-body density matrix suffices, even for correlated occupations
and without stationarity of the full state. Compare Panhans and Ortmann (arXiv:2104.08608, Eqs. (1)–(3))
for the source `−F B`. The grand-canonical specialization uses `H − μN`
only for the weights, as distinguished in [Sasagawa–Tanaka, Eqs. (14), (19)](https://arxiv.org/pdf/1105.1423#page=3).
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.LinearResponse
open _root_.SecondQuantization.Fermionic.AlgebraicFock
  (finiteSecondQuantization finiteSecondQuantization_lie finiteSecondQuantization_exp_conjugate
    finiteHilbertDgamma_basisState_of_eigenbasis)
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

local notation "OneBody" => EuclideanSpace ℂ Mode
local notation "Fock" => Common.FiniteHilbertFock (Occupation Mode)
local notation "basis" => (EuclideanSpace.basisFun Mode ℂ)

/-- Bounded Heisenberg evolution of a second-quantized one-body observable
is the second quantization of the original one-body evolution. -/
theorem finiteSecondQuantization_heisenbergEvolution
    (one : BoundedFreeSystem OneBody)
    (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (A : OneBody →L[ℂ] OneBody) (t : ℝ) :
    finiteSecondQuantization (heisenbergEvolution (freePropagatorGroup one) t A) =
      heisenbergEvolution (freePropagatorGroup many) t (finiteSecondQuantization A) := by
  have hgen : schrodingerGenerator many =
      finiteSecondQuantization (schrodingerGenerator one) := by
    simp only [schrodingerGenerator, hhbar, hH, map_smul]
  simp only [heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp, hgen,
    Complex.coe_smul]
  simpa only [neg_smul, neg_neg] using
    finiteSecondQuantization_exp_conjugate (b := basis)
      (schrodingerGenerator one) A (-t)

/-- Spectral weights are mean occupations, not normalized one-particle probabilities. -/
def oneBodyLehmannTable (ε n : Mode → ℝ) (A B : OneBody →L[ℂ] OneBody) :
    FiniteLehmannTable Mode where
  energy := ε
  probability := n
  matrixA := fun i j => inner ℂ (basis i) (A (basis j))
  matrixB := fun i j => inner ℂ (basis i) (B (basis j))

/-- The full-Fock grand-canonical state is stationary under the unshifted
quadratic Hamiltonian in the same energy mode basis. -/
theorem isStationary_finiteGrandCanonicalGibbsDensityOperator
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (β μ : ℝ) :
    IsStationary (freePropagatorGroup many) (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation := by
  apply isStationary_expectation_of_commute_hamiltonian
  let E := Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ
  let bF := (EuclideanSpace.basisFun (Occupation Mode) ℂ).toHilbertBasis
  have hamiltonian (n : Occupation Mode) :
      many.hamiltonian.1 (bF n) = (fermionEnergy ε n : ℂ) • bF n := by
    simp only [hH, bF, OrthonormalBasis.coe_toHilbertBasis, ← Common.finiteHilbertBasisState.eq_def,
      fermionEnergy_eq_sum, Complex.ofReal_sum]
    exact finiteHilbertDgamma_basisState_of_eigenbasis (EuclideanSpace.basisFun Mode ℂ).toBasis
      one.hamiltonian.1.toLinearMap (fun i => (ε i : ℂ)) heigen n
  change many.hamiltonian.1 * (finiteGrandCanonicalGibbsDensityOperator ε β μ).op =
    (finiteGrandCanonicalGibbsDensityOperator ε β μ).op * many.hamiltonian.1
  symm
  unfold finiteGrandCanonicalGibbsDensityOperator
  simpa only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul] using
    eigenbasisGibbsDensityOperator_comp_eq_smul_comp_of_basis_shift bF E β 0
      (eigenbasisGibbsSummable_of_finite E β) many.hamiltonian.1
      (fun n => .inr ⟨n, (fermionEnergy ε n : ℂ), hamiltonian n, sub_self _⟩)

/-- In the energy basis of a diagonal one-particle density, the two-time
commutator depends only on the lag. Its ordered weight is
`(i/ℏ)(nᵢ−nⱼ) Aᵢⱼ Bⱼᵢ`, even for correlated mode occupations. -/
theorem commutatorSusceptibility_eq_lehmann_of_diagonal_oneBody
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (ρ : DensityOperator Fock) (n : Mode → ℝ)
    (hγ : oneBodyDensityMatrix ρ = Matrix.diagonal (fun i => (n i : ℂ)))
    (A B : OneBody →L[ℂ] OneBody) (t s : ℝ) :
    commutatorSusceptibility (freePropagatorGroup many) many.hbar
      ρ.expectation (finiteSecondQuantization A) (finiteSecondQuantization B) t s =
      ∑ p : Mode × Mode, (finiteLehmannTableTransitionData one.hbar
        (oneBodyLehmannTable ε n A B) p).timeTerm (t - s) := by
  have _hbar := one.hbar_pos.ne'
  let C := heisenbergEvolution (freePropagatorGroup one) (t - s) A
  let c (X : OneBody →L[ℂ] OneBody) : Matrix Mode Mode ℂ :=
    fun i j => inner ℂ (basis i) (X (basis j))
  have hdiag (X : OneBody →L[ℂ] OneBody) (i : Mode) :
      inner ℂ (basis i) (heisenbergEvolution (freePropagatorGroup one) s X (basis i)) =
        inner ℂ (basis i) (X (basis i)) := by
    rw [inner_heisenbergEvolution_of_eigenvectors one _ _ _ _ (heigen i) (heigen i)]
    simp
  rw [commutatorSusceptibility, hhbar,
    ← finiteSecondQuantization_heisenbergEvolution one many hH hhbar A t,
    ← finiteSecondQuantization_heisenbergEvolution one many hH hhbar B s,
    ← finiteSecondQuantization_lie (b := basis), lie_heisenbergEvolution_eq_relativeTime,
    (oneBodyDensityMatrix_eq_diagonal_iff ρ basis n).mp hγ, LieRing.of_associative_ring_bracket]
  have h := Matrix.sum_weight_sub_mul_eq_sum_diagonal_reverseCommutator
    (fun i => -(n i : ℂ)) (c C) (c B)
  simp only [Matrix.mul_apply, neg_sub_neg, ← Complex.ofReal_sub, neg_mul, ← mul_neg, neg_sub] at h
  simp only [c, C] at h
  simp only [hdiag, sub_apply, inner_sub_right, OrthonormalBasis.inner_clm_mul_eq_sum,
    mul_comm _ (n _ : ℂ)]
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i, j⟩ _
  simp only [finiteLehmannTableTransitionData, oneBodyLehmannTable,
    LehmannTransitionData.timeTerm, orderedLehmannTransitionData_weight,
    orderedLehmannTransitionData_energyGap, orderedLehmannTransitionWeight,
    orderedLehmannEnergyGap,
    inner_heisenbergEvolution_of_eigenvectors one (basis j) (basis i) (ε j) (ε i)
      (heigen j) (heigen i) A (t - s)]
  ac_rfl

/-- At fixed positive switching rate the full-Fock response channel, including
its explicit one-body observable variation, reduces to the ordinary finite
Lehmann response plus the occupation-weighted contact. `V` is supplied, not inferred
from the two current vertices. -/
theorem infiniteTimeAdiabaticResponse_eq_finiteLehmannTable_of_diagonal_oneBody
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (ρ : DensityOperator Fock) (n : Mode → ℝ)
    (hγ : oneBodyDensityMatrix ρ = Matrix.diagonal (fun i => (n i : ℂ)))
    (A B V : OneBody →L[ℂ] OneBody) (ω η : ℝ) (hη : 0 < η) :
    (⟨finiteSecondQuantization A, finiteSecondQuantization B, finiteSecondQuantization V⟩
        : ResponseChannel Fock).infiniteTimeAdiabaticResponse (freePropagatorGroup many)
      many.hbar ρ.expectation ω η
      (adiabaticIntegrable_of_bounded_pos many _ _ _ ω η hη).lag =
    finiteLehmannTableResponse one.hbar ω η (oneBodyLehmannTable ε n A B) +
      ∑ i, inner ℂ (basis i) (V (basis i)) * (n i : ℂ) := by
  have hlag := (adiabaticIntegrable_of_bounded_pos many ρ.expectation
    (finiteSecondQuantization A) (finiteSecondQuantization B) ω η hη).lag
  unfold FourierLaplaceLagIntegrable at hlag
  unfold ResponseChannel.infiniteTimeAdiabaticResponse
  dsimp only
  rw [(oneBodyDensityMatrix_eq_diagonal_iff ρ basis n).mp hγ]
  refine congrArg (· + _) ?_
  let T := finiteLehmannTableTransitionData one.hbar (oneBodyLehmannTable ε n A B)
  have hseries := LehmannTransitionData.integrableOn_tsum_adiabaticTimeTerm_Ioi_zero T ω η hη
    Summable.of_finite
  have hfinite : MeasureTheory.IntegrableOn
      (fun t => ∑ p : Mode × Mode, (T p).adiabaticTimeTerm ω η t) (Set.Ioi 0) :=
    by simpa only [tsum_fintype] using hseries
  simp only [infiniteTimeAdiabaticTransform,
    commutatorSusceptibility_eq_lehmann_of_diagonal_oneBody one many hH hhbar ε heigen ρ n hγ,
    sub_zero,
    finiteLehmannTableResponse, Finset.mul_sum]
  change (∫ t : ℝ in Set.Ioi 0, ∑ p : Mode × Mode, (T p).adiabaticTimeTerm ω η t) =
    ∑ p : Mode × Mode, (T p).frequencyTerm ω η
  simpa only [tsum_fintype] using
    LehmannTransitionData.integral_tsum_adiabaticTimeTerm_Ioi_zero T ω η hη
      Summable.of_finite

/-- In the grand-canonical state the table and contact use Fermi occupations.
The vector-potential channel is supplied; no static subtraction is imposed. -/
theorem finiteVolumeConductivity_finiteGrandCanonicalGibbs_eq_finiteTable
    (volume : QuantumTheory.Transport.PositiveVolume)
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hhbar : many.hbar = one.hbar)
    (ε : Mode → ℝ) (heigen : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (β μ : ℝ) (A B V : OneBody →L[ℂ] OneBody) (ω η : ℝ) (hη : 0 < η) :
    QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential volume ω η (Or.inr hη.ne')
      ((⟨finiteSecondQuantization A, finiteSecondQuantization B, finiteSecondQuantization V⟩
          : ResponseChannel Fock).infiniteTimeAdiabaticResponse (freePropagatorGroup many)
        many.hbar (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation ω η
        (adiabaticIntegrable_of_bounded_pos many _ _ _ ω η hη).lag) =
    QuantumTheory.Transport.finiteConductivityTableValue volume one.hbar ω η (Or.inr hη.ne')
      ⟨oneBodyLehmannTable ε (Common.thermalOccupation .fermion (fun j => ε j - μ) β) A B,
        ∑ i, inner ℂ (basis i) (V (basis i)) *
        (Common.thermalOccupation .fermion (fun j => ε j - μ) β i : ℂ)⟩ := by
  rw [QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential,
    infiniteTimeAdiabaticResponse_eq_finiteLehmannTable_of_diagonal_oneBody
      one many hH hhbar ε heigen (finiteGrandCanonicalGibbsDensityOperator ε β μ)
      (Common.thermalOccupation .fermion (fun i => ε i - μ) β)
      (oneBodyDensityMatrix_finiteGrandCanonicalGibbsDensityOperator ε β μ) A B V ω η hη]
  rfl

open Filter QuantumTheory.Transport
open scoped Topology

/-- The shifted Fermi occupation is differentiable at every energy. -/
theorem differentiableAt_fermiWeight (β μ E : ℝ) :
    DifferentiableAt ℝ (Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β) E := by
  have h := (hasDerivAt_fermiDiracOccupation β (E - μ)).comp E ((hasDerivAt_id' E).sub_const μ)
  exact h.differentiableAt

private theorem continuous_fermiWeight (β μ : ℝ) :
    Continuous (Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β) :=
  continuous_iff_continuousAt.mpr fun E => (differentiableAt_fermiWeight β μ E).continuousAt

/-- The complex Fermi occupation is integrable on every finite energy window. -/
theorem intervalIntegrable_fermiWeight (β μ a d : ℝ) :
    IntervalIntegrable (fun E => (Common.thermalOccupation .fermion
      (fun u : ℝ => u - μ) β E : ℂ)) MeasureTheory.volume a d :=
  (Complex.continuous_ofReal.comp (continuous_fermiWeight β μ)).intervalIntegrable a d

/-- In a finite ensemble of quadratic samples, the real grand-canonical Fock
conductivity and the normalized ordinary one-particle Bastin trace have the same
clean limit under independent switching and broadening paths. The currents and
contact are specified per sample; equal-energy measured-current blocks and the
static response plus contact must vanish. No cancellation is assumed *between*
samples. With probability weights this is a quenched, not annealed, comparison. -/
theorem tendsto_finiteWeightedSum_quadraticConductivity_sub_bastin
    {Ω α : Type*} [Fintype Ω] (L : Filter α) (η Γ : α → ℝ)
    (hpos : ∀ x, 0 < η x) (hη : Tendsto η L (nhdsWithin 0 (Set.Ioi 0)))
    (hΓpos : ∀ x, 0 < Γ x) (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
    (vol : PositiveVolume) (w : Ω → ℝ) (β μ lower upper radius : ℝ)
    (one : Ω → BoundedFreeSystem OneBody) (many : Ω → BoundedFreeSystem Fock)
    (hH : ∀ s, (many s).hamiltonian.1 = finiteSecondQuantization (one s).hamiltonian.1)
    (hh : ∀ s, (many s).hbar = (one s).hbar)
    (ε : Ω → Mode → ℝ) (he : ∀ s i, (one s).hamiltonian.1 (basis i) = (ε s i : ℂ) • basis i)
    (A B V : Ω → OneBody →L[ℂ] OneBody)
    (hblock : ∀ s i j, ε s i = ε s j → inner ℂ (basis i) (A s (basis j)) = 0)
    (hr : 0 < radius) (hgap : ∀ s i j, ε s i ≠ ε s j → 2 * radius < |ε s i - ε s j|)
    (hl : ∀ s i, lower ≤ ε s i - radius) (hu : ∀ s i, ε s i + radius ≤ upper)
    (hstatic : ∀ s, let n := Common.thermalOccupation .fermion (fun i => ε s i - μ) β
      finiteLehmannTableResponse (one s).hbar 0 0 (oneBodyLehmannTable (ε s) n (A s) (B s)) +
        ∑ i, inner ℂ (basis i) (V s (basis i)) * (n i : ℂ) = 0) :
    Tendsto (fun x => ∑ s, w s *
      ((finiteVolumeConductivityFromVectorPotential vol 0 (η x) (Or.inr (hpos x).ne')
        ((⟨finiteSecondQuantization (A s), finiteSecondQuantization (B s),
            finiteSecondQuantization (V s)⟩ : ResponseChannel Fock).infiniteTimeAdiabaticResponse
          (freePropagatorGroup (many s)) (many s).hbar
          (finiteGrandCanonicalGibbsDensityOperator (ε s) β μ).expectation 0 (η x)
          (adiabaticIntegrable_of_bounded_pos (many s) _ _ _ 0 (η x) (hpos x)).lag)).re -
        bastinStredaTraceConductivityPrefactor (one s).hbar / vol.volume *
          (regularizedTracedBastinEnergyIntegral (one s).hamiltonian.1 (A s) (B s) (Γ x)
            lower upper (fun E => (Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β E : ℂ))
            (one s).hamiltonian.2 (hΓpos x) (intervalIntegrable_fermiWeight β μ lower upper)).re))
      L (nhds 0) := by
  let f := Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β
  have hf : Continuous f := continuous_fermiWeight β μ
  conv_rhs => rw [← Finset.sum_const_zero (s := (Finset.univ : Finset Ω))]
  apply tendsto_finsetSum
  intro s _
  let T := oneBodyLehmannTable (ε s) (fun i => f (ε s i)) (A s) (B s)
  let C := ∑ i, inner ℂ (basis i) (V s (basis i)) * (f (ε s i) : ℂ)
  have hres : T.residueAt 0 = 0 := T.residueAt_zero_of_equalEnergy (fun _ _ h => congrArg f h)
  have htable := tendsto_finiteConductivityTableValue_re_zero_rate vol (one s).hbar
    ⟨T, C⟩ (one s).hbar_pos hres (hstatic s)
  have hb := tendsto_regularizedTracedBastinEnergyIntegral_of_interband L Γ hΓpos hΓ
    vol (one s).hbar
    lower upper radius basis (one s).hamiltonian.1 (A s) (B s) (ε s) f
    (one s).hamiltonian.2 (he s) (hblock s) hf hr (hgap s) (hl s) (hu s)
  have hη' : Tendsto (fun x => (⟨η x, hpos x⟩ : Set.Ioi (0 : ℝ))) L
      (comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) := tendsto_comap_iff.mpr hη
  have hlim := ((htable.comp hη').sub hb).const_mul (w s)
  change Tendsto _ L (nhds (w s * (finiteLehmannDCSpectralCoefficient vol (one s).hbar T -
    finiteLehmannDCSpectralCoefficient vol (one s).hbar T))) at hlim
  rw [sub_self, mul_zero] at hlim
  apply hlim.congr'
  filter_upwards with x
  have hx := hpos x
  rw [finiteVolumeConductivity_finiteGrandCanonicalGibbs_eq_finiteTable
    vol (one s) (many s) (hH s) (hh s) (ε s) (he s) β μ (A s) (B s) (V s) 0 (η x) hx]
  rfl

/-- In the zero-frequency *difference* under exchange of the measured and source
vertices, the static paramagnetic terms agree by index exchange, and a common
contact cancels exactly. The equal-energy Bastin blocks cancel in the trace,
not as individual matrix elements. The two widths may tend to zero independently.
This is twice the antisymmetric conductivity of a finite quadratic sample,
not a thermodynamic or disorder-broadening limit. -/
theorem tendsto_quadraticConductivity_sub_swap_sub_bastin
    {α : Type*} (L : Filter α) (η Γ : α → ℝ)
    (hpos : ∀ x, 0 < η x) (hη : Tendsto η L (nhdsWithin 0 (Set.Ioi 0)))
    (hΓpos : ∀ x, 0 < Γ x) (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
    (vol : PositiveVolume) (β μ lower upper radius : ℝ)
    (one : BoundedFreeSystem OneBody) (many : BoundedFreeSystem Fock)
    (hH : many.hamiltonian.1 = finiteSecondQuantization one.hamiltonian.1)
    (hh : many.hbar = one.hbar) (ε : Mode → ℝ)
    (he : ∀ i, one.hamiltonian.1 (basis i) = (ε i : ℂ) • basis i)
    (A B V : OneBody →L[ℂ] OneBody) (hr : 0 < radius)
    (hgap : ∀ i j, ε i ≠ ε j → 2 * radius < |ε i - ε j|)
    (hl : ∀ i, lower ≤ ε i - radius) (hu : ∀ i, ε i + radius ≤ upper) :
    let f := Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β
    let σ (X Y : OneBody →L[ℂ] OneBody) (r : ℝ) (hrate : 0 < r) :=
      (finiteVolumeConductivityFromVectorPotential vol 0 r (Or.inr hrate.ne')
      ((⟨finiteSecondQuantization X, finiteSecondQuantization Y,
        finiteSecondQuantization V⟩ : ResponseChannel Fock).infiniteTimeAdiabaticResponse
          (freePropagatorGroup many) many.hbar
          (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation 0 r
          (adiabaticIntegrable_of_bounded_pos many _ _ _ 0 r hrate).lag)).re
    let btrace (X Y : OneBody →L[ℂ] OneBody) (g : ℝ) (hg : 0 < g) :=
      (regularizedTracedBastinEnergyIntegral one.hamiltonian.1 X Y g lower upper (fun e => (f e : ℂ))
        one.hamiltonian.2 hg (intervalIntegrable_fermiWeight β μ lower upper)).re
    Tendsto (fun x => (σ A B (η x) (hpos x) - σ B A (η x) (hpos x)) -
        bastinStredaTraceConductivityPrefactor one.hbar / vol.volume *
          (btrace A B (Γ x) (hΓpos x) - btrace B A (Γ x) (hΓpos x))) L (nhds 0) := by
  intro f σ btrace
  let T (X Y : OneBody →L[ℂ] OneBody) := oneBodyLehmannTable ε (fun i => f (ε i)) X Y
  let S (X Y : OneBody →L[ℂ] OneBody) := finiteLehmannTableResponse one.hbar 0 0 (T X Y)
  have hS : S A B = S B A := by
    simp only [S, finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ one.hbar_pos.ne',
      Complex.ofReal_zero, mul_zero, add_zero, finiteLehmannTableComplexEnergyResponse]
    rw [← Equiv.sum_comp (Equiv.prodComm Mode Mode) (fun p : Mode × Mode =>
      Complex.simplePoleFinitePart ((T B A).transitionNumerator p.1 p.2) (((T B A).energy p.1 - (T B A).energy p.2 : ℝ) : ℂ))]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨i, j⟩ := p
    simp only [T, oneBodyLehmannTable, FiniteLehmannTable.transitionNumerator, Equiv.prodComm_apply,
      Prod.swap, Complex.ofReal_sub]
    rw [← neg_sub (f (ε i) : ℂ) (f (ε j) : ℂ),
      ← neg_sub (ε j : ℂ) (ε i : ℂ)]
    simp only [neg_mul, Complex.simplePoleFinitePart_neg_neg, mul_right_comm]
  have hlim (X Y : OneBody →L[ℂ] OneBody) := tendsto_finiteConductivityTableValue_re_zero_rate
    vol one.hbar ⟨T X Y, -S X Y⟩ one.hbar_pos ((T X Y).residueAt_zero_of_equalEnergy (fun _ _ h => congrArg f h))
    (add_neg_cancel _)
  have hη' : Tendsto (fun x => (⟨η x, hpos x⟩ : Set.Ioi (0 : ℝ))) L
      (comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) := tendsto_comap_iff.mpr hη
  have hs := ((hlim A B).sub (hlim B A)).comp hη'
  have hb := tendsto_regularizedTracedBastinEnergyIntegral_sub_swap L Γ hΓpos hΓ
    vol one.hbar lower upper radius basis one.hamiltonian.1 A B ε f one.hamiltonian.2 he
    (continuous_fermiWeight β μ) hr hgap hl hu
  have h := hs.sub hb
  change Tendsto _ L (nhds ((finiteLehmannDCSpectralCoefficient vol one.hbar (T A B) -
      finiteLehmannDCSpectralCoefficient vol one.hbar (T B A)) -
      (finiteLehmannDCSpectralCoefficient vol one.hbar (T A B) -
      finiteLehmannDCSpectralCoefficient vol one.hbar (T B A)))) at h
  rw [sub_self] at h
  apply h.congr'
  filter_upwards with x
  have hx := hpos x
  simp only [Function.comp_apply, σ, btrace,
    finiteVolumeConductivity_finiteGrandCanonicalGibbs_eq_finiteTable vol one many hH hh ε he β μ _ _ V 0 _ hx]
  congr 1
  let C := ∑ i, inner ℂ (basis i) (V (basis i)) * (f (ε i) : ℂ)
  change (finiteConductivityTableValue vol one.hbar 0 (η x) (Or.inr hx.ne') ⟨T A B, -S A B⟩).re -
      (finiteConductivityTableValue vol one.hbar 0 (η x) (Or.inr hx.ne') ⟨T B A, -S B A⟩).re =
    (finiteConductivityTableValue vol one.hbar 0 (η x) (Or.inr hx.ne') ⟨T A B, C⟩).re -
      (finiteConductivityTableValue vol one.hbar 0 (η x) (Or.inr hx.ne') ⟨T B A, C⟩).re
  rw [hS]
  simp only [finiteConductivityTableValue, finiteVolumeConductivityFromVectorPotential, add_mul, Complex.add_re]
  abel

end
end SecondQuantization.Fermionic.Transport
