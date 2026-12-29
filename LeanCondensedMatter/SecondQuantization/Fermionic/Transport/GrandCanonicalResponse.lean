import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticLiouville

set_option linter.style.header false

/-!
# Chemical-potential shifts of the finite quadratic Peierls response

The Gibbs operator is normalized with the generator `H − μN`, but the Peierls
commutator evolves the same way under `H` and `H − μN`: its second-quantized
vertices commute with total particle number. This connects the zero-interaction
Liouville germ to the unshifted quadratic response used in the Bastin comparison.
It preserves the mixed contact and fixed positive switching; no zero-width
limit or extension to number-changing observables is claimed.

At zero coupling the same samplewise normalized coefficient reaches the
total finite-volume Bastin trace along independent positive switching and
resolvent-width paths. This does not compare finite broadenings or identify
the coupling parameter with disorder strength.

The density convention is Dereziński, arXiv:math-ph/0511030, Eq. (96),
with the grand-canonical one-particle weight; Sec. 11.1 distinguishes
that occupation weight from the real-time generator.
-/

namespace SecondQuantization.Fermionic.Transport

open scoped QuantumTheory.PeierlsPhase

open QuantumTheory QuantumTheory.LinearResponse
open AlgebraicFock (finiteHilbertDgamma occupationConjugate_dGamma_eq_diagonalOperator)
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode]
  [AddCommGroup E] [Module ℝ E] {r : ℕ}

local notation "Fock" => Common.FiniteHilbertFock (Occupation Mode)
local notation "Op" => (Fock →L[ℂ] Fock)
local notation "One" => ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))

/-- The normalized Gibbs state of the shifted quadratic Hamiltonian is
the existing finite grand-canonical occupation state, as a density operator. -/
theorem gibbsState_eq_finiteGrandCanonicalGibbsDensityOperator
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (K : One) (ε : Mode → ℝ) (β μ : ℝ)
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (H : Observable Fock) (hH : H.1 = finiteHilbertDgamma b (K - (μ : ℂ) • LinearMap.id)) :
    gibbsState H β = finiteGrandCanonicalGibbsDensityOperator ε β μ := by
  let ξ : Mode → ℝ := fun i => ε i - μ
  let L : One := K - (μ : ℂ) • LinearMap.id
  let B := (EuclideanSpace.basisFun (Occupation Mode) ℂ).toHilbertBasis
  have hξ (i : Mode) : L (b i) = (ξ i : ℂ) • b i := by
    change K (b i) - (μ : ℂ) • b i = _
    rw [hK, show (ξ i : ℂ) = (ε i : ℂ) - (μ : ℂ) from Complex.ofReal_sub _ _, sub_smul]
  have hdiag : H.1 = Common.finiteHilbertOperatorAlgEquiv (freeHamiltonian ξ) := by
    rw [hH]
    change Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b (AlgebraicFock.dGamma (Site →₀ ℂ) L)) = _
    rw [occupationConjugate_dGamma_eq_diagonalOperator b L (fun i => (ξ i : ℂ)) hξ]
    simp only [freeHamiltonian, fermionEnergy_eq_sum, Complex.ofReal_sum]
  let en := Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ
  have henergy (n : Occupation Mode) : (H.1 : Fock →ₗ[ℂ] Fock) (B n) = (en n : ℂ) • B n := by
    change H.1 (B n) = _
    simp only [hdiag, B, OrthonormalBasis.coe_toHilbertBasis,
      ← Common.finiteHilbertBasisState.eq_def, Common.finiteHilbertOperator_basisState,
      freeHamiltonian_basisState, map_smul, Common.finiteHilbertFockEquiv_basisState, en,
      Common.grandCanonicalEnergy_eq_shifted]
    rfl
  exact gibbsState_eq_eigenbasisGibbsDensityOperator H β B en
    (eigenbasisGibbsSummable_of_finite en β) henergy

private theorem heisenbergEvolution_eq_of_commutingShift {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (shifted unshifted : BoundedFreeSystem H)
    (hbar : shifted.hbar = unshifted.hbar) (C A : H →L[ℂ] H)
    (hH : shifted.hamiltonian.1 = unshifted.hamiltonian.1 + C)
    (hCH : Commute C unshifted.hamiltonian.1) (hCA : Commute C A) (t : ℝ) :
    heisenbergEvolution (freePropagatorGroup shifted) t A =
      heisenbergEvolution (freePropagatorGroup unshifted) t A := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let B := ((unshifted.hbar : ℂ)⁻¹) • unshifted.hamiltonian.1
  let D := ((unshifted.hbar : ℂ)⁻¹) • C
  let P := LinearPMap.boundedEvolution B
  let Q := LinearPMap.boundedEvolution D
  have hDB : Commute D B := (hCH.smul_left _).smul_right _
  have hneg : freePropagator shifted (-t) = P (-t) * Q (-t) := by
    simp only [freePropagator, hH, hbar, smul_add]
    exact LinearPMap.boundedEvolution_add_generator_of_commute B D hDB.symm (-t)
  have hpos : freePropagator shifted t = Q t * P t := by
    simp only [freePropagator, hH, hbar, smul_add]
    change LinearPMap.boundedEvolution (B + D) t = _
    rw [add_comm B D]
    exact LinearPMap.boundedEvolution_add_generator_of_commute D B hDB t
  have hDA : Commute D A := hCA.smul_left _
  have hQA : Q (-t) * A * Q t = A := by
    simpa only [Q, LinearPMap.boundedEvolution, Complex.ofReal_neg, neg_mul, neg_neg, ← neg_smul]
      using SemiconjBy.exp_neg_mul_mul_exp_eq_self
        (hDA.smul_left (-((t : ℂ) * Complex.I))).symm
  rw [heisenbergEvolution_freePropagatorGroup_apply, heisenbergEvolution_freePropagatorGroup_apply,
    hneg, hpos]
  change P (-t) * Q (-t) * A * (Q t * P t) = P (-t) * A * P t
  calc
    _ = P (-t) * (Q (-t) * A * Q t) * P t := by simp only [mul_assoc]
    _ = _ := by rw [hQA]

/-- At zero coupling, the actual Peierls Liouville germ uses the same
positive-switching causal channel as the quadratic one-body comparison. The
propagators themselves need not agree, only the neutral current orbits do. -/
theorem peierlsLiouvilleResponse_zero_eq_grandCanonicalCausal
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (geometry : Site → E)
    (measured source : E →ₗ[ℝ] ℝ) (K : One) (ε : Mode → ℝ)
    (β μ q ω η : ℝ) (hη : 0 < η)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (unshifted : BoundedFreeSystem Fock)
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : unshifted.hamiltonian.1 = finiteHilbertDgamma b K)
    (h₀ : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g 0)) :
    let hbar := unshifted.hbar
    let channel := peierlsResponseChannel b geometry measured source K hbar q
    peierlsLiouvilleResponse b geometry measured source K β μ q hbar g
        (Complex.ofReal (hbar * ω) + Complex.I * Complex.ofReal (hbar * η)) 0 =
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup unshifted) unshifted.hbar
        (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation ω η := by
  intro hbar channel
  let shifted : BoundedFreeSystem Fock := ⟨⟨_, h₀⟩, hbar, unshifted.hbar_pos⟩
  let d := finiteHilbertDgamma b
  let C : Op := -((μ : ℂ) • d LinearMap.id)
  have hshift : shifted.hamiltonian.1 = d (K - (μ : ℂ) • LinearMap.id) := by
    change peierlsCouplingHamiltonian b K μ g 0 = _
    simp only [peierlsCouplingHamiltonian, zero_smul, add_zero]
    rfl
  have hstate : gibbsState shifted.hamiltonian β = finiteGrandCanonicalGibbsDensityOperator ε β μ :=
    gibbsState_eq_finiteGrandCanonicalGibbsDensityOperator b K ε β μ hK shifted.hamiltonian hshift
  have hsum : shifted.hamiltonian.1 = unshifted.hamiltonian.1 + C := by
    rw [hshift, hH, map_sub, map_smul, sub_eq_add_neg]
  have hC (X : One) : Commute C (d X) := by
    have hc : Commute (d LinearMap.id) (d X) := by
      rw [commute_iff_lie_eq, ← d.map_lie]
      change d (LinearMap.id * X - X * LinearMap.id) = 0
      simp only [← Module.End.one_eq_id, one_mul, mul_one, sub_self, map_zero]
    exact (hc.smul_left (μ : ℂ)).neg_left
  have horbit (X : One) (t : ℝ) :
      heisenbergEvolution (freePropagatorGroup shifted) t (d X) =
        heisenbergEvolution (freePropagatorGroup unshifted) t (d X) :=
    heisenbergEvolution_eq_of_commutingShift shifted unshifted rfl C (d X)
      hsum (by rw [hH]; exact hC K) (hC X) t
  have hf := peierlsLiouvilleResponse_ofReal_eq_causal b geometry measured source K
    β μ q hbar unshifted.hbar_pos g 0 ω η hη (by simpa only [Complex.ofReal_zero] using h₀)
  simp only [Complex.ofReal_zero] at hf
  change _ = channel.infiniteTimeAdiabaticResponse (freePropagatorGroup shifted)
    shifted.hbar (gibbsState shifted.hamiltonian β).expectation ω η at hf
  rw [hf, hstate]
  unfold ResponseChannel.infiniteTimeAdiabaticResponse
  apply congrArg (· + (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation
    channel.observableVariation)
  apply congrArg (fun f : ℝ → ℂ => infiniteTimeAdiabaticTransform f ω η)
  funext t
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K
  have hA : heisenbergEvolution (freePropagatorGroup shifted) t channel.measured =
      heisenbergEvolution (freePropagatorGroup unshifted) t channel.measured :=
    horbit (J measured) t
  simp only [commutatorSusceptibility, hA, heisenbergEvolution_zero]
  rfl

section BastinBoundary

open QuantumTheory.Transport Filter
open scoped Topology

/-- The actual order-zero coupling coefficient reaches the total fixed-volume
one-particle Bastin trace along independent positive regulator paths. The
quadratic theorem is applied to the same states after the neutral-orbit
chemical-potential comparison, with no assumption at zero switching. -/
theorem tendsto_finiteWeightedSum_peierlsLiouvilleConstantCoeff_sub_bastin
    {Ω α : Type*} [Fintype Ω] (L : Filter α) (η Γ : α → ℝ)
    (hη : Tendsto η L (nhdsWithin 0 (Set.Ioi 0))) (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
    (vol : PositiveVolume) (w : Ω → ℝ) (β μ q lower upper radius : ℝ)
    (b : Ω → Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : Ω → (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ε : Ω → Mode → ℝ)
    (one : Ω → BoundedFreeSystem (EuclideanSpace ℂ Mode))
    (many : Ω → BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ s i, K s (b s i) = (ε s i : ℂ) • b s i)
    (hOne : ∀ s, (one s).hamiltonian.1 =
      Common.finiteHilbertOperatorAlgEquiv ((b s).repr.conjAlgEquiv ℂ (K s)))
    (hMany : ∀ s, (many s).hamiltonian.1 = AlgebraicFock.finiteHilbertDgamma (b s) (K s))
    (hh : ∀ s, (many s).hbar = (one s).hbar)
    (g : Ω → Common.NumberConservingVertexLabel Mode r → ℂ)
    (h₀ : ∀ s, IsSelfAdjoint (peierlsCouplingHamiltonian (b s) (K s) μ (g s) 0))
    (hr : 0 < radius) (hgap : ∀ s i j, ε s i ≠ ε s j → 2 * radius < |ε s i - ε s j|)
    (hl : ∀ s i, lower ≤ ε s i - radius) (hu : ∀ s i, ε s i + radius ≤ upper) :
    let j (s : Ω) (d : E →ₗ[ℝ] ℝ) := Common.finiteHilbertOperatorAlgEquiv
      ((b s).repr.conjAlgEquiv ℂ (LinearMap.oneParticleDirectionalCurrent
        geometry ((one s).hbar : ℂ) (q : ℂ) (K s) d))
    Tendsto (fun x => ∑ s, w s *
      ((finiteVolumeConductivityFromVectorPotential vol 0 (η x)
        (PowerSeries.constantCoeff (PowerSeries.taylorSeries
          (peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q (one s).hbar (g s)
            (Complex.ofReal ((one s).hbar * 0) + Complex.I *
              Complex.ofReal ((one s).hbar * η x)))))).re -
        bastinStredaTraceConductivityPrefactor (one s).hbar / vol.volume *
          (regularizedTracedBastinEnergyIntegral (one s).hamiltonian.1
            (j s measured) (j s source) (Γ x) lower upper
            (fun u => (Common.thermalOccupation .fermion (fun v : ℝ => v - μ) β u : ℂ))).re))
      L (nhds 0) := by
  intro j
  have hlim := tendsto_finiteWeightedSum_freePeierlsConductivity_sub_bastin
    L η Γ hη hΓ vol w β μ q lower upper radius b geometry measured source K ε
    one many hK hOne hMany hh hr hgap hl hu
  apply hlim.congr'
  filter_upwards [hη.eventually self_mem_nhdsWithin] with x hx
  have hx' : 0 < η x := hx
  refine Finset.sum_congr rfl fun s _ => ?_
  have hrep := peierlsLiouvilleResponse_zero_eq_grandCanonicalCausal
    (b s) geometry measured source (K s) (ε s) β μ q 0 (η x) hx' (g s)
    (many s) (hK s) (hMany s) (h₀ s)
  dsimp only at hrep
  simp only [PowerSeries.constantCoeff_taylorSeries, ← hh s, hrep, j]

end BastinBoundary

end
end SecondQuantization.Fermionic.Transport
