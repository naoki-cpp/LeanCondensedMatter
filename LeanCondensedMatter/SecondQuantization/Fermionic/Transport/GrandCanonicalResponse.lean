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

The density convention is Dereziński, arXiv:math-ph/0511030, Eq. (96),
with the grand-canonical one-particle weight; Sec. 11.1 distinguishes
that occupation weight from the real-time generator.
-/

namespace SecondQuantization.Fermionic.Transport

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
  let B : HilbertBasis (Occupation Mode) ℂ Fock := Common.finiteHilbertBasis
  have hξ (i : Mode) : L (b i) = (ξ i : ℂ) • b i := by
    change K (b i) - (μ : ℂ) • b i = _
    rw [hK, show (ξ i : ℂ) = (ε i : ℂ) - (μ : ℂ) from Complex.ofReal_sub _ _, sub_smul]
  have hdiag₀ : AlgebraicFock.occupationConjugate b (AlgebraicFock.dGamma (Site →₀ ℂ) L) =
      freeHamiltonian ξ := by
    rw [occupationConjugate_dGamma_eq_diagonalOperator b L (fun i => (ξ i : ℂ)) hξ]
    simp only [freeHamiltonian, fermionEnergy_eq_sum, Complex.ofReal_sum]
  have hdiag : H.1 = Common.finiteHilbertOperatorAlgEquiv (freeHamiltonian ξ) :=
    hH.trans (congrArg (fun T : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode =>
      Common.finiteHilbertOperatorAlgEquiv T) hdiag₀)
  let en := Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ
  have henergy (n : Occupation Mode) : (H.1 : Fock →ₗ[ℂ] Fock) (B n) = (en n : ℂ) • B n := by
    change H.1 (B n) = _
    simp only [hdiag, B, Common.finiteHilbertBasis_apply, Common.finiteHilbertOperator_basisState,
      freeHamiltonian_basisState, map_smul, Common.finiteHilbertFockEquiv_basisState, en,
      Common.grandCanonicalEnergy_eq_shifted]
    rfl
  exact gibbsState_eq_eigenbasisGibbsDensityOperator H β B en
    (eigenbasisGibbsSummable_of_finite en β) henergy

private theorem commute_finiteHilbertDgamma_id
    (b : Module.Basis Mode ℂ (Site →₀ ℂ)) (X : One) :
    Commute (finiteHilbertDgamma b LinearMap.id) (finiteHilbertDgamma b X) := by
  apply sub_eq_zero.mp
  change ⁅finiteHilbertDgamma b LinearMap.id, finiteHilbertDgamma b X⁆ = 0
  rw [← (finiteHilbertDgamma b).map_lie]
  change finiteHilbertDgamma b (LinearMap.id * X - X * LinearMap.id) = 0
  simp only [← Module.End.one_eq_id, one_mul, mul_one, sub_self, map_zero]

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
  have hQA : Commute (Q (-t)) A := by
    unfold Q LinearPMap.boundedEvolution
    exact ((hCA.smul_left _).smul_left _).exp_left
  have hQ : Q (-t) * Q t = 1 := by
    unfold Q
    rw [← LinearPMap.boundedEvolution_add, neg_add_cancel, LinearPMap.boundedEvolution_zero]
  rw [heisenbergEvolution_freePropagatorGroup_apply, heisenbergEvolution_freePropagatorGroup_apply,
    hneg, hpos]
  change P (-t) * Q (-t) * A * (Q t * P t) = P (-t) * A * P t
  calc
    _ = P (-t) * (Q (-t) * A) * (Q t * P t) := by simp only [mul_assoc]
    _ = P (-t) * A * (Q (-t) * Q t) * P t := by rw [hQA.eq]; simp only [mul_assoc]
    _ = _ := by rw [hQ, mul_one]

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
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup unshifted) hbar
        (finiteGrandCanonicalGibbsDensityOperator ε β μ).toNormalizedFunctional ω η := by
  intro hbar channel
  let shifted : BoundedFreeSystem Fock := ⟨⟨_, h₀⟩, hbar, unshifted.hbar_pos⟩
  let d := finiteHilbertDgamma b
  let C : Op := -((μ : ℂ) • d LinearMap.id)
  have hshift : shifted.hamiltonian.1 = d (K - (μ : ℂ) • LinearMap.id) := by
    change peierlsCouplingHamiltonian b K μ g 0 = _
    calc
      _ = Common.finiteHilbertOperatorAlgEquiv (AlgebraicFock.occupationConjugate b
          (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id))) := by
        simp only [peierlsCouplingHamiltonian, zero_smul, add_zero]
      _ = _ := rfl
  have hstate : gibbsState shifted.hamiltonian β = finiteGrandCanonicalGibbsDensityOperator ε β μ :=
    gibbsState_eq_finiteGrandCanonicalGibbsDensityOperator b K ε β μ hK shifted.hamiltonian hshift
  have hsum : shifted.hamiltonian.1 = unshifted.hamiltonian.1 + C := by
    rw [hshift, hH, map_sub, map_smul, sub_eq_add_neg]
  have hC (X : One) : Commute C (d X) :=
    ((commute_finiteHilbertDgamma_id b X).smul_left (μ : ℂ)).neg_left
  have horbit (X : One) (t : ℝ) :
      heisenbergEvolution (freePropagatorGroup shifted) t (d X) =
        heisenbergEvolution (freePropagatorGroup unshifted) t (d X) :=
    heisenbergEvolution_eq_of_commutingShift shifted unshifted rfl C (d X)
      hsum (by rw [hH]; exact hC K) (hC X) t
  have hf := peierlsLiouvilleResponse_ofReal_eq_causal b geometry measured source K
    β μ q hbar unshifted.hbar_pos g 0 ω η hη (by simpa only [Complex.ofReal_zero] using h₀)
  simp only [Complex.ofReal_zero] at hf
  change _ = channel.infiniteTimeAdiabaticResponse (freePropagatorGroup shifted)
    hbar (gibbsState shifted.hamiltonian β).toNormalizedFunctional ω η at hf
  rw [hf, hstate]
  unfold ResponseChannel.infiniteTimeAdiabaticResponse
  apply congrArg (· + (finiteGrandCanonicalGibbsDensityOperator ε β μ).toNormalizedFunctional
    channel.observableVariation)
  apply congrArg (fun f : ℝ → ℂ => infiniteTimeAdiabaticTransform f ω η)
  funext t
  let J := LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K
  have hA : heisenbergEvolution (freePropagatorGroup shifted) t channel.measured =
      heisenbergEvolution (freePropagatorGroup unshifted) t channel.measured :=
    horbit (J measured) t
  have hB : heisenbergEvolution (freePropagatorGroup shifted) 0 channel.source =
      heisenbergEvolution (freePropagatorGroup unshifted) 0 channel.source :=
    horbit (J source) 0
  simp only [commutatorSusceptibility, hA, hB]

end
end SecondQuantization.Fermionic.Transport
