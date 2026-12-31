import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.PeierlsChannel
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticLiouville
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.QuadraticResponse

set_option linter.style.header false

/-!
# Chemical-potential shifts of the finite quadratic Peierls response

The interacting Peierls response evolves the current under the physical Hamiltonian
and normalizes the Gibbs state with `H − μN`. At zero coupling this state has explicit
occupation weights, giving the quadratic response used in the Bastin comparison.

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
open AlgebraicFock (finiteHilbertDgamma finiteHilbertDgamma_basisState_of_eigenbasis)
open scoped BigOperators

noncomputable section

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode]
  [AddCommGroup E] [Module ℝ E] {r : ℕ}

local notation "Fock" => Common.FiniteHilbertFock (Occupation Mode)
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
  let en := Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ
  have henergy (n : Occupation Mode) : (H.1 : Fock →ₗ[ℂ] Fock) (B n) = (en n : ℂ) • B n := by
    change H.1 (B n) = (Common.grandCanonicalEnergy ε μ n : ℂ) • B n
    rw [hH, Common.grandCanonicalEnergy_eq_shifted]
    change finiteHilbertDgamma b L (B n) = (fermionEnergy ξ n : ℂ) • B n
    simp only [B, OrthonormalBasis.coe_toHilbertBasis, ← Common.finiteHilbertBasisState.eq_def,
      fermionEnergy_eq_sum, Complex.ofReal_sum]
    exact finiteHilbertDgamma_basisState_of_eigenbasis b L (fun i => (ξ i : ℂ)) hξ n
  exact gibbsState_eq_eigenbasisGibbsDensityOperator H β B en
    (eigenbasisGibbsSummable_of_finite en β) henergy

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
    (hH : unshifted.hamiltonian.1 = finiteHilbertDgamma b K) :
    let hbar := unshifted.hbar
    let channel := peierlsResponseChannel b geometry measured source K hbar q
    peierlsLiouvilleResponse b geometry measured source K β μ q hbar g
        (Complex.ofReal (hbar * ω) + Complex.I * Complex.ofReal (hbar * η)) 0 =
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup unshifted) unshifted.hbar
        (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation ω η
        (adiabaticIntegrable_of_bounded_pos unshifted _ _ _ ω η hη).lag := by
  intro hbar channel
  have hquad (ν : ℝ) : peierlsCouplingHamiltonian b K ν g 0 =
      finiteHilbertDgamma b (K - (ν : ℂ) • LinearMap.id) := by
    simp only [peierlsCouplingHamiltonian, zero_smul, add_zero]
    rfl
  have hphys : peierlsCouplingHamiltonian b K 0 g 0 = unshifted.hamiltonian.1 := by
    rw [hquad, Complex.ofReal_zero, zero_smul, sub_zero, hH]
  have h₀ : IsSelfAdjoint (peierlsCouplingHamiltonian b K μ g 0) := by
    rw [isSelfAdjoint_peierlsCouplingHamiltonian_iff, hphys]
    exact unshifted.hamiltonian.2
  have hstate := gibbsState_eq_finiteGrandCanonicalGibbsDensityOperator b K ε β μ hK
    ⟨_, h₀⟩ (hquad μ)
  have hphysical : (⟨_, isSelfAdjoint_peierlsCouplingHamiltonian_iff.mp h₀⟩ : Observable Fock) =
      unshifted.hamiltonian := Subtype.ext hphys
  have hf := peierlsLiouvilleResponse_ofReal_eq_causal b geometry measured source K
    β μ q hbar unshifted.hbar_pos g 0 ω η hη (by simpa only [Complex.ofReal_zero] using h₀)
  simp only [Complex.ofReal_zero] at hf
  exact hf.trans (congrArg₂ (fun H (ρ : DensityOperator Fock) =>
    let system : BoundedFreeSystem Fock := ⟨H, hbar, unshifted.hbar_pos⟩
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) hbar ρ.expectation ω η
      (adiabaticIntegrable_of_bounded_pos system _ _ _ ω η hη).lag) hphysical hstate)

section BastinBoundary

open QuantumTheory.Transport Filter
open scoped Topology

/-- The actual order-zero coupling coefficient reaches the total fixed-volume
one-particle Bastin trace along independent positive regulator paths. The
quadratic theorem is applied to the same states after the neutral-orbit
chemical-potential comparison, with no assumption at zero switching. -/
theorem tendsto_finiteWeightedSum_peierlsLiouvilleConstantCoeff_sub_bastin
    {Ω α : Type*} [Fintype Ω] (L : Filter α) (η Γ : α → ℝ)
    (hpos : ∀ x, 0 < η x) (hη : Tendsto η L (nhdsWithin 0 (Set.Ioi 0)))
    (hΓpos : ∀ x, 0 < Γ x) (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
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
    (hr : 0 < radius) (hgap : ∀ s i j, ε s i ≠ ε s j → 2 * radius < |ε s i - ε s j|)
    (hl : ∀ s i, lower ≤ ε s i - radius) (hu : ∀ s i, ε s i + radius ≤ upper) :
    let j (s : Ω) (d : E →ₗ[ℝ] ℝ) := Common.finiteHilbertOperatorAlgEquiv
      ((b s).repr.conjAlgEquiv ℂ (LinearMap.oneParticleDirectionalCurrent
        geometry ((one s).hbar : ℂ) (q : ℂ) (K s) d))
    Tendsto (fun x => ∑ s, w s *
      ((finiteVolumeConductivityFromVectorPotential vol 0 (η x) (Or.inr (hpos x).ne')
        (PowerSeries.constantCoeff (PowerSeries.taylorSeries
          (peierlsLiouvilleResponse (b s) geometry measured source (K s) β μ q (one s).hbar (g s)
            (Complex.ofReal ((one s).hbar * 0) + Complex.I *
              Complex.ofReal ((one s).hbar * η x)))))).re -
        bastinStredaTraceConductivityPrefactor (one s).hbar / vol.volume *
          (regularizedTracedBastinEnergyIntegral (one s).hamiltonian.1
            (j s measured) (j s source) (Γ x) lower upper
            (fun u => (Common.thermalOccupation .fermion (fun v : ℝ => v - μ) β u : ℂ))
            (one s).hamiltonian.2 (hΓpos x) (intervalIntegrable_fermiWeight β μ lower upper)).re))
      L (nhds 0) := by
  intro j
  have hlim := tendsto_finiteWeightedSum_freePeierlsConductivity_sub_bastin
    L η Γ hpos hη hΓpos hΓ vol w β μ q lower upper radius b geometry measured source K ε
    one many hK hOne hMany hh hr hgap hl hu
  apply hlim.congr'
  filter_upwards [hη.eventually self_mem_nhdsWithin] with x hx
  have hx' : 0 < η x := hx
  refine Finset.sum_congr rfl fun s _ => ?_
  have hrep := peierlsLiouvilleResponse_zero_eq_grandCanonicalCausal
    (b s) geometry measured source (K s) (ε s) β μ q 0 (η x) hx' (g s)
    (many s) (hK s) (hMany s)
  dsimp only at hrep
  simp only [PowerSeries.constantCoeff_taylorSeries, ← hh s, hrep, j]

end BastinBoundary

end
end SecondQuantization.Fermionic.Transport
