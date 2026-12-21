import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.GrandCanonicalResponse

set_option linter.style.header false

/-!
# The free Peierls coupling coefficient at the Bastin boundary

At every fixed positive switching rate, the constant coupling coefficient of
the finite Peierls Liouville germ is the actual quadratic causal channel.
The finite weighted sum therefore obeys the existing total Bastin comparison
along independently vanishing switching rates and resolvent widths. The
matching state, source, and contact are retained in each sample before
averaging. This does not identify the Taylor parameter with disorder strength
or assert equality at finite broadening, positive-order interacting Bastin
coefficients, or a thermodynamic limit.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.LinearResponse QuantumTheory.Transport Filter
open scoped Topology BigOperators

noncomputable section

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode]
  [AddCommGroup E] [Module ℝ E] {r : ℕ}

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
  rw [hh s] at hrep
  simp only [PowerSeries.constantCoeff_taylorSeries, hrep, hh s, j]

end
end SecondQuantization.Fermionic.Transport
