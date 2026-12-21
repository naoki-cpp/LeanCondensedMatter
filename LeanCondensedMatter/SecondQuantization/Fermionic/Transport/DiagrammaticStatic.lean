import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticResponse

set_option linter.style.header false

/-!
# Static Matsubara response for finite exact-difference Peierls sources

The general equal-energy thermal term of
[Watzenböck et al., Eqs. (27), (30)–(31)](https://arxiv.org/pdf/2112.02903#page=9)
vanishes for a free exact-difference Peierls current in the matching hopping
eigenbasis. This uses the current's energy factor, not the vanishing Lehmann
residue. The mixed contact of
[Nourafkan–Tremblay, Eqs. (11)–(12), (14)](https://arxiv.org/pdf/1807.03852#page=4)
is still present and cancels the static table response by a separate identity.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory.LinearResponse

noncomputable section

variable {Site Mode E : Type*} [Fintype Mode] [AddCommGroup E] [Module ℝ E] {r : ℕ}

/-- A canonical free Peierls current vanishes on the whole equal-energy block,
including its off-diagonal entries. Therefore the free bilinear particle-hole
covariance of the two Peierls vertices does not contribute at zero Matsubara
index in the hopping eigenbasis. -/
theorem freePeierlsConductivityTable_zeroModeCovariance_eq_zero
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ)
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i) :
    let T := freePeierlsConductivityTable b geometry measured source K ε β μ q hbar
    freeBilinearZeroModeCovariance ε β μ T.lehmann.matrixA T.lehmann.matrixB = 0 := by
  classical
  dsimp only [freeBilinearZeroModeCovariance]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split
  next he =>
    have hA : (freePeierlsConductivityTable b geometry measured source K ε β μ q hbar).lehmann.matrixA i j = 0 := by
      change b.repr (LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ)
        K measured (b j)) i = 0
      rw [peierlsCurrent_energy_entry b geometry measured K ε hbar q hK i j, he, sub_self,
        mul_zero, zero_mul]
    rw [hA, zero_mul, zero_mul]
  next => rfl

variable [LinearOrder Mode]

/-- At zero interaction coupling, the thermal response of the canonical Peierls
vertices in a hopping eigenbasis uses the same finite table plus mixed contact
at every integer Matsubara index, including zero. This is a raw response,
before dividing by the electric-field frequency factor. -/
theorem peierlsThermalResponse_zero_eq_finiteTable_of_eigenbasis
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) (hβ : 0 < β) (m : ℤ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i) :
    let T := freePeierlsConductivityTable b geometry measured source K ε β μ q hbar
    let ν := 2 * Real.pi * (m : ℝ) / β
    peierlsThermalResponse b geometry measured source K ε β μ q hbar m g 0 =
      finiteLehmannTableComplexEnergyResponse T.lehmann (Complex.I * (ν : ℂ)) + T.contact := by
  dsimp only
  rw [peierlsThermalResponse_zero_eq_finiteTable_add_zeroMode
    b geometry measured source K ε β μ q hbar hβ m g,
    freePeierlsConductivityTable_zeroModeCovariance_eq_zero
      b geometry measured source K ε β μ q hbar hK, mul_zero, add_zero]

/-- With exact site-coordinate differences the zero Matsubara component
of the free thermal response (including the actual mixed contact) is zero.
No zero-rate conductivity or interacting Ward identity is asserted. -/
theorem peierlsThermalResponse_zero_static_eq_zero
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) (hβ : 0 < β) (hhbar : hbar ≠ 0)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i) :
    peierlsThermalResponse b geometry measured source K ε β μ q hbar 0 g 0 = 0 := by
  let T := freePeierlsConductivityTable b geometry measured source K ε β μ q hbar
  have h := freePeierlsConductivityTable_static_add_contact
    b geometry measured source K ε β μ q hbar hhbar hK
  change finiteLehmannTableResponse hbar 0 0 T.lehmann + T.contact = 0 at h
  rw [finiteLehmannTableResponse_eq_complexEnergyResponse hbar 0 0 _ hhbar] at h
  rw [peierlsThermalResponse_zero_eq_finiteTable_of_eigenbasis
    b geometry measured source K ε β μ q hbar hβ 0 g hK]
  simpa only [Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_add] using h

end

end SecondQuantization.Fermionic.Transport
