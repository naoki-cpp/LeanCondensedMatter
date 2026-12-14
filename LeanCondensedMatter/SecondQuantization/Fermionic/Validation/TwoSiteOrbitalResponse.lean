import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Models.OrbitalTransport.TwoSite
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Channel
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Bounded fermionic Kubo response for the two-site internal-orbital model

The four one-particle basis labels are (0,p_x), (0,p_y), (1,p_x), (1,p_y).
Each finite matrix is converted by `LinearMap.ofFiniteAmplitudes` and lifted by
`boundedOneBodyOperator` on the full 16-dimensional fermionic Fock space.

The Hamiltonian is the second quantization of the explicit two-site orbital
Hamiltonian, rather than an unrelated free propagator. A measured orbital bond
flux is paired with a charge bond-current source derived from the *same*
hopping Hamiltonian. The fixed-observable Kubo channel is a specific response
convention: it does not include the explicit Peierls derivative of a source-
dependent orbital current, and the response to vector potential must not be
called a physical DC orbital Hall conductivity without further contact, field
and geometry normalizations.
-/

namespace SecondQuantization.Fermionic.Validation.TwoSiteOrbitalResponse

open _root_.SecondQuantization.Fermionic.Lattice
open _root_.SecondQuantization.Fermionic.Transport
open QuantumTheory.LinearResponse
open QuantumTheory.Models.OrbitalTransport.TwoSite
open scoped BigOperators

noncomputable section

/-- Full finite fermionic Fock space for four spinless orbital modes. -/
abbrev OrbitalFock := Common.FiniteHilbertFock (Occupation (Fin 4))

/-- Canonical finite free dynamics of the same orbital Hamiltonian with ℏ=1. -/
noncomputable def orbitalFreeSystem (Δ hoppingStrength : ℝ) :
    BoundedFreeSystem OrbitalFock :=
  finiteHoppingFreeSystem (LinearMap.ofFiniteAmplitudes (hamiltonian Δ hoppingStrength))
    (isSelfAdjoint_boundedHoppingHamiltonian _ (by
      intro i j
      simpa only [LinearMap.ofFiniteAmplitudes_apply, Matrix.conjTranspose_apply] using
        congrArg (fun A : OrbitalMatrix => A j i)
          (hamiltonian_isHermitian Δ hoppingStrength).star_eq)) 1 (by norm_num)

/-- Reversing the bond reverses its bounded orbital current. -/
theorem boundedOrbitalBondFlux_reverse (hoppingStrength : ℝ) :
    boundedOneBodyOperator (LinearMap.ofFiniteAmplitudes (outgoingBondFlux hoppingStrength 1)) =
      -boundedOneBodyOperator (LinearMap.ofFiniteAmplitudes (outgoingBondFlux hoppingStrength 0)) := by
  rw [outgoingBondFlux_reverse, ← map_neg]
  congr 1
  apply Finsupp.basisSingleOne.ext
  intro j
  ext i
  change (LinearMap.ofFiniteAmplitudes (-outgoingBondFlux hoppingStrength 0)).amplitude i j =
    -(LinearMap.ofFiniteAmplitudes (outgoingBondFlux hoppingStrength 0)).amplitude i j
  simp only [LinearMap.ofFiniteAmplitudes_apply, Matrix.neg_apply]

/-- A concrete mixed orbital-flux / charge-source causal response channel.
Its fixed measured observable has no explicit source/contact variation by
construction; a Peierls-dependent measured orbital flux requires another channel. -/
noncomputable def orbitalChargeResponseChannel (hoppingStrength : ℝ) :
    ResponseChannel OrbitalFock :=
  ResponseChannel.fixed
    (boundedOneBodyOperator (LinearMap.ofFiniteAmplitudes (outgoingBondFlux hoppingStrength 0)))
    (boundedOneBodyOperator (LinearMap.ofFiniteAmplitudes (chargeBondSource hoppingStrength)))

end
end SecondQuantization.Fermionic.Validation.TwoSiteOrbitalResponse
