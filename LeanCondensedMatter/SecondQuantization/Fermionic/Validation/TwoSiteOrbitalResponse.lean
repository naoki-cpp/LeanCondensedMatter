import LeanCondensedMatter.Models.OrbitalTransport.TwoSite
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Free
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Channel
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Bounded fermionic Kubo response for the two-site internal-orbital model

The four one-particle basis labels are (0,p_x), (0,p_y), (1,p_x), (1,p_y).
The existing matrix-to-Hilbert-space representation is lifted by
`finiteSecondQuantization` on the full 16-dimensional fermionic Fock space.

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

open _root_.SecondQuantization.Fermionic.AlgebraicFock
open QuantumTheory.LinearResponse
open QuantumTheory.Models.OrbitalTransport.TwoSite

noncomputable section

/-- Full finite fermionic Fock space for four spinless orbital modes. -/
abbrev OrbitalFock := Common.FiniteHilbertFock (Occupation (Fin 4))

/-- Canonical finite free dynamics of the same orbital Hamiltonian with ℏ=1. -/
noncomputable def orbitalFreeSystem (Δ hoppingStrength : ℝ) :
    BoundedFreeSystem OrbitalFock := by
  let A := (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (hamiltonian Δ hoppingStrength)
  have hA : IsSelfAdjoint A := by
    apply IsSelfAdjoint.map (Matrix.toEuclideanCLM :
      OrbitalMatrix ≃⋆ₐ[ℂ] (OneParticleSpace →L[ℂ] OneParticleSpace))
    exact (hamiltonian_isHermitian Δ hoppingStrength).isSelfAdjoint
  have hstar : star (finiteSecondQuantization A) = finiteSecondQuantization (star A) :=
    star_finiteHilbertOperator_dGamma (Common.finiteHilbertOrthonormalBasis (Config := Fin 4)) A
  exact ⟨⟨finiteSecondQuantization A, by rw [isSelfAdjoint_iff, hstar, hA.star_eq]⟩, 1, by norm_num⟩

/-- A concrete mixed orbital-flux / charge-source causal response channel.
Its fixed measured observable has no explicit source/contact variation by
construction; a Peierls-dependent measured orbital flux requires another channel. -/
noncomputable def orbitalChargeResponseChannel (hoppingStrength : ℝ) :
    ResponseChannel OrbitalFock :=
  ResponseChannel.fixed
    (finiteSecondQuantization ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (outgoingBondFlux hoppingStrength 0)))
    (finiteSecondQuantization ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (chargeBondSource hoppingStrength)))

end
end SecondQuantization.Fermionic.Validation.TwoSiteOrbitalResponse
