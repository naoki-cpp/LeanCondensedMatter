import LeanCondensedMatter.Math.OperatorTheory.Unbounded.Adjoint
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.L2.Multiplication1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.LaplacianSelfAdjoint1D
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Self-adjointness of the one-dimensional bounded-potential Schrödinger Hamiltonian

This module proves self-adjointness of

`H = -κ Δ + V`

for nonzero real `κ` and an essentially bounded real multiplication potential `V`.
Symmetry on the stated `H²(ℝ)` domain does not require `κ ≠ 0`. For the general
distinction between symmetry and domain-preserving self-adjointness under a
bounded symmetric perturbation, see [Teschl, §6.1, Theorem 6.4](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=147).

For a vector `u` in the adjoint domain of `H`, the adjoint relation supplies an `L²`
representative of `H†u`. Subtracting the bounded symmetric potential contribution and dividing by
`-κ` yields the corresponding adjoint-domain witness for the free Laplacian. Free-Laplacian
self-adjointness then forces `u ∈ H²`, providing the reverse domain inclusion required by the
self-adjointness criterion.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory InnerProductSpace

/-- The real-potential Schrödinger Hamiltonian is symmetric on its explicit `H²(ℝ)` domain. -/
theorem continuumRealPotentialSchrodingerHamiltonian1D_isFormalAdjoint
    (κ : ℝ) (potential : ℝ → ℝ)
    (hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ)) :
    (continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential).IsFormalAdjoint
      (continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential) := by
  intro ψ φ
  change continuumH2Domain1D at ψ φ
  change
    inner ℂ
        (-(κ : ℂ) • continuumH2LaplacianPMap1D ψ +
          l2MultiplicationOperator1D (realLInfMultiplier1D potential hpotential)
            (ψ : ContinuumL2Wavefunction1D))
        (φ : ContinuumL2Wavefunction1D) =
      inner ℂ
        (ψ : ContinuumL2Wavefunction1D)
        (-(κ : ℂ) • continuumH2LaplacianPMap1D φ +
          l2MultiplicationOperator1D (realLInfMultiplier1D potential hpotential)
            (φ : ContinuumL2Wavefunction1D))
  rw [inner_add_left, inner_add_right]
  congr 1
  · rw [inner_smul_left, inner_smul_right, continuumH2Laplacian1D_symmetric]
    simp
  · exact realL2MultiplicationOperator1D_symmetric potential hpotential
      (ψ : ContinuumL2Wavefunction1D) (φ : ContinuumL2Wavefunction1D)

/-- For nonzero kinetic coefficient and bounded real potential, every vector in the adjoint domain
of `H = -κ Δ + V` already belongs to the explicit `H²(ℝ)` domain. -/
theorem continuumRealPotentialSchrodingerHamiltonian1D_adjoint_domain_le
    (κ : ℝ) (potential : ℝ → ℝ)
    (hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ))
    (hκ : κ ≠ 0) :
    (continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential).adjoint.domain ≤
      continuumH2Domain1D := by
  intro u hu
  apply continuumH2LaplacianPMap1D_adjoint_domain_le
  let H := continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
  let M := l2MultiplicationOperator1D (realLInfMultiplier1D potential hpotential)
  let uAdj : H.adjoint.domain := ⟨u, hu⟩
  let wH : ContinuumL2Wavefunction1D := H.adjoint uAdj
  apply LinearPMap.mem_adjoint_domain_of_exists
  refine ⟨-((κ : ℂ)⁻¹) • (wH - M u), ?_⟩
  intro ψ
  have hadj :=
    LinearPMap.adjoint_isFormalAdjoint (T := H) (continuumSobolevDomain1D_dense 2)
      uAdj ψ
  change
    inner ℂ wH (ψ : ContinuumL2Wavefunction1D) =
      inner ℂ u
        (-(κ : ℂ) • continuumH2LaplacianPMap1D ψ +
          M (ψ : ContinuumL2Wavefunction1D)) at hadj
  have hM :
      inner ℂ (M u) (ψ : ContinuumL2Wavefunction1D) =
        inner ℂ u (M (ψ : ContinuumL2Wavefunction1D)) := by
    simpa [M] using
      realL2MultiplicationOperator1D_symmetric potential hpotential u
        (ψ : ContinuumL2Wavefunction1D)
  change
    inner ℂ (-((κ : ℂ)⁻¹) • (wH - M u)) (ψ : ContinuumL2Wavefunction1D) =
      inner ℂ u (continuumH2LaplacianPMap1D ψ)
  rw [inner_smul_left, inner_sub_left]
  simp only [map_neg, map_inv₀, Complex.conj_ofReal,
    continuumH2LaplacianPMap1D_domain, neg_mul]
  rw [hadj, hM, inner_add_right, inner_smul_right]
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  field_simp [hκc]
  ring

/-- The one-dimensional Schrödinger Hamiltonian with nonzero real kinetic coefficient and bounded
real scalar potential is self-adjoint on the explicit `H²(ℝ)` domain. -/
theorem continuumRealPotentialSchrodingerHamiltonian1D_isSelfAdjoint
    (κ : ℝ) (potential : ℝ → ℝ)
    (hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ))
    (hκ : κ ≠ 0) :
    IsSelfAdjoint (continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential) := by
  apply (LinearPMap.isSelfAdjoint_iff_adjoint_domain_le_of_isFormalAdjoint
    (A := continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential)
    (continuumSobolevDomain1D_dense 2)
    (continuumRealPotentialSchrodingerHamiltonian1D_isFormalAdjoint κ potential hpotential)).mpr
  simpa only [continuumRealPotentialSchrodingerHamiltonian1D_domain] using
    continuumRealPotentialSchrodingerHamiltonian1D_adjoint_domain_le κ potential hpotential hκ

end
end Continuum
end SingleParticle
end QuantumMechanics
