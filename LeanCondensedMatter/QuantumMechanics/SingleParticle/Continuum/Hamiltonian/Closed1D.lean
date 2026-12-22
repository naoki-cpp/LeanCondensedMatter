import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Regularity1D
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-!
# Closed Schrödinger Hamiltonian on the explicit `H²` domain

The canonical `H²` Laplacian is closed: its graph is the equality locus of two continuous
maps into tempered distributions. Maximal-domain regularity proves the converse graph inclusion.
The bounded-potential Schrödinger graph is a continuous preimage of this closed graph.

For nonzero kinetic coefficient `κ`, graph membership for

`H = -κ Δ + V`

is characterized entirely in tempered distributions by

`ι(y - Vx) = -κ Δ ι(x)`.

The converse direction uses this equation to exhibit an `L²` representative of the distributional
Laplacian; maximal-domain regularity then recovers `x ∈ H²`. The map `(x,y) ↦ (x,(y - Vx)/(-κ))`
is continuous, so pulling back the Laplacian graph preserves closedness.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory SchwartzMap Laplacian LineDeriv

/-- The graph of the canonical Laplacian is exactly the distributional Laplacian equation. -/
theorem mem_continuumH2LaplacianPMap1D_graph_iff
    (z : ContinuumL2Wavefunction1D × ContinuumL2Wavefunction1D) :
    z ∈ continuumH2LaplacianPMap1D.graph ↔
      l2ToTemperedDistribution1D z.2 = Δ (l2ToTemperedDistribution1D z.1) := by
  rw [LinearPMap.mem_graph_iff']
  constructor
  · rintro ⟨ψ, rfl⟩
    exact l2ToTemperedDistribution1D_continuumH2Laplacian1D ψ
  · intro hz
    have hdomain := (mem_continuumH2Domain1D_iff_exists_laplacian z.1).mpr ⟨z.2, hz⟩
    refine ⟨⟨z.1, hdomain⟩, Prod.ext rfl ?_⟩
    exact l2ToTemperedDistribution1D_injective
      ((l2ToTemperedDistribution1D_continuumH2Laplacian1D ⟨z.1, hdomain⟩).trans hz.symm)

/-- The distributional Laplacian on the full `H²` domain is closed. -/
theorem continuumH2LaplacianPMap1D_isClosed : continuumH2LaplacianPMap1D.IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph :
      (continuumH2LaplacianPMap1D.graph :
        Set (ContinuumL2Wavefunction1D × ContinuumL2Wavefunction1D)) =
        {z | l2ToTemperedDistribution1D z.2 = Δ (l2ToTemperedDistribution1D z.1)} := by
    ext z
    exact mem_continuumH2LaplacianPMap1D_graph_iff z
  rw [hgraph]
  apply isClosed_eq
  · exact l2ToTemperedDistribution1D.continuous.comp (by fun_prop)
  · have hcont :
        Continuous (fun z : ContinuumL2Wavefunction1D × ContinuumL2Wavefunction1D =>
          (LineDeriv.laplacianCLM ℂ ℝ 𝓢'(ℝ, ℂ))
            (l2ToTemperedDistribution1D z.1)) := by
      fun_prop
    simpa only [TemperedDistribution.laplacianCLM_apply] using hcont

/-- The `L²` Hamiltonian value represents the expected distributional Schrödinger action. -/
theorem l2ToTemperedDistribution1D_continuumSchrodingerHamiltonian1D
    (κ : ℝ) (potential : ContinuumLInfMultiplier1D) (ψ : continuumH2Domain1D) :
    l2ToTemperedDistribution1D (continuumSchrodingerHamiltonian1D κ potential ψ) =
      -(κ : ℂ) • Δ (l2ToTemperedDistribution1D (ψ : ContinuumL2Wavefunction1D)) +
        l2ToTemperedDistribution1D
          (l2MultiplicationOperator1D potential (ψ : ContinuumL2Wavefunction1D)) := by
  rw [continuumSchrodingerHamiltonian1D_apply, map_add, map_smul,
    l2ToTemperedDistribution1D_continuumH2Laplacian1D]

-- Removing the bounded potential and dividing by the nonzero kinetic coefficient
-- pulls the distributional Hamiltonian equation back to the existing Laplacian graph.
private theorem mem_rescaled_laplacian_graph_iff
    (κ : ℝ) (potential : ContinuumLInfMultiplier1D) (hκ : κ ≠ 0)
    (z : ContinuumL2Wavefunction1D × ContinuumL2Wavefunction1D) :
    (z.1, (-(κ : ℂ))⁻¹ • (z.2 - l2MultiplicationOperator1D potential z.1)) ∈
        continuumH2LaplacianPMap1D.graph ↔
      l2ToTemperedDistribution1D (z.2 - l2MultiplicationOperator1D potential z.1) =
        -(κ : ℂ) • Δ (l2ToTemperedDistribution1D z.1) := by
  rw [mem_continuumH2LaplacianPMap1D_graph_iff, map_smul,
    inv_smul_eq_iff₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hκ))]

/-- For nonzero kinetic coefficient, graph membership is equivalent to the distributional
Schrödinger equation. The equation itself recovers the `H²` domain in the reverse direction. -/
theorem mem_continuumSchrodingerHamiltonian1D_graph_iff
    (κ : ℝ) (potential : ContinuumLInfMultiplier1D) (hκ : κ ≠ 0)
    (z : ContinuumL2Wavefunction1D × ContinuumL2Wavefunction1D) :
    z ∈ (continuumSchrodingerHamiltonian1D κ potential).graph ↔
      l2ToTemperedDistribution1D
          (z.2 - l2MultiplicationOperator1D potential z.1) =
        -(κ : ℂ) • Δ (l2ToTemperedDistribution1D z.1) := by
  constructor
  · intro hz
    rw [LinearPMap.mem_graph_iff] at hz
    obtain ⟨ψ, hx, hy⟩ := hz
    have hH := l2ToTemperedDistribution1D_continuumSchrodingerHamiltonian1D κ potential ψ
    rw [← hx, ← hy, map_sub, hH, add_sub_cancel_right]
  · intro hz
    obtain ⟨ψ, hx, hy⟩ := (LinearPMap.mem_graph_iff _).mp
      ((mem_rescaled_laplacian_graph_iff κ potential hκ z).mpr hz)
    exact (LinearPMap.mem_graph_iff _).mpr ⟨ψ, hx, by
      rw [continuumSchrodingerHamiltonian1D_apply, hy, hx,
        smul_inv_smul₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hκ)), sub_add_cancel]⟩

/-- The one-dimensional Schrödinger Hamiltonian with an essentially bounded potential is closed on
`H²(ℝ)` whenever the kinetic coefficient is nonzero. -/
theorem continuumSchrodingerHamiltonian1D_isClosed
    (κ : ℝ) (potential : ContinuumLInfMultiplier1D) (hκ : κ ≠ 0) :
    (continuumSchrodingerHamiltonian1D κ potential).IsClosed := by
  let T (z : ContinuumL2Wavefunction1D × ContinuumL2Wavefunction1D) :=
    (z.1, (-(κ : ℂ))⁻¹ • (z.2 - l2MultiplicationOperator1D potential z.1))
  have hgraph : ((continuumSchrodingerHamiltonian1D κ potential).graph : Set _) =
      T ⁻¹' (continuumH2LaplacianPMap1D.graph : Set _) :=
    Set.ext fun z => (mem_continuumSchrodingerHamiltonian1D_graph_iff κ potential hκ z).trans
      (mem_rescaled_laplacian_graph_iff κ potential hκ z).symm
  rw [LinearPMap.IsClosed, hgraph]
  exact continuumH2LaplacianPMap1D_isClosed.preimage (by dsimp [T]; fun_prop)

/-- Real bounded scalar-potential specialization of closedness. -/
theorem continuumRealPotentialSchrodingerHamiltonian1D_isClosed
    (κ : ℝ) (potential : ℝ → ℝ)
    (hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ))
    (hκ : κ ≠ 0) :
    (continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential).IsClosed :=
  continuumSchrodingerHamiltonian1D_isClosed
    κ (realLInfMultiplier1D potential hpotential) hκ

end
end Continuum
end SingleParticle
end QuantumMechanics
