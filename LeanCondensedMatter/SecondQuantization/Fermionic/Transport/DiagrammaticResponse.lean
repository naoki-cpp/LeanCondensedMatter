import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.BilinearObservable
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonGibbs
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.GeometricCurrent

set_option linter.style.header false

/-!
# Peierls response in fermionic diagram coordinates

The measured and source currents and mixed contact are the one-body
Peierls operators (Nourafkan–Tremblay, PRB 98, 165130 (2018),
Eqs. (11), (12), (14)), transported through the same chosen one-particle
basis. The interaction is source-independent here: this theorem does not
supply interaction-induced source vertices for a general quartic coupling.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory QuantumTheory.LinearResponse

noncomputable section

variable {Site Mode E : Type*} [LinearOrder Site] [Fintype Site]
  [LinearOrder Mode] [Fintype Mode] [AddCommGroup E] [Module ℝ E]

/-- For a source-independent interaction and the one-body Peierls vertices,
the positive Matsubara channel response is the connected two-insertion
thermal trace plus the normalized one-insertion contact. The one-particle
basis can be chosen configuration by configuration; the interacting
Hamiltonian and the Gibbs eigenbasis must match in these coordinates. -/
theorem integral_peierlsThermalTrace_eq_channelResponse
    {ι : Type*} [Finite ι] [Nonempty ι]
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q : ℝ) (hβ : 0 < β) (n : ℤ) (hn : 0 < n)
    (g : Common.QuarticVertexLabel Mode → ℂ) (lam : ℂ)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : system.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
        lam • Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let J := LinearMap.oneParticleDirectionalCurrent geometry (system.hbar : ℂ) (q : ℂ)
    let C := J (-(J K source)) measured
    let channel : ResponseChannel (Common.FiniteHilbertFock (Occupation Mode)) :=
      ⟨AlgebraicFock.finiteHilbertDgamma b (J K measured),
        AlgebraicFock.finiteHilbertDgamma b (J K source), AlgebraicFock.finiteHilbertDgamma b C⟩
    let energy := fermionEnergy (fun k => ε k - μ)
    let V := Common.fieldInteractionOn Finset.univ create annihilate Common.quarticLocalLeg g
    let A := bilinearObservableInsertion ε 0 (fun i j => b.repr (J K measured (b j)) i)
    let B := bilinearObservableInsertion ε 0 (fun i j => b.repr (J K source (b j)) i)
    let D := bilinearObservableInsertion ε 0 (fun i j => b.repr (C (b j)) i)
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      Common.analyticConnectedTwoInsertionTrace energy V (Common.finiteContinuousOperatorAlgEquiv A)
        (Common.finiteContinuousOperatorAlgEquiv B) β τ 0 lam) +
      Common.analyticNormalizedOneInsertionTrace energy V (Common.finiteContinuousOperatorAlgEquiv D) β lam =
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data) 0 (ν / system.hbar) := by
  have hdiag : AlgebraicFock.occupationConjugate b
      (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) =
      Finsupp.diagonalOperator (fun c => (fermionEnergy (fun k => ε k - μ) c : ℂ)) := by
    rw [AlgebraicFock.occupationConjugate_dGamma_eq_diagonalOperator b _
      (fun i => ((ε i - μ : ℝ) : ℂ))]
    · simp only [fermionEnergy_eq_sum, Complex.ofReal_sum]
    · intro i
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hK,
        Complex.ofReal_sub, sub_smul]
  rw [hdiag] at hH
  dsimp only
  apply Common.integral_analyticConnectedTwoInsertionTrace_add_oneInsertion_eq_channelResponse
    _ _ _ _ _ β hβ n hn lam system hH data hp
  all_goals exact finiteHilbertDgamma_eq_bilinearObservableInsertion_zero b _ ε

end

end SecondQuantization.Fermionic.Transport
