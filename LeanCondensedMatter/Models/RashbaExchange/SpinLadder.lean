import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Models.RashbaExchange.SpinTorque
import LeanCondensedMatter.Transport.Disorder.SCBA

set_option linter.style.header false

/-!
# Finite spin-current insertion in a conserving Rashba ladder

The same ensemble second moment is used in both SCBA self-energies and in the
retarded–advanced ladder. Spin-independent impurity matrices may mix arbitrary
momenta. The in-plane spin does not commute with the clean Hamiltonian: its
torque supplies the conventional z-spin current in the bare Ward insertion.
The spectral-separation term must be retained at finite broadening. This is
not an energy-integrated or zero-width DC spin Hall conductivity.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.SpinfulModes QuantumTheory.SpinHalf QuantumTheory.ConservationLaw
open QuantumTheory.Transport QuantumTheory.Transport.FiniteDisorderEnsemble
open SecondQuantization InternalSpace

noncomputable section

variable {Grid Ω : Type*} [Fintype Grid] [Fintype Ω]
local notation "Mode" => SpinfulMode Grid
local notation "F" => Common.finiteHilbertOperatorAlgEquiv (Config := Mode)

private theorem impurity_spin_commute (V : Matrix Grid Grid ℂ) (spinScale : ℝ) (direction : Fin 2) :
    Commute (F (Finsupp.blockDiagonalLinear ((Equiv.prodComm (Fin 2) Grid).trans toLex) (fun _ => V)))
      (F (spinOneBodyLinear (Site := Grid) spinScale (cartesianBasisVector (inPlanePauliAxis direction)))) := by
  exact (Finsupp.blockDiagonalLinear_commute_swap (toLex : Grid × Fin 2 ≃ Mode) V
    (spinMatrix spinScale (cartesianBasisVector (inPlanePauliAxis direction)))).map F

private theorem hilbert_spin_torque (params : HamiltonianParameters) (hm : params.effectiveMass ≠ 0)
    (hΔ : params.exchangeSplitting = 0) (momentum : Grid → ℝ × ℝ) (direction : Fin 2) (spinScale : ℝ) :
    let K := F (finiteRashbaMomentumHamiltonian params momentum)
    let Q := F (spinOneBodyLinear (Site := Grid) spinScale (cartesianBasisVector (inPlanePauliAxis direction)))
    K * Q - Q * K = (2 * Complex.I * params.effectiveMass * params.rashbaVelocity : ℂ) •
      F (conventionalCurrent (finiteRashbaMomentumVelocity params momentum direction)
        (spinOneBodyLinear spinScale (cartesianBasisVector .z))) := by
  let K := finiteRashbaMomentumHamiltonian params momentum
  let S := spinOneBodyLinear (Site := Grid) spinScale (cartesianBasisVector (inPlanePauliAxis direction))
  let J := conventionalCurrent (finiteRashbaMomentumVelocity params momentum direction)
    (spinOneBodyLinear spinScale (cartesianBasisVector .z))
  let c : ℂ := 2 * Complex.I * params.effectiveMass * params.rashbaVelocity
  have hmapped : K * S - S * K = c • J := lie_finiteRashbaMomentumHamiltonian_inPlaneSpin
    params hm hΔ momentum direction spinScale
  change F K * F S - F S * F K = c • F J
  calc
    _ = F (K * S - S * K) := by rw [map_sub, map_mul, map_mul]
    _ = F (c • J) := congrArg F hmapped
    _ = _ := map_smul F c J

/-- A spin-independent, possibly anisotropic finite ensemble dresses the spectral spin
insertion and the bare conventional current together. The right hand side is the spin-weighted
Green jump. Existence of the retarded/advanced SCBA solutions and invertibility of the
ladder are explicit hypotheses; neither stationarity nor a DC limit is substituted. -/
theorem finiteRashba_spin_ladder_ward
    (params : HamiltonianParameters) (hm : params.effectiveMass ≠ 0)
    (hΔ : params.exchangeSplitting = 0) (momentum : Grid → ℝ × ℝ)
    (direction : Fin 2) (spinScale : ℝ)
    (ensemble : FiniteDisorderEnsemble (H := EuclideanSpace ℂ Mode) (Ω := Ω))
    (hbase : ensemble.baseHamiltonian.1 = F (finiteRashbaMomentumHamiltonian params momentum))
    (himp : ∀ ω, ∃ V : Matrix Grid Grid ℂ, (ensemble.impurityPotential ω).1 =
      F (Finsupp.blockDiagonalLinear ((Equiv.prodComm (Fin 2) Grid).trans toLex) (fun _ => V)))
    {eR ηR eA ηA : ℝ}
    (sR : FiniteSCBASolution ensemble eR ηR) (sA : FiniteSCBASolution ensemble eA ηA)
    (hinv : IsUnit (1 - retardedAdvancedLadderCLM ensemble.secondMoment (sR.green .retarded) (sA.green .advanced))) :
    let spin := F (spinOneBodyLinear spinScale (cartesianBasisVector (inPlanePauliAxis direction)))
    let current := F (conventionalCurrent (finiteRashbaMomentumVelocity params momentum direction)
      (spinOneBodyLinear spinScale (cartesianBasisVector .z)))
    sR.green .retarded *
      Ring.inverse (1 - retardedAdvancedLadderCLM ensemble.secondMoment (sR.green .retarded) (sA.green .advanced))
        ((spectralParameter .advanced eA ηA - spectralParameter .retarded eR ηR) • spin +
          (2 * Complex.I * params.effectiveMass * params.rashbaVelocity : ℂ) • current) *
      sA.green .advanced = sR.green .retarded * spin - spin * sA.green .advanced := by
  intro spin current
  have hcomm (ω : Ω) : Commute (ensemble.impurityPotential ω).1 spin := by
    obtain ⟨V, hv⟩ := himp ω
    rw [hv]
    exact impurity_spin_commute V spinScale direction
  have htorque : ensemble.baseHamiltonian.1 * spin - spin * ensemble.baseHamiltonian.1 =
      (2 * Complex.I * params.effectiveMass * params.rashbaVelocity : ℂ) • current := by
    rw [hbase]
    exact hilbert_spin_torque params hm hΔ momentum direction spinScale
  have h := resummedLadderVertex_ward_with_commutator (eR := eR) (ηR := ηR) (eA := eA) (ηA := ηA)
    ensemble.baseHamiltonian ensemble.secondMoment (sR.green .retarded) (sA.green .advanced)
    (sR.shift_inverse_pair .retarded).2 (sA.shift_inverse_pair .advanced).1 spin
    (fun X => by simpa only [one_mul] using
      ensemble.mul_secondMoment_mul_of_commutes 1 X spin (fun _ => Commute.one_right _) hcomm)
    (fun X => by simpa only [mul_one] using
      ensemble.mul_secondMoment_mul_of_commutes spin X 1 hcomm (fun _ => Commute.one_right _)) hinv
  simpa only [htorque] using h

end
end QuantumTheory.Models.RashbaExchange
