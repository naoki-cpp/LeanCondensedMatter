import LeanCondensedMatter.Models.RashbaExchange.MomentumGridLehmann
import LeanCondensedMatter.Models.RashbaExchange.TwoMomentumBenchmark

set_option linter.style.header false

/-!
# A physical one-electron state for the clean two-momentum benchmark

The two sampled momenta are (0,0) and (0,1). A single electron in the lower
spin-x orbital at (0,1) defines a stationary state on the full fermionic Fock
space. Its spin-charge response agrees with the finite Lehmann table for every
real frequency and positive switching rate. At ω = η = 1 the response is (3 − i)/10.
-/

namespace QuantumTheory.Models.RashbaExchange.TwoMomentumBenchmark

open QuantumTheory.LinearResponse QuantumTheory.SpinfulModes InternalSpace
open SecondQuantization SecondQuantization.Fermionic SecondQuantization.Fermionic.Transport
noncomputable section

private abbrev Ix := Fin 2 × Fin 2
private abbrev Mode := SpinfulMode (Fin 2)
private abbrev H := EuclideanSpace ℂ Mode
private abbrev e (k s : Fin 2) : H := Common.finiteHilbertBasisState (toLex (k,s))
private abbrev u : ℂ := (1 + Complex.I) / 2
private def vec (i : Ix) : H :=
  u • e i.1 0 + (if i.2 = 0 then -u else u) • e i.1 1

private theorem coordInner (k l a b : Fin 2) :
    inner ℂ (e k a) (e l b) = if (k,a) = (l,b) then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (EuclideanSpace.basisFun Mode ℂ).orthonormal
    (toLex (k,a)) (toLex (l,b))
  simpa [e, Common.finiteHilbertBasisState] using h

private theorem ortho : Orthonormal ℂ vec := by
  rw [orthonormal_iff_ite]
  rintro ⟨k,a⟩ ⟨l,b⟩
  simp only [vec, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, coordInner]
  by_cases h : k = l
  · subst l; fin_cases a <;> fin_cases b <;>
      norm_num [u, Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  · simp [h]

private def B : OrthonormalBasis Ix ℂ H :=
  OrthonormalBasis.mk ortho (ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp
    [Ix, H, Mode, SpinfulMode, finrank_euclideanSpace])).ge

private abbrev params : HamiltonianParameters := ⟨1, 1, 0, one_ne_zero⟩
private def sample (k : Fin 2) : ℝ × ℝ := (0, if k = 0 then 0 else 1)
private abbrev F := Common.finiteHilbertOperatorAlgEquiv (Config := Mode)
private abbrev block (M : Fin 2 → PauliMatrix) :=
  Finsupp.blockDiagonalLinear (toLex : Ix ≃ Mode) M

private theorem coordOp (M : Fin 2 → PauliMatrix) (k l a b : Fin 2) :
    inner ℂ (e k a) (F (block M) (e l b)) = if k = l then M l a b else 0 := by
  rw [Common.inner_finiteHilbertOperator_basisState]
  exact Finsupp.blockDiagonalLinear_entry _ _ _ _ _ _

private theorem coordOpVec (M : Fin 2 → PauliMatrix) (k l a b : Fin 2) :
    inner ℂ (e k a) (F (block M) (vec (l,b))) =
      if k = l then u * M l a 0 + (if b = 0 then -u else u) * M l a 1 else 0 := by
  simp only [vec, map_add, map_smul, inner_add_right, inner_smul_right, coordOp]
  split <;> simp_all

private def one := finiteHoppingOneParticleFreeSystem
  (finiteRashbaMomentumHamiltonian params sample)
  (finiteRashbaMomentumFockHamiltonian_selfAdjoint params sample) 1 (by norm_num)

private theorem eigen (i : Ix) :
    one.hamiltonian.1 (vec i) = (table.energy i : ℂ) • vec i := by
  obtain ⟨l,b⟩ := i
  apply (WithLp.equiv 2 (Mode → ℂ)).injective; funext t
  obtain ⟨⟨k,a⟩, rfl⟩ := (toLex : Ix ≃ Mode).surjective t
  change (one.hamiltonian.1 (vec (l,b))) (toLex (k,a)) =
    (((table.energy (l,b) : ℂ) • vec (l,b)) : H) (toLex (k,a))
  rw [← EuclideanSpace.basisFun_inner Mode ℂ, ← EuclideanSpace.basisFun_inner Mode ℂ]
  change inner ℂ (e k a) (F (block _) (vec (l,b))) =
    inner ℂ (e k a) ((table.energy (l,b) : ℂ) • vec (l,b))
  rw [coordOpVec]
  have energies (l b : Fin 2) : table.energy (l,b) =
      kineticEnergy params 0 (sample l).2 +
        (if b = 0 then -(1 * (sample l).2) else 1 * (sample l).2) := rfl
  rw [energies]
  simp only [vec, inner_smul_right, inner_add_right, coordInner]
  by_cases h : k = l
  · subst k; fin_cases l <;> fin_cases a <;> fin_cases b <;>
      norm_num [vec, inner_smul_right, inner_add_right, coordInner, sample, params, hamiltonian, kineticEnergy,
        pauliCombination_eq_components, rashbaPauliCoefficients, pauliX, pauliY, pauliZ,
        Matrix.one_apply] <;> ring
  · simp [h]

private def data : EnergyEigenbasisLehmannData one Ix where
  basis := B.toHilbertBasis
  energy := table.energy
  hamiltonian_apply_basis := by simpa [B, OrthonormalBasis.coe_toHilbertBasis] using eigen
  probability := table.probability
  probability_nonneg := by rintro i; change 0 ≤ if i = (1,0) then (1:ℝ) else 0; split <;> norm_num
  probability_hasSum := by
    change HasSum (fun i : Ix => if i = (1,0) then (1:ℝ) else 0) 1
    simpa using hasSum_single ((1,0) : Ix)
      (f := fun i : Ix => if i = (1,0) then (1:ℝ) else 0) (fun i hi => ite_eq_right hi)

private abbrev S := SpinHalf.cartesianBasisVector .z
private abbrev J := ConservationLaw.conventionalCurrent (finiteRashbaMomentumVelocity params sample 1)
  (spinOneBodyLinear 1 S)
private abbrev V := finiteRashbaMomentumVelocity params sample 0
private abbrev frame : PauliMatrix := !![1,1; -1,1]
private abbrev matA (k : Fin 2) : PauliMatrix :=
  ConservationLaw.conventionalCurrent (velocityOperator params 1 0 (sample k).2) ((1/2:ℂ) • pauliZ)
private abbrev matB (k : Fin 2) : PauliMatrix := velocityOperator params 0 0 (sample k).2

private theorem current_block : J = block matA := by
  let speed := fun k : Fin 2 => velocityOperator params 1 0 (sample k).2
  let spin := fun _ : Fin 2 => (1/2:ℂ) • pauliZ
  have hs : spinOneBodyLinear (Site := Fin 2) 1 S = block spin := by
    change block (fun _ => SpinHalf.spinMatrix 1 S) = _
    rw [SpinHalf.spinMatrix_cartesianBasisVector]
    norm_num [spin, pauliBasis]
  rw [show J = ConservationLaw.conventionalCurrent (block speed) (spinOneBodyLinear 1 S) from rfl, hs]
  change (1/2:ℂ) • (block speed * block spin + block spin * block speed) =
    block ((1/2:ℂ) • (speed * spin + spin * speed))
  simp only [block, map_smul, map_add, Finsupp.blockDiagonalLinear_mul]

private theorem transformed (M : Fin 2 → PauliMatrix) (i j : Ix) :
    inner ℂ (vec i) (F (block M) (vec j)) =
      if i.1 = j.1 then ((1/2:ℂ) • (frame.conjTranspose * M i.1 * frame)) i.2 j.2 else 0 := by
  obtain ⟨k,a⟩ := i
  obtain ⟨l,b⟩ := j
  change inner ℂ (u • e k 0 + (if a = 0 then -u else u) • e k 1) (F (block M) (vec (l,b))) = _
  simp only [inner_add_left, inner_smul_left, coordOpVec]
  have h2 : (starRingEnd ℂ) (2:ℂ) = 2 := map_ofNat _ _
  by_cases h : k = l
  · subst l; fin_cases a <;> fin_cases b <;>
      norm_num [frame, u, Matrix.mul_apply, Fin.sum_univ_two, h2] <;>
      ring_nf <;> norm_num [Complex.I_sq, h2] <;> ring
  · simp [h]

private theorem basis_vec (i : Ix) : data.basis i = vec i := by
  simp [data, B, OrthonormalBasis.coe_toHilbertBasis]

private theorem physicalTable : finiteLehmannTableOfEigenbasis one data (F J) (F V) = table := by
  have hA : (fun i j : Ix => inner ℂ (data.basis i) (F J (data.basis j))) = table.matrixA := by
    funext i j
    rw [basis_vec, basis_vec, current_block]
    exact transformed matA i j
  have hB : (fun i j : Ix => inner ℂ (data.basis i) (F V (data.basis j))) = table.matrixB := by
    funext i j
    rw [basis_vec, basis_vec]
    change _ = (if i.1 = j.1 then
      ((1/2:ℂ) • (frame.conjTranspose * ((1:ℂ) • matB i.1) * frame)) i.2 j.2 else 0)
    rw [one_smul]
    exact transformed matB i j
  exact congrArg₂ (FiniteLehmannTable.mk table.energy table.probability) hA hB

/-- A single electron in the lower spin-x orbital of the positive-momentum sample
gives the nonzero two-momentum response on the entire fermionic Fock space. The
volume is one, the charge is positive, and the mixed observable variation is zero.
The other zero-momentum doublet is included; there is no broadening-removal or bulk limit. -/
theorem exists_stationary_fock_response :
    let p : Fin 2 → ℝ × ℝ := fun k => (0, if k = 0 then 0 else 1)
    let h : HamiltonianParameters := ⟨1, 1, 0, one_ne_zero⟩
    let many := finiteRashbaMomentumFreeSystem h p 1 (by norm_num)
    let channel := finiteRashbaMomentumSpinChargeChannel h p 1
      (SpinHalf.cartesianBasisVector .z) 1 0 1 0
    ∃ ψ : ↥(Metric.sphere (0 : EuclideanSpace ℂ (SpinfulMode (Fin 2))) 1),
      let ρ := (QuantumTheory.pure (oneParticleFockState ψ)).expectation
      ψ.1 = ((1 + Complex.I)/2) • Common.finiteHilbertBasisState (toLex ((1,0) : Fin 2 × Fin 2)) +
        (-((1 + Complex.I)/2)) • Common.finiteHilbertBasisState (toLex ((1,1) : Fin 2 × Fin 2)) ∧
      IsStationary (freePropagatorGroup many) ρ ∧
      (∀ (ω η : ℝ) (hη : 0 < η), channel.infiniteTimeAdiabaticResponse
        (freePropagatorGroup many) 1 ρ ω η
        (adiabaticIntegrable_of_bounded_pos many _ _ _ ω η hη).lag = finiteLehmannTableResponse 1 ω η table) ∧
      channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) 1 ρ 1 1
          (adiabaticIntegrable_of_bounded_pos many _ _ _ 1 1 zero_lt_one).lag =
        (3 - Complex.I) / 10 ∧
      Transport.finiteVolumeConductivityFromVectorPotential ⟨1, by norm_num⟩ 1 1 (Or.inr one_ne_zero)
        (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) 1 ρ 1 1
          (adiabaticIntegrable_of_bounded_pos many _ _ _ 1 1 zero_lt_one).lag) =
        -(2 + Complex.I) / 10 := by
  intro p h many channel
  let ψ : ↥(Metric.sphere (0 : H) 1) := ⟨data.basis (1,0), by
    simpa only [Metric.mem_sphere, dist_zero_right] using data.basis.orthonormal.1 (1,0)⟩
  let ρ := (QuantumTheory.pure (oneParticleFockState ψ)).expectation
  have resp (ω η : ℝ) (hη : 0 < η) := finiteRashbaMomentum_response_of_occupied_eigenbasis
    params sample 1 (by norm_num) data (1,0) (by
      change (if ((1,0):Ix) = (1,0) then (1:ℝ) else 0) = 1
      simp)
    1 S 1 0 1 0 ω η hη
  have eqn (ω η : ℝ) (hη : 0 < η) : channel.infiniteTimeAdiabaticResponse
      (freePropagatorGroup many) 1 ρ ω η
        (adiabaticIntegrable_of_bounded_pos many _ _ _ ω η hη).lag = finiteLehmannTableResponse 1 ω η table := by
    have hh := (resp ω η hη).2
    change channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) 1 ρ ω η
        (adiabaticIntegrable_of_bounded_pos many _ _ _ ω η hη).lag =
      finiteLehmannTableResponse 1 ω η (finiteLehmannTableOfEigenbasis one data (F J)
        (F (((1:ℝ):ℂ) • V))) + ρ 0 at hh
    rw [Complex.ofReal_one, one_smul, physicalTable, map_zero, add_zero] at hh
    exact hh
  have hψ : ψ.1 = u • e 1 0 + (-u) • e 1 1 := by
    change data.basis (1,0) = _
    rw [basis_vec]
    rfl
  refine ⟨ψ, hψ, (resp 1 1 (by norm_num)).1, eqn,
    (eqn 1 1 (by norm_num)).trans response_at_unit_rate.1, ?_⟩
  rw [eqn 1 1 (by norm_num)]
  simpa only [Transport.finiteConductivityTableValue, add_zero] using response_at_unit_rate.2

end
end QuantumTheory.Models.RashbaExchange.TwoMomentumBenchmark
