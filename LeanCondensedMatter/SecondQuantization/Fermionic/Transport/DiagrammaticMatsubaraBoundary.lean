import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.DiagrammaticResponse

set_option linter.style.header false

/-!
# Matsubara frequency boundaries of the finite Peierls response

The general equal-energy thermal term of
[Watzenböck et al., Eqs. (27), (30)–(31)](https://arxiv.org/pdf/2112.02903#page=9)
vanishes for a free exact-difference Peierls current in the matching hopping
eigenbasis. This uses the current's energy factor, not the vanishing Lehmann
residue. The mixed contact of
[Nourafkan–Tremblay, Eqs. (11)–(12), (14)](https://arxiv.org/pdf/1807.03852#page=4)
is still present and cancels the static table response by a separate identity.

At large positive Matsubara index:
The equal-time commutator fixes the leading dispersive coefficient; the normalized
instantaneous contact is a separate contribution. Compare Shimizu and Yuge,
arXiv:1101.1585, Eqs. (17), (20), (22), and Rostami et al., arXiv:2102.04425,
Eqs. (5), (39)–(41) for the ordered spectral numerator.
-/

namespace SecondQuantization.Fermionic.Transport

open scoped QuantumTheory.PeierlsPhase

open QuantumTheory QuantumTheory.LinearResponse

noncomputable section

section HighFrequency

variable {Site Mode E : Type*} [LinearOrder Mode] [Fintype Mode] [AddCommGroup E] [Module ℝ E]
variable {r : ℕ}

/-- For the interacting finite Peierls response at positive Matsubara index,
the zeroth high-frequency term is the normalized contact and the coefficient
of inverse complex energy is the expectation of source times measured minus
measured times source. The bounds are configuration-wise at a fixed coupling,
not termwise convergence in the coupling or a zero-rate limit. -/
theorem peierlsThermalResponse_positiveMatsubara_highFrequency
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q : ℝ) (hβ : 0 < β) (n : ℤ) (hn : 0 < n)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : system.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
        lam • Common.ladderInteractionOn Finset.univ create annihilate
          Common.NumberConservingVertexLabel.localLeg g))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let channel := peierlsResponseChannel b geometry measured source K system.hbar q
    let table := finiteLehmannTableOfEigenbasis system data channel.measured channel.source
    let ν := 2 * Real.pi * (n : ℝ) / β
    let z := Complex.I * (ν : ℂ)
    let ϕ := (eigenbasisDensityOperator system data).expectation
    let Δ := peierlsThermalResponse b geometry measured source K ε β μ q system.hbar hβ.ne' n g lam -
      ϕ channel.observableVariation
    ‖Δ‖ ≤ (∑ mn : ι × ι, ‖table.transitionNumerator mn.1 mn.2‖) / ν ∧
    ‖z * Δ - ϕ (channel.source * channel.measured - channel.measured * channel.source)‖ ≤
      (∑ mn : ι × ι, ‖table.transitionNumerator mn.1 mn.2‖ *
        |table.energy mn.1 - table.energy mn.2|) / ν := by
  intro channel table ν z ϕ Δ
  have hν : 0 < ν := by
    dsimp only [ν]
    positivity
  have hz : z.im = ν := by simp [z, Complex.mul_im]
  have hΔ : Δ = finiteLehmannTableComplexEnergyResponse table z := by
    dsimp only [Δ, ϕ, z, ν, table, channel]
    rw [peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode
      b geometry measured source K ε β μ q hβ.ne' n g lam system hK hH data hp,
      ite_eq_right hn.ne', zero_mul, add_zero, ResponseChannel.finiteComplexEnergyResponse,
      add_sub_cancel_right]
  have hzpos : 0 < z.im := hz.symm ▸ hν
  rw [hΔ, ← hz]
  refine ⟨norm_finiteLehmannTableComplexEnergyResponse_le table hzpos, ?_⟩
  change ‖z * finiteLehmannTableComplexEnergyResponse table z -
    (eigenbasisDensityOperator system data).expectation
      (channel.source * channel.measured - channel.measured * channel.source)‖ ≤ _
  rw [← sum_transitionNumerator_eq_eigenbasisExpectation_reverse_commutator]
  exact norm_mul_finiteLehmannTableComplexEnergyResponse_sub_sum_le table hzpos

end HighFrequency

open scoped InnerProduct

variable {Site Mode E : Type*} [Fintype Mode] [AddCommGroup E] [Module ℝ E] {r : ℕ}

/-- A canonical free Peierls current vanishes on the whole equal-energy block,
including its off-diagonal entries. Therefore the free bilinear particle-hole
covariance of the two Peierls vertices does not contribute at zero Matsubara
index in the hopping eigenbasis. -/
theorem freePeierlsConductivityTable_zeroModeCovariance_eq_zero
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar]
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
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (m : ℤ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i) :
    let T := freePeierlsConductivityTable b geometry measured source K ε β μ q hbar
    let ν := 2 * Real.pi * (m : ℝ) / β
    peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' m g 0 =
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
    (ε : Mode → ℝ) (β μ q hbar : ℝ) [NeZero hbar] (hβ : 0 < β) (hhbar : hbar ≠ 0)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i) :
    peierlsThermalResponse b geometry measured source K ε β μ q hbar hβ.ne' 0 g 0 = 0 := by
  let T := freePeierlsConductivityTable b geometry measured source K ε β μ q hbar
  have h := freePeierlsConductivityTable_static_add_contact
    b geometry measured source K ε β μ q hbar hhbar hK
  change finiteLehmannTableResponse hbar (hscale := ⟨hhbar⟩) 0 0 T.lehmann + T.contact = 0 at h
  rw [finiteLehmannTableResponse_eq_complexEnergyResponse hbar 0 0 _ hhbar] at h
  rw [peierlsThermalResponse_zero_eq_finiteTable_of_eigenbasis
    b geometry measured source K ε β μ q hbar hβ 0 g hK]
  simpa only [Int.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_add] using h

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem peierlsResponseChannel_source_eq_commutator
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (μ hbar q : ℝ) [NeZero hbar] (lam : ℂ)
    (V : Common.FiniteHilbertFock (Occupation Mode) →L[ℂ]
      Common.FiniteHilbertFock (Occupation Mode))
    (hV : Commute V
      (AlgebraicFock.finiteHilbertDgamma b (SiteGeometry.directionalPosition geometry source))) :
    let d := AlgebraicFock.finiteHilbertDgamma b
    let P := d (SiteGeometry.directionalPosition geometry source)
    let H := d (K - (μ : ℂ) • LinearMap.id) + lam • V
    (peierlsResponseChannel b geometry measured source K hbar q).source =
      PeierlsPhase.peierlsCoupling hbar q • (H * P - P * H) := by
  let d := AlgebraicFock.finiteHilbertDgamma b
  let X := SiteGeometry.directionalPosition geometry source
  let L := K - (μ : ℂ) • LinearMap.id
  let c := PeierlsPhase.peierlsCoupling (hbar : ℂ) (q : ℂ)
  have hL : L * X - X * L = K * X - X * K := by
    simp only [L, ← Module.End.one_eq_id, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
    abel
  have hd : d (L * X - X * L) = d L * d X - d X * d L :=
    d.map_lie L X
  have hJ : LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K source =
      c • (K * X - X * K) := rfl
  have hsource : d (LinearMap.oneParticleDirectionalCurrent geometry (hbar : ℂ) (q : ℂ) K source) =
      c • ((d L + lam • V) * d X - d X * (d L + lam • V)) := by
    rw [hJ, map_smul, ← hL, hd]
    change V * d X = d X * V at hV
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hV]
    exact congrArg (c • ·) (by abel)
  dsimp only [peierlsResponseChannel]
  dsimp only [d, X, L, c] at hsource
  exact hsource

/-- A source-independent interaction that commutes with the lifted source
position leaves the bare Peierls source equal to the full-Hamiltonian
position commutator (compare [Giuliani–Mastropietro–Porta, Eq. (2.15)](https://arxiv.org/pdf/1511.04047#page=6)).
Its entries on any equal-energy block are zero, including
its diagonal mean, so the Matsubara covariance of
[Watzenböck et al., Eqs. (30)–(31)](https://arxiv.org/pdf/2112.02903#page=9)
vanishes. The separately normalized mixed contact remains in the finite
complex-energy channel. Source-independence alone would not imply this,
and no static Ward or DC conductivity limit is taken. -/
theorem peierlsThermalResponse_eq_complexEnergyResponse_of_commute_sourcePosition
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : Module.Basis Mode ℂ (Site →₀ ℂ))
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ε : Mode → ℝ) (β μ q : ℝ) (hβ : β ≠ 0) (n : ℤ)
    (g : Common.NumberConservingVertexLabel Mode r → ℂ) (lam : ℂ)
    (system : BoundedFreeSystem (Common.FiniteHilbertFock (Occupation Mode)))
    (hK : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hH : system.hamiltonian.1 = Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate b
        (AlgebraicFock.dGamma (Site →₀ ℂ) (K - (μ : ℂ) • LinearMap.id)) +
        lam • Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))
    (hV : Commute (Common.finiteHilbertOperatorAlgEquiv
      (Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g))
      (AlgebraicFock.finiteHilbertDgamma b (SiteGeometry.directionalPosition geometry source)))
    (data : EnergyEigenbasisLehmannData system ι)
    (hp : ∀ m, data.probability m = eigenbasisGibbsProbability data.energy β m) :
    let channel := peierlsResponseChannel b geometry measured source K system.hbar q
    let ν := 2 * Real.pi * (n : ℝ) / β
    peierlsThermalResponse b geometry measured source K ε β μ q system.hbar hβ n g lam =
      channel.finiteComplexEnergyResponse system data (Complex.I * (ν : ℂ)) := by
  classical
  let d := AlgebraicFock.finiteHilbertDgamma b
  let X := d (SiteGeometry.directionalPosition geometry source)
  let V := Common.finiteHilbertOperatorAlgEquiv
    (Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)
  let channel := peierlsResponseChannel b geometry measured source K system.hbar q
  let T := finiteLehmannTableOfEigenbasis system data channel.measured channel.source
  have hfull : system.hamiltonian.1 = d (K - (μ : ℂ) • LinearMap.id) + lam • V := by
    rw [hH, map_add, map_smul]
    rfl
  have hsource : channel.source = PeierlsPhase.peierlsCoupling system.hbar q •
      (system.hamiltonian.1 * X - X * system.hamiltonian.1) := by
    rw [hfull]
    exact peierlsResponseChannel_source_eq_commutator
      b geometry measured source K μ system.hbar q lam V hV
  have hzero (i j : ι) (he : data.energy i = data.energy j) : T.matrixB i j = 0 := by
    change inner ℂ (data.basis i) (channel.source (data.basis j)) = 0
    rw [hsource, smul_apply, inner_smul_right,
      EnergyEigenbasisLehmannData.hamiltonianCommutator_matrixEntry system data X i j,
      he, sub_self, Complex.ofReal_zero, zero_mul, mul_zero]
  have hdiag (i : ι) : T.matrixB i i = 0 := hzero i i rfl
  have hc : T.zeroModeCovariance = 0 := by
    simp only [FiniteLehmannTable.zeroModeCovariance, hdiag, mul_zero, Finset.sum_const_zero,
      sub_zero]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ _
    split
    next he =>
      have he' : data.energy i = data.energy j := he
      rw [hzero j i he'.symm, mul_zero]
    next => rfl
  dsimp only
  rw [peierlsThermalResponse_eq_complexEnergyResponse_add_zeroMode
    b geometry measured source K ε β μ q hβ n g lam system hK hH data hp]
  change _ + _ * T.zeroModeCovariance = _
  rw [hc, mul_zero, add_zero]

end

end SecondQuantization.Fermionic.Transport
