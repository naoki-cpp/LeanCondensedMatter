import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import Mathlib.Analysis.Analytic.Constructions

set_option linter.style.header false

/-!
# Finite response through the Liouville resolvent

The gap operator is commutation by the Hamiltonian: its `(n,m)` matrix entry has eigenvalue
`Eₙ - Eₘ`. The channel uses the resolvent of this gap operator on its source, then the ordered
commutator expectation and the separately added contact. This is a representation of the
same finite Lehmann function (Rostami et al., arXiv:2102.04425, Eqs. (5), (7), (39)–(41),
with the repository's `−F B` source convention), not an interpolation from Matsubara data.
-/

namespace QuantumTheory.LinearResponse

open ContinuousLinearMap
open scoped InnerProduct

noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

/-- The complex-energy shift of the commutator operator. -/
def liouvilleShift (K : Op) (z : ℂ) : Op →L[ℂ] Op :=
  z • 1 - ((ContinuousLinearMap.mul ℂ Op) K - (ContinuousLinearMap.mul ℂ Op).flip K)

@[simp] theorem liouvilleShift_apply (K : Op) (z : ℂ) (X : Op) :
    liouvilleShift K z X = z • X - (K * X - X * K) :=
  rfl

private theorem liouvilleShift_matrixEntry (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (z : ℂ) (X : Op) (n m : ι) :
    inner ℂ (data.basis n) (liouvilleShift system.hamiltonian.1 z X (data.basis m)) =
      (((data.energy m - data.energy n : ℝ) : ℂ) + z) *
        inner ℂ (data.basis n) (X (data.basis m)) := by
  have hK : ContinuousLinearMap.adjoint system.hamiltonian.1 = system.hamiltonian.1 := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using system.hamiltonian.2.star_eq
  have hleft : inner ℂ (data.basis n) ((system.hamiltonian.1 * X) (data.basis m)) =
      (data.energy n : ℂ) * inner ℂ (data.basis n) (X (data.basis m)) := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hK,
      data.hamiltonian_apply_basis, inner_smul_left, Complex.conj_ofReal]
  have hright : inner ℂ (data.basis n) ((X * system.hamiltonian.1) (data.basis m)) =
      (data.energy m : ℂ) * inner ℂ (data.basis n) (X (data.basis m)) := by
    rw [mul_apply_eq_comp, data.hamiltonian_apply_basis, map_smul, inner_smul_right]
  simp only [liouvilleShift_apply, sub_apply, smul_apply, inner_sub_right, inner_smul_right,
    hleft, hright, Complex.ofReal_sub]
  ring

private theorem liouvilleDenominator_ne_zero (e : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (e : ℂ) + z ≠ 0 := by
  intro h
  exact hz (by simpa using congrArg Complex.im h)

/-- At a nonreal energy, the finite Hamiltonian gap shift is invertible even
in the presence of coincident energies. -/
theorem isUnit_liouvilleShift [FiniteDimensional ℂ H] (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (liouvilleShift system.hamiltonian.1 z) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hker : ∀ X : Op, liouvilleShift system.hamiltonian.1 z X = 0 → X = 0 := by
    intro X hX
    apply data.basis.ext_continuousLinearMap
    intro m
    apply data.basis.repr.injective
    ext n
    have h := liouvilleShift_matrixEntry system data z X n m
    have hh : inner ℂ (data.basis n) (X (data.basis m)) = 0 := by
      rw [hX, zero_apply, inner_zero_right] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (liouvilleDenominator_ne_zero _ hz)
    simpa only [HilbertBasis.repr_apply_apply, zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply] using hh
  have hinj : Function.Injective (liouvilleShift system.hamiltonian.1 z) := by
    intro X Y hXY
    exact sub_eq_zero.mp (hker (X - Y) (by rw [map_sub, hXY, sub_self]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (liouvilleShift system.hamiltonian.1 z).toLinearMap)).mp hinj⟩

private theorem liouvilleInverse_matrixEntry [FiniteDimensional ℂ H]
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    {z : ℂ} (hz : z.im ≠ 0) (B : Op) (n m : ι) :
    inner ℂ (data.basis n)
        (Ring.inverse (liouvilleShift system.hamiltonian.1 z) B (data.basis m)) =
      inner ℂ (data.basis n) (B (data.basis m)) /
        (((data.energy m - data.energy n : ℝ) : ℂ) + z) := by
  have hu := Ring.mul_inverse_cancel _ (isUnit_liouvilleShift system data hz)
  have he : liouvilleShift system.hamiltonian.1 z
      (Ring.inverse (liouvilleShift system.hamiltonian.1 z) B) = B :=
    DFunLike.congr_fun hu B
  rw [eq_div_iff (liouvilleDenominator_ne_zero _ hz), mul_comm, ← liouvilleShift_matrixEntry,
    he]

/-- Evaluate the gap-resolvent commutator and the unchanged contact term.
A bounded expectation functional suffices to define the expression; its
Gibbs normalization or analyticity is supplied separately by consumers. -/
def ResponseChannel.liouvilleResponse (channel : ResponseChannel H) (K : Op)
    (ω : Op →L[ℂ] ℂ) (z : ℂ) : ℂ :=
  let X := Ring.inverse (liouvilleShift K z) channel.source
  ω (X * channel.measured - channel.measured * X) + ω channel.observableVariation

/-- The Liouville resolvent reproduces the actual finite spectral response,
including the same independent contact. No choice of eigenbasis is needed
on the resolvent side. Evaluation at spectral poles is excluded. -/
theorem ResponseChannel.liouvilleResponse_eq_finiteComplexEnergyResponse
    [FiniteDimensional ℂ H] [Fintype ι] (channel : ResponseChannel H)
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    {z : ℂ} (hz : z.im ≠ 0) :
    channel.liouvilleResponse system.hamiltonian.1
        (eigenbasisNormalizedFunctional system data).toContinuousLinearMap z =
      channel.finiteComplexEnergyResponse system data z := by
  let X := Ring.inverse (liouvilleShift system.hamiltonian.1 z) channel.source
  let ω := eigenbasisNormalizedFunctional system data
  let A := channel.measured
  change ω (X * A - A * X) + ω channel.observableVariation = _
  simp only [ResponseChannel.finiteComplexEnergyResponse, map_sub]
  congr 1
  rw [eigenbasisExpectation_mul_eq_tsum, eigenbasisExpectation_mul_eq_tsum,
    tsum_fintype, tsum_fintype, finiteLehmannTableComplexEnergyResponse]
  have hswap : ∑ mn : ι × ι, eigenbasisForwardWeight system data X A mn =
      ∑ mn : ι × ι, eigenbasisForwardWeight system data X A mn.swap :=
    ((Equiv.prodComm ι ι).sum_comp (eigenbasisForwardWeight system data X A)).symm
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun mn _ => ?_
  rcases mn with ⟨m, n⟩
  simp only [Prod.swap_prod_mk, eigenbasisForwardWeight, FiniteLehmannTable.transitionNumerator,
    finiteLehmannTableOfEigenbasis, Complex.ofReal_sub, X,
    liouvilleInverse_matrixEntry system data hz]
  simp only [div_eq_mul_inv]
  ring

/-- The causal channel at strictly positive switching is the same resolvent evaluation.
This does not include a static Ward subtraction or a zero-rate limit. -/
theorem ResponseChannel.infiniteTimeAdiabaticResponse_eq_liouvilleResponse
    [FiniteDimensional ℂ H] [Finite ι] (channel : ResponseChannel H)
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    (ω η : ℝ) (hη : 0 < η) :
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        (eigenbasisNormalizedFunctional system data) ω η =
      channel.liouvilleResponse system.hamiltonian.1
        (eigenbasisNormalizedFunctional system data).toContinuousLinearMap
        ((system.hbar : ℂ) * (ω : ℂ) + Complex.I * ((system.hbar : ℂ) * (η : ℂ))) := by
  letI := Fintype.ofFinite ι
  rw [channel.infiniteTimeAdiabaticResponse_eq_finiteComplexEnergyResponse system data ω η hη,
    channel.liouvilleResponse_eq_finiteComplexEnergyResponse system data]
  simpa [Complex.add_im, Complex.mul_im] using (mul_pos system.hbar_pos hη).ne'

/-- Analytic coupling dependence of the basis-independent response at fixed complex energy.
Only the gap shift at the expansion center needs to be a unit; no analytic choice of an
eigenbasis is required. The complex continuation of the expectation is supplied as a
continuous linear functional, and need not itself be a positive state off the real axis. -/
theorem ResponseChannel.analyticAt_liouvilleResponse (channel : ResponseChannel H)
    {K : ℂ → Op} {state : ℂ → (Op →L[ℂ] ℂ)} {center : ℂ}
    (hK : AnalyticAt ℂ K center) (hstate : AnalyticAt ℂ state center)
    (z : ℂ) (hz : IsUnit (liouvilleShift (K center) z)) :
    AnalyticAt ℂ (fun t => channel.liouvilleResponse (K t) (state t) z) center := by
  let S := fun t => liouvilleShift (K t) z
  let L := ContinuousLinearMap.mul ℂ Op - (ContinuousLinearMap.mul ℂ Op).flip
  have hS : AnalyticAt ℂ S center :=
    analyticAt_const.sub ((L.analyticAt _).comp hK)
  have hI : AnalyticAt ℂ Ring.inverse (S center) := analyticAt_inverse hz.unit
  have hInv : AnalyticAt ℂ (fun t => Ring.inverse (S t)) center := hI.comp hS
  let X := fun t => Ring.inverse (S t) channel.source
  have hX : AnalyticAt ℂ X center :=
    ((ContinuousLinearMap.apply ℂ Op channel.source).analyticAt _).comp hInv
  let C := fun t => X t * channel.measured - channel.measured * X t
  have hC : AnalyticAt ℂ C center :=
    (hX.mul analyticAt_const).sub (analyticAt_const.mul hX)
  let eval : (Op →L[ℂ] ℂ) →L[ℂ] Op →L[ℂ] ℂ := (ContinuousLinearMap.apply ℂ ℂ).flip
  exact ((eval.analyticAt_bilinear _).comp (hstate.prod hC)).add
    (((ContinuousLinearMap.apply ℂ ℂ channel.observableVariation).analyticAt _).comp hstate)

end
end QuantumTheory.LinearResponse
