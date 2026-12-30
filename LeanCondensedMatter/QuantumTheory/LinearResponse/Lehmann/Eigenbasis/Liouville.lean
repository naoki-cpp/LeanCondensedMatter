import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialConjugation
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.AdjointConjugation
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Table
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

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
  z • 1 - ContinuousLinearMap.commutator ℂ Op K

@[simp] theorem liouvilleShift_apply (K : Op) (z : ℂ) (X : Op) :
    liouvilleShift K z X = z • X - (K * X - X * K) :=
  rfl

/-- A bounded self-adjoint Hamiltonian has an invertible gap shift off the real axis,
independently of the state and the spectral type of the Hamiltonian. -/
theorem isUnit_liouvilleShift {K : Op} (hK : IsSelfAdjoint K) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (liouvilleShift K z) := by
  rw [liouvilleShift, ← Algebra.algebraMap_eq_smul_one, ← spectrum.notMem_iff]
  exact fun h => hz (hK.im_eq_zero_of_mem_spectrum_commutator h)

private theorem liouvilleShift_matrixEntry (system : BoundedFreeSystem H)
    (data : EnergyEigenbasisLehmannData system ι) (z : ℂ) (X : Op) (n m : ι) :
    inner ℂ (data.basis n) (liouvilleShift system.hamiltonian.1 z X (data.basis m)) =
      (((data.energy m - data.energy n : ℝ) : ℂ) + z) *
        inner ℂ (data.basis n) (X (data.basis m)) := by
  rw [liouvilleShift_apply, sub_apply, inner_sub_right, smul_apply, inner_smul_right,
    EnergyEigenbasisLehmannData.hamiltonianCommutator_matrixEntry system data X n m]
  simp only [Complex.ofReal_sub]
  ring

private theorem liouvilleDenominator_ne_zero (e : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (e : ℂ) + z ≠ 0 := by
  intro h
  exact hz (by simpa using congrArg Complex.im h)

private theorem liouvilleInverse_matrixEntry
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    {z : ℂ} (hz : z.im ≠ 0) (B : Op) (n m : ι) :
    inner ℂ (data.basis n)
        (Ring.inverse (liouvilleShift system.hamiltonian.1 z) B (data.basis m)) =
      inner ℂ (data.basis n) (B (data.basis m)) /
        (((data.energy m - data.energy n : ℝ) : ℂ) + z) := by
  have hu := Ring.mul_inverse_cancel _ (isUnit_liouvilleShift system.hamiltonian.2 hz)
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
    [Fintype ι] (channel : ResponseChannel H)
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    {z : ℂ} (hz : z.im ≠ 0) :
    channel.liouvilleResponse system.hamiltonian.1
        ((eigenbasisDensityOperator system data).expectation) z =
      channel.finiteComplexEnergyResponse system data z := by
  simp only [ResponseChannel.liouvilleResponse, ResponseChannel.finiteComplexEnergyResponse]
  congr 1
  rw [← sum_transitionNumerator_eq_eigenbasisExpectation_reverse_commutator,
    finiteLehmannTableComplexEnergyResponse_eq_sum _ _ (by
      intro i j he
      exact hz (by simpa using congrArg Complex.im he))]
  refine Finset.sum_congr rfl fun mn _ => ?_
  simp only [FiniteLehmannTable.transitionNumerator, finiteLehmannTableOfEigenbasis,
    liouvilleInverse_matrixEntry system data hz, ← mul_div_assoc]

/-- The causal channel at strictly positive switching is the same resolvent evaluation.
This does not include a static Ward subtraction or a zero-rate limit. -/
theorem ResponseChannel.infiniteTimeAdiabaticResponse_eq_liouvilleResponse
    [Finite ι] (channel : ResponseChannel H)
    (system : BoundedFreeSystem H) (data : EnergyEigenbasisLehmannData system ι)
    (ω η : ℝ) (hη : 0 < η) :
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system) system.hbar
        ((eigenbasisDensityOperator system data).expectation) ω η
        (adiabaticIntegrable_of_bounded_pos system _ _ _ ω η hη).lag =
      channel.liouvilleResponse system.hamiltonian.1
        ((eigenbasisDensityOperator system data).expectation)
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
  have hS : AnalyticAt ℂ S center := analyticAt_const.sub
    (((ContinuousLinearMap.commutator ℂ Op).analyticAt _).comp hK)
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
