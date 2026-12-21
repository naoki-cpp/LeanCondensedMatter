import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Liouville
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.AdjointConjugation
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor

set_option linter.style.header false

/-!
# Ordered coupling expansion of the Liouville response

At fixed complex energy, factoring the affine gap shift on the right gives
`(S - t D) = (1 - t D R₀) S`, hence the inverse coefficients are
`R₀ (D R₀)^n`, with composition acting right to left. The geometric
inverse uses the same local Neumann reasoning as [Teschl, Theorem 2.15 and
Eq. (2.87)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=88),
here for an affine coupling rather than variation of the spectral point.

The prepared expectation contributes its own coupling coefficients, including
to the contact. The response is linear in the probe throughout; the coupling
order is not the nonlinear-response order of Rostami et al., Eqs. (39)–(41).
No claim is made at a singular center or about extracting a real-frequency
boundary value from discrete Matsubara samples.
-/

namespace QuantumTheory.LinearResponse

open ContinuousLinearMap Filter
open scoped Topology BigOperators

noncomputable section

/-- Coupling expansion of a noncommuting inverse at an invertible center. -/
private theorem hasFPowerSeriesAt_inverse_sub_smul
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [HasSummableGeomSeries A]
    (S V : A) (hS : IsUnit S) :
    ∃ p : FormalMultilinearSeries ℂ ℂ A,
      HasFPowerSeriesAt (fun t => Ring.inverse (S - t • V)) p 0 ∧
      ∀ n, p.coeff n = Ring.inverse S * (V * Ring.inverse S) ^ n := by
  let R := Ring.inverse S
  let L : ℂ →L[ℂ] A := (ContinuousLinearMap.id ℂ ℂ).smulRight (V * R)
  let M : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A R
  have hgeo : HasFPowerSeriesAt (fun u : A => Ring.inverse (1 - u))
      (formalMultilinearSeries_geometric ℂ A) (L 0) := by
    rw [map_zero]
    exact ⟨1, hasFPowerSeriesOnBall_inverse_one_sub ℂ A⟩
  obtain ⟨r, hr⟩ := hgeo.compContinuousLinearMap
  let q := (formalMultilinearSeries_geometric ℂ A).compContinuousLinearMap L
  have hM : HasFPowerSeriesAt (M ∘ (fun u : A => Ring.inverse (1 - u)) ∘ L)
      (M.compFormalMultilinearSeries q) 0 := ⟨r, M.comp_hasFPowerSeriesOnBall hr⟩
  refine ⟨_, hM.congr (.of_forall fun t => ?_), fun n => ?_⟩
  · change R * Ring.inverse (1 - t • (V * R)) = Ring.inverse (S - t • V)
    have hfactor : S - t • V = (1 - t • (V * R)) * S := by
      rw [sub_mul, one_mul, smul_mul_assoc, Ring.inverse_mul_cancel_right _ _ hS]
    rw [hfactor, Ring.inverse_mul (.inr hS)]
  · change R * (List.ofFn fun _ : Fin n => (1 : ℂ) • (V * R)).prod = _
    simp only [one_smul, List.ofFn_const, List.prod_replicate]
    rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

/-- Ordered Taylor coefficient of the affine gap inverse at the unperturbed
Hamiltonian. Multiplication means composition of maps on the operator space. -/
def liouvilleNeumannCoefficient (K V : Op) (z : ℂ) (n : ℕ) : Op →L[ℂ] Op :=
  let R := Ring.inverse (liouvilleShift K z)
  R * (ContinuousLinearMap.commutator ℂ Op V * R) ^ n

/-- The ordered coefficients form the actual local analytic expansion, not
merely a formal recursion. The only invertibility premise is at the center. -/
theorem hasFPowerSeriesAt_liouvilleInverse_affine
    (K V : Op) (z : ℂ) (hz : IsUnit (liouvilleShift K z)) :
    ∃ p : FormalMultilinearSeries ℂ ℂ (Op →L[ℂ] Op),
      HasFPowerSeriesAt (fun t => Ring.inverse (liouvilleShift (K + t • V) z)) p 0 ∧
      ∀ n, p.coeff n = liouvilleNeumannCoefficient K V z n := by
  let D := ContinuousLinearMap.commutator ℂ Op V
  obtain ⟨p, hp, hc⟩ := hasFPowerSeriesAt_inverse_sub_smul (liouvilleShift K z) D hz
  refine ⟨p, hp.congr (.of_forall fun t => congrArg Ring.inverse ?_), hc⟩
  apply ContinuousLinearMap.ext
  intro X
  simp only [liouvilleShift_apply, sub_apply, smul_apply, D, ContinuousLinearMap.commutator,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

private theorem taylorSeries_comp_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {p : FormalMultilinearSeries ℂ ℂ E} (hp : HasFPowerSeriesAt f p 0)
    (L : E →L[ℂ] ℂ) :
    AnalyticAt ℂ (fun t => L (f t)) 0 ∧
    PowerSeries.taylorSeries (fun t => L (f t)) =
      PowerSeries.mk (fun n => L (p.coeff n)) := by
  obtain ⟨r, hr⟩ := hp
  have hL : HasFPowerSeriesAt (L ∘ f) (L.compFormalMultilinearSeries p) 0 :=
    ⟨r, L.comp_hasFPowerSeriesOnBall hr⟩
  refine ⟨hL.analyticAt, ?_⟩
  exact PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hL

/-- The affine Liouville response coefficient convolves the Gibbs/expectation
series with the ordered inverse coefficients, then adds the separate contact
expectation at that same coupling order. The bounded analytic expectation
need not be a positive state at complex coupling. -/
theorem ResponseChannel.coeff_taylorSeries_liouvilleResponse_affine
    [FiniteDimensional ℂ H] (channel : ResponseChannel H)
    (K V : Op) (z : ℂ) (hz : IsUnit (liouvilleShift K z))
    {state : ℂ → (Op →L[ℂ] ℂ)} {p : FormalMultilinearSeries ℂ ℂ (Op →L[ℂ] ℂ)}
    (hstate : HasFPowerSeriesAt state p 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.taylorSeries
      (fun t => channel.liouvilleResponse (K + t • V) (state t) z)) =
      (∑ ij ∈ Finset.antidiagonal n,
        let X := liouvilleNeumannCoefficient K V z ij.2 channel.source
        p.coeff ij.1 (X * channel.measured - channel.measured * X)) +
        p.coeff n channel.observableVariation := by
  classical
  obtain ⟨r, hr, hc⟩ := hasFPowerSeriesAt_liouvilleInverse_affine K V z hz
  let A := channel.measured
  let C : (Op →L[ℂ] Op) →L[ℂ] Op :=
    ((ContinuousLinearMap.commutator ℂ Op).flip A).comp
      (ContinuousLinearMap.apply ℂ Op channel.source)
  let F (t : ℂ) := Ring.inverse (liouvilleShift (K + t • V) z)
  let b := Module.finBasis ℂ Op
  let coord i := (b.coord i).toContinuousLinearMap
  let f i (t : ℂ) := state t (b i)
  let g i (t : ℂ) := coord i (C (F t))
  let h (t : ℂ) := state t channel.observableVariation
  have hf i := taylorSeries_comp_map hstate (ContinuousLinearMap.apply ℂ ℂ (b i))
  have hg i := taylorSeries_comp_map hr ((coord i).comp C)
  have hh := taylorSeries_comp_map hstate (ContinuousLinearMap.apply ℂ ℂ channel.observableVariation)
  have hs : ∀ i, AnalyticAt ℂ (fun t => f i t * g i t) 0 :=
    fun i => (hf i).1.mul (hg i).1
  let W (t : ℂ) := LinearMap.finiteWeightedSum
    (fun _ : Fin (Module.finrank ℂ Op) => (1 : ℂ))
    (fun i => f i t * g i t)
  have hW : AnalyticAt ℂ W 0 := by
    simp only [W, LinearMap.finiteWeightedSum_apply, one_smul]
    exact Finset.analyticAt_fun_sum _ fun i _ => hs i
  have he :
      (fun t => channel.liouvilleResponse (K + t • V) (state t) z) =
        fun t => W t + h t := by
    funext t
    have hb := congrArg (state t) (b.sum_repr (C (F t)))
    simp only [map_sum, map_smul, smul_eq_mul] at hb
    unfold ResponseChannel.liouvilleResponse W h f g
    simp only [LinearMap.finiteWeightedSum_apply, one_smul]
    exact congrArg (· + state t channel.observableVariation)
      (hb.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
  have hha : AnalyticAt ℂ h 0 := hh.1
  have hht : PowerSeries.taylorSeries h =
      PowerSeries.mk (fun i => p.coeff i channel.observableVariation) := hh.2
  rw [he]
  change PowerSeries.coeff n (PowerSeries.taylorSeries (W + h)) = _
  rw [PowerSeries.taylorSeries_add hW hha, map_add, hht, PowerSeries.coeff_mk]
  apply congrArg (· + p.coeff n channel.observableVariation)
  unfold W
  rw [PowerSeries.taylorSeries_finiteWeightedSum _ _ hs]
  simp only [LinearMap.finiteWeightedSum_apply, one_smul]
  rw [map_sum]
  have hterm i : PowerSeries.taylorSeries (fun t => f i t * g i t) =
      PowerSeries.mk (fun j => p.coeff j (b i)) *
        PowerSeries.mk (fun j => coord i (C (r.coeff j))) := by
    exact (PowerSeries.taylorSeries_mul (hf i).1 (hg i).1).trans
      (congrArg₂ (· * ·) (hf i).2 (hg i).2)
  simp only [hterm, PowerSeries.coeff_mul, PowerSeries.coeff_mk, hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij _ => ?_
  let X := C (liouvilleNeumannCoefficient K V z ij.2)
  change (∑ i, p.coeff ij.1 (b i) * b.repr X i) = p.coeff ij.1 X
  have hb := congrArg (p.coeff ij.1) (b.sum_repr X)
  simp only [map_sum, map_smul, smul_eq_mul] at hb
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hb

end
end QuantumTheory.LinearResponse
