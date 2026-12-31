import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.Liouville
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.AdjointConjugation
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor

set_option linter.style.header false

/-!
# Ordered coupling expansion of the Liouville response

At fixed complex energy, factoring the affine gap shift on the right gives
`(S - t D) = (1 - t D R₀) S`, hence the inverse coefficients are
`R₀ (D R₀)^n`, with composition acting right to left. The geometric
inverse reuses Mathlib's scalar-parameter Neumann series, in the same local form as
[Teschl, Theorem 2.15 and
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
  let S := liouvilleShift K z
  let D := ContinuousLinearMap.commutator ℂ Op V
  let R := Ring.inverse S
  let M := ContinuousLinearMap.mul ℂ (Op →L[ℂ] Op) R
  have hgeo := (M.comp_hasFPowerSeriesOnBall
    (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ (D * R))).hasFPowerSeriesAt
  refine ⟨_, hgeo.congr (.of_forall fun t => ?_), fun n => ?_⟩
  · have hshift : liouvilleShift (K + t • V) z = S - t • D := by
      simp only [S, liouvilleShift, D, map_add, map_smul]
      abel
    have hfactor : S - t • D = (1 - t • (D * R)) * S := by
      rw [sub_mul, one_mul, smul_mul_assoc, Ring.inverse_mul_cancel_right _ _ hz]
    change R * Ring.inverse (1 - t • (D * R)) = Ring.inverse (liouvilleShift (K + t • V) z)
    rw [hshift, hfactor, Ring.inverse_mul (.inr hz)]
  · change R * (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((D * R) ^ n) (fun _ => 1)) = _
    simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul]
    rfl

/-- The affine Liouville response coefficient convolves the Gibbs/expectation
series with the ordered inverse coefficients, then adds the separate contact
expectation at that same coupling order. The bounded analytic expectation
need not be a positive state at complex coupling. -/
theorem ResponseChannel.coeff_taylorSeries_liouvilleResponse_affine
    (channel : ResponseChannel H)
    (K V : Op) (z : ℂ) (hz : IsUnit (liouvilleShift K z))
    {state : ℂ → (Op →L[ℂ] ℂ)} {p : FormalMultilinearSeries ℂ ℂ (Op →L[ℂ] ℂ)}
    (hstate : HasFPowerSeriesAt state p 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.taylorSeries
      (fun t => channel.liouvilleResponse (K + t • V) (state t) z)) =
      (∑ ij ∈ Finset.antidiagonal n,
        let X := liouvilleNeumannCoefficient K V z ij.2 channel.source
        p.coeff ij.1 (X * channel.measured - channel.measured * X)) +
        p.coeff n channel.observableVariation := by
  obtain ⟨r, hr, hc⟩ := hasFPowerSeriesAt_liouvilleInverse_affine K V z hz
  let A := channel.measured
  let C : (Op →L[ℂ] Op) →L[ℂ] Op :=
    ((ContinuousLinearMap.commutator ℂ Op).flip A).comp
      (ContinuousLinearMap.apply ℂ Op channel.source)
  let F (t : ℂ) := Ring.inverse (liouvilleShift (K + t • V) z)
  have hC : HasFPowerSeriesAt (C ∘ F) (C.compFormalMultilinearSeries r) 0 := by
    obtain ⟨_, h⟩ := hr
    exact ⟨_, C.comp_hasFPowerSeriesOnBall h⟩
  let B : (Op →L[ℂ] ℂ) →L[ℂ] Op →L[ℂ] ℂ := (ContinuousLinearMap.apply ℂ ℂ).flip
  have hpair := hstate.bilinear_pairing hC B
  let L := ContinuousLinearMap.apply ℂ ℂ channel.observableVariation
  have hL : HasFPowerSeriesAt (L ∘ state) (L.compFormalMultilinearSeries p) 0 := by
    obtain ⟨_, h⟩ := hstate
    exact ⟨_, L.comp_hasFPowerSeriesOnBall h⟩
  change PowerSeries.coeff n (PowerSeries.taylorSeries
    ((fun t => B (state t) ((C ∘ F) t)) + (L ∘ state))) = _
  rw [PowerSeries.taylorSeries_add hpair.analyticAt hL.analyticAt, map_add,
    PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hpair,
    PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hL,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, FormalMultilinearSeries.coeff_ofScalars]
  refine congrArg (· + p.coeff n channel.observableVariation) ?_
  refine Finset.sum_congr rfl fun ij _ => ?_
  change p.coeff ij.1 (C (r.coeff ij.2)) = _
  rw [hc]
  rfl

end
end QuantumTheory.LinearResponse
