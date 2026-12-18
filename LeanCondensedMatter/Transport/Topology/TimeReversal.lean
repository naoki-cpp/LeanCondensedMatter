import LeanCondensedMatter.Transport.Topology
import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.Antiunitary
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Trace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option linter.style.header false

/-!
# Time reversal of a gapped Bloch system

The partner block has Hamiltonian `Θ H(−k) Θ⁻¹` and the same Fermi level. This
construction relates two systems, without assuming a symmetry of either one.
-/

namespace QuantumTheory.Transport.Topology.GappedBlochSystem

open ContinuousLinearMap PeriodicBlochProjector MeasureTheory

noncomputable section

variable {K H : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {Lstar : Submodule ℤ K} (S : GappedBlochSystem (H := H) Lstar) (Θ : H ≃ₗᵢ⋆[ℂ] H)

/-- Transport the Hamiltonian and the occupied subspace together, so an
occupied eigenstate stays occupied. No assumption on the square of `Θ` is needed. -/
def timeReversed : GappedBlochSystem (H := H) Lstar where
  blochHamiltonian := {
    hamiltonian k := Θ.conjugateOperator (S.blochHamiltonian.hamiltonian (-k))
    selfAdjoint k := Θ.conjugateOperator_isSelfAdjoint (S.blochHamiltonian.selfAdjoint (-k))
    periodic G k := by
      change Θ.conjugateOperator (S.blochHamiltonian.hamiltonian (-((G : K) + k))) = _
      rw [neg_add]
      exact congrArg _ (S.blochHamiltonian.periodic (-G) (-k))
    smooth := Θ.conjugateOperatorReal.contDiff.comp (S.blochHamiltonian.smooth.comp contDiff_neg) }
  fermiLevel := S.fermiLevel
  fermiGap k := by
    have h := (spectrum.notMem_iff.mp (S.fermiGap (-k))).map Θ.conjugateOperatorRingHom
    rw [map_sub, Algebra.algebraMap_eq_smul_one] at h
    have h1 : Θ.conjugateOperator 1 = 1 := map_one Θ.conjugateOperatorRingHom
    change IsUnit (Θ.conjugateOperator ((S.fermiLevel : ℂ) • 1) -
      Θ.conjugateOperator (S.blochHamiltonian.hamiltonian (-k))) at h
    rw [Θ.conjugateOperator.map_smulₛₗ, Complex.conj_ofReal, h1, ← Algebra.algebraMap_eq_smul_one] at h
    exact spectrum.notMem_iff.mpr h
  occupiedProjector := {
    projector k := Θ.conjugateOperator (S.occupiedProjector.projector (-k))
    isStarProjection k :=
      ⟨(S.occupiedProjector.isStarProjection (-k)).isIdempotentElem.map Θ.conjugateOperatorRingHom,
        Θ.conjugateOperator_isSelfAdjoint (S.occupiedProjector.isStarProjection (-k)).isSelfAdjoint⟩
    periodic G k := by
      change Θ.conjugateOperator (S.occupiedProjector.projector (-((G : K) + k))) = _
      rw [neg_add]
      exact congrArg _ (S.occupiedProjector.periodic (-G) (-k))
    smooth := Θ.conjugateOperatorReal.contDiff.comp (S.occupiedProjector.smooth.comp contDiff_neg) }
  occupiedProjector_apply_eigenvector k E x hx := by
    obtain ⟨x, rfl⟩ := Θ.surjective x
    have he : S.blochHamiltonian.hamiltonian (-k) x = (E : ℂ) • x := by
      apply Θ.injective
      rw [← Θ.conjugateOperator_apply, map_smulₛₗ, Complex.conj_ofReal]
      exact hx
    change Θ.conjugateOperator (S.occupiedProjector.projector (-k)) (Θ x) = _
    rw [Θ.conjugateOperator_apply, S.occupiedProjector_apply_eigenvector (-k) E x he]
    split <;> simp

/-- The two momentum derivative signs cancel; conjugation of the imaginary
trace reverses the real Berry curvature. -/
theorem berryCurvature_timeReversed (k u v : K) :
    (S.timeReversed Θ).occupiedProjector.berryCurvature k u v =
      -S.occupiedProjector.berryCurvature (-k) u v := by
  have hd (w : K) : (S.timeReversed Θ).occupiedProjector.directionalDerivative k w =
      -Θ.conjugateOperator (S.occupiedProjector.directionalDerivative (-k) w) := by
    have h := (S.occupiedProjector.smooth.differentiable (by simp) (-k)).hasFDerivAt.comp k
      (hasFDerivAt_id (𝕜 := ℝ) k).neg
    have hc := (Θ.conjugateOperatorReal.hasFDerivAt.comp k h).fderiv
    change (fderiv ℝ (Θ.conjugateOperatorReal ∘ S.occupiedProjector.projector ∘ Neg.neg) k) w = _
    rw [hc]
    change Θ.conjugateOperatorReal ((fderiv ℝ S.occupiedProjector.projector (-k)) (-w)) = _
    rw [map_neg, map_neg]
    rfl
  have ht (A : H →L[ℂ] H) : finiteDimensionalOperatorTrace (Θ.conjugateOperator A) =
      star (finiteDimensionalOperatorTrace A) := by
    simpa only [finiteDimensionalOperatorTrace_apply, IsTraceClass.trace_eq_linearMap_trace]
      using Θ.conjugateOperator_trace (isTraceClass_of_finiteDimensional A)
        (isTraceClass_of_finiteDimensional (Θ.conjugateOperator A)) rfl
  apply Complex.ofReal_injective
  rw [coe_berryCurvature, hd, hd, Complex.ofReal_neg]
  have h := congrArg (starRingEnd ℂ) (S.occupiedProjector.coe_berryCurvature (-k) u v)
  rw [Complex.conj_ofReal, BerryGeometry.projectorCurvatureComplex, map_mul, Complex.conj_I,
    neg_mul] at h
  rw [h, neg_neg, BerryGeometry.projectorCurvatureComplex, neg_mul_neg, neg_mul_neg,
    show (S.timeReversed Θ).occupiedProjector.projector k =
      Θ.conjugateOperator (S.occupiedProjector.projector (-k)) from rfl,
    ← Θ.conjugateOperator_mul, ← Θ.conjugateOperator_mul, ← map_sub, ← Θ.conjugateOperator_mul, ht]
  rfl

/-- Time-reversed partners have opposite Chern integrals on any reciprocal
fundamental domain. Momentum inversion need not preserve the chosen cell. -/
theorem chernIntegral_timeReversed {L : Submodule ℤ (ℝ × ℝ)} [Countable L]
    (B : GappedBlochSystem (H := H) L) {F : Set (ℝ × ℝ)}
    (hF : IsAddFundamentalDomain L F volume) :
    (B.timeReversed Θ).occupiedProjector.chernIntegral F =
      -B.occupiedProjector.chernIntegral F := by
  have hm : MeasurePreserving (Neg.neg : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_neg ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have hneg : IsAddFundamentalDomain L (Neg.neg ⁻¹' F) volume :=
    hF.preimage_of_equiv hm.quasiMeasurePreserving (Equiv.neg L).bijective
      (fun g k => show -(-(g : ℝ × ℝ) + k) = (g : ℝ × ℝ) + -k by rw [neg_add, neg_neg, add_comm])
  have h := hm.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding
    (fun k => B.occupiedProjector.berryCurvature (-k) (1, 0) (0, 1)) F
  simp only [neg_neg] at h
  calc
    _ = -B.occupiedProjector.chernIntegral (Neg.neg ⁻¹' F) := by
      simp only [chernIntegral, berryCurvature_timeReversed, integral_neg, neg_neg, neg_div]
      rw [← h]
    _ = _ := congrArg Neg.neg (B.occupiedProjector.chernIntegral_eq_of_isAddFundamentalDomain hneg hF)

end

end QuantumTheory.Transport.Topology.GappedBlochSystem
