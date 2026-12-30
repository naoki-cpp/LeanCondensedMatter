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
# Time reversal of periodic Bloch projectors

The antiunitary partner of a smooth periodic projector is defined without a
Hamiltonian, a spectral gap, or a symmetry of the original projector.
For a gapped Bloch system the same operation transports its occupied
projector alongside the Hamiltonian and keeps the Fermi level fixed.
-/

namespace QuantumTheory.Transport.Topology

open ContinuousLinearMap MeasureTheory

noncomputable section

variable {K H : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Lstar : Submodule ℤ K}

namespace PeriodicBlochProjector

variable (P : PeriodicBlochProjector (H := H) Lstar) (Θ : H ≃ₗᵢ⋆[ℂ] H)

/-- Antiunitarily conjugate the projector at inverted momentum. No condition on
the square of the antiunitary is needed to compare partners. -/
def timeReversed : PeriodicBlochProjector (H := H) Lstar where
  projector k := Θ.conjugateOperator (P.projector (-k))
  isStarProjection k :=
    ⟨(P.isStarProjection (-k)).isIdempotentElem.map Θ.conjugateOperatorRingHom,
      Θ.conjugateOperator_isSelfAdjoint (P.isStarProjection (-k)).isSelfAdjoint⟩
  periodic G k := by
    change Θ.conjugateOperator (P.projector (-((G : K) + k))) = _
    rw [neg_add]
    exact congrArg _ (P.periodic (-G) (-k))
  smooth := Θ.conjugateOperatorReal.contDiff.comp (P.smooth.comp contDiff_neg)

variable [FiniteDimensional ℂ H]

/-- The two momentum derivative signs cancel; conjugation of the imaginary
trace reverses the real Berry curvature. Compare [Panati, Eq. (6)](https://arxiv.org/pdf/math-ph/0601034#page=8)
for a projector that is itself invariant under this operation. Here the partner can differ. -/
theorem berryCurvature_timeReversed (k u v : K) :
    (P.timeReversed Θ).berryCurvature k u v =
      -P.berryCurvature (-k) u v := by
  have hd (w : K) : (P.timeReversed Θ).directionalDerivative k w =
      -Θ.conjugateOperator (P.directionalDerivative (-k) w) := by
    have h := (P.smooth.differentiable (by simp) (-k)).hasFDerivAt.comp k
      (hasFDerivAt_id (𝕜 := ℝ) k).neg
    have hc := (Θ.conjugateOperatorReal.hasFDerivAt.comp k h).fderiv
    change (fderiv ℝ (Θ.conjugateOperatorReal ∘ P.projector ∘ Neg.neg) k) w = _
    rw [hc]
    change Θ.conjugateOperatorReal ((fderiv ℝ P.projector (-k)) (-w)) = _
    rw [map_neg, map_neg]
    rfl
  have ht (A : H →L[ℂ] H) : finiteDimensionalOperatorTrace (Θ.conjugateOperator A) =
      star (finiteDimensionalOperatorTrace A) := by
    simpa only [finiteDimensionalOperatorTrace_apply, IsTraceClass.trace_eq_linearMap_trace]
      using Θ.conjugateOperator_trace (isTraceClass_of_finiteDimensional A)
        (isTraceClass_of_finiteDimensional (Θ.conjugateOperator A)) rfl
  apply Complex.ofReal_injective
  rw [coe_berryCurvature, hd, hd, Complex.ofReal_neg]
  have h := congrArg (starRingEnd ℂ) (P.coe_berryCurvature (-k) u v)
  rw [Complex.conj_ofReal, BerryGeometry.projectorCurvatureComplex, map_mul, Complex.conj_I,
    neg_mul] at h
  rw [h, neg_neg, BerryGeometry.projectorCurvatureComplex, neg_mul_neg, neg_mul_neg,
    show (P.timeReversed Θ).projector k =
      Θ.conjugateOperator (P.projector (-k)) from rfl,
    ← Θ.conjugateOperator_mul, ← Θ.conjugateOperator_mul, ← map_sub, ← Θ.conjugateOperator_mul, ht]
  rfl

/-- Time-reversed partners have opposite Chern integrals on any reciprocal
fundamental domain. Momentum inversion preserves the planar orientation, not
necessarily the cell. No integrality is asserted. -/
theorem chernIntegral_timeReversed {L : Submodule ℤ (ℝ × ℝ)} [Countable L]
    (Q : PeriodicBlochProjector (H := H) L) {F : Set (ℝ × ℝ)}
    (hF : IsAddFundamentalDomain L F volume)
    (hQ : IntegrableOn (fun k => Q.berryCurvature k (1, 0) (0, 1)) F)
    (hR : IntegrableOn (fun k => (Q.timeReversed Θ).berryCurvature k (1, 0) (0, 1)) F) :
    (Q.timeReversed Θ).chernIntegral F hR =
      -Q.chernIntegral F hQ := by
  have hm : MeasurePreserving (Neg.neg : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_neg ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have hneg : IsAddFundamentalDomain L (Neg.neg ⁻¹' F) volume :=
    hF.preimage_of_equiv hm.quasiMeasurePreserving (Equiv.neg L).bijective
      (fun g k => show -(-(g : ℝ × ℝ) + k) = (g : ℝ × ℝ) + -k by rw [neg_add, neg_neg, add_comm])
  have h := hm.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding
    (fun k => Q.berryCurvature (-k) (1, 0) (0, 1)) F
  simp only [neg_neg] at h
  calc
    _ = -Q.chernIntegral (Neg.neg ⁻¹' F)
        (Q.integrableOn_berryCurvature_of_isAddFundamentalDomain hF hneg hQ) := by
      simp only [chernIntegral, berryCurvature_timeReversed, integral_neg, neg_neg, neg_div]
      rw [← h]
    _ = _ := congrArg Neg.neg (Q.chernIntegral_eq_of_isAddFundamentalDomain hneg hF hQ)

end PeriodicBlochProjector

namespace GappedBlochSystem

variable [FiniteDimensional ℂ H]
    (S : GappedBlochSystem (H := H) Lstar) (Θ : H ≃ₗᵢ⋆[ℂ] H)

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
  occupiedProjector := S.occupiedProjector.timeReversed Θ
  occupiedProjector_apply_eigenvector k E x hx := by
    obtain ⟨x, rfl⟩ := Θ.surjective x
    have he : S.blochHamiltonian.hamiltonian (-k) x = (E : ℂ) • x := by
      apply Θ.injective
      rw [← Θ.conjugateOperator_apply, map_smulₛₗ, Complex.conj_ofReal]
      exact hx
    change Θ.conjugateOperator (S.occupiedProjector.projector (-k)) (Θ x) = _
    rw [Θ.conjugateOperator_apply, S.occupiedProjector_apply_eigenvector (-k) E x he]
    split <;> simp

end GappedBlochSystem

end

end QuantumTheory.Transport.Topology
