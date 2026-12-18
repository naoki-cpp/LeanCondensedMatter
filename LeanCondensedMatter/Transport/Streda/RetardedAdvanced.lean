import LeanCondensedMatter.Transport.Streda.TraceKernel
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Retarded–advanced trace channel of the conventional Smrčka–Středa I term

This module isolates the finite-dimensional two-Green trace block

```text
Tr[J_meas G_left Γ G_right]
```

that carries the retarded–advanced (RA) part of the conventional I contribution. The supplied
Green operators and source vertex are kept independent, so downstream disorder approximations can
reuse this algebra without being identified with the exact clean resolvent.

The conventional I primitive is RA minus the same-side RR/AA half-sum. Only its vertex-symmetric
part has the overlap-free surface form; the antisymmetric part is the overlap. See Bonbien and
Manchon, [arXiv:2005.04678](https://arxiv.org/abs/2005.04678), Eqs. (6), (8a), (9) and (11).
Here the common ℏ/(2π) prefactor is omitted and the primitive multiplies `-f′`.
These are trace identities, not a disorder approximation or a DC or thermodynamic limit.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Finite-dimensional trace block with independently supplied left/right Green operators and
measured/source vertices.  This is the common RA and same-side trace block. -/
noncomputable def twoGreenVertexTraceKernel
    (measuredVertex leftGreen sourceVertex rightGreen : H →L[ℂ] H) : ℂ :=
  finiteDimensionalOperatorTrace
    (measuredVertex * leftGreen * sourceVertex * rightGreen)

/-- The supplied two-Green trace is continuous along continuous propagator paths. -/
theorem continuous_twoGreenVertexTraceKernel {T : Type*} [TopologicalSpace T]
    (X Y : H →L[ℂ] H) {L M : T → H →L[ℂ] H}
    (hL : Continuous L) (hM : Continuous M) :
    Continuous (fun t => twoGreenVertexTraceKernel X (L t) Y (M t)) :=
  (finiteDimensionalOperatorTrace (H := H)).continuous.comp
    (((continuous_const.mul hL).mul continuous_const).mul hM)

/-- Cyclicity exchanges the two vertex–Green pairs. Swapping only the vertices is
therefore a symmetry for equal Green operators, not in general for an RA block. -/
theorem twoGreenVertexTraceKernel_swap_pairs
    (X L Y M : H →L[ℂ] H) :
    twoGreenVertexTraceKernel X L Y M =
      twoGreenVertexTraceKernel Y M X L :=
  Algebra.projectorBlockTrace_swap _ finiteDimensionalOperatorTrace_mul_comm X L Y M

/-- Explicit same-side half-sum accompanying the RA block for arbitrary measured/source vertices.
The advanced term retains the current order produced directly by the Smrčka–Středa surface factor. -/
noncomputable def sameSideVertexTraceRemainder
    (measuredVertex sourceVertex retardedGreen advancedGreen : H →L[ℂ] H) : ℂ :=
  (1 / 2 : ℂ) *
    (twoGreenVertexTraceKernel measuredVertex retardedGreen sourceVertex retardedGreen +
      twoGreenVertexTraceKernel sourceVertex advancedGreen measuredVertex advancedGreen)

/-- Conventional Smrčka–Středa I primitive for supplied Green operators, before
projecting onto the symmetric surface and antisymmetric overlap parts. -/
noncomputable def suppliedGreenStredaIPrimitiveTraceKernel
    (measuredVertex retardedGreen sourceVertex advancedGreen : H →L[ℂ] H) : ℂ :=
  twoGreenVertexTraceKernel
      measuredVertex retardedGreen sourceVertex advancedGreen -
    sameSideVertexTraceRemainder
      measuredVertex sourceVertex retardedGreen advancedGreen

/-- For arbitrary current vertices, the clean regularized Středa I primitive is exactly the
supplied-Green `RA - RR/AA` trace kernel evaluated on the canonical resolvents. -/
theorem regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen
    (hamiltonian measuredVertex sourceVertex : H →L[ℂ] H)
    (energy broadening : ℝ) :
    regularizedStredaSurfacePrimitiveTrace
        hamiltonian measuredVertex sourceVertex energy broadening =
      suppliedGreenStredaIPrimitiveTraceKernel
        measuredVertex
        (retardedResolvent hamiltonian energy broadening)
        sourceVertex
        (advancedResolvent hamiltonian energy broadening) := by
  let R : H →L[ℂ] H := retardedResolvent hamiltonian energy broadening
  let A : H →L[ℂ] H := advancedResolvent hamiltonian energy broadening
  simp only [regularizedStredaSurfacePrimitiveTrace, regularizedStredaSurfacePrimitiveOperator,
    retardedAdvancedResolventDifference,
    suppliedGreenStredaIPrimitiveTraceKernel, sameSideVertexTraceRemainder,
    twoGreenVertexTraceKernel, sub_mul, mul_sub, map_smul, map_sub, smul_eq_mul]
  rw [show finiteDimensionalOperatorTrace (sourceVertex * A * measuredVertex * R) =
      finiteDimensionalOperatorTrace (measuredVertex * R * sourceVertex * A) from
    twoGreenVertexTraceKernel_swap_pairs sourceVertex A measuredVertex R]
  ring

/-- The RR/AA remainder is symmetric in the ordered vertices. -/
theorem sameSideVertexTraceRemainder_swap
    (X Y R A : H →L[ℂ] H) :
    sameSideVertexTraceRemainder X Y R A =
      sameSideVertexTraceRemainder Y X R A := by
  unfold sameSideVertexTraceRemainder
  rw [twoGreenVertexTraceKernel_swap_pairs X R Y R,
    twoGreenVertexTraceKernel_swap_pairs Y A X A]

/-- The symmetric projection has the surface form of Bonbien–Manchon Eq. (9).
The trace algebra only requires the same two Green operators in both vertex orders. -/
theorem suppliedGreenStredaIPrimitiveTraceKernel_symm
    (X Y R A : H →L[ℂ] H) :
    (suppliedGreenStredaIPrimitiveTraceKernel X R Y A +
      suppliedGreenStredaIPrimitiveTraceKernel Y R X A) / 2 =
      -(1 / 2 : ℂ) * twoGreenVertexTraceKernel X (R - A) Y (R - A) := by
  unfold suppliedGreenStredaIPrimitiveTraceKernel
  rw [sameSideVertexTraceRemainder_swap Y X R A,
    twoGreenVertexTraceKernel_swap_pairs Y R X A]
  unfold sameSideVertexTraceRemainder
  rw [twoGreenVertexTraceKernel_swap_pairs Y A X A]
  simp only [twoGreenVertexTraceKernel, mul_sub, sub_mul, map_sub]
  ring

/-- Antisymmetrizing the conventional I primitive cancels RR and AA exactly,
leaving the antisymmetric RA trace. This is the overlap part of the Středa
split, not the full antisymmetric response: the conventional II contribution
must still be included. -/
theorem suppliedGreenStredaIPrimitiveTraceKernel_antisymm
    (X Y R A : H →L[ℂ] H) :
    (suppliedGreenStredaIPrimitiveTraceKernel X R Y A -
      suppliedGreenStredaIPrimitiveTraceKernel Y R X A) / 2 =
      (twoGreenVertexTraceKernel X R Y A -
        twoGreenVertexTraceKernel Y R X A) / 2 := by
  unfold suppliedGreenStredaIPrimitiveTraceKernel
  rw [sameSideVertexTraceRemainder_swap X Y R A]
  ring

/-- The diagonal Kubo–Greenwood weight is a squared Hilbert–Schmidt norm.
Compare [Crépieux–Bruno, (A13)](https://arxiv.org/pdf/cond-mat/0101376#page=12)
and [Bonbien–Manchon, (9)](https://arxiv.org/pdf/2005.04678#page=2).
This is the primitive multiplying `−f′` at fixed positive broadening, not the
RA block alone or a statement about signs of finite-window endpoint terms. -/
theorem regularizedStredaSurfacePrimitiveTrace_self_eq_sum_norm_sq [CompleteSpace H]
    {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℂ H)
    {hamiltonian J : H →L[ℂ] H} (hH : IsSelfAdjoint hamiltonian) (hJ : IsSelfAdjoint J)
    (E η : ℝ) (hη : 0 < η) :
    regularizedStredaSurfacePrimitiveTrace hamiltonian J J E η =
      ((2 * η ^ 2 * ∑ i, ‖(advancedResolvent hamiltonian E η * J *
        retardedResolvent hamiltonian E η) (basis i)‖ ^ 2 : ℝ) : ℂ) := by
  let R := retardedResolvent hamiltonian E η
  let A := advancedResolvent hamiltonian E η
  let T (side : SpectralSide) :=
    algebraMap ℂ (H →L[ℂ] H) (spectralParameter side E η) - hamiltonian
  have hR : R * T .retarded = 1 :=
    spectralResolvent_mul_spectralShift .retarded hamiltonian hH E η hη.ne'
  have hA : T .advanced * A = 1 :=
    spectralShift_mul_spectralResolvent .advanced hamiltonian hH E η hη.ne'
  have hjump : R - A = (-2 * (η : ℂ) * Complex.I) • (R * A) := by
    have hT : T .advanced - T .retarded =
        algebraMap ℂ (H →L[ℂ] H) (-2 * (η : ℂ) * Complex.I) := by
      dsimp only [T]
      rw [sub_sub_sub_cancel_right, ← map_sub]
      congr 1
      rw [spectralParameter_advanced_ofRegulator, spectralParameter_retarded_ofRegulator]
      unfold spectralParameterOfRegulator
      rw [Complex.ofReal_neg]
      ring
    calc
      R - A = R * (T .advanced - T .retarded) * A := by
        rw [mul_sub, sub_mul, hR, one_mul, mul_assoc, hA, mul_one]
      _ = _ := by
        rw [hT, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  let K := A * J * R
  have hstar : star R = A := by
    simpa only [R, A, retardedResolvent, advancedResolvent,
      spectralResolvent_retarded_ofRegulator, spectralResolvent_advanced_ofRegulator] using
        star_resolvent_spectralParameterOfRegulator hamiltonian hH E η
  have hK : star K = K := by
    have ha : star A = R := by rw [← hstar, star_star]
    unfold K
    rw [star_mul, star_mul, hstar, hJ.star_eq, ha, mul_assoc]
  have htrace : finiteDimensionalOperatorTrace (J * (R * A) * J * (R * A)) =
      ((∑ i, ‖K (basis i)‖ ^ 2 : ℝ) : ℂ) := by
    calc
      _ = finiteDimensionalOperatorTrace (star K * K) := by
        rw [hK, ← mul_assoc (J * (R * A) * J) R A, finiteDimensionalOperatorTrace_mul_comm _ A]
        simp only [K, mul_assoc]
      _ = _ := by
        rw [finiteDimensionalOperatorTrace_apply, LinearMap.trace_eq_sum_inner _ basis,
          Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro i _
        change inner ℂ (basis i) (star K (K (basis i))) = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        exact (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm
  have hdiag := suppliedGreenStredaIPrimitiveTraceKernel_symm J J R A
  rw [add_self_div_two] at hdiag
  rw [regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen, hdiag, hjump]
  simp only [twoGreenVertexTraceKernel, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [htrace, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  ring_nf
  simp [Complex.I_sq, K, A, R]

end
end Transport
end QuantumTheory
