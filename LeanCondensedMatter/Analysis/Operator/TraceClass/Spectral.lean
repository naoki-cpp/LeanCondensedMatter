import LeanCondensedMatter.Analysis.Operator.TraceClass.Trace
import LeanCondensedMatter.Analysis.Operator.TraceClass.Ops
import LeanCondensedMatter.Analysis.FunctionalCalculus.CFC
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import LeanCondensedMatter.Analysis.Operator.Spectral.EigenvectorFamily
import LeanCondensedMatter.Analysis.Operator.DiagonalExpectation

set_option linter.style.header false

/-!
# Spectral trace class and trace formulas

The spectral summability predicate and spectral trace use the indexed nonzero real eigenvalues
with multiplicity. Compactness and self-adjointness are explicit hypotheses for spectral expansion.
For compact self-adjoint operators, absolute spectral summability is equivalent to general
trace-class membership, and the eigenvalue sums recover the complex trace and trace norm.
Diagonal expectations are transported losslessly to real scalars.
-/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ContinuousLinearMap

variable {T : H →L[ℂ] H}

/-- The absolute values of the indexed nonzero real eigenvalues of `T`, with multiplicity, are
summable.

For the compact self-adjoint operators used by this project, this is the spectral summability
condition underlying spectral-trace arguments. The predicate itself deliberately does **not** assert
compactness or symmetry; those hypotheses are supplied separately wherever the spectral theorem is
used.

No separate "independent of the choice of eigenbasis" lemma is needed here: `EigenvectorIndex T`
and the eigenvalue recorded at each index (`a.1.1`) depend only on the eigenspaces of `T` and their
dimensions, not on which orthonormal basis `stdOrthonormalBasis` happens to pick within each
(possibly multi-dimensional) eigenspace. -/
def HasSummableRealEigenvalues (T : H →L[ℂ] H) : Prop :=
  Summable (fun a : EigenvectorIndex T => |a.1.1|)

/-- The (totalized) spectral sum of the indexed nonzero real eigenvalues of `T`, with
multiplicity.  As for Mathlib's `tsum`, this definition is available for every operator; theorems
that identify or manipulate the sum state `HasSummableRealEigenvalues T` explicitly. -/
noncomputable def spectralTrace (T : H →L[ℂ] H) : ℝ :=
  ∑' a : EigenvectorIndex T, a.1.1

omit [CompleteSpace H] in
/-- Splits the spectral-trace `tsum` over `EigenvectorIndex S` into an outer sum over the
base nonzero eigenvalues and an inner finite sum over each eigenspace's basis vectors. -/
theorem tsum_eigenvectorIndex_eq_tsum_mul_finrank {S : H →L[ℂ] H}
    (hS : Summable (fun a : EigenvectorIndex S => a.1.1)) :
    ∑' a : EigenvectorIndex S, a.1.1 =
      ∑' μ : { ν : ℝ // ν ≠ 0 },
        (Module.finrank ℂ (Module.End.eigenspace (S : H →ₗ[ℂ] H) (μ.1 : ℂ)) : ℝ) * μ.1 := by
  have hsplit : ∑' a : EigenvectorIndex S, a.1.1 =
      ∑' (μ : { ν : ℝ // ν ≠ 0 }) (i : Fin (Module.finrank ℂ
        (Module.End.eigenspace (S : H →ₗ[ℂ] H) (μ.1 : ℂ)))), (⟨μ, i⟩ : EigenvectorIndex S).1.1 :=
    hS.tsum_sigma
  rw [hsplit]
  refine tsum_congr fun μ => ?_
  simp [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ContinuousLinearMap

variable {T : H →L[ℂ] H}

/-- The eigenvector expansion of a compact self-adjoint operator, paired with a vector, sums to the
lossless real diagonal expectation. -/
theorem hasSum_eigen_expansion_diagonalExpectationValue
    (hT : IsCompactOperator T) (hTself : IsSelfAdjoint T) (x : H) :
    HasSum (fun a : EigenvectorIndex T =>
      a.1.1 * ‖(inner ℂ (eigenvectorFamily hT a) x : ℂ)‖ ^ 2)
      (diagonalExpectationValue T hTself x) := by
  set e := eigenvectorFamily hT with he_def
  have hs := (hasSum_eigenvectorFamily hT hTself.isSymmetric x).mapL (innerSL ℂ x)
  rw [← he_def] at hs
  have hs' :
      HasSum (fun a : EigenvectorIndex T =>
        ((a.1.1 * ‖(inner ℂ (e a) x : ℂ)‖ ^ 2 : ℝ) : ℂ))
        (inner ℂ x (T x)) := by
    simpa using HasSum.congr_fun hs fun a => by
      symm
      have hstep : (innerSL ℂ x ((a.1.1 : ℂ) • (inner ℂ (e a) x : ℂ) • e a) : ℂ)
          = (a.1.1 : ℂ) * (inner ℂ (e a) x * inner ℂ x (e a) : ℂ) := by
        simp
      rw [hstep, show (inner ℂ x (e a) : ℂ) =
          starRingEnd ℂ (inner ℂ (e a) x) from (inner_conj_symm x (e a)).symm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [← coe_diagonalExpectationValue_right T hTself x] at hs'
  exact Complex.hasSum_ofReal.mp hs'

end ContinuousLinearMap

/-! ## General trace-class and spectral presentations -/

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ContinuousLinearMap

variable {T : H →L[ℂ] H}

private theorem cfcAbs_apply_eigenvector
    (hself : IsSelfAdjoint T) {v : H} {c : ℝ}
    (hv : (T : H →ₗ[ℂ] H) v = (c : ℂ) • v) :
    CFC.abs T v = ((|c| : ℝ) : ℂ) • v := by
  rw [CFC.abs_eq_cfc_norm T hself]
  simpa only [Real.norm_eq_abs] using
    (cfc_apply_eigenvector (T := T) hself hv (f := fun x : ℝ => ‖x‖) continuous_norm)

/-- A diagonal transform of a compact self-adjoint operator has a basis whose diagonal
series agrees with the corresponding transformed nonzero eigenvalue series. The transform must
vanish on the kernel; the sum equivalence does not require summability in advance. -/
theorem exists_diagonal_hilbertBasis_hasSum_iff
    (hcompact : IsCompactOperator T) (hself : IsSelfAdjoint T)
    {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (happly : ∀ (v : H) (c : ℝ),
      (T : H →ₗ[ℂ] H) v = (c : ℂ) • v → S v = (f c : ℂ) • v) :
    ∃ (u : Set H) (b : HilbertBasis u ℂ H), ∀ c : ℝ,
      HasSum (fun i => diagonalExpectationValue S hS (b i)) c ↔
      HasSum (fun a : EigenvectorIndex T => f a.1.1) c := by
  classical
  let hsym : T.IsSymmetric := hself.isSymmetric
  let e : EigenvectorIndex T → H := eigenvectorFamily hcompact
  have he : Orthonormal ℂ e := by
    simpa [e] using orthonormal_eigenvectorFamily hcompact hsym
  obtain ⟨u, b, j, hj, hb_j, hker⟩ :=
    exists_hilbertBasis_extension_eigenvectorFamily hcompact hsym
  let g : u → ℝ := fun i => diagonalExpectationValue S hS (b i)
  have hpoint (a : EigenvectorIndex T) : g (j a) = f a.1.1 := by
    change diagonalExpectationValue S hS (b (j a)) = f a.1.1
    apply Complex.ofReal_injective
    rw [coe_diagonalExpectationValue_right, hb_j,
      happly (e a) a.1.1 (apply_eigenvectorFamily hcompact a),
      inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K, he.1 a]
    simp
  have hzero (x : u) (hx : x ∉ Set.range j) : g x = 0 := by
    change diagonalExpectationValue S hS (b x) = 0
    have hxker := hker x hx
    have hSzero : S (b x) = 0 := by
      simpa only [hf0, Complex.ofReal_zero, zero_smul] using
        happly (b x) 0 (by simpa using hxker)
    apply Complex.ofReal_injective
    rw [coe_diagonalExpectationValue_right, hSzero]
    simp
  refine ⟨u, b, fun c => ?_⟩
  change HasSum g c ↔ HasSum (fun a : EigenvectorIndex T => f a.1.1) c
  constructor
  · intro hfull
    have hrestricted : HasSum (g ∘ j) c := (hj.hasSum_iff hzero).mpr hfull
    exact hrestricted.congr_fun fun a => (hpoint a).symm
  · intro hweights
    have hrestricted : HasSum (g ∘ j) c := HasSum.congr_fun hweights hpoint
    exact (hj.hasSum_iff hzero).mp hrestricted

/-- On compact self-adjoint operators, general trace-class membership is exactly absolute
summability of the nonzero real eigenvalues with multiplicity. -/
theorem isTraceClass_iff_hasSummableRealEigenvalues
    (hcompact : IsCompactOperator T) (hself : IsSelfAdjoint T) :
    IsTraceClass T ↔ HasSummableRealEigenvalues T := by
  obtain ⟨u, b, hb⟩ := exists_diagonal_hilbertBasis_hasSum_iff hcompact hself
    (CFC.abs_nonneg T).isSelfAdjoint abs abs_zero
    (fun _ _ hv => cfcAbs_apply_eigenvector hself hv)
  constructor
  · intro htrace
    exact ((hb _).mp (htrace.hasSum_abs_diagonalExpectationValue b)).summable
  · intro hspec
    have hweights : Summable (fun a : EigenvectorIndex T => |a.1.1|) := hspec
    exact (isTraceClass_iff_isTraceClassWrt b T).mpr ((hb _).mpr hweights.hasSum).summable

/-- A self-adjoint trace-class operator has absolutely summable nonzero real eigenvalues. -/
theorem IsTraceClass.hasSummableRealEigenvalues
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) :
    HasSummableRealEigenvalues T :=
  (isTraceClass_iff_hasSummableRealEigenvalues hT.isCompact hself).1 hT

/-- The lossless real trace of a self-adjoint trace-class operator equals its spectral sum. -/
theorem IsTraceClass.realTrace_eq_spectralTrace
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) :
    hT.realTrace hself = spectralTrace T := by
  obtain ⟨u, b, hb⟩ := exists_diagonal_hilbertBasis_hasSum_iff hT.isCompact hself
    hself (fun c => c) rfl (fun _ _ hv => hv)
  exact ((hb _).mp (hT.hasSum_realTrace hself b)).tsum_eq.symm

/-- `spectralTrace` can be computed against any Hilbert basis using lossless diagonal expectation
values. -/
theorem hasSum_diagonalExpectationValue_eq_spectralTrace
    (hT : IsCompactOperator T) (hTself : IsSelfAdjoint T)
    (h : HasSummableRealEigenvalues T) {ι : Type*} (d : HilbertBasis ι ℂ H) :
    HasSum (fun i => diagonalExpectationValue T hTself (d i)) (spectralTrace T) := by
  have htrace : IsTraceClass T :=
    (isTraceClass_iff_hasSummableRealEigenvalues hT hTself).mpr h
  rw [← htrace.realTrace_eq_spectralTrace hTself]
  exact htrace.hasSum_realTrace hTself d

/-- On self-adjoint trace-class operators, the general complex trace agrees with the real spectral
trace after coercion to `ℂ`. -/
theorem IsTraceClass.trace_eq_spectralTrace
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) :
    hT.trace = (spectralTrace T : ℂ) := by
  rw [← hT.realTrace_eq_spectralTrace hself, hT.coe_realTrace hself]

/-- On self-adjoint trace-class operators, the canonical trace norm is the absolute eigenvalue sum
with multiplicity. -/
theorem IsTraceClass.traceNorm_eq_tsum_abs_eigenvalues
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) :
    hT.traceNorm = ∑' a : EigenvectorIndex T, |a.1.1| := by
  obtain ⟨u, b, hb⟩ := exists_diagonal_hilbertBasis_hasSum_iff hT.isCompact hself
    (CFC.abs_nonneg T).isSelfAdjoint abs abs_zero
    (fun _ _ hv => cfcAbs_apply_eigenvector hself hv)
  exact ((hb _).mp (hT.hasSum_abs_diagonalExpectationValue b)).tsum_eq.symm

omit [CompleteSpace H] in
/-- Real weights of a positive operator in a diagonalizing Hilbert basis are nonnegative. -/
theorem diagonal_weight_nonneg (hpos : T.IsPositive)
    {ι : Type*} (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hdiag : ∀ i, T (b i) = (w i : ℂ) • b i) (i : ι) :
    0 ≤ w i := by
  have h := hpos.re_inner_nonneg_right (b i)
  rw [hdiag i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h
  simpa using h

/-- The trace of a product with a diagonal trace-class operator is the weighted diagonal
series of the bounded factor. The weights may be complex; positivity and normalization
are not required. -/
theorem IsTraceClass.hasSum_trace_comp_right_diagonal
    (hT : IsTraceClass T) (A : H →L[ℂ] H) {ι : Type*}
    (b : HilbertBasis ι ℂ H) (w : ι → ℂ)
    (hdiag : ∀ i, T (b i) = w i • b i) :
    HasSum (fun i => w i * inner ℂ (b i) (A (b i))) (hT.comp_right A).trace := by
  rw [hT.trace_comp_comm A]
  exact HasSum.congr_fun ((hT.comp_left A).hasSum_trace b) fun i => by
    rw [mul_apply_eq_comp, hdiag i, map_smul, inner_smul_right]

/-- For real diagonal weights and a self-adjoint bounded factor, the trace pairing
has the corresponding lossless real series. -/
theorem IsTraceClass.hasSum_real_trace_comp_right_diagonal
    (hT : IsTraceClass T) (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {ι : Type*}
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hdiag : ∀ i, T (b i) = (w i : ℂ) • b i)
    {r : ℝ} (hr : (hT.comp_right A).trace = (r : ℂ)) :
    HasSum (fun i => w i * diagonalExpectationValue A hA (b i)) r := by
  apply Complex.hasSum_ofReal.mp
  rw [← hr]
  simpa only [Complex.ofReal_mul, coe_diagonalExpectationValue_right] using
    hT.hasSum_trace_comp_right_diagonal A b (fun i => (w i : ℂ)) hdiag

/-- The complex trace of a trace-class operator diagonal in a Hilbert basis is the sum
of its diagonal weights. -/
theorem IsTraceClass.hasSum_complex_diagonal_weights
    (hT : IsTraceClass T) {ι : Type*} (b : HilbertBasis ι ℂ H) (w : ι → ℂ)
    (hdiag : ∀ i, T (b i) = w i • b i) : HasSum w hT.trace := by
  exact HasSum.congr_fun (hT.hasSum_trace b) fun i => by
    rw [hdiag i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp

/-- A bounded operator with nonnegative real weights in a diagonalizing Hilbert basis is
trace class exactly when the weights are absolutely summable. -/
theorem isTraceClass_iff_summable_diagonal_weights
    {ι : Type*} (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hdiag : ∀ i, T (b i) = (w i : ℂ) • b i) (hn : ∀ i, 0 ≤ w i) :
    IsTraceClass T ↔ Summable (fun i => ‖w i‖) := by
  constructor
  · intro ht
    have hs := (ht.hasSum_complex_diagonal_weights b (fun i => (w i : ℂ)) hdiag).summable.norm
    simpa [Complex.norm_real, Real.norm_eq_abs] using hs
  · intro hs
    have hc : Summable (fun i => ‖(w i : ℂ)‖) := by simpa using hs
    have heq : T = HilbertBasis.diagonalOp b (fun i => (w i : ℂ)) := by
      apply ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
      rintro _ ⟨i, rfl⟩
      rw [hdiag i, HilbertBasis.diagonalOp_apply_basis b _ hc i]
    rw [heq]
    exact HilbertBasis.diagonalOp_isTraceClass b w hs hn

/-- The real trace of a self-adjoint trace-class operator is the sum of its
real diagonal weights in a diagonalizing Hilbert basis. -/
theorem IsTraceClass.hasSum_diagonal_weights
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) {ι : Type*}
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hdiag : ∀ i, T (b i) = (w i : ℂ) • b i) :
    HasSum w (hT.realTrace hself) :=
  HasSum.congr_fun (hT.hasSum_realTrace hself b) fun i => by
    symm
    apply Complex.ofReal_injective
    rw [coe_diagonalExpectationValue_right, hdiag i, inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp

/-- A positive trace-class factor has continuous trace pairings with uniformly bounded
operator families whose diagonal matrix coefficients in its diagonalizing basis are continuous.
Operator-norm continuity of the family is not required. -/
theorem IsTraceClass.continuous_trace_comp_right_of_diagonal
    (hT : IsTraceClass T) (hpos : T.IsPositive)
    {X ι : Type*} [TopologicalSpace X] (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hdiag : ∀ i, T (b i) = (w i : ℂ) • b i)
    (F : X → (H →L[ℂ] H)) (C : ℝ) (hbound : ∀ t, ‖F t‖ ≤ C)
    (hcoeff : ∀ i, Continuous (fun t => inner ℂ (b i) (F t (b i)))) :
    Continuous (fun t => (hT.comp_right (F t)).trace) := by
  have heq : (fun t => (hT.comp_right (F t)).trace) =
      (fun t => ∑' i, (w i : ℂ) * inner ℂ (b i) (F t (b i))) :=
    funext fun t => (hT.hasSum_trace_comp_right_diagonal (F t) b
      (fun i => (w i : ℂ)) hdiag).tsum_eq.symm
  rw [heq]
  apply continuous_tsum (fun i => continuous_const.mul (hcoeff i))
    ((hT.hasSum_diagonal_weights hpos.isSelfAdjoint b w hdiag).summable.mul_right C)
  intro i t
  have hw := diagonal_weight_nonneg hpos b w hdiag i
  have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
  have hdiag' : ‖inner ℂ (b i) (F t (b i))‖ ≤ C := by
    calc
      _ ≤ ‖b i‖ * ‖F t (b i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖b i‖ * (‖F t‖ * ‖b i‖) :=
        mul_le_mul_of_nonneg_left ((F t).le_opNorm _) (norm_nonneg _)
      _ ≤ C := by simpa only [hnorm, one_mul, mul_one] using hbound t
  simpa only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw] using
    mul_le_mul_of_nonneg_left hdiag' hw

/-- The trace pairing with any bounded operator is the convergent eigenvector-weighted
diagonal series of a self-adjoint trace-class operator. Neither positivity nor normalization
of the trace-class factor is required. -/
theorem IsTraceClass.hasSum_trace_comp_right_eigenvector
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) (A : H →L[ℂ] H) :
    HasSum (fun a : EigenvectorIndex T => (a.1.1 : ℂ) *
      (inner ℂ (eigenvectorFamily hT.isCompact a)
        (A (eigenvectorFamily hT.isCompact a)) : ℂ)) (hT.comp_right A).trace := by
  classical
  rw [hT.trace_comp_comm A]
  obtain ⟨u, b, j, hj, hb_j, hker⟩ :=
    exists_hilbertBasis_extension_eigenvectorFamily hT.isCompact hself.isSymmetric
  let g : u → ℂ := fun i => inner ℂ (b i) ((A * T) (b i))
  have hpoint (a : EigenvectorIndex T) :
      g (j a) = (a.1.1 : ℂ) *
        inner ℂ (eigenvectorFamily hT.isCompact a) (A (eigenvectorFamily hT.isCompact a)) := by
    change inner ℂ (b (j a)) ((A * T) (b (j a))) = _
    have hev : T (eigenvectorFamily hT.isCompact a) =
        (a.1.1 : ℂ) • eigenvectorFamily hT.isCompact a :=
      apply_eigenvectorFamily hT.isCompact a
    rw [hb_j, mul_apply_eq_comp, hev, map_smul, inner_smul_right]
  have hzero (x : u) (hx : x ∉ Set.range j) : g x = 0 := by
    change inner ℂ (b x) ((A * T) (b x)) = 0
    simp [mul_apply_eq_comp, hker x hx]
  have hfull : HasSum g (hT.comp_left A).trace := (hT.comp_left A).hasSum_trace b
  simpa only [Function.comp_apply] using
    HasSum.congr_fun ((hj.hasSum_iff hzero).mpr hfull) fun a => (hpoint a).symm

/-- The spectral trace pairing with a self-adjoint bounded operator is a lossless real series.
The real sum value is identified by its exact complex embedding. -/
theorem IsTraceClass.hasSum_real_trace_comp_right_eigenvector
    (hT : IsTraceClass T) (hself : IsSelfAdjoint T) (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {r : ℝ} (hr : (hT.comp_right A).trace = (r : ℂ)) :
    HasSum (fun a : EigenvectorIndex T => a.1.1 *
      diagonalExpectationValue A hA (eigenvectorFamily hT.isCompact a)) r := by
  apply Complex.hasSum_ofReal.mp
  rw [← hr]
  simpa only [Complex.ofReal_mul, coe_diagonalExpectationValue_right] using
    hT.hasSum_trace_comp_right_eigenvector hself A

end ContinuousLinearMap

/-! ## Spectral trace for positive diagonal operators -/

noncomputable section

namespace HilbertBasis

open ContinuousLinearMap

variable {ι : Type*}

/-- The spectral trace of a diagonal operator with nonnegative weights is their sum. -/
theorem spectralTrace_diagonalOp_eq_tsum (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (ha_nonneg : ∀ i, 0 ≤ a i) :
    spectralTrace (diagonalOp b (fun i => (a i : ℂ))) = ∑' i, a i := by
  let T := diagonalOp b (fun i => (a i : ℂ))
  let hpos := diagonalOp_isPositive b a ha ha_nonneg
  let hstc := diagonalOp_isTraceClass b a ha ha_nonneg
  have htrace := hstc.hasSum_realTrace hpos.isSelfAdjoint b
  rw [hstc.realTrace_eq_spectralTrace hpos.isSelfAdjoint] at htrace
  have hpoint :
      (fun i => diagonalExpectationValue T hpos.isSelfAdjoint (b i)) = a := by
    funext i
    simpa [T] using diagonalExpectationValue_diagonalOp b a ha ha_nonneg i
  change HasSum (fun i => diagonalExpectationValue T hpos.isSelfAdjoint (b i))
    (spectralTrace T) at htrace
  rw [hpoint] at htrace
  exact htrace.tsum_eq.symm

end HilbertBasis
