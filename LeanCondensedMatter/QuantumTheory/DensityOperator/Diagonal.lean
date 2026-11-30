import LeanCondensedMatter.Analysis.Operator.Spectral.EigenvectorFamily
import LeanCondensedMatter.Analysis.InfiniteSum.Normalization
import LeanCondensedMatter.Analysis.Operator.TraceClass.Trace
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Diagonal density operators

Construction, spectral diagonalization, and expectation formulas for density operators in Hilbert bases.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Normalize summable nonnegative diagonal weights to obtain a density operator. -/
def diagonalDensityOperator (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (ha_nonneg : ∀ i, 0 ≤ a i)
    (hZ : 0 < ∑' i, a i) : DensityOperator H := by
  let p : ι → ℝ := Real.normalizedWeight a
  have hp_nonneg : ∀ i, 0 ≤ p i :=
    Real.normalizedWeight_nonneg a ha_nonneg
  have hp_norm : Summable fun i => ‖p i‖ :=
    Real.summable_norm_normalizedWeight a ha
  let hpos :=
    HilbertBasis.diagonalOp_isPositive b p hp_norm hp_nonneg
  let htrace :=
    HilbertBasis.diagonalOp_isTraceClass b p hp_norm hp_nonneg
  refine
    { op := HilbertBasis.diagonalOp b (fun i => (p i : ℂ))
      pos := hpos
      isTraceClass := htrace
      trace_eq_one := ?_ }
  have htraceSum :
      HasSum (fun i => (p i : ℂ)) htrace.trace := by
    exact HasSum.congr_fun (htrace.hasSum_trace b) fun i => by
      rw [HilbertBasis.diagonalOp_apply_basis b (fun i => (p i : ℂ))
        (by simpa using hp_norm) i]
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
  have hp_hasSum : HasSum p 1 :=
    Real.hasSum_normalizedWeight a (Summable.of_norm ha) hZ.ne'
  exact htraceSum.unique (Complex.hasSum_ofReal.mpr hp_hasSum)

/-- Every density operator is diagonal in a Hilbert basis. The basis extends the canonical
orthonormal family of nonzero spectral eigenvectors; all additional basis vectors lie in the
kernel and therefore have weight zero. -/
theorem DensityOperator.exists_diagonal_hilbertBasis (ρ : DensityOperator H) :
    ∃ (u : Set H) (b : HilbertBasis u ℂ H) (w : u → ℝ),
      ∀ i, ρ.op (b i) = (w i : ℂ) • b i := by
  classical
  let hρcompact : IsCompactOperator ρ.op := ρ.spectralTraceClass.compact
  obtain ⟨u, b, j, -, hb_j, hker⟩ :=
    exists_hilbertBasis_extension_eigenvectorFamily hρcompact ρ.isSymmetric
  have heigen (x : u) : ∃ c : ℝ, ρ.op (b x) = (c : ℂ) • b x := by
    by_cases hx : x ∈ Set.range j
    · rcases hx with ⟨a, rfl⟩
      refine ⟨a.1.1, ?_⟩
      rw [hb_j]
      exact apply_eigenvectorFamily hρcompact a
    · refine ⟨0, ?_⟩
      simpa using hker x hx
  choose w hw using heigen
  exact ⟨u, b, w, hw⟩

/-- A real eigenvalue appearing in a diagonalization of a positive density operator is
nonnegative. -/
theorem DensityOperator.diagonal_weight_nonneg (ρ : DensityOperator H)
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) (i : ι) :
    0 ≤ w i := by
  have h := ρ.pos.re_inner_nonneg_right (b i)
  rw [hρ i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h
  simpa using h

/-- The diagonal expectation series is absolutely summable and has sum equal to the canonical
complex density-state expectation. -/
theorem DensityOperator.hasSum_expectation_diagonal (ρ : DensityOperator H)
    (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    HasSum (fun i => (w i : ℂ) * inner ℂ (b i) (A (b i))) (ρ.expectation A) := by
  have hsum :
      HasSum (fun i => inner ℂ (b i) ((ρ.op * A) (b i))) (ρ.expectation A) := by
    rw [ρ.expectation_apply]
    exact (ρ.isTraceClass.comp_right A).hasSum_trace b
  exact HasSum.congr_fun hsum fun i => by
    symm
    rw [mul_apply_eq_comp]
    calc
      inner ℂ (b i) (ρ.op (A (b i))) =
          inner ℂ (ρ.op (b i)) (A (b i)) := by
        simpa only [ρ.isSelfAdjoint.adjoint_eq] using
          (ContinuousLinearMap.adjoint_inner_right ρ.op (b i) (A (b i)))
      _ = (w i : ℂ) * inner ℂ (b i) (A (b i)) := by
        rw [hρ i, inner_smul_left]
        simp

/-- Dimension-independent diagonal expectation formula over a Hilbert basis. -/
theorem DensityOperator.expectation_eq_tsum_diagonal (ρ : DensityOperator H)
    (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    ρ.expectation A = ∑' i, (w i : ℂ) * inner ℂ (b i) (A (b i)) :=
  (ρ.hasSum_expectation_diagonal A b w hρ).tsum_eq.symm

/-- A trace-class density operator diagonal in a Hilbert basis has an absolutely
convergent expectation series, which may be regrouped by any map of basis labels.
This does not assert trace continuity in the operator norm. -/
theorem DensityOperator.expectation_eq_tsum_fiberwise (ρ : DensityOperator H)
    (A : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i)
    {κ : Type*} (f : ι → κ) :
    ρ.expectation A =
      ∑' k : κ, ∑' i : {i : ι // f i = k},
        (w i.val : ℂ) * inner ℂ (b i.val) (A (b i.val)) :=
  ((ρ.hasSum_expectation_diagonal A b w hρ).tsum_fiberwise f).tsum_eq.symm

/-- For an observable, the same diagonal formula is a lossless real-valued series. -/
theorem DensityOperator.hasSum_real_expectation_diagonal (ρ : DensityOperator H)
    (A : Observable H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    HasSum (fun i => w i * diagonalExpectationValue A.1 A.2 (b i))
      (Complex.selfAdjointEquiv ⟨ρ.expectation A.1,
        ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩) := by
  have hcomplex :
      HasSum
        (fun i => ((w i * diagonalExpectationValue A.1 A.2 (b i) : ℝ) : ℂ))
        (ρ.expectation A.1) :=
    HasSum.congr_fun (ρ.hasSum_expectation_diagonal A.1 b w hρ) fun i => by
      rw [Complex.ofReal_mul, coe_diagonalExpectationValue_right]
  apply Complex.hasSum_ofReal.mp
  rw [Complex.coe_selfAdjointEquiv]
  exact hcomplex

/-- The real-valued observable expectation is the `tsum` of the weighted diagonal values. -/
theorem DensityOperator.real_expectation_eq_tsum_diagonal (ρ : DensityOperator H)
    (A : Observable H) (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    Complex.selfAdjointEquiv ⟨ρ.expectation A.1,
        ρ.expectation_isSelfAdjoint_of_isSymmetric A.2.isSymmetric⟩ =
      ∑' i, w i * diagonalExpectationValue A.1 A.2 (b i) :=
  (ρ.hasSum_real_expectation_diagonal A b w hρ).tsum_eq.symm

/-- If a density operator is diagonal in a Hilbert basis, its weights sum to one. -/
theorem DensityOperator.hasSum_diagonal_weights (ρ : DensityOperator H)
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (happly : ∀ i, ρ.op (b i) = (w i : ℂ) • b i) :
    HasSum w 1 :=
  HasSum.congr_fun (ρ.hasSum_diagonalExpectationValue_eq_one b) fun i => by
    symm
    apply Complex.ofReal_injective
    rw [coe_diagonalExpectationValue_right, happly i, inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp

/-- Uniformly bounded operator families have continuous density expectations when their diagonal
matrix coefficients are continuous. Operator-norm continuity is not required. -/
theorem DensityOperator.continuous_expectation_of_diagonal
    {T : Type*} [TopologicalSpace T] (ρ : DensityOperator H)
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (hρ : ∀ i, ρ.op (b i) = (w i : ℂ) • b i)
    (F : T → (H →L[ℂ] H)) (C : ℝ) (hbound : ∀ t, ‖F t‖ ≤ C)
    (hcoeff : ∀ i, Continuous (fun t => inner ℂ (b i) (F t (b i)))) :
    Continuous (fun t => ρ.expectation (F t)) := by
  have heq : (fun t => ρ.expectation (F t)) =
      (fun t => ∑' i, (w i : ℂ) * inner ℂ (b i) (F t (b i))) :=
    funext fun t => ρ.expectation_eq_tsum_diagonal (F t) b w hρ
  rw [heq]
  apply continuous_tsum (fun i => continuous_const.mul (hcoeff i))
    ((ρ.hasSum_diagonal_weights b w hρ).summable.mul_right C)
  intro i t
  have hw := ρ.diagonal_weight_nonneg b w hρ i
  have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
  have hdiag : ‖inner ℂ (b i) (F t (b i))‖ ≤ C := by
    calc
      _ ≤ ‖b i‖ * ‖F t (b i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖b i‖ * (‖F t‖ * ‖b i‖) :=
        mul_le_mul_of_nonneg_left ((F t).le_opNorm _) (norm_nonneg _)
      _ ≤ C := by simpa only [hnorm, one_mul, mul_one] using hbound t
  simpa only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw] using
    mul_le_mul_of_nonneg_left hdiag hw

/-- A nonnegative diagonal weight of a density operator is at most one. -/
theorem DensityOperator.diagonal_weight_le_one (ρ : DensityOperator H)
    (b : HilbertBasis ι ℂ H) (w : ι → ℝ)
    (happly : ∀ i, ρ.op (b i) = (w i : ℂ) • b i)
    (i : ι) :
    w i ≤ 1 := by
  have hw_nonneg : ∀ j, 0 ≤ w j :=
    ρ.diagonal_weight_nonneg b w happly
  have hs := (ρ.hasSum_diagonal_weights b w happly).summable
  calc
    w i ≤ ∑' j, w j := hs.le_tsum i (fun j _ => hw_nonneg j)
    _ = 1 := (ρ.hasSum_diagonal_weights b w happly).tsum_eq

/-- The normalized diagonal density operator acts by its normalized weight. -/
theorem diagonalDensityOperator_apply_basis (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (ha : Summable fun i => ‖a i‖) (ha_nonneg : ∀ i, 0 ≤ a i)
    (hZ : 0 < ∑' i, a i) (i : ι) :
    (diagonalDensityOperator b a ha ha_nonneg hZ).op (b i) =
      (Real.normalizedWeight a i : ℂ) • b i := by
  change HilbertBasis.diagonalOp b
      (fun i => (Real.normalizedWeight a i : ℂ)) (b i) = _
  simpa using HilbertBasis.diagonalOp_apply_basis b
    (fun i => (Real.normalizedWeight a i : ℂ))
    (by simpa using Real.summable_norm_normalizedWeight a ha) i

end QuantumTheory
