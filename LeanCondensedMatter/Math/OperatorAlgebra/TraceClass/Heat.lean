import LeanCondensedMatter.Math.Analysis.InfiniteSum.Exponential
import LeanCondensedMatter.Math.OperatorAlgebra.Ideals.HilbertSchmidt
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.General
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral
import LeanCondensedMatter.Math.OperatorTheory.Spectral.EigenvectorFamily
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.CompactResolvent
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.Heat
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.LowerResolvent

set_option linter.style.header false

/-!
# Heat trace from a compact lower resolvent

For a self-adjoint partial operator bounded below, the energy sum counts
each dimension of each nonzero resolvent eigenspace. Compactness gives the
basis, not summability. A Hilbert–Schmidt resolvent suffices at every positive time.
-/

namespace LinearPMap

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {a m β : ℝ}
variable (hA : IsSelfAdjoint A) (ha : a < m) (hm : HasFormLowerBound A m)
    (hβ : 0 < β)

private theorem exists_diagonal_heatOperator_of_compact
    (hR : IsCompactOperator (lowerResolvent A hA ha hm)) :
    ∃ b : HilbertBasis (EigenvectorIndex (lowerResolvent A hA ha hm)) ℂ H,
      ∀ i, heatOperator A hA hm hβ (b i) =
        (Real.exp (-β * (a + i.1.1⁻¹)) : ℂ) • b i := by
  obtain ⟨b, hb⟩ := exists_eigenbasis_of_isCompactOperator_lowerResolvent hA ha hm hR
  refine ⟨b, fun i => ?_⟩
  obtain ⟨x, hx, he⟩ := (hb i).2
  rw [← hx] at he ⊢
  exact heatOperator_apply_of_eigenvector hA hm hβ x _ he

/-- Thermal truncation error in trace norm: trace-class heat at the earlier time `β`
suffices to control the unoccupied tail at `β + γ`. This requires neither a compact
resolvent nor a finite-dimensional occupied subspace. -/
theorem traceNorm_heatOperator_unoccupied_le {μ γ : ℝ} (hγ : 0 < γ) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-lowerResolvent A hA ha hm))
    (hK : IsTraceClass (heatOperator A hA hm hβ)) :
    ∃ h : IsTraceClass (heatOperator A hA hm (add_pos hβ hγ) *
        (1 - gapProjection A hA ha hm hμ hg)),
      h.traceNorm ≤ Real.exp (-γ * μ) * hK.traceNorm := by
  rw [heatOperator_add hA hm hβ hγ, mul_assoc]
  exact ⟨hK.comp_right _, (hK.traceNorm_comp_right_le _).trans
    (mul_le_mul_of_nonneg_right (norm_heatOperator_mul_one_sub_gapProjection_le hA hm hγ ha hμ hg)
      hK.traceNorm_nonneg)⟩

/-- The error of replacing a heat-weighted observable trace by its occupied contribution.
The same scalar `z` normalizes both traces: choose the full partition function for an
expectation contribution, or `1` for the unnormalized trace. This is not an error bound
for a truncated state normalized by its own partition function. -/
theorem norm_heatObservable_div_sub_occupied_le
    {A : H →ₗ.[ℂ] H} {a m β γ μ : ℝ}
    (hA : IsSelfAdjoint A) (ha : a < m) (hm : A.HasFormLowerBound m)
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : a < μ)
    (hg : -((μ - a)⁻¹) ∉ spectrum ℝ (-A.lowerResolvent hA ha hm))
    (hK : IsTraceClass (A.heatOperator hA hm hβ)) (W : H →L[ℂ] H) (z : ℂ) :
    let K := A.heatOperator hA hm (add_pos hβ hγ)
    let P := A.gapProjection hA ha hm hμ hg
    ∃ (hFull : IsTraceClass (K * W)) (hOcc : IsTraceClass (K * P * W)),
      ‖hFull.trace / z - hOcc.trace / z‖ ≤
        ‖W‖ * (Real.exp (-γ * μ) * hK.traceNorm) / ‖z‖ := by
  dsimp only
  let K := A.heatOperator hA hm (add_pos hβ hγ)
  let P := A.gapProjection hA ha hm hμ hg
  have hTotal : IsTraceClass K := by
    dsimp only [K]
    rw [LinearPMap.heatOperator_add hA hm hβ hγ]
    exact hK.comp_right _
  let hOcc := (hTotal.comp_right P).comp_right W
  obtain ⟨hTail, hBound⟩ :=
    LinearPMap.traceNorm_heatOperator_unoccupied_le hA ha hm hβ hγ hμ hg hK
  refine ⟨hTotal.comp_right W, hOcc, ?_⟩
  have heq : (K * P * W) + K * (1 - P) * W = K * W := by
    rw [← add_mul, ← mul_add]
    simp
  have hadd := hOcc.trace_add (hTail.comp_right W)
  have htrace : (hTotal.comp_right W).trace = hOcc.trace + (hTail.comp_right W).trace := by
    have hcongr {S T : H →L[ℂ] H} (e : S = T) (hS : IsTraceClass S)
        (hT : IsTraceClass T) : hT.trace = hS.trace := by cases e; rfl
    exact (hcongr heq _ _).trans hadd
  rw [← sub_div, htrace, add_sub_cancel_left, norm_div]
  exact div_le_div_of_nonneg_right
    ((hTail.norm_trace_comp_right_le W).trans
      (mul_le_mul_of_nonneg_left hBound (norm_nonneg W))) (norm_nonneg z)

/-- Exact Boltzmann summability criterion at a fixed positive time. -/
theorem isTraceClass_heatOperator_iff_of_compact_lowerResolvent
    (hR : IsCompactOperator (lowerResolvent A hA ha hm)) :
    IsTraceClass (heatOperator A hA hm hβ) ↔
      Summable (fun i : EigenvectorIndex (lowerResolvent A hA ha hm) =>
        Real.exp (-β * (a + i.1.1⁻¹))) := by
  obtain ⟨b, hb⟩ := exists_diagonal_heatOperator_of_compact hA ha hm hβ hR
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    isTraceClass_iff_summable_diagonal_weights b
      (fun i => (Real.exp (-β * (a + i.1.1⁻¹)) : ℂ)) hb

/-- Heat is trace class at every inverse temperature above a nonnegative
threshold iff the multiplicity-counted spectrum obeys every exponential
counting bound above that threshold. At zero this is subexponential growth. -/
theorem forall_isTraceClass_heatOperator_iff_card_le
    (hR : IsCompactOperator (lowerResolvent A hA ha hm)) {b : ℝ} (hb : 0 ≤ b) :
    (∀ (β : ℝ) (h : b < β), IsTraceClass (heatOperator A hA hm (hb.trans_lt h))) ↔
      ∀ α : ℝ, b < α → ∃ C : ℝ, ∀ R : ℝ, ∀ s : Finset (EigenvectorIndex (lowerResolvent A hA ha hm)),
        (∀ i ∈ s, a + i.1.1⁻¹ ≤ R) → (s.card : ℝ) ≤ C * Real.exp (α * R) := by
  have hE (i : EigenvectorIndex (lowerResolvent A hA ha hm)) : a ≤ a + i.1.1⁻¹ :=
    le_add_of_nonneg_right (inv_nonneg.mpr
      (eigenvalue_nonneg_of_isPositive (lowerResolvent_isPositive hA ha hm) i))
  refine Iff.trans ?_ (Real.forall_summable_exp_neg_mul_iff_card_le hE hb)
  exact forall_congr' fun _ => forall_congr' fun h =>
    isTraceClass_heatOperator_iff_of_compact_lowerResolvent hA ha hm (hb.trans_lt h) hR

/-- The multiplicity-counted energy sum converges to the canonical real trace. -/
theorem hasSum_heatOperator_trace_of_compact_lowerResolvent
    (hR : IsCompactOperator (lowerResolvent A hA ha hm))
    (hK : IsTraceClass (heatOperator A hA hm hβ)) :
    HasSum (fun i : EigenvectorIndex (lowerResolvent A hA ha hm) =>
      Real.exp (-β * (a + i.1.1⁻¹)))
      (hK.realTrace (heatOperator_isPositive hA hm hβ).isSelfAdjoint) := by
  obtain ⟨b, hb⟩ := exists_diagonal_heatOperator_of_compact hA ha hm hβ hR
  exact hK.hasSum_diagonal_weights (heatOperator_isPositive hA hm hβ).isSelfAdjoint b _ hb

/-- A Hilbert–Schmidt lower resolvent is sufficient for trace-class heat at
every positive time, without a separate hypothesis on the eigenvalue growth. -/
theorem isTraceClass_heatOperator_of_isHilbertSchmidt_lowerResolvent
    (hR : IsHilbertSchmidt (lowerResolvent A hA ha hm)) :
    IsTraceClass (heatOperator A hA hm hβ) := by
  obtain ⟨b, hb⟩ := exists_eigenbasis_of_isCompactOperator_lowerResolvent hA ha hm hR.isCompact
  apply (isTraceClass_heatOperator_iff_of_compact_lowerResolvent hA ha hm hβ hR.isCompact).2
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_
    ((hR.hasSum_norm_sq_apply b).summable.mul_left (Real.exp (-β * a) * (2 / β ^ 2)))
  intro i
  have hr := lt_of_le_of_ne
    (eigenvalue_nonneg_of_isPositive (lowerResolvent_isPositive hA ha hm) i) i.1.2.symm
  rw [(hb i).1, norm_smul, b.orthonormal.1 i, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_add, Real.exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [neg_mul, ← div_eq_mul_inv, Real.exp_neg]
  have hx := div_pos hβ hr
  have h : (β / i.1.1) ^ 2 / 2 ≤ Real.exp (β / i.1.1) := by
    linarith only [hx, Real.quadratic_le_exp_of_nonneg hx.le]
  refine le_trans ((inv_le_inv₀ (Real.exp_pos _) (div_pos (sq_pos_of_pos hx) zero_lt_two)).mpr h) ?_
  apply le_of_eq
  rw [inv_div, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]

end LinearPMap
