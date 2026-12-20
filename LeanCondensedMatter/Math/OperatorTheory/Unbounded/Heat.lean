import LeanCondensedMatter.Math.OperatorTheory.Unbounded.LowerResolvent
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Heat operators for lower-bounded self-adjoint partial operators

For `A ≥ m I`, use the bounded positive inverse `R = (A - (m - 1) I)⁻¹`.
The continuous function of `R` equal to `exp(-β (m - 1 + 1/r))` for `r > 0`
and zero at `r = 0` gives the heat operator for `β > 0`. The value at zero
accounts for the possible spectral accumulation of the resolvent, not an
eigenvalue of `A`. No powers of the unbounded operator are formed.
-/

namespace LinearPMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {m β : ℝ}

private def heatResolventFunction (a β r : ℝ) : ℝ :=
  Real.exp (-β * a) * expNegInvGlue (r / β)

private theorem continuous_heatResolventFunction (a β : ℝ) :
    Continuous (heatResolventFunction a β) :=
  continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const _))

private theorem heatResolventFunction_of_pos (a : ℝ) (hβ : 0 < β) {r : ℝ} (hr : 0 < r) :
    heatResolventFunction a β r = Real.exp (-β * (a + r⁻¹)) := by
  rw [heatResolventFunction, expNegInvGlue, ite_eq_right (div_pos hr hβ).not_ge,
    ← Real.exp_add, inv_div, div_eq_mul_inv]
  congr 1
  ring

private theorem heatResolventFunction_of_nonpos (a : ℝ) (hβ : 0 < β)
    {r : ℝ} (hr : r ≤ 0) : heatResolventFunction a β r = 0 := by
  rw [heatResolventFunction, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr hβ.le),
    mul_zero]

private theorem sub_one_lt (m : ℝ) : m - 1 < m := sub_lt_self m zero_lt_one

/-- Bounded heat operator at positive inverse temperature for a self-adjoint
partial operator with explicit form lower bound. -/
def heatOperator (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {m β : ℝ} (hm : HasFormLowerBound A m) (_hβ : 0 < β) : H →L[ℂ] H :=
  cfc (heatResolventFunction (m - 1) β) (lowerResolvent A hA (sub_one_lt m) hm)

theorem heatOperator_isPositive
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    (heatOperator A hA hm hβ).IsPositive := by
  exact ContinuousLinearMap.nonneg_iff_isPositive.mp
    (cfc_nonneg fun r _ => mul_nonneg (Real.exp_nonneg _) (expNegInvGlue.nonneg (r / β)))

/-- The heat operator respects the supplied lower form bound, in operator order. -/
theorem heatOperator_le
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    heatOperator A hA hm hβ ≤ Real.exp (-β * m) • (1 : H →L[ℂ] H) := by
  let R := lowerResolvent A hA (sub_one_lt m) hm
  have hR := (lowerResolvent_isPositive hA (sub_one_lt m) hm).isSelfAdjoint
  have hb : ‖R‖ ≤ 1 := by
    have h := norm_lowerResolvent_le hA (sub_one_lt m) hm
    simpa only [sub_sub_cancel, inv_one] using h
  have hs (r : ℝ) (hr : r ∈ spectrum ℝ R) :
      heatResolventFunction (m - 1) β r ≤ Real.exp (-β * m) := by
    by_cases hp : 0 < r
    · have hnr := quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ R hr)
      have hrl : r ≤ 1 := (Real.le_norm_self _).trans (hnr.trans hb)
      have hri : 1 ≤ r⁻¹ := by
        simpa only [inv_one] using (inv_le_inv₀ zero_lt_one hp).mpr hrl
      rw [heatResolventFunction_of_pos _ hβ hp]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (by linarith only [hri]) (neg_nonpos.mpr hβ.le))
    · rw [heatResolventFunction_of_nonpos _ hβ (le_of_not_gt hp)]
      exact Real.exp_nonneg _
  rw [heatOperator, ← Algebra.algebraMap_eq_smul_one]
  exact cfc_le_algebraMap _ _ R hs (continuous_heatResolventFunction _ _).continuousOn hR

/-- The bounded heat operator acts on every domain eigenvector by the
Boltzmann factor. No eigenbasis or trace-class assumption is needed. -/
theorem heatOperator_apply_of_eigenvector
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    (x : A.domain) (E : ℝ) (hx : A x = (E : ℂ) • (x : H)) :
    heatOperator A hA hm hβ (x : H) = (Real.exp (-β * E) : ℂ) • (x : H) := by
  by_cases hzero : (x : H) = 0
  · rw [hzero, (heatOperator A hA hm hβ).map_zero, smul_zero]
  have hE : m ≤ E := by
    have h := hm x
    rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    change m * ‖(x : H)‖ ^ 2 ≤ ((E : ℂ) * (‖(x : H)‖ : ℂ) ^ 2).re at h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    exact (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hzero))).mp h
  let a := m - 1
  have ha : a < m := sub_one_lt m
  have hEa : 0 < E - a := sub_pos.mpr (ha.trans_le hE)
  let R := lowerResolvent A hA ha hm
  have hRx : R (x : H) = (((E - a)⁻¹ : ℝ) : ℂ) • (x : H) := by
    have he := lowerResolvent_apply_shift hA ha hm x
    rw [hx, ← sub_smul, (lowerResolvent A hA ha hm).map_smul, ← Complex.ofReal_sub] at he
    calc
      R (x : H) = (((E - a)⁻¹ : ℝ) : ℂ) • ((↑(E - a) : ℂ) • R (x : H)) := by
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hEa.ne',
          Complex.ofReal_one, one_smul]
      _ = _ := congrArg (_ • ·) he
  have hR := (lowerResolvent_isPositive hA ha hm).isSelfAdjoint
  have he := cfc_apply_eigenvector hR
    (c := (E - a)⁻¹) hRx
    (continuous_heatResolventFunction a β)
  change cfc (heatResolventFunction a β) R (x : H) = _
  rw [he, heatResolventFunction_of_pos _ hβ (inv_pos.mpr hEa), inv_inv, show a + (E - a) = E by ring]

private theorem boundedRealization_spectrum_ge
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m)
    (B : H →L[ℂ] H) (hAB : ∀ x : A.domain, A x = B (x : H))
    {E : ℝ} (hE : E ∈ spectrum ℝ B) : m ≤ E := by
  have hB := isSelfAdjoint_of_boundedRealization A hA B hAB
  have hform (x : H) : m * ‖x‖ ^ 2 ≤ (inner ℂ x (B x)).re := by
    let S : Set H := {y | m * ‖y‖ ^ 2 ≤ (inner ℂ y (B y)).re}
    have hS : _root_.IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
    have hsub : (A.domain : Set H) ⊆ S := fun y hy => by
      simpa only [S, Set.mem_ofPred_eq, hAB] using hm ⟨y, hy⟩
    exact closure_minimal hsub hS (hA.dense_domain x)
  have hlo : algebraMap ℝ (H →L[ℂ] H) m ≤ B := by
    apply ContinuousLinearMap.le_def.mpr
    refine ContinuousLinearMap.isPositive_def'.mpr
      ⟨hB.sub (IsSelfAdjoint.algebraMap (H →L[ℂ] H) (show IsSelfAdjoint m from rfl)),
        fun x => ?_⟩
    change 0 ≤ (inner ℂ ((B - algebraMap ℝ (H →L[ℂ] H) m) x) x).re
    calc
      0 ≤ (inner ℂ x ((B - algebraMap ℝ (H →L[ℂ] H) m) x)).re := by
        rw [_root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
          one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_sub_right,
          inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          Complex.sub_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact sub_nonneg.mpr (hform x)
      _ = _ := inner_re_symm (𝕜 := ℂ) _ _
  have hc : cfc (fun _ : ℝ => m) B ≤ cfc (fun t : ℝ => t) B := by
    rwa [cfc_const m B hB, cfc_id' ℝ B hB]
  exact (cfc_le_iff _ _ B continuousOn_const continuousOn_id hB).mp hc E hE

/-- In the bounded overlap the resolvent construction gives exactly the bounded
Gibbs exponential multiplier. No compactness, trace class, or eigenbasis is needed.
The multiplier is the definition of `QuantumTheory.gibbsOp`. Compare
[Teschl, §3.1, Eqs. (3.55)–(3.56)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=110)
for the restriction to the spectrum and agreement with the bounded calculus. -/
theorem heatOperator_eq_cfc_of_boundedRealization
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β)
    (B : H →L[ℂ] H) (hAB : ∀ x : A.domain, A x = B (x : H)) :
    heatOperator A hA hm hβ = cfc (fun E : ℝ => Real.exp (-β * E)) B := by
  let a := m - 1
  let f : ℝ → ℝ := fun E => (E - a)⁻¹
  have hB := isSelfAdjoint_of_boundedRealization A hA B hAB
  have hpos (E : ℝ) (hE : E ∈ spectrum ℝ B) : 0 < E - a :=
    sub_pos.mpr ((sub_one_lt m).trans_le (boundedRealization_spectrum_ge hA hm B hAB hE))
  have hf : ContinuousOn f (spectrum ℝ B) :=
    (continuous_id.sub continuous_const).continuousOn.inv₀ fun E hE => (hpos E hE).ne'
  have hsub : cfc (fun E : ℝ => E - a) B = B - algebraMap ℝ (H →L[ℂ] H) a := by
    rw [cfc_sub (fun E : ℝ => E) (fun _ => a) B continuousOn_id continuousOn_const,
      cfc_id' ℝ B hB, cfc_const a B hB]
  have hleft : cfc f B * (B - algebraMap ℝ (H →L[ℂ] H) a) = 1 := calc
    _ = cfc (fun E => f E * (E - a)) B := by
      rw [← hsub]
      exact (cfc_mul f (fun E : ℝ => E - a) B hf
        (continuous_id.sub continuous_const).continuousOn).symm
    _ = cfc (fun _ : ℝ => (1 : ℝ)) B := cfc_congr fun E hE => inv_mul_cancel₀ (hpos E hE).ne'
    _ = 1 := by rw [cfc_const 1 B hB, map_one]
  let R := lowerResolvent A hA (sub_one_lt m) hm
  have hR : R = cfc f B := by
    ext x
    have hRx : (B - algebraMap ℝ (H →L[ℂ] H) a) (R x) = x := by
      rw [_root_.sub_apply, Algebra.algebraMap_eq_smul_one,
        _root_.smul_apply, one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ),
        RCLike.ofReal_eq_complex_ofReal]
      simpa only [R, a, hAB] using apply_sub_smul_lowerResolvent hA (sub_one_lt m) hm x
    calc
      R x = (cfc f B * (B - algebraMap ℝ (H →L[ℂ] H) a)) (R x) := by
        rw [hleft, one_apply_eq_self]
      _ = cfc f B x := by rw [mul_apply_eq_comp, hRx]
  change cfc (heatResolventFunction a β) R = _
  rw [hR, ← cfc_comp _ _ B hB (continuous_heatResolventFunction a β).continuousOn hf]
  apply cfc_congr
  intro E hE
  change heatResolventFunction a β ((E - a)⁻¹) = _
  rw [heatResolventFunction_of_pos _ hβ (inv_pos.mpr (hpos E hE)), inv_inv,
    show a + (E - a) = E by ring]

/-- Positive times add under multiplication, without an exponential
series for an unbounded operator. -/
theorem heatOperator_add
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    heatOperator A hA hm (add_pos hβ hγ) =
      heatOperator A hA hm hβ * heatOperator A hA hm hγ := by
  unfold heatOperator
  rw [← cfc_mul _ _ _ (continuous_heatResolventFunction _ _).continuousOn
    (continuous_heatResolventFunction _ _).continuousOn]
  apply cfc_congr
  intro r _
  by_cases hp : 0 < r
  · simp only [heatResolventFunction_of_pos _ (add_pos hβ hγ) hp,
      heatResolventFunction_of_pos _ hβ hp, heatResolventFunction_of_pos _ hγ hp, ← Real.exp_add]
    congr 1
    ring
  · simp only [heatResolventFunction_of_nonpos _ (add_pos hβ hγ) (le_of_not_gt hp),
      heatResolventFunction_of_nonpos _ hβ (le_of_not_gt hp),
      heatResolventFunction_of_nonpos _ hγ (le_of_not_gt hp), mul_zero]

/-- The heat operator is injective, even if zero is an accumulation point
of the resolvent spectrum. This does not assert bounded invertibility. -/
theorem heatOperator_injective
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    Function.Injective (heatOperator A hA hm hβ) := by
  let R := lowerResolvent A hA (sub_one_lt m) hm
  have hR : 0 ≤ R := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (lowerResolvent_isPositive hA (sub_one_lt m) hm)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hz := (ContinuousLinearMap.cfc_apply_eq_zero_iff hR.isSelfAdjoint x
    (continuous_heatResolventFunction (m - 1) β).continuousOn).mp hx
  have hid := ContinuousLinearMap.cfc_apply_eq_zero_iff hR.isSelfAdjoint x
    (f := fun t => t) continuousOn_id
  rw [cfc_id' ℝ R hR.isSelfAdjoint] at hid
  apply (map_eq_zero_iff R (lowerResolvent_injective hA (sub_one_lt m) hm)).mp
  apply hid.mpr
  apply hz.mono
  intro r hr
  by_contra h
  have hp := lt_of_le_of_ne' (spectrum_nonneg_of_nonneg hR r.property) h
  rw [heatResolventFunction_of_pos _ hβ hp] at hr
  exact (Real.exp_pos _).ne' hr

/-- On a nontrivial Hilbert space the heat operator is nonzero. -/
theorem heatOperator_ne_zero [Nontrivial H]
    (hA : IsSelfAdjoint A) (hm : HasFormLowerBound A m) (hβ : 0 < β) :
    heatOperator A hA hm hβ ≠ 0 :=
  fun h => LinearMap.ne_zero_of_injective (f := (heatOperator A hA hm hβ).toLinearMap)
    (heatOperator_injective hA hm hβ) (congrArg ContinuousLinearMap.toLinearMap h)

end

end LinearPMap
