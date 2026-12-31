import LeanCondensedMatter.Math.OperatorTheory.DiagonalExpectation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

set_option linter.style.header false

/-!
# Polar factor for bounded operators

For a bounded endomorphism `T`, the polar partial isometry `U` satisfies
`U U† U = U`, `U |T| = T` and `U† T = |T|`. Its construction extends the
isometry on the range of `|T|` by zero on the orthogonal complement. Its initial
and final projections are the projections onto the closures of the ranges of
`|T|` and `T`, respectively (Nayak, Corollary 2.2).
-/

noncomputable section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem norm_cfcAbs_apply_eq (T : H →L[ℂ] H) (x : H) :
    ‖CFC.abs T x‖ = ‖T x‖ := by
  have h : (ContinuousLinearMap.adjoint (CFC.abs T)).comp (CFC.abs T) =
      (ContinuousLinearMap.adjoint T).comp T := by
    change star (CFC.abs T) * CFC.abs T = star T * T
    rw [(CFC.abs_nonneg T).isSelfAdjoint.star_eq, CFC.abs_mul_abs]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [apply_norm_sq_eq_inner_adjoint_left (CFC.abs T), apply_norm_sq_eq_inner_adjoint_left T, h]

/-- Polar decomposition with the standard initial and final projections. These
are closed-range projections; the ranges themselves need not be closed. -/
theorem exists_polarPartialIsometry (T : H →L[ℂ] H) :
    ∃ U : H →L[ℂ] H,
      U * star U * U = U ∧
      U * CFC.abs T = T ∧
      star U * T = CFC.abs T ∧
      ‖U‖ ≤ 1 ∧
      star U * U = (CFC.abs T).range.topologicalClosure.starProjection ∧
      U * star U = T.range.topologicalClosure.starProjection := by
  let A : H →L[ℂ] H := CFC.abs T
  let R : Submodule ℂ H := LinearMap.range A.toLinearMap
  let C : Submodule ℂ H := R.topologicalClosure
  let j : R →ₗ[ℂ] C := Submodule.inclusion R.le_topologicalClosure
  have hAxC (x : H) : A x ∈ C :=
    R.le_topologicalClosure (LinearMap.mem_range_self A.toLinearMap x)
  have hj_dense : DenseRange j := by
    change DenseRange (Set.inclusion (show (R : Set H) ⊆ (C : Set H) from R.le_topologicalClosure))
    rw [denseRange_inclusion_iff]
    simpa [C, Submodule.topologicalClosure_coe]
  have hbound : ∃ c : ℝ, ∀ x : H, ‖T x‖ ≤ c * ‖A x‖ := by
    refine ⟨1, fun x => ?_⟩
    rw [one_mul, norm_cfcAbs_apply_eq]
  let f : R →L[ℂ] H := T.toLinearMap.compLeftInverse A.toLinearMap
  let y (x : H) : R := ⟨A x, LinearMap.mem_range_self A.toLinearMap x⟩
  have hf (x : H) : f (y x) = T x :=
    LinearMap.compLeftInverse_apply_of_bdd T.toLinearMap A.toLinearMap hbound x (A x) rfl
  have hf_norm (z : R) : ‖f z‖ = ‖j z‖ := by
    obtain ⟨z, x, rfl⟩ := z
    exact (congrArg norm (hf x)).trans (norm_cfcAbs_apply_eq T x).symm
  letI : CompleteSpace C := R.isClosed_topologicalClosure.completeSpace_coe
  let V : C →ₗᵢ[ℂ] H := f.toLinearMap.extendOfIsometry hj_dense hf_norm
  let U : H →L[ℂ] H := V.toContinuousLinearMap.comp C.orthogonalProjectionOnto
  have hleft : U * A = T := by
    apply ContinuousLinearMap.ext
    intro x
    change V (C.orthogonalProjectionOnto (A x)) = T x
    rw [show C.orthogonalProjectionOnto (A x) = j (y x) from
      C.orthogonalProjectionOnto_mem_subspace_eq_self (j (y x))]
    exact (LinearMap.extendOfIsometry_eq f.toLinearMap hj_dense hf_norm (y x)).trans (hf x)
  have hUU : star U * U = C.starProjection := by
    change (adjoint U).comp U = C.subtypeL.comp C.orthogonalProjectionOnto
    unfold U
    rw [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto,
      ← ContinuousLinearMap.comp_assoc]
    rw [ContinuousLinearMap.comp_assoc C.subtypeL
      (ContinuousLinearMap.adjoint V.toContinuousLinearMap) V.toContinuousLinearMap]
    rw [LinearIsometry.adjoint_comp_self V]
    rfl
  have hpartial : U * star U * U = U := by
    rw [mul_assoc, hUU]
    exact ContinuousLinearMap.ext fun x => congrArg V
      (Submodule.orthogonalProjectionOnto_starProjection_of_le (le_refl C) x)
  have hright : star U * T = A := by
    rw [← hleft, ← mul_assoc, hUU]
    exact ContinuousLinearMap.ext fun x => C.starProjection_eq_self_iff.mpr (hAxC x)
  have hcontract : ‖U‖ ≤ 1 := by
    refine (V.toContinuousLinearMap.opNorm_comp_le C.orthogonalProjectionOnto).trans ?_
    simpa only [one_mul] using
      mul_le_mul V.norm_toContinuousLinearMap_le C.orthogonalProjectionOnto_norm_le
        (norm_nonneg _) zero_le_one
  let Q := U * star U
  let D := T.range.topologicalClosure
  have hproj : IsStarProjection Q := isStarProjection_iff'.mpr
    ⟨by dsimp [Q]; rw [← mul_assoc, hpartial], by simp [Q]⟩
  obtain ⟨hQ, hQeq⟩ := isStarProjection_iff_eq_starProjection_range.mp hproj
  letI : Q.range.HasOrthogonalProjection := hQ
  have hmap : R.map U.toLinearMap = T.range := by
    rw [← LinearMap.range_comp]
    change (U * A).range = T.range
    rw [hleft]
  have hup : U * C.starProjection = U := by rw [← hUU, ← mul_assoc, hpartial]
  have hQT : Q * T = T := by rw [← hleft, ← mul_assoc, hpartial]
  have hR : Q.range = D := by
    refine le_antisymm ?_ (T.range.topologicalClosure_minimal ?_ ?_)
    · calc
        Q.range ≤ U.range := LinearMap.range_comp_le_range (star U).toLinearMap U.toLinearMap
        _ = C.map U.toLinearMap := by
          rw [← C.range_starProjection, ← LinearMap.range_comp]
          exact congrArg (fun F : H →L[ℂ] H => F.range) hup.symm
        _ ≤ D := by simpa only [hmap] using R.topologicalClosure_map U
    · rw [← hQT]
      exact LinearMap.range_comp_le_range T.toLinearMap Q.toLinearMap
    · rw [← Q.range.orthogonal_orthogonal]
      exact Submodule.isClosed_orthogonal _
  exact ⟨U, hpartial, hleft, hright, hcontract, hUU,
    hQeq.trans (Submodule.starProjection_inj.mpr hR)⟩

/-- The polar factor is unique once it is supported on the closed range of `|T|`.
Agreement on the range alone does not constrain its orthogonal complement. -/
theorem eq_of_polarFactorization {T U V : H →L[ℂ] H}
    (hU : U * CFC.abs T = T) (hV : V * CFC.abs T = T)
    (hsU : U * (CFC.abs T).range.topologicalClosure.starProjection = U)
    (hsV : V * (CFC.abs T).range.topologicalClosure.starProjection = V) : U = V := by
  have heq : (↑((CFC.abs T).range.topologicalClosure) : Set H) ⊆ {x | U x = V x} := by
    refine closure_minimal ?_ (isClosed_eq U.continuous V.continuous)
    rintro z ⟨x, rfl⟩
    change U (CFC.abs T x) = V (CFC.abs T x)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hU, hV]
  apply ContinuousLinearMap.ext
  intro x
  rw [← hsU, ← hsV, mul_apply_eq_comp, mul_apply_eq_comp]
  exact heq ((CFC.abs T).range.topologicalClosure.starProjection_apply_mem x)

/-- The diagonal of the operator absolute value is the absolute pairing with a polar factor. -/
theorem diagonalExpectationValue_abs_eq_norm_inner_left_of_polar
    {T : H →L[ℂ] H} (U : H →L[ℂ] H)
    (hU : star U * T = CFC.abs T) (x : H) :
    diagonalExpectationValue (CFC.abs T) (CFC.abs_nonneg T).isSelfAdjoint x =
      ‖inner ℂ (U x) (T x)‖ := by
  have hdiag :
      (diagonalExpectationValue (CFC.abs T) (CFC.abs_nonneg T).isSelfAdjoint x : ℂ) =
        inner ℂ (U x) (T x) := by
    rw [coe_diagonalExpectationValue_right, ← hU, mul_apply_eq_comp]
    exact ContinuousLinearMap.adjoint_inner_right U x (T x)
  have hnonneg := diagonalExpectationValue_nonneg
    (CFC.abs T) (nonneg_iff_isPositive.mp (CFC.abs_nonneg T)) x
  rw [← hdiag, Complex.norm_real, Real.norm_of_nonneg hnonneg]

end ContinuousLinearMap

open Filter Topology

section LocalSquareRoot

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℝ A]

/-- The square root branch at one in a real Banach star algebra.
It preserves the commutant and self-adjointness near the identity. -/
theorem exists_local_squareRoot :
    ∃ R : A → A, R 1 = 1 ∧ ∀ᶠ a in 𝓝 (1 : A),
      ContDiffAt ℝ ⊤ R a ∧ IsUnit (R a) ∧ R a * R a = a ∧
      (IsSelfAdjoint a → IsSelfAdjoint (R a)) ∧
      ∀ b : A, Commute a b → Commute (R a) b := by
  let f : A → A := fun x => x + x * x
  have hf : ContDiffAt ℝ ⊤ f 0 := contDiffAt_id.add (contDiffAt_id.mul contDiffAt_id)
  have hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := by
    have hi := hasFDerivAt_id (𝕜 := ℝ) (0 : A)
    convert hi.add (hi.mul' hi) using 1
    · rfl
    · ext x
      simp
  let g := hf.localInverse hd (by simp)
  have h0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by
    simpa only [h0] using hf.localInverse_apply_image hd (by simp)
  have hg : ContDiffAt ℝ ⊤ g 0 := by
    simpa only [h0] using hf.to_localInverse hd (by simp)
  let t : A → A := fun a => (4 : ℝ)⁻¹ • (a - 1)
  have ht : ContDiff ℝ ⊤ t := by
    unfold t
    fun_prop
  have ht1 : t 1 = 0 := by simp [t]
  let r := fun a => g (t a)
  let R := fun a => 1 + r a + r a
  have hr : Tendsto r (𝓝 1) (𝓝 0) := by
    have h := (hg.continuousAt.tendsto).comp
      (show Tendsto t (𝓝 1) (𝓝 0) by simpa only [ht1] using ht.continuous.tendsto 1)
    rwa [hg0] at h
  have hR : Tendsto R (𝓝 1) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : A))).add hr).add hr
  refine ⟨R, by simp [R, r, ht1, hg0], ?_⟩
  have ht' : Tendsto t (𝓝 1) (𝓝 0) := by
    simpa only [ht1] using ht.continuous.tendsto 1
  have hfg : ∀ᶠ x in 𝓝 (0 : A), f (g x) = x := by
    have he := (hf.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
    rw [h0] at he
    exact he
  have hgf : ∀ᶠ x in 𝓝 (0 : A), g (f x) = x :=
    (hf.hasStrictFDerivAt hd (by simp)).eventually_left_inverse
  have hs : Tendsto (fun a => star (r a)) (𝓝 1) (𝓝 0) := by simpa using hr.star
  filter_upwards [ht'.eventually (hg.eventually (by simp)), ht'.eventually hfg,
    hs.eventually hgf, hr.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2)),
    hR.eventually (Units.isOpen.mem_nhds (show IsUnit (1 : A) from isUnit_one))]
    with a hga hfa hsa hsmall hunit
  change f (r a) = t a at hfa
  have hra : ContDiffAt ℝ ⊤ r a := hga.comp a ht.contDiffAt
  refine ⟨(contDiffAt_const.add hra).add hra, hunit, ?_, ?_, ?_⟩
  · calc
      R a * R a = 1 + (4 : ℝ) • f (r a) := by
        simp only [R, f, mul_add, add_mul, mul_one, one_mul, show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num,
          add_smul, one_smul]
        abel
      _ = a := by
        rw [hfa]
        unfold t
        rw [smul_inv_smul₀ (by norm_num : (4 : ℝ) ≠ 0), add_comm, sub_add_cancel]
  · intro ha
    have hx : star (r a) = r a := by
      have he : f (star (r a)) = star (f (r a)) := by simp [f]
      change g (f (star (r a))) = star (r a) at hsa
      rw [he, hfa, show star (t a) = t a by simp [t, ha.star_eq]] at hsa
      exact hsa.symm
    change star (R a) = R a
    simp only [R, star_add, star_one, hx]
  · intro b hab
    have he : f (r a) * b = b * f (r a) := by
      rw [hfa]
      simp only [t, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hab.eq]
    let c := r a * b - b * r a
    have hc : c = -(r a * c + c * r a) := by
      unfold f at he
      rw [add_mul, mul_add] at he
      unfold c
      rw [eq_neg_iff_add_eq_zero]
      calc
        _ = (r a * b + r a * r a * b) - (b * r a + b * (r a * r a)) := by
          simp only [mul_sub, sub_mul, mul_assoc]
          abel
        _ = 0 := sub_eq_zero.mpr he
    have hn : ‖r a‖ < 1/2 := by simpa [Metric.mem_ball] using hsmall
    have hle : ‖c‖ ≤ ‖r a‖ * ‖c‖ + ‖c‖ * ‖r a‖ := by
      calc
        _ = ‖r a * c + c * r a‖ := (congrArg norm hc).trans (norm_neg _)
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have hc0 : c = 0 := by
      by_contra hne
      nlinarith [mul_lt_mul_of_pos_right hn (norm_pos_iff.mpr hne)]
    have hcomm : Commute (r a) b := sub_eq_zero.mp hc0
    exact ((Commute.one_left b).add_left hcomm).add_left hcomm


/-- For close orthogonal projections the polar factor of their overlap is
a smooth unitary intertwiner. The same function works along the diagonal. -/
theorem exists_local_projection_transport :
    ∃ W : A × A → A, ∀ p : A, IsStarProjection p →
      W (p, p) = 1 ∧ ∀ᶠ z in 𝓝 (p, p),
        ContDiffAt ℝ ⊤ W z ∧ (IsStarProjection z.1 → IsStarProjection z.2 →
          star (W z) * W z = 1 ∧ W z * star (W z) = 1 ∧ z.2 * W z = W z * z.1) := by
  obtain ⟨R, hr, hnear⟩ := exists_local_squareRoot (A := A)
  let S (z : A × A) := z.2 * z.1 + (1 - z.2) * (1 - z.1)
  let D (z : A × A) := 1 - (z.2 - z.1) * (z.2 - z.1)
  have hS : ContDiff ℝ ⊤ S := (contDiff_snd.mul contDiff_fst).add
    ((contDiff_const.sub contDiff_snd).mul (contDiff_const.sub contDiff_fst))
  have hD : ContDiff ℝ ⊤ D := contDiff_const.sub
    ((contDiff_snd.sub contDiff_fst).mul (contDiff_snd.sub contDiff_fst))
  refine ⟨fun z => S z * Ring.inverse (R (D z)), fun p hp => ?_⟩
  have hpp : p * p = p := hp.isIdempotentElem
  have hdiag : D (p, p) = 1 := by simp [D]
  constructor
  · change S (p, p) * Ring.inverse (R (D (p, p))) = 1
    rw [hdiag, hr, Ring.inverse_one, mul_one]
    simp only [S, hpp, sub_mul, mul_sub, one_mul, mul_one]
    abel
  have ht : Tendsto D (𝓝 (p, p)) (𝓝 1) := hdiag ▸ hD.continuous.tendsto (p, p)
  filter_upwards [ht.eventually hnear] with z hz
  obtain ⟨hreg, hu, hsq, hsa, hc⟩ := hz
  have hi : ContDiffAt ℝ ⊤ Ring.inverse (R (D z)) := contDiffAt_ringInverse ℝ hu.unit
  have hir := hi.comp z (hreg.comp z hD.contDiffAt)
  refine ⟨hS.contDiffAt.mul hir, fun ha hb => ?_⟩
  have haa : z.1 * z.1 = z.1 := ha.isIdempotentElem
  have hbb : z.2 * z.2 = z.2 := hb.isIdempotentElem
  have ha' (x : A) : z.1 * (z.1 * x) = z.1 * x := by rw [← mul_assoc, haa]
  have hb' (x : A) : z.2 * (z.2 * x) = z.2 * x := by rw [← mul_assoc, hbb]
  have hstar : IsSelfAdjoint (D z) := by
    simp [IsSelfAdjoint, D, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq]
  have hleft : star (S z) * S z = D z := by
    simp only [S, D, star_add, star_mul, star_sub, star_one, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq,
      sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, mul_assoc, haa, hbb, hb']
    abel
  have hright : S z * star (S z) = D z := by
    simp only [S, D, star_add, star_mul, star_sub, star_one, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq,
      sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, mul_assoc, haa, hbb, ha']
    abel
  have hcomm : Commute (D z) z.1 := by
    change D z * z.1 = z.1 * D z
    simp only [D, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, haa, hbb, ha']
    abel
  have hscomm : Commute (D z) (S z) := by
    change D z * S z = S z * D z
    calc
      _ = S z * star (S z) * S z := by rw [hright]
      _ = _ := by rw [mul_assoc, hleft]
  let B := Ring.inverse (R (D z))
  have hl : B * R (D z) = 1 := by
    change Ring.inverse (hu.unit : A) * (hu.unit : A) = 1
    rw [Ring.inverse_unit]
    exact hu.unit.inv_val
  have hr' : R (D z) * B = 1 := by
    change (hu.unit : A) * Ring.inverse (hu.unit : A) = 1
    rw [Ring.inverse_unit]
    exact hu.unit.val_inv
  have hs : star B = B := by
    have h := congrArg star hl
    rw [star_mul, (hsa hstar).star_eq, star_one] at h
    exact hu.mul_right_inj.mp (h.trans hr'.symm)
  have hbc (b : A) (h : Commute (D z) b) : B * b = b * B := by
    apply hu.mul_right_inj.mp
    rw [← mul_assoc, hr', one_mul, ← mul_assoc, (hc b h).eq, mul_assoc, hr', mul_one]
  have hq : B * D z * B = 1 := by rw [← hsq, ← mul_assoc, hl, one_mul, hr']
  change star (S z * B) * (S z * B) = 1 ∧ S z * B * star (S z * B) = 1 ∧
    z.2 * (S z * B) = S z * B * z.1
  rw [star_mul, hs]
  have hmove : z.2 * S z = S z * z.1 := by
    simp only [S, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, mul_assoc, haa, hbb, hb']
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc, mul_assoc B (star (S z)), hleft, hq]
  · have hh := congrArg star (hbc _ hscomm)
    rw [star_mul, star_mul, hs] at hh
    rw [← hbc _ hscomm, ← hh, ← mul_assoc, mul_assoc B (S z), hright, hq]
  · rw [← mul_assoc, hmove, mul_assoc, mul_assoc, hbc _ hcomm]

end LocalSquareRoot

open scoped ContDiff
open Filter Topology

/-- Smooth unitary transport along a continuous homotopy of projections
which is stationary off a compact set. The transport fixes every point
where the entire homotopy is constant. -/
theorem exists_unitary_of_projection_homotopy
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [ContinuousStar A] [StarModule ℝ A]
    (F : ℝ → E → A) (hf : Continuous (Function.uncurry F))
    (hs : ∀ t, ContDiff ℝ ∞ (F t)) (hp : ∀ t x, IsStarProjection (F t x))
    {K : Set E} (hk : IsCompact K) (hout : ∀ x ∉ K, ∀ t, F t x = F 0 x) :
    ∃ U : E → A, ContDiff ℝ ∞ U ∧ ∀ x, star (U x) * U x = 1 ∧ U x * star (U x) = 1 ∧
      F 1 x * U x = U x * F 0 x ∧ ((∀ t, F t x = F 0 x) → U x = 1) := by
  obtain ⟨W, hw⟩ := exists_local_projection_transport (A := A)
  let T (s t : ℝ) := ∃ U : E → A, ContDiff ℝ ∞ U ∧ ∀ x, star (U x) * U x = 1 ∧
    U x * star (U x) = 1 ∧ F t x * U x = U x * F s x ∧
      ((∀ r, F r x = F 0 x) → U x = 1)
  have trans {r s t : ℝ} : T r s → T s t → T r t := by
    rintro ⟨U, hu, hU⟩ ⟨V, hv, hV⟩
    refine ⟨fun x => V x * U x, hv.mul hu, fun x => ?_⟩
    obtain ⟨a, b, c, d⟩ := hU x
    obtain ⟨e, f, g, h⟩ := hV x
    rw [star_mul]
    refine ⟨?_, ?_, ?_, fun he => by change V x * U x = 1; rw [d he, h he, one_mul]⟩
    · rw [← mul_assoc, mul_assoc _ (star (V x)), e, mul_one, a]
    · rw [← mul_assoc, mul_assoc _ (U x), b, mul_one, f]
    · rw [← mul_assoc, g, mul_assoc, c, mul_assoc]
  let good (a b : A) := ContDiffAt ℝ ⊤ W (a, b) ∧
    (IsStarProjection a → IsStarProjection b → star (W (a, b)) * W (a, b) = 1 ∧
      W (a, b) * star (W (a, b)) = 1 ∧ b * W (a, b) = W (a, b) * a)
  have lift (s t : ℝ) (hg : ∀ x, good (F s x) (F t x)) : T s t := by
    refine ⟨fun x => W (F s x, F t x), ?_, fun x => ?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro x
      exact ((hg x).1.of_le (show (∞ : WithTop ℕ∞) ≤ ⊤ from le_top)).comp x ((hs s).prodMk (hs t)).contDiffAt
    · obtain ⟨a, b, c⟩ := (hg x).2 (hp s x) (hp t x)
      refine ⟨a, b, c, fun he => ?_⟩
      change W (F s x, F t x) = 1
      rw [he s, he t]
      exact (hw _ (hp 0 x)).1
  have near (s : ℝ) : ∀ᶠ t in 𝓝 s, T s t ∧ T t s := by
    have hloc : ∀ᶠ t in 𝓝 s, ∀ x ∈ K, good (F s x) (F t x) ∧ good (F t x) (F s x) := by
      apply hk.eventually_forall_of_forall_eventually
      intro x _
      have h₁ := ((hs s).continuous.comp (continuous_snd : Continuous (fun z : ℝ × E => z.2))).prodMk hf
      have h₂ := hf.prodMk ((hs s).continuous.comp (continuous_snd : Continuous (fun z : ℝ × E => z.2)))
      exact ((h₁.tendsto (s, x)).eventually (hw _ (hp s x)).2).and
        ((h₂.tendsto (s, x)).eventually (hw _ (hp s x)).2)
    filter_upwards [hloc] with t ht
    have hall (x : E) : good (F s x) (F t x) ∧ good (F t x) (F s x) := by
      by_cases hx : x ∈ K
      · exact ht x hx
      rw [hout x hx s, hout x hx t]
      exact ⟨(hw _ (hp 0 x)).2.self_of_nhds, (hw _ (hp 0 x)).2.self_of_nhds⟩
    exact ⟨lift s t (fun x => (hall x).1), lift t s (fun x => (hall x).2)⟩
  have hopen : IsOpen {t | T 0 t} :=
    isOpen_iff_mem_nhds.mpr fun s hs' => (near s).mono fun _ ht => trans hs' ht.1
  have hclosed : IsClosed {t | T 0 t} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    exact fun s hs' => (near s).mono fun _ ht h => hs' (trans h ht.2)
  have hzero : T 0 0 := (near 0).self_of_nhds.1
  have hall := IsClopen.eq_univ (s := {t | T 0 t}) ⟨hclosed, hopen⟩ ⟨0, hzero⟩
  exact show (1 : ℝ) ∈ {t | T 0 t} by rw [hall]; exact Set.mem_univ _

/-- A smooth family of orthogonal projections on a vector space admits
a global smooth unitary frame. The exhaustion function cuts the contraction
into compactly supported homotopies. The frame is not required to inherit
any translation symmetries of the projections. -/
theorem exists_unitary_frame_of_exhaustion
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [ContinuousStar A] [StarModule ℝ A]
    (P : E → A) (hs : ContDiff ℝ ∞ P) (hp : ∀ x, IsStarProjection (P x))
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hn : ∀ x, 0 ≤ r x)
    (hk : ∀ a : ℝ, IsCompact {x | r x ≤ a}) :
    ∃ U : E → A, ContDiff ℝ ∞ U ∧ ∀ x, star (U x) * U x = 1 ∧ U x * star (U x) = 1 ∧
      P x * U x = U x * P 0 := by
  classical
  let F (t : ℝ) (x : E) := P (Real.smoothTransition (t - r x) • x)
  have hF (t : ℝ) : ContDiff ℝ ∞ (F t) :=
    hs.comp ((Real.smoothTransition.contDiff.comp (contDiff_const.sub hr)).smul contDiff_id)
  have h0 (x : E) : F 0 x = P 0 := by
    unfold F
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hn x)), zero_smul]
  have hfix {t : ℝ} {x : E} (h : r x + 1 ≤ t) : F t x = P x := by
    unfold F
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - r x), one_smul]
  have step (n : ℕ) : ∃ W : E → A, ContDiff ℝ ∞ W ∧ ∀ x, star (W x) * W x = 1 ∧
      W x * star (W x) = 1 ∧ F (n + 1 : ℝ) x * W x = W x * F n x ∧
      (r x + 1 ≤ n → W x = 1) := by
    let G := fun t : ℝ => F (n + Real.smoothTransition t)
    have hc : Continuous (Function.uncurry G) := by
      have hχ : Continuous Real.smoothTransition := Real.smoothTransition.continuous
      have hc := hr.continuous
      have hd := hs.continuous
      unfold Function.uncurry G F
      fun_prop
    have hout (x : E) (hx : x ∉ {x | r x ≤ (n : ℝ) + 1}) (t : ℝ) : G t x = G 0 x := by
      change ¬ r x ≤ (n : ℝ) + 1 at hx
      have he (s : ℝ) : G s x = P 0 := by
        unfold G F
        rw [Real.smoothTransition.zero_of_nonpos
          (by linarith [Real.smoothTransition.le_one s] :
            (n : ℝ) + Real.smoothTransition s - r x ≤ 0), zero_smul]
      rw [he t, he 0]
    obtain ⟨W, hw, hW⟩ := exists_unitary_of_projection_homotopy G hc
      (fun _ => hF _) (fun _ _ => hp _) (hk ((n : ℝ) + 1)) hout
    refine ⟨W, hw, fun x => ?_⟩
    obtain ⟨a, b, c, d⟩ := hW x
    refine ⟨a, b, ?_, fun hx => d (fun t => ?_)⟩
    · unfold G at c
      simpa only [Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ)),
        Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ)), add_zero] using c
    · have he (s : ℝ) : G s x = P x :=
        hfix (hx.trans (le_add_of_nonneg_right (Real.smoothTransition.nonneg s)))
      rw [he t, he 0]
  choose W hw hW using step
  let U : ℕ → E → A := Nat.rec (fun _ => 1) (fun n u x => W n x * u x)
  have hU (n : ℕ) : ContDiff ℝ ∞ (U n) := by
    induction n with
    | zero => exact contDiff_const
    | succ n ih => exact (hw n).mul ih
  have hi (n : ℕ) (x : E) : star (U n x) * U n x = 1 ∧ U n x * star (U n x) = 1 ∧
      F n x * U n x = U n x * P 0 := by
    induction n with
    | zero => simp [U, h0]
    | succ n ih =>
      obtain ⟨a, b, c⟩ := ih
      obtain ⟨e, f, g, _⟩ := hW n x
      rw [show U (n+1) x = W n x * U n x from rfl, Nat.cast_succ, star_mul]
      refine ⟨?_, ?_, ?_⟩
      · rw [← mul_assoc, mul_assoc _ (star (W n x)), e, mul_one, a]
      · rw [← mul_assoc, mul_assoc _ (U n x), b, mul_one, f]
      · rw [← mul_assoc, g, mul_assoc, c, mul_assoc]
  have stable {x : E} {n m : ℕ} (hn' : r x + 1 ≤ n) (hm : n ≤ m) :
      U m x = U n x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m h ih =>
      change W m x * U m x = _
      rw [(hW m x).2.2.2 (hn'.trans (Nat.cast_le.mpr h)), one_mul, ih]
  choose N hN using fun x => exists_nat_gt (r x + 1)
  let V (x : E) := U (N x) x
  refine ⟨V, ?_, fun x => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    apply (hU (N x)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt (hr.continuous.add (continuous_const (y := (1 : ℝ))))
      continuous_const).mem_nhds (show r x + 1 < (N x : ℝ) from hN x)] with y hy
    change U (N y) y = U (N x) y
    exact (stable (hN y).le (le_max_left (N y) (N x))).symm.trans
      (stable (x := y) (n := N x) (le_of_lt hy) (le_max_right (N y) (N x)))
  · have h := hi (N x) x
    rw [hfix (hN x).le] at h
    exact h
