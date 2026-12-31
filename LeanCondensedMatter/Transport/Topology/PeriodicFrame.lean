import LeanCondensedMatter.Transport.Topology
import LeanCondensedMatter.Math.Analysis.Calculus.PeriodicIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option linter.style.header false

/-! # The Chern obstruction to a periodic Bloch frame

The curvature of a line projector described by a single normalized frame is the curl of
its Berry connection. Periodicity cancels opposite edges, as in the smooth Stokes step
in [Monaco et al., Eq. (7.5)](https://arxiv.org/pdf/1612.09552#page=37). This gives the
smooth rank-one necessity of [Theorem 2.5(i)](https://arxiv.org/pdf/1612.09552#page=9),
not general Chern integrality.
-/

namespace QuantumTheory.Transport.Topology.PeriodicBlochProjector

open Set MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
variable {L : Submodule ℤ K} (P : PeriodicBlochProjector (H := H) L)

omit [FiniteDimensional ℂ H] in
private theorem directionalDerivative_rankOne (ψ : K → H) {k : K}
    (hψ : DifferentiableAt ℝ ψ k) (hP : ∀ q, P.projector q = rankOne ℂ (ψ q) (ψ q))
    (u : K) :
    P.directionalDerivative k u =
      rankOne ℂ (fderiv ℝ ψ k u) (ψ k) + rankOne ℂ (ψ k) (fderiv ℝ ψ k u) := by
  ext z
  have hF : DifferentiableAt ℝ P.projector k := P.smooth.differentiable (by simp) k
  let evaluate := (ContinuousLinearMap.apply ℂ H z).restrictScalars ℝ
  have he := evaluate.hasFDerivAt.comp k hF.hasFDerivAt
  have h : fderiv ℝ (fun q => P.projector q z) k u = P.directionalDerivative k u z :=
    DFunLike.congr_fun he.fderiv u
  have hr : (fun q => P.projector q z) = fun q => ⟪ψ q, z⟫_ℂ • ψ q := by
    funext q
    rw [hP q, rankOne_apply]
  have hprod := (hψ.hasFDerivAt.inner ℂ (hasFDerivAt_const z k)).smul hψ.hasFDerivAt
  have hp := hprod.fderiv
  change fderiv ℝ (fun q => ⟪ψ q, z⟫_ℂ • ψ q) k = _ at hp
  rw [hr, hp] at h
  simpa [directionalDerivative, rankOne_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, add_comm] using h.symm

private def frameConnection (ψ : K → H) (hψ : ContDiff ℝ 2 ψ) (u : K) (k : K) : ℝ := by
  have _hd : DifferentiableAt ℝ ψ k := hψ.differentiable (by norm_num) k
  exact -(⟪ψ k, fderiv ℝ ψ k u⟫_ℂ).im

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
private theorem frameConnection_contDiff (ψ : K → H) (hψ : ContDiff ℝ 2 ψ) (u : K) :
    ContDiff ℝ 1 (frameConnection ψ hψ u) :=
  (Complex.imCLM.contDiff.comp
    ((hψ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).inner ℂ
      ((hψ.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const))).neg

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
private theorem frameConnection_periodic (ψ : K → H) (hψ : ContDiff ℝ 2 ψ)
    (hper : ∀ (G : L) (k : K), ψ (G +ᵥ k) = ψ k) (u : K) (G : L) (k : K) :
    frameConnection ψ hψ u (G +ᵥ k) = frameConnection ψ hψ u k := by
  have hdiff := hψ.differentiable (by norm_num)
  have _ht : DifferentiableAt ℝ (fun x => ψ ((G : K) + x)) k := by
    rw [show (fun x => ψ ((G : K) + x)) = ψ from funext (hper G)]
    exact hdiff k
  have hd : fderiv ℝ ψ (G +ᵥ k) = fderiv ℝ ψ k := by
    change fderiv ℝ ψ ((G : K) + k) = _
    rw [← fderiv_comp_add_left]
    exact congrArg (fun f : K → H => fderiv ℝ f k) (funext (hper G))
  simp only [frameConnection, hper, hd]

/-- Pointwise, a smooth unit frame gives the projector curvature as the
antisymmetrized derivative of its real Berry connection. -/
private theorem berryCurvature_eq_frameCurl (ψ : K → H) (hψ : ContDiff ℝ 2 ψ)
    (hnorm : ∀ k, ‖ψ k‖ = 1)
    (hP : ∀ q, P.projector q = rankOne ℂ (ψ q) (ψ q))
    (k u v : K) :
    P.berryCurvature k u v =
      fderiv ℝ (frameConnection ψ hψ v) k u - fderiv ℝ (frameConnection ψ hψ u) k v := by
  have hdiff : DifferentiableAt ℝ ψ k := hψ.differentiable (by norm_num) k
  have _hc (w : K) : DifferentiableAt ℝ (frameConnection ψ hψ w) k :=
    (frameConnection_contDiff ψ hψ w).differentiable one_ne_zero k
  have _hn := hdiff.inner ℂ hdiff
  have hunit : (fun q => ⟪ψ q, ψ q⟫_ℂ) = fun _ => 1 := by
    funext q
    rw [inner_self_eq_norm_sq_to_K, hnorm q]
    norm_num
  have hzero (w : K) : ⟪fderiv ℝ ψ k w, ψ k⟫_ℂ + ⟪ψ k, fderiv ℝ ψ k w⟫_ℂ = 0 := by
    have hh := fderiv_inner_apply ℂ hdiff hdiff w
    rw [hunit, fderiv_const_apply, add_comm] at hh
    exact hh.symm
  have hcurv : P.berryCurvature k u v = -2 * (⟪fderiv ℝ ψ k u, fderiv ℝ ψ k v⟫_ℂ).im := by
    apply Complex.ofReal_injective
    rw [P.coe_berryCurvature, hP k, P.directionalDerivative_rankOne ψ hdiff hP,
      P.directionalDerivative_rankOne ψ hdiff hP]
    exact BerryGeometry.rankOneProjectorCurvature_eq _ _ _ (hnorm k) (hzero u) (hzero v)
  have hdd : DifferentiableAt ℝ (fderiv ℝ ψ) k :=
    (hψ.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero k
  have hdc (a b : K) :
      fderiv ℝ (frameConnection ψ hψ b) k a =
        -(⟪ψ k, fderiv ℝ (fderiv ℝ ψ) k a b⟫_ℂ +
          ⟪fderiv ℝ ψ k a, fderiv ℝ ψ k b⟫_ℂ).im := by
    have hi := hdiff.hasFDerivAt.inner ℂ (hdd.hasFDerivAt.clm_apply
      (hasFDerivAt_const b k))
    have hd := (Complex.imCLM.hasFDerivAt.comp k hi).neg.fderiv
    have h := DFunLike.congr_fun hd a
    change fderiv ℝ (fun t => -(⟪ψ t, fderiv ℝ ψ t b⟫_ℂ).im) k a = _ at h
    change fderiv ℝ (fun t => -(⟪ψ t, fderiv ℝ ψ t b⟫_ℂ).im) k a = _
    simpa [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply] using h
  have hs : IsSymmSndFDerivAt ℝ ψ k := hψ.contDiffAt.isSymmSndFDerivAt
    (show minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) from by simp)
  have hconj : (⟪fderiv ℝ ψ k v, fderiv ℝ ψ k u⟫_ℂ).im =
      -(⟪fderiv ℝ ψ k u, fderiv ℝ ψ k v⟫_ℂ).im := by
    rw [← inner_conj_symm (𝕜 := ℂ) (fderiv ℝ ψ k v) (fderiv ℝ ψ k u), Complex.conj_im]
  rw [hcurv, hdc u v, hdc v u, hs u v, Complex.add_im, Complex.add_im, hconj]
  ring

variable {Lrect : Submodule ℤ (ℝ × ℝ)}
  (Q : PeriodicBlochProjector (H := H) Lrect)

/-- A globally periodic unit Bloch frame rules out a nonzero Chern integral
on a rectangle whose side translations belong to the reciprocal lattice.
No eigenbasis or gap condition beyond the stated projector is used. -/
theorem chernIntegral_eq_zero_of_periodicFrame
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hx : ((b - a, 0) : ℝ × ℝ) ∈ Lrect) (hy : ((0, d - c) : ℝ × ℝ) ∈ Lrect)
    (ψ : ℝ × ℝ → H) (hψ : ContDiff ℝ 2 ψ) (hnorm : ∀ k, ‖ψ k‖ = 1)
    (hper : ∀ (G : Lrect) (k : ℝ × ℝ), ψ (G +ᵥ k) = ψ k)
    (hQ : ∀ k, Q.projector k = rankOne ℂ (ψ k) (ψ k)) :
    Q.chernIntegral (Ico a b ×ˢ Ico c d) = 0 := by
  let A := frameConnection ψ hψ (1, 0)
  let B := frameConnection ψ hψ (0, 1)
  let g (k : ℝ × ℝ) := fderiv ℝ A k (0, 1)
  let f (k : ℝ × ℝ) := fderiv ℝ B k (1, 0)
  have hA : ContDiff ℝ 1 A := frameConnection_contDiff ψ hψ _
  have hB : ContDiff ℝ 1 B := frameConnection_contDiff ψ hψ _
  have hg : Continuous g := (hA.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hf : Continuous f := (hB.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hAface (x : ℝ) : A (x, d) = A (x, c) := by
    simpa [A, show (⟨(0, d - c), hy⟩ : Lrect) +ᵥ ((x, c) : ℝ × ℝ) = (x, d) by
      change (0 + x, (d - c) + c) = (x, d)
      simp] using frameConnection_periodic ψ hψ hper (1, 0) ⟨(0, d - c), hy⟩ (x, c)
  have hBface (y : ℝ) : B (b, y) = B (a, y) := by
    simpa [B, show (⟨(b - a, 0), hx⟩ : Lrect) +ᵥ ((a, y) : ℝ × ℝ) = (b, y) by
      change ((b - a) + a, 0 + y) = (b, y)
      simp] using frameConnection_periodic ψ hψ hper (0, 1) ⟨(b - a, 0), hx⟩ (a, y)
  have hbder (x y : ℝ) : HasDerivAt (B ∘ fun t : ℝ => (t, y)) (f (x, y)) x := by
    exact (hB.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have hader (x y : ℝ) : HasDerivAt (A ∘ fun t : ℝ => (x, t)) (g (x, y)) y := by
    exact (hA.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have _hcurl : IntegrableOn (fun p => f p - g p) (Ico a b ×ˢ Ico c d) :=
    ((hf.sub hg).continuousOn (s := Icc a b ×ˢ Icc c d)).integrableOn_Ico_prod_Ico
  have _hsum : IntegrableOn (fun p => f p + -g p) (Ico a b ×ˢ Ico c d) := by
    simpa only [sub_eq_add_neg] using _hcurl
  have _hx : IntervalIntegrable (fun y => B (b, y) - B (a, y)) volume c d := by
    simp only [hBface, sub_self]
    exact intervalIntegrable_const
  have _hy : IntervalIntegrable (fun x => -A (x, d) - -A (x, c)) volume a b := by
    simp only [hAface, sub_self]
    exact intervalIntegrable_const
  have hboundary := setIntegral_prod_Ico_deriv_add_eq_boundary
    (A := B) (B := fun k => -A k) (f := f) (g := fun k => -g k) hab hcd
    hf.continuousOn hg.neg.continuousOn
    (fun x _ y _ => hbder x y) (fun x _ y _ => (hader x y).neg)
  unfold chernIntegral
  simp_rw [fun k => Q.berryCurvature_eq_frameCurl ψ hψ hnorm hQ k (1, 0) (0, 1)]
  change -(∫ k in Ico a b ×ˢ Ico c d, f k - g k) / (2 * Real.pi) = 0
  simp only [sub_eq_add_neg]
  rw [hboundary]
  simp [hAface, hBface]

/-- A unit frame periodic in y with one phase winding across the x seam
has Chern integral +1 in the repository convention. -/
theorem chernIntegral_eq_one_of_winding
    (ψ : ℝ × ℝ → H) (hψ : ContDiff ℝ 2 ψ) (hnorm : ∀ k, ‖ψ k‖ = 1)
    (hy : ∀ x, ψ (x, 1) = ψ (x, 0))
    (hx : ∀ y : ℝ, ψ (1, y) = Complex.exp ((↑y : ℂ) * (2 * Real.pi * Complex.I)) • ψ (0, y))
    (hQ : ∀ k, Q.projector k = rankOne ℂ (ψ k) (ψ k)) :
    let hi : IntegrableOn (fun k => Q.berryCurvature k (1, 0) (0, 1))
        (Icc (0, 0) (1, 1)) :=
      (Q.continuous_berryCurvature _ _).continuousOn.integrableOn_compact isCompact_Icc
    Q.chernIntegral (Icc (0, 0) (1, 1)) hi = 1 := by
  intro hi
  let A := frameConnection ψ hψ (1, 0)
  let B := frameConnection ψ hψ (0, 1)
  have hA : ContDiff ℝ 1 A := frameConnection_contDiff ψ hψ _
  have hB : ContDiff ℝ 1 B := frameConnection_contDiff ψ hψ _
  have hd := hψ.differentiable (by norm_num)
  have hAface (x : ℝ) : A (x, 1) = A (x, 0) := by
    have hh (y : ℝ) : HasDerivAt (fun t => ψ (t, y)) (fderiv ℝ ψ (x, y) (1, 0)) x :=
      (hd (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    have h := hh 1
    rw [funext hy] at h
    simp only [A, frameConnection, hy, h.unique (hh 0)]
  have hBface (y : ℝ) : B (1, y) = B (0, y) - 2 * Real.pi := by
    have hh (x : ℝ) : HasDerivAt (fun t => ψ (x, t)) (fderiv ℝ ψ (x, y) (0, 1)) y :=
      (hd (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    let c : ℂ := 2 * Real.pi * Complex.I
    let z := Complex.exp (y * c)
    have hz : star z * z = 1 := by
      change starRingEnd ℂ (Complex.exp (y * c)) * Complex.exp (y * c) = 1
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp [c, mul_assoc]
    have h := hh 1
    rw [funext hx] at h
    have he := (((hasDerivAt_id' y).ofReal_comp.mul_const c).cexp).smul (hh 0)
    have heq : fderiv ℝ ψ (1, y) (0, 1) =
        z • fderiv ℝ ψ (0, y) (0, 1) + (z * c) • ψ (0, y) := by
      simpa only [one_mul, Complex.ofReal_one, add_comm] using h.unique he
    unfold B frameConnection
    rw [heq, hx]
    change -(⟪z • ψ (0, y), _⟫_ℂ).im = _
    rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hnorm, Complex.ofReal_one, one_pow, mul_one,
      mul_add, ← mul_assoc, hz, one_mul, ← mul_assoc, hz, one_mul]
    simp [c]
    <;> ring
  have ha := hA.differentiable one_ne_zero
  have hb := hB.differentiable one_ne_zero
  have he (k : ℝ × ℝ) : Q.berryCurvature k (1, 0) (0, 1) =
      fderiv ℝ B k (1, 0) + (-fderiv ℝ A k) (0, 1) := by
    rw [Q.berryCurvature_eq_frameCurl ψ hψ hnorm hQ]
    rfl
  have hj := integral_divergence_prod_Icc_of_hasFDerivAt_of_le B (fun k => -A k)
    (fderiv ℝ B) (fun k => -fderiv ℝ A k) (0, 0) (1, 1) ⟨zero_le_one, zero_le_one⟩
    hB.continuous.continuousOn hA.continuous.neg.continuousOn
    (fun k _ => (hb k).hasFDerivAt) (fun k _ => (ha k).hasFDerivAt.neg)
    (hi.congr_fun (fun {k} _ => he k) measurableSet_Icc)
  unfold chernIntegral
  simp_rw [he]
  rw [hj]
  have hbi := (hB.continuous.comp
    (show Continuous (fun t : ℝ => ((0 : ℝ), t)) from continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  simp only [hAface, sub_self, zero_add, hBface]
  rw [intervalIntegral.integral_sub (f := fun t => B (0, t)) hbi intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  field_simp [Real.pi_ne_zero]
  <;> ring

end
end QuantumTheory.Transport.Topology.PeriodicBlochProjector
