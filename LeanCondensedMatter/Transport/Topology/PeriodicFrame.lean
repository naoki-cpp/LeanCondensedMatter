import LeanCondensedMatter.Transport.Topology
import LeanCondensedMatter.Math.Analysis.Calculus.PeriodicIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option linter.style.header false

/-! # The Chern obstruction to a periodic Bloch frame

The curvature of a line projector described by a single normalized frame is the curl of
its Berry connection. If the frame is periodic, the connection agrees on opposite edges
and its curvature integrates to zero. This is the necessity direction of the frame
criterion ([Monaco et al., Theorem 2.5(i)](https://arxiv.org/pdf/1612.09552#page=9)), not general Chern integrality.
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

private def frameConnection (ψ : K → H) (u : K) (k : K) : ℝ :=
  -(⟪ψ k, fderiv ℝ ψ k u⟫_ℂ).im

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
private theorem frameConnection_contDiff (ψ : K → H) (hψ : ContDiff ℝ 2 ψ) (u : K) :
    ContDiff ℝ 1 (frameConnection ψ u) :=
  (Complex.imCLM.contDiff.comp
    ((hψ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).inner ℂ
      ((hψ.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const))).neg

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
private theorem frameConnection_periodic (ψ : K → H)
    (hper : ∀ (G : L) (k : K), ψ (G +ᵥ k) = ψ k) (u : K) (G : L) (k : K) :
    frameConnection ψ u (G +ᵥ k) = frameConnection ψ u k := by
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
      fderiv ℝ (frameConnection ψ v) k u - fderiv ℝ (frameConnection ψ u) k v := by
  have hdiff : DifferentiableAt ℝ ψ k := hψ.differentiable (by norm_num) k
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
      fderiv ℝ (frameConnection ψ b) k a =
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
  let A := frameConnection ψ (1, 0)
  let B := frameConnection ψ (0, 1)
  let g (k : ℝ × ℝ) := fderiv ℝ A k (0, 1)
  let f (k : ℝ × ℝ) := fderiv ℝ B k (1, 0)
  have hA : ContDiff ℝ 1 A := frameConnection_contDiff ψ hψ _
  have hB : ContDiff ℝ 1 B := frameConnection_contDiff ψ hψ _
  have hg : Continuous g := (hA.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hf : Continuous f := (hB.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hg0 : (∫ k in Ico a b ×ˢ Ico c d, g k) = 0 := by
    refine setIntegral_prod_Ico_eq_zero_of_hasDerivAt_snd hcd A g hg ?_ ?_
    · intro x y
      exact (hA.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    · intro x
      have h := frameConnection_periodic ψ hper (1, 0) ⟨(0, d - c), hy⟩ (x, c)
      have hh : (⟨(0, d - c), hy⟩ : Lrect) +ᵥ ((x, c) : ℝ × ℝ) = (x, d) := by
        change (0 + x, (d - c) + c) = (x, d)
        simp
      rw [hh] at h
      exact h
  have hf0 : (∫ k in Ico a b ×ˢ Ico c d, f k) = 0 := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ico a b) (Ico c d) f]
    -- Product measures on the two copies of ℝ are the same ambient volume here.
    rw [← Measure.volume_eq_prod]
    apply setIntegral_prod_Ico_eq_zero_of_hasDerivAt_snd hab (fun k => B k.swap)
      (fun k => f k.swap) (hf.comp continuous_swap)
    · intro y x
      exact (hB.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    · intro y
      have h := frameConnection_periodic ψ hper (0, 1) ⟨(b - a, 0), hx⟩ (a, y)
      have hh : (⟨(b - a, 0), hx⟩ : Lrect) +ᵥ ((a, y) : ℝ × ℝ) = (b, y) := by
        change ((b - a) + a, 0 + y) = (b, y)
        simp
      rw [hh] at h
      exact h
  have hgi {j : ℝ × ℝ → ℝ} (hj : Continuous j) : IntegrableOn j (Ico a b ×ˢ Ico c d) :=
    (hj.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  unfold chernIntegral
  simp_rw [fun k => Q.berryCurvature_eq_frameCurl ψ hψ hnorm hQ k (1, 0) (0, 1)]
  change -(∫ k in Ico a b ×ˢ Ico c d, f k - g k) / (2 * Real.pi) = 0
  rw [integral_sub (hgi hf) (hgi hg), hf0, hg0]
  simp

end
end QuantumTheory.Transport.Topology.PeriodicBlochProjector
