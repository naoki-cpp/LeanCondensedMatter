import LeanCondensedMatter.Transport.Topology.Kubo
import LeanCondensedMatter.Transport.Topology
import LeanCondensedMatter.Math.Analysis.Calculus.PeriodicIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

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
    have hz : (starRingEnd ℂ) z * z = 1 := by
      change starRingEnd ℂ (Complex.exp (y * c)) * Complex.exp (y * c) = 1
      rw [← Complex.exp_conj, ← Complex.exp_add]
      norm_num [c, mul_assoc, map_ofNat]
    have h := hh 1
    rw [funext hx] at h
    have he := (((hasDerivAt_id' y).ofReal_comp.mul_const c).cexp).smul (hh 0)
    have heq : fderiv ℝ ψ (1, y) (0, 1) =
        z • fderiv ℝ ψ (0, y) (0, 1) + (z * c) • ψ (0, y) := by
      simpa only [one_mul, Complex.ofReal_one, add_comm] using h.unique he
    unfold B frameConnection
    rw [heq, hx]
    change -(⟪z • ψ (0, y), _⟫_ℂ).im = _
    have hn : ⟪ψ (0, y), ψ (0, y)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      norm_num
    change starRingEnd ℂ z * z = 1 at hz
    rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
      hn, mul_one, mul_add, ← mul_assoc, hz, one_mul, ← mul_assoc, hz, one_mul]
    simp [c]
    ring
  have ha := hA.differentiable one_ne_zero
  have hb := hB.differentiable one_ne_zero
  have he (k : ℝ × ℝ) : Q.berryCurvature k (1, 0) (0, 1) =
      fderiv ℝ B k (1, 0) + (-fderiv ℝ A k) (0, 1) := by
    rw [Q.berryCurvature_eq_frameCurl ψ hψ hnorm hQ]
    rfl
  have hiA (y : ℝ) : IntervalIntegrable (fun x => -A (x, y)) volume 0 1 :=
    (hA.continuous.comp (continuous_id.prodMk (continuous_const (y := y)))).neg.intervalIntegrable 0 1
  have hiB (x : ℝ) : IntervalIntegrable (fun y => B (x, y)) volume 0 1 :=
    (hB.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable 0 1
  have _ha₀ := hiA 0
  have _ha₁ := hiA 1
  have _hb₁ := hiB 1
  have hbi := hiB 0
  have _hshift : IntervalIntegrable (fun t => B (0, t) - 2 * Real.pi) volume 0 1 :=
    hbi.sub intervalIntegrable_const
  have _hdiv : IntegrableOn (fun k => fderiv ℝ B k (1, 0) + (-fderiv ℝ A k) (0, 1))
      (Icc (0, 0) (1, 1)) := hi.congr_fun (fun {k} _ => he k) measurableSet_Icc
  have hj := integral_divergence_prod_Icc_of_hasFDerivAt_of_le B (fun k => -A k)
    (fderiv ℝ B) (fun k => -fderiv ℝ A k) (0, 0) (1, 1) ⟨zero_le_one, zero_le_one⟩
    hB.continuous.continuousOn hA.continuous.neg.continuousOn
    (fun k _ => (hb k).hasFDerivAt) (fun k _ => (ha k).hasFDerivAt.neg)
    (hi.congr_fun (fun {k} _ => he k) measurableSet_Icc)
  unfold chernIntegral
  simp_rw [he]
  rw [hj]
  simp only [hAface, sub_self, zero_add, hBface]
  rw [intervalIntegral.integral_sub (f := fun t => B (0, t)) hbi intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  field_simp [Real.pi_ne_zero]
  ring

/-- Spectral flattening with energies −1 on the occupied space and +1
on its orthogonal complement. -/
def flattenedSystem (P : PeriodicBlochProjector (H := H) Lrect) :
    GappedBlochSystem (H := H) Lrect where
  blochHamiltonian :=
    { hamiltonian := fun k => 1 - (P.projector k + P.projector k)
      selfAdjoint := fun k => by
        change star (1 - (P.projector k + P.projector k)) = _
        rw [star_sub, star_one, star_add, (P.isStarProjection k).isSelfAdjoint]
      periodic := fun G k => by rw [P.periodic G k]
      smooth := contDiff_const.sub (P.smooth.add P.smooth) }
  fermiLevel := 0
  fermiGap := by
    intro k
    let p := P.projector k
    have hp : p * p = p := (P.isStarProjection k).isIdempotentElem
    rw [Complex.ofReal_zero, spectrum.zero_notMem_iff]
    have hi : (1 - (p + p)) * (1 - (p + p)) = 1 := by
      simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hp]
      abel
    exact ⟨⟨_, _, hi, hi⟩, rfl⟩
  occupiedProjector := P
  occupiedProjector_apply_eigenvector := by
    intro k E x h
    let p := P.projector k
    have hp : p * p = p := (P.isStarProjection k).isIdempotentElem
    have hpx : p (p x) = p x := DFunLike.congr_fun hp x
    change x - (p x + p x) = (E : ℂ) • x at h
    have ht := congrArg p h
    rw [map_sub, map_add, hpx, map_smul] at ht
    change p x = if E < 0 then x else 0
    split
    · rename_i he
      have hne : (E : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt (he.trans zero_lt_one)))
      have hz : ((E : ℂ) - 1) • (x - p x) = 0 := by
        rw [sub_smul, one_smul, smul_sub, ← h, ← ht]
        abel
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hne)).symm
    · rename_i he
      have hne : (E : ℂ) + 1 ≠ 0 := by
        exact_mod_cast (show E + 1 ≠ 0 by linarith)
      have hz : ((E : ℂ) + 1) • p x = 0 := by
        rw [add_smul, one_smul, ← ht]
        abel
      exact (smul_eq_zero.mp hz).resolve_left hne

namespace WindingModel

open Real Filter _root_.Topology

private def angle (x : ℝ) : ℝ :=
  π / 2 * smoothTransition (1 / 2 + Real.cos (x * (2 * π)))

private theorem angle_period (x : ℝ) : angle (x + 1) = angle x := by
  simp only [angle, add_mul, one_mul, Real.cos_add_two_pi]

private theorem angle_smooth : ContDiff ℝ ∞ angle := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold angle
  fun_prop

private def phase (m : ℤ) (y : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * (y : ℂ) * (2 * Real.pi * Complex.I))

private theorem phase_norm (m : ℤ) (y : ℝ) : ‖phase m y‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem phase_y (m : ℤ) (y : ℝ) : phase m (y + 1) = phase m y := by
  unfold phase
  push_cast
  rw [mul_add, mul_one, add_mul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem phase_x (m : ℤ) (y : ℝ) :
    phase (m + 1) y = Complex.exp ((y : ℂ) * (2 * Real.pi * Complex.I)) * phase m y := by
  unfold phase
  push_cast
  rw [add_mul, one_mul, add_mul, Complex.exp_add, mul_comm]

private def mode (f : ℝ → ℝ) (c : ℝ) (k : ℝ × ℝ) : ℂ :=
  (f k.1 : ℂ) * phase ⌊k.1 + c⌋ k.2

private theorem mode_smooth (f : ℝ → ℝ) (c : ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ (x : ℝ) (m : ℤ), x + c = m → ∀ᶠ t in 𝓝 x, f t = 0) :
    ContDiff ℝ ∞ (mode f c) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  let m := ⌊k.1 + c⌋
  by_cases h : k.1 + c = m
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto k).eventually (hz k.1 m h)] with y hy
    simp [mode, hy]
  have hl : (m : ℝ) < k.1 + c := lt_of_le_of_ne (Int.floor_le _) (Ne.symm h)
  have hu : k.1 + c < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hc : ContDiff ℝ ∞ (fun y : ℝ × ℝ => (f y.1 : ℂ) * phase m y.2) := by
    unfold phase
    have hr : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    fun_prop
  apply hc.contDiffAt.congr_of_eventuallyEq
  have ht : Continuous (fun y : ℝ × ℝ => y.1 + c) := continuous_fst.add continuous_const
  filter_upwards [(ht.tendsto k).eventually (Ioo_mem_nhds hl hu)] with y hy
  unfold mode
  rw [Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩]

/-- Two overlapping amplitudes with phase changes confined to their
zero plateaus. The lift is periodic along y and twisted along x. -/
def frame (u v : H) (k : ℝ × ℝ) : H :=
  mode (fun x => Real.cos (angle x)) 0 k • u +
    mode (fun x => Real.sin (angle x)) (1/2) k • v

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem frame_smooth (u v : H) : ContDiff ℝ ∞ (frame u v) := by
  have hc : Continuous (fun x : ℝ => 1 / 2 + Real.cos (x * (2 * π))) := by fun_prop
  have h₁ : ContDiff ℝ ∞ (mode (fun x => Real.cos (angle x)) 0) := by
    refine mode_smooth _ _ angle_smooth.cos ?_
    intro x m hm
    have h : 1 < 1 / 2 + Real.cos (x * (2 * π)) := by
      rw [show x = (m : ℝ) by linarith, Real.cos_int_mul_two_pi]
      norm_num
    filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds h)] with y hy
    simp only [angle, smoothTransition.one_of_one_le (le_of_lt hy), mul_one, Real.cos_pi_div_two]
  have h₂ : ContDiff ℝ ∞ (mode (fun x => Real.sin (angle x)) (1/2)) := by
    refine mode_smooth _ _ angle_smooth.sin ?_
    intro x m hm
    have h : 1 / 2 + Real.cos (x * (2 * π)) < 0 := by
      rw [show x * (2 * π) = (m : ℝ) * (2 * π) - π by rw [← hm]; ring,
        Real.cos_int_mul_two_pi_sub_pi]
      norm_num
    filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds h)] with y hy
    simp only [angle, smoothTransition.zero_of_nonpos (le_of_lt hy), mul_zero, Real.sin_zero]
  exact (h₁.smul contDiff_const).add (h₂.smul contDiff_const)

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem frame_x (u v : H) (x y : ℝ) :
    frame u v (x+1, y) = Complex.exp ((y : ℂ) * (2 * Real.pi * Complex.I)) • frame u v (x,y) := by
  have hx (c : ℝ) : ⌊x + 1 + c⌋ = ⌊x + c⌋ + 1 := by
    rw [add_right_comm, Int.floor_add_one]
  simp only [frame, mode, angle_period, hx, phase_x, smul_add, smul_smul]
  congr 2 <;> ring

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem frame_y (u v : H) (x y : ℝ) : frame u v (x, y+1) = frame u v (x,y) := by
  simp only [frame, mode, phase_y]


omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem frame_norm (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u, v⟫_ℂ = 0)
    (k : ℝ × ℝ) : ‖frame u v k‖ = 1 := by
  have horth (a b : ℂ) : ⟪a • u, b • v⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, ho, mul_zero, mul_zero]
  have hn : ‖frame u v k‖ ^ 2 = 1 := by
    unfold frame
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth _ _),
      ← sq, ← sq]
    simp only [norm_smul, mode, norm_mul, phase_norm, hu, hv, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq _
  nlinarith [norm_nonneg (frame u v k)]

/-- Reciprocal lattice generated by the ordered Cartesian unit vectors. -/
def lattice : Submodule ℤ (ℝ × ℝ) := Submodule.span ℤ {(1, 0), (0, 1)}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
private theorem periodic (u v : H) (G : lattice) (k : ℝ × ℝ) :
    rankOne ℂ (frame u v (G +ᵥ k)) (frame u v (G +ᵥ k)) =
      rankOne ℂ (frame u v k) (frame u v k) := by
  let P (x : ℝ × ℝ) := rankOne ℂ (frame u v x) (frame u v x)
  have h (g : ℝ × ℝ) (hg : g ∈ lattice) : Function.Periodic P g := by
    unfold lattice at hg
    induction hg using Submodule.span_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl | h
      · rintro ⟨x, y⟩
        change rankOne ℂ (frame u v (x + 1, y + 0)) (frame u v (x + 1, y + 0)) = _
        rw [add_zero, frame_x]
        let z := Complex.exp ((y : ℂ) * (2 * Real.pi * Complex.I))
        have hz : (starRingEnd ℂ) z * z = 1 := by
          have he : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
          rw [Complex.conj_mul', he]
          norm_num
        ext w
        change ⟪z • frame u v (x, y), w⟫_ℂ • (z • frame u v (x, y)) = _
        rw [inner_smul_left, smul_smul, mul_right_comm, hz, one_mul]
        rfl
      · obtain rfl := Set.mem_singleton_iff.mp h
        rintro ⟨x, y⟩
        change rankOne ℂ (frame u v (x + 0, y + 1)) (frame u v (x + 0, y + 1)) = _
        rw [add_zero, frame_y]
    | zero => intro x; rw [add_zero]
    | add a b _ _ ha hb => exact ha.add_period hb
    | smul n a _ ha => exact ha.zsmul n
  change P ((G : ℝ × ℝ) + k) = P k
  rw [add_comm, h G G.property k]

omit [FiniteDimensional ℂ H] in
private theorem smooth_projector (u v : H) :
    ContDiff ℝ ∞ (fun x => rankOne ℂ (frame u v x) (frame u v x)) := by
  have hb : IsBoundedBilinearMap ℝ (fun q : H × H => rankOne ℂ q.1 q.2) := by
    constructor
    · intro a b c
      ext w
      simp [rankOne_apply]
    · intro r a b
      ext w
      simp [rankOne_apply, smul_comm r]
    · intro a b c
      ext w
      simp [rankOne_apply]
    · intro r a b
      ext w
      simp only [rankOne_apply, smul_apply]
      rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, mul_smul,
        Complex.coe_smul]
    · exact ⟨1, one_pos, fun x y => by simp [norm_rankOne]⟩
  exact hb.contDiff.comp ((frame_smooth u v).prodMk (frame_smooth u v))

/-- Occupied line of the winding model in the plane spanned by an orthonormal pair. -/
def projector (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u, v⟫_ℂ = 0) :
    PeriodicBlochProjector (H := H) lattice where
  projector k := rankOne ℂ (frame u v k) (frame u v k)
  isStarProjection k := isStarProjection_rankOne_self (frame_norm u v hu hv ho k)
  periodic := periodic u v
  smooth := smooth_projector u v

theorem chernIntegral_projector (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u, v⟫_ℂ = 0) :
    let P := projector u v hu hv ho
    let hi : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1))
        (Icc (0, 0) (1, 1)) :=
      (P.continuous_berryCurvature _ _).continuousOn.integrableOn_compact isCompact_Icc
    P.chernIntegral (Icc (0, 0) (1, 1)) hi = 1 := by
  intro P hi
  exact P.chernIntegral_eq_one_of_winding (frame u v) ((frame_smooth u v).of_le (by simp))
    (frame_norm u v hu hv ho) (fun x => by simpa using frame_y u v x 0)
    (fun y => by simpa using frame_x u v 0 y) (fun _ => rfl)


/-- Two flat bands over the unit reciprocal torus give one positive
conductance quantum in the ordered x,y convention. -/
theorem two_band_hall (e hbar : ℝ) (hhbar : 0 < hbar) :
    ∃ (B : GappedBlochSystem (H := EuclideanSpace ℂ (Fin 2)) lattice)
      (σ : ℝ × ℝ → ℝ),
      (∀ k, Tendsto (fun η : Set.Ioi (0 : ℝ) =>
        ((B.blochConductivityTensor k e hbar hhbar η).hallComponent (1, 0) (0, 1)).re)
        (comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds (σ k))) ∧
      IntegrableOn σ (Icc (0, 0) (1, 1)) ∧
      (∫ k in Icc (0, 0) (1, 1), σ k) / (2 * π) ^ 2 =
        e ^ 2 / planckConstantFromReduced hbar := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let u := b 0
  let v := b 1
  have hu : ‖u‖ = 1 := b.orthonormal.1 _
  have hv : ‖v‖ = 1 := b.orthonormal.1 _
  have ho : ⟪u, v⟫_ℂ = 0 := b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  let B := (projector u v hu hv ho).flattenedSystem
  have hx : ((1, 0) : ℝ × ℝ) ∈ lattice := Submodule.subset_span (by simp)
  have hy : ((0, 1) : ℝ × ℝ) ∈ lattice := Submodule.subset_span (by simp)
  have ht := B.exists_tknn_dc_limit (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) hx hy e hbar hhbar
  obtain ⟨C, σ, hC, hdc, hrest⟩ := ht
  have hi := hrest.1
  have hσ := hrest.2
  have hcell : (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) '' Icc (0, 0) (1, 1) =
      Icc (0, 0) (1, 1) := by
    change id '' (Icc (0, 0) (1, 1) : Set (ℝ × ℝ)) = _
    rw [Set.image_id]
  have _hi : IntegrableOn (fun k => B.occupiedProjector.berryCurvature k (1, 0) (0, 1))
      (Icc (0, 0) (1, 1)) :=
    (B.occupiedProjector.continuous_berryCurvature _ _).continuousOn.integrableOn_compact isCompact_Icc
  have _hi' : IntegrableOn (fun k => B.occupiedProjector.berryCurvature k (1, 0) (0, 1))
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) '' Icc (0, 0) (1, 1)) := by rwa [hcell]
  unfold chernIntegral at hC
  have _hσcell := hi
  rw [hcell] at hC hi hσ
  have _hsq : IntegrableOn (fun k => σ k) (Icc (0, 0) (1, 1)) := hi
  have hc : (C : ℝ) = 1 := hC.symm.trans (chernIntegral_projector u v hu hv ho)
  exact ⟨B, σ, hdc, hi, by rwa [hc, mul_one] at hσ⟩

end WindingModel

end
end QuantumTheory.Transport.Topology.PeriodicBlochProjector
