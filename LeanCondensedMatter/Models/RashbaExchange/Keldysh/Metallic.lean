import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import LeanCondensedMatter.Math.Analysis.Lorentzian.DoublePole
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Math.Analysis.Lorentzian.Pole
import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Dilution
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Skew
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.TMatrix
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Vertex
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Model.Dispersion
import LeanCondensedMatter.Models.RashbaExchange.Model.Spectral
import LeanCondensedMatter.Models.RashbaExchange.TMatrix
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.QuantumTheory.Scattering.TMatrix
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Transport.Keldysh.Disk
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Transport on a single metallic circle

[Onoda, Sugimoto and Nagaosa, Eqs. (12)–(16)](https://arxiv.org/pdf/cond-mat/0605580#page=2).
The two diagonal amplitudes refer to one retarded solution. Exchanging the
scattering amplitudes in the collision term leaves the propagators fixed.
-/

namespace QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse

noncomputable section

open Filter MeasureTheory
open QuantumTheory.Transport.Keldysh
open InternalSpace (PauliOperator)
open scoped Topology

private theorem shifted_energy_ne_zero (x n s : ℝ) (hn : n ≠ 0) (hs : s ≠ 0) :
    (x : ℂ) + ((s * n : ℝ) : ℂ) * Complex.I ≠ 0 := by
  intro h
  exact mul_ne_zero hs hn (by simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add, Complex.zero_im] using congrArg Complex.im h)

private theorem retarded_energy_ne_zero (x n : ℝ) (hn : n ≠ 0) :
    (x : ℂ) - (n : ℂ) * Complex.I ≠ 0 := by
  intro h
  exact hn (by simpa using congrArg Complex.im h)

/-- A regular simple pole on a moving radial coordinate x. The derivative
of the cumulative, density-scaled disk integral has one mixed and two
same-side products. The regular factors include the radial Jacobian and
are continuous up to zero density. Only the value of the mixed numerator
at the pole is specified. No convergence of the integral is assumed. -/
def HasRadialPole (f : ℝ → ℝ → ℂ) (c : ℂ) : Prop :=
  ∃ (ε : ℝ) (A R S : ℝ × ℝ → ℂ), 0 < ε ∧
    ContinuousOn A (Set.Icc (-1) 1 ×ˢ Set.Icc 0 ε) ∧
    ContinuousOn R (Set.Icc (-1) 1 ×ˢ Set.Icc 0 ε) ∧
    ContinuousOn S (Set.Icc (-1) 1 ×ˢ Set.Icc 0 ε) ∧
    A (0, 0) = c ∧
    ∀ n, ∀ hn : n ∈ Set.Ioo 0 ε, ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      have _hR := shifted_energy_ne_zero x n 1 hn.1.ne' one_ne_zero
      have _hA := shifted_energy_ne_zero x n (-1) hn.1.ne' (neg_ne_zero.mpr one_ne_zero)
      HasDerivAt (f n)
        ((Lorentzian.spectralKernel x n : ℂ) * A (x, n) +
          (n : ℂ) * (((x : ℂ) + (((1 : ℝ) * n : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * R (x, n) +
          (n : ℂ) * (((x : ℂ) + (((-1 : ℝ) * n : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * S (x, n)) x

/-- As density tends to zero, the two double-pole integrals vanish and
the mixed term tends to π times its on-shell numerator. -/
theorem HasRadialPole.tendsto {f : ℝ → ℝ → ℂ} {c : ℂ} (h : HasRadialPole f c) :
    Tendsto (fun n => f n 1 - f n (-1)) (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * c)) := by
  obtain ⟨ε, A, R, S, hε, hA, hR, hS, hc, hf⟩ := h
  have _he : ∀ᶠ n in 𝓝[>] (0 : ℝ), n < ε :=
    nhdsWithin_le_nhds (Iio_mem_nhds hε)
  have _hi (n : ℝ) (hn : 0 < n) (hεn : n < ε) :
      IntervalIntegrable (fun x : ℝ => (Lorentzian.spectralKernel x n : ℂ) * A (x, n))
        volume (-1) 1 := by
    have cont : ContinuousOn (fun x => A (x, n)) (Set.uIcc (-1 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hA.comp (by fun_prop) (fun x hx => ⟨hx, hn.le, hεn.le⟩)
    exact ((Complex.continuous_ofReal.comp
      (Lorentzian.continuous_spectralKernel_fixed_broadening n hn.ne')).continuousOn.mul
        cont).intervalIntegrable
  have doublePole (F : ℝ × ℝ → ℂ)
      (hF : ContinuousOn F (Set.Icc (-1) 1 ×ˢ Set.Icc 0 ε))
      (s : ℝ) (hs : s ≠ 0) (n : ℝ) (hn : 0 < n) (hεn : n < ε) :
      IntervalIntegrable (fun x : ℝ => (n : ℂ) *
        (((x : ℂ) + ((s * n : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * F (x, n)) volume (-1) 1 := by
    have hc : Continuous (fun x : ℝ => ((x : ℂ) + ((s * n : ℝ) : ℂ) * Complex.I)⁻¹) :=
      (Complex.continuous_ofReal.add continuous_const).inv₀
        (fun x => shifted_energy_ne_zero x n s hn.ne' hs)
    have hFn : ContinuousOn (fun x => F (x, n)) (Set.uIcc (-1 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hF.comp (by fun_prop) (fun x hx => ⟨hx, hn.le, hεn.le⟩)
    exact ((continuous_const.mul (hc.pow 2)).continuousOn.mul hFn).intervalIntegrable
  have _hR := doublePole R hR 1 one_ne_zero
  have _hS := doublePole S hS (-1) (neg_ne_zero.mpr one_ne_zero)
  have ha := Lorentzian.tendsto_integral_spectralKernel_mul A 1 one_pos ⟨ε, hε, hA⟩
  have _hpos (n : ℝ) (hn : 0 < n) (x : ℝ) :=
    shifted_energy_ne_zero x n 1 hn.ne' one_ne_zero
  have _hneg (n : ℝ) (hn : 0 < n) (x : ℝ) :=
    shifted_energy_ne_zero x n (-1) hn.ne' (neg_ne_zero.mpr one_ne_zero)
  have hr := Lorentzian.tendsto_integral_width_mul_inv_sq_mul_zero R 1 1
    (by norm_num) one_pos ⟨ε, hε, hR⟩
  have hs := Lorentzian.tendsto_integral_width_mul_inv_sq_mul_zero S (-1) 1
    (by norm_num) one_pos ⟨ε, hε, hS⟩
  rw [hc, Complex.real_smul] at ha
  have ht := (ha.add hr.1).add hs.1
  rw [add_zero, add_zero] at ht
  refine ht.congr' ?_
  have hsmall : ∀ᶠ n in 𝓝[>] (0 : ℝ), n ∈ Set.Ioo 0 ε := Ioo_mem_nhdsGT hε
  refine hsmall.mono ?_
  intro n hn
  have _hrNonzero := _hpos n hn.1
  have _haNonzero := _hneg n hn.1
  have ia := _hi n hn.1 hn.2
  have ir := _hR n hn.1 hn.2
  have is := _hS n hn.1 hn.2
  dsimp only
  rw [← intervalIntegral.integral_add ia ir, ← intervalIntegral.integral_add (ia.add ir) is]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (hf n hn) ((ia.add ir).add is)

/-- A same-side occupied trace may have a simple pole after the energy
integral. This is a pointwise bound on its density-scaled radial integrand.
The value at the moving shell need not converge. -/
def HasOccupiedBound (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ (M : ℝ) (g : ℝ → ℝ → ℂ), ∀ᶠ n in 𝓝[>] (0 : ℝ),
    IntervalIntegrable (g n) volume (-1) 1 ∧
    ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (f n) (g n x) x ∧
      (n + |x|) * ‖g n x‖ ≤ n * M

/-- On the normalized radial interval, x² ≤ |x|. A Lorentzian of width
√n therefore bounds the scaled occupied integral even at the shell. -/
theorem HasOccupiedBound.sqrt_bound {f : ℝ → ℝ → ℂ} (h : HasOccupiedBound f) :
    ∃ M : ℝ, ∀ᶠ n in 𝓝[>] (0 : ℝ), ‖f n 1 - f n (-1)‖ ≤ |M| * Real.sqrt n * Real.pi := by
  obtain ⟨M, g, hg⟩ := h
  refine ⟨M, ?_⟩
  refine (hg.and self_mem_nhdsWithin).mono ?_
  intro n hdata
  have hn := hdata.1
  have hn₀ : 0 < n := hdata.2
  have hs := (Real.sqrt_pos.mpr hn₀).ne'
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => (hn.2 x hx).1) hn.1]
  refine (Lorentzian.norm_integral_le_mul_integral_spectralKernel (g n) (-1) 1
    (Real.sqrt n) (|M| * Real.sqrt n) (by norm_num) hn.1 ?_).trans
    (mul_le_mul_of_nonneg_left (Lorentzian.integral_spectralKernel_symmetric_lt_pi 1 _ hs).le
      (by positivity))
  intro x hx
  have hxx : x ^ 2 ≤ |x| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨hx.1.le, hx.2⟩)
  have hxn := (hn.2 x (by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Set.Ioc_subset_Icc_self hx)).2
  have hd : 0 < n + x ^ 2 := by positivity
  rw [Lorentzian.spectralKernel, ite_eq_right hs, Real.sq_sqrt hn₀.le, ← mul_div_assoc,
    mul_assoc |M|, ← sq, Real.sq_sqrt hn₀.le, le_div_iff₀ hd, mul_comm, mul_comm |M|]
  exact (mul_le_mul_of_nonneg_right (add_le_add (le_refl n) hxx) (norm_nonneg _)).trans
    (hxn.trans (mul_le_mul_of_nonneg_left (le_abs_self M) hn₀.le))

/-- The density-scaled occupied response vanishes in the dilute limit. -/
theorem HasOccupiedBound.tendsto {f : ℝ → ℝ → ℂ} (h : HasOccupiedBound f) :
    Tendsto (fun n => f n 1 - f n (-1)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := h.sqrt_bound
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hM ?_
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun n : ℝ => n) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Real.sqrt_zero] using hid.sqrt
  simpa using (hs.const_mul |M|).mul_const Real.pi

local notation "toOp" => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

/-- Regularity at fixed positive density. The path can be extended
continuously outside the regulator interval of interest. These are
conditions on the kernels before momentum integration. The response
equations need only hold for positive regulators. -/
structure RegularBoundary (X : ℝ → FieldResponse) (a μ : ℝ) : Prop where
  density : ∀ η, (X η).density = (X 0).density
  hbar : ∀ η, (X η).hbar = (X 0).hbar
  cutoff : ∀ η, (X η).cutoff = (X 0).cutoff
  scalar : Continuous (fun η => (X η).scalar μ)
  axial : Continuous (fun η => (X η).axial μ)
  source : Continuous (fun z : (ℝ × ℝ) × ℝ => (X z.1.1).surface 0 μ 0 z.1.2 z.2)
  pair : Continuous (fun z : (ℝ × ℝ) × ℝ => (X z.1.1).pair μ raising z.1.2 z.2)
  trace : Continuous (fun z : (ℝ × ℝ) × ℝ =>
    (X z.1.1).measured 0 ((X z.1.1).pair μ raising) z.1.2 z.2)
  bare : ∀ i j, Continuous (fun z : (ℝ × ℝ) × ℝ =>
    (X z.1.1).measured i ((X z.1.1).surface j μ 0) z.1.2 z.2)
  energy : ∀ η i j p, (X η).response.SeaRegular i j a μ p
  sea : ∀ i j, Continuous (fun z : (ℝ × ℝ) × ℝ =>
    (X z.1.1).response.seaKernel i j a μ (z.1.2, z.2) (energy z.1.1 i j _))

/-- Joint continuity at fixed density gives all disk-integrability witnesses. -/
theorem RegularBoundary.momentIntegrable {X : ℝ → FieldResponse} {a μ : ℝ}
    (h : RegularBoundary X a μ) (η : ℝ) : (X η).MomentIntegrable a μ where
  source := diskIntegrable_of_continuous _ (fun t => (X t).surface 0 μ 0) h.source η
  pair := diskIntegrable_of_continuous _ (fun t => (X t).pair μ raising) h.pair η
  trace := diskIntegrable_of_continuous _
    (fun t => (X t).measured 0 ((X t).pair μ raising)) h.trace η
  bare i j := diskIntegrable_of_continuous _
    (fun t => (X t).measured i ((X t).surface j μ 0)) (h.bare i j) η
  sea i j := ⟨h.energy η i j, diskIntegrable_of_continuous _
    (fun t x y => (X t).response.seaKernel i j a μ (x, y) (h.energy t i j _)) (h.sea i j) η⟩

private theorem diskIntegral_cutoff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (F : ℝ → ℝ → ℝ → V)
    (hF : Continuous (fun z : (ℝ × ℝ) × ℝ => F z.1.1 z.1.2 z.2)) (t : ℝ)
    {P Q : ℝ} (he : P = Q) :
    diskIntegral P (F t) (diskIntegrable_of_continuous P F hF t) =
      diskIntegral Q (F t) (diskIntegrable_of_continuous Q F hF t) := by
  subst Q
  rfl

/-- Positive-density boundary values follow by continuity on the finite disk.
There is no bound uniform in density in this step. -/
theorem RegularBoundary.limits {X : ℝ → FieldResponse} {a μ e : ℝ}
    (h : RegularBoundary X a μ) (he : e ≠ 0) (hn : 0 < (X 0).density) :
    Moments.Limits (fun η => (X η).moments he a μ (h.momentIntegrable η)) (𝓝[>] 0)
      ((X 0).moments he a μ (h.momentIntegrable 0)) := by
  let P := (X 0).cutoff
  have hs (r : Fin 2) (f : ℝ → Fin 2 → Fin 2 → ℂ)
      (hf : ∀ i j, Continuous (fun η => f η i j)) :
      Continuous (fun η => (X η).sheet he r (f η)) := by
    have heq (η : ℝ) : (X η).sheet he r = (X 0).sheet he r := by
      ext1 g
      simp only [sheet, h.density, h.hbar]
    simp only [heq]
    exact ((X 0).sheet he r).continuous_of_finiteDimensional.comp
      (continuous_pi fun i => continuous_pi fun j => hf i j)
  have hmeasure (η : ℝ) : QuantumTheory.Transport.momentumMeasurePrefactor (X η).hbar =
      QuantumTheory.Transport.momentumMeasurePrefactor (X 0).hbar := by
    simp only [QuantumTheory.Transport.momentumMeasurePrefactor, h.hbar]
  have hm (f : ℝ → ℝ → ℝ → PauliOperator)
      (hf : Continuous (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)) :
      Continuous (fun η => ((toOp).symm ((X η).moment (f η)
          (diskIntegrable_of_continuous _ f hf η))) 0 1) := by
    have hop : Continuous (toOp).symm :=
      (toOp).symm.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    have hM : Continuous (fun η => (X η).moment (f η)
          (diskIntegrable_of_continuous _ f hf η)) := by
      simp only [moment, h.density, hmeasure, diskIntegral_cutoff f hf _ (h.cutoff _)]
      exact (continuous_const (y := ((X 0).density : ℂ))).smul
        ((continuous_const (y := (QuantumTheory.Transport.momentumMeasurePrefactor
          (X 0).hbar : ℂ))).smul (continuous_diskIntegral P f hf))
    exact (continuous_apply 1).comp ((continuous_apply 0).comp (hop.comp hM))
  have hc (f : ℝ → ℝ → ℝ → ℂ)
      (hf : Continuous (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)) :
      Continuous (fun η => diskConductivity (X η).hbar (X η).cutoff (f η)
        (diskIntegrable_of_continuous _ f hf η)) := by
    simp only [diskConductivity, hmeasure, h.hbar, diskIntegral_cutoff f hf _ (h.cutoff _)]
    exact continuous_const.mul (continuous_diskIntegral P f hf)
  have hw : Continuous (fun η => (X η).weight μ) := by
    have hd : ((X 0).density : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
    have hw : (fun η => (X η).weight μ) = fun η =>
        (((X η).scalar μ + (X η).axial μ) / (X 0).density) *
          star (((X η).scalar μ - (X η).axial μ) / (X 0).density) := by
      funext η
      have hη : ((X η).density : ℂ) ≠ 0 := by rw [h.density η]; exact hd
      rw [weight, h.density η, ite_eq_left hn.ne']
    rw [hw]
    exact ((h.scalar.add h.axial).div_const _).mul ((h.scalar.sub h.axial).div_const _).star
  have hb : Continuous (fun η => (X η).upperSource μ (h.momentIntegrable η).source) :=
    hm (fun η => (X η).surface 0 μ 0) h.source
  have hk : Continuous (fun η => (X η).upperPair μ (h.momentIntegrable η).pair) :=
    hm (fun η => (X η).pair μ raising) h.pair
  have hu : Continuous (fun η => ((X η).moments he a μ (h.momentIntegrable η)).upper) := by
    exact hb.mul (hs 0 (fun η _ _ => (X η).responseIntegral 0 ((X η).pair μ raising)
        (h.momentIntegrable η).trace)
      (fun _ _ => hc (fun η => (X η).measured 0 ((X η).pair μ raising)) h.trace))
  refine ⟨hw.continuousWithinAt, hk.continuousWithinAt, hu.continuousWithinAt, ?_, ?_⟩
  · exact fun r => (hs r (fun η i j => (X η).responseIntegral i ((X η).surface j μ 0)
        ((h.momentIntegrable η).bare i j))
      (fun i j => hc (fun η => (X η).measured i ((X η).surface j μ 0)) (h.bare i j))).continuousWithinAt
  · exact fun r => (hs r (fun η i j => (X η).response.sigmaII i j a μ (X η).hbar (X η).cutoff
        ((h.momentIntegrable η).sea i j))
      (fun i j => hc (fun η x y => (X η).response.seaKernel i j a μ (x, y) (h.energy η i j _)) (h.sea i j))).continuousWithinAt

/-- A radial primitive represents the actual retarded diagonal loop at every
moving cutoff on the physical interval, eventually along the density limit. -/
def RepresentsLoopProfile (D : ℝ → FieldResponse) (ρ : ℝ → ℝ → ℝ) (μ : ℝ) (j : Fin 2)
    (f : ℝ → ℝ → ℂ) : Prop :=
  ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
    let X := { D n with cutoff := ρ n x }
    ∃ h : X.LoopRegular .retarded μ, f n x = X.loop .retarded μ h j j

private theorem loop_endpoints {D : ℝ → FieldResponse} {ρ : ℝ → ℝ → ℝ} {μ : ℝ}
    {j : Fin 2} {f : ℝ → ℝ → ℂ}
    (hρ : ∀ᶠ n in 𝓝[>] (0 : ℝ), ρ n (-1) = 0 ∧ ρ n 1 = (D n).cutoff)
    (hf : RepresentsLoopProfile D ρ μ j f) :
    ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ h, f n 1 - f n (-1) = (D n).loop .retarded μ h j j := by
  filter_upwards [hρ, hf] with n hn h
  obtain ⟨rfl₀, rfl₁⟩ := hn
  have h₀ := h (-1) Set.left_mem_uIcc
  have h₁ := h 1 Set.right_mem_uIcc
  rw [rfl₀] at h₀
  rw [rfl₁] at h₁
  obtain ⟨hr₀, he₀⟩ := h₀
  obtain ⟨hr₁, he₁⟩ := h₁
  intro hr
  let X := { D n with cutoff := 0 }
  have hzero : X.loop .retarded μ hr₀ j j = 0 := by
    have _hr (g : ℝ → ℂ) : IntervalIntegrable g volume 0 X.cutoff :=
      IntervalIntegrable.refl
    have _ha (p : ℝ) (hp : p ∈ Set.uIcc 0 X.cutoff) :
        IntervalIntegrable (fun θ =>
          (QuantumTheory.spectralParameter .retarded μ X.broadening •
              (1 : InternalSpace.PauliMatrix) -
            hamiltonian X.params (p * Real.cos θ) (p * Real.sin θ) - X.selfEnergy .retarded μ)⁻¹ j j)
          volume 0 (2 * Real.pi) := by
      have hp₀ : p = 0 := by simpa only [X, Set.uIcc_self, Set.mem_singleton_iff] using hp
      have _hs := hr₀ p hp
      subst p
      simp only [zero_mul]
      exact intervalIntegrable_const
    apply mul_eq_zero_of_right
    apply intervalIntegral.integral_same
  rw [he₀, he₁, hzero, sub_zero]

/-- A regular retarded loop in the same radial coordinate. Subtract
the simple pole before passing to zero density. The regular remainder
determines the real principal value at the chosen finite cutoff. -/
def HasLoopPole (f : ℝ → ℝ → ℂ) (weight G : ℝ) : Prop :=
  ∃ (A : ℝ → ℂ) (R : ℝ × ℝ → ℂ) (_hA : Continuous A) (hR : Continuous R),
    have _hi : IntervalIntegrable (fun x => R (0, x)) volume (-1) 1 :=
      (hR.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    A 0 = weight ∧
    (∫ x in (-1 : ℝ)..1, R (0, x)) = (G : ℂ) ∧
    ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (f n) (R (n, x) - A n * ((x : ℂ) - n * Complex.I)⁻¹) x

private theorem integrate_retarded_pole {n : ℝ} (hn : n ≠ 0)
    (hc : Continuous (fun x : ℝ => ((x : ℂ) - n * Complex.I)⁻¹)) :
    (∫ x in (-1 : ℝ)..1, ((x : ℂ) - n * Complex.I)⁻¹) =
      Complex.I * ((∫ x in (-1 : ℝ)..1, Lorentzian.spectralKernel x n : ℝ) : ℂ) := by
  have _hd (x : ℝ) := retarded_energy_ne_zero x n hn
  have _hp (x : ℝ) : (x : ℂ) + n * Complex.I ≠ 0 := by
    simpa only [one_mul] using shifted_energy_ne_zero x n 1 hn one_ne_zero
  have _hnx (x : ℝ) : -(x : ℂ) - n * Complex.I ≠ 0 := by
    simpa only [Complex.ofReal_neg] using _hd (-x)
  have _hLor : IntervalIntegrable (fun x => Lorentzian.spectralKernel x n)
      volume (-1) 1 := (Lorentzian.continuous_spectralKernel_fixed_broadening n hn).intervalIntegrable
    (μ := volume) (-1) 1
  have _hC := (Complex.continuous_ofReal.comp
    (Lorentzian.continuous_spectralKernel_fixed_broadening n hn)).intervalIntegrable
    (μ := volume) (-1) 1
  let h := fun x : ℝ => ((x : ℂ) - n * Complex.I)⁻¹
  change Continuous h at hc
  have hsym : (∫ x in (-1 : ℝ)..1, h (-x)) = ∫ x in (-1 : ℝ)..1, h x := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hn' : IntervalIntegrable (fun x => h (-x)) volume (-1) 1 :=
    (hc.comp continuous_neg).intervalIntegrable _ _
  change (∫ x in (-1 : ℝ)..1, h x) = _
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_mul, ← mul_assoc]
  conv_lhs => rhs; rw [← hsym]
  rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) hn',
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change h x + h (-x) = _
  dsimp only [h]
  rw [Complex.ofReal_neg, show -(x : ℂ) - n * Complex.I = -((x : ℂ) + n * Complex.I) by ring,
    inv_neg]
  rw [← sub_eq_add_neg, ← neg_sub,
    Lorentzian.inv_add_I_sub_inv_sub_I_eq_spectralKernel x n hn]
  ring

/-- The real regular part and the spectral weight give the full complex
loop limit with the retarded sign. -/
theorem HasLoopPole.tendsto {f : ℝ → ℝ → ℂ} {weight G : ℝ}
    (h : HasLoopPole f weight G) :
    Tendsto (fun n => f n 1 - f n (-1)) (𝓝[>] 0)
      (𝓝 ((G : ℂ) - weight * Complex.I * Real.pi)) := by
  obtain ⟨A, R, hA, hR, hA₀, hR₀, hf⟩ := h
  have _hi (n : ℝ) : IntervalIntegrable (fun x => R (n, x)) volume (-1) 1 :=
    (hR.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hr : Continuous (fun n => ∫ x in (-1 : ℝ)..1, R (n, x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun n x => R (n, x)) hR _ _
  have hπ := (Complex.continuous_ofReal.tendsto _).comp
    (Lorentzian.tendsto_integral_spectralKernel_symmetric 1 one_pos)
  have ht := ((hr.tendsto 0).mono_left nhdsWithin_le_nhds).sub
    (((hA.tendsto 0).mono_left nhdsWithin_le_nhds).mul (hπ.const_mul Complex.I))
  rw [hR₀, hA₀, ← mul_assoc] at ht
  apply ht.congr'
  have hnpos : ∀ᶠ n in 𝓝[>] (0 : ℝ), 0 < n := self_mem_nhdsWithin
  refine hf.mp (hnpos.mono ?_)
  intro n hn
  have _hd (x : ℝ) := retarded_energy_ne_zero x n hn.ne'
  intro hfn
  have hc : Continuous (fun x : ℝ => ((x : ℂ) - n * Complex.I)⁻¹) := by
    refine (Complex.continuous_ofReal.sub continuous_const).inv₀ ?_
    exact fun x => retarded_energy_ne_zero x n (show 0 < n from hn).ne'
  have hi : IntervalIntegrable (fun x => R (n, x)) volume (-1) 1 :=
    (hR.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hj := (hc.intervalIntegrable (μ := volume) (-1) 1).const_mul (A n)
  change (∫ x in (-1 : ℝ)..1, R (n, x)) - A n * (Complex.I *
    ((∫ x in (-1 : ℝ)..1, Lorentzian.spectralKernel x n : ℝ) : ℂ)) = _
  rw [← integrate_retarded_pole (show 0 < n from hn).ne' hc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi hj]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hfn (hi.sub hj)

/-- At fixed impurity strength the resummed amplitude is continuous in
the two *self-consistent* diagonal loops away from their impurity poles. -/
theorem tendsto_weight {D : ℝ → FieldResponse} {μ u : ℝ} {g₀ g₁ : ℂ}
    (hs : ∀ᶠ n in 𝓝[>] (0 : ℝ), (D n).SolvesAt μ ∧
      (D n).density = n ∧ (D n).strength = u)
    {L₀ L₁ : ℝ → ℂ}
    (h₀ : Tendsto L₀ (𝓝[>] 0) (𝓝 g₀)) (h₁ : Tendsto L₁ (𝓝[>] 0) (𝓝 g₁))
    (e₀ : ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ h, L₀ n = (D n).loop .retarded μ h 0 0)
    (e₁ : ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ h, L₁ n = (D n).loop .retarded μ h 1 1)
    (d₀ : 1 - (u : ℂ) * g₀ ≠ 0) (d₁ : 1 - (u : ℂ) * g₁ ≠ 0) :
    Tendsto (fun n => (D n).weight μ) (𝓝[>] 0)
      (𝓝 (((u : ℂ) / (1 - u * g₀)) * star ((u : ℂ) / (1 - u * g₁)))) := by
  have hu : Tendsto (fun n => ((D n).strength : ℂ)) (𝓝[>] 0) (𝓝 (u : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs] with n hn
    exact congrArg Complex.ofReal hn.2.2.symm
  have h := (hu.div (tendsto_const_nhds.sub (hu.mul h₀)) d₀).mul
    (hu.div (tendsto_const_nhds.sub (hu.mul h₁)) d₁).star
  have _he₀ : ∀ᶠ n in 𝓝[>] (0 : ℝ), 1 - ((D n).strength : ℂ) * L₀ n ≠ 0 :=
    (tendsto_const_nhds.sub (hu.mul h₀)).eventually_ne d₀
  have _he₁ : ∀ᶠ n in 𝓝[>] (0 : ℝ), 1 - ((D n).strength : ℂ) * L₁ n ≠ 0 :=
    (tendsto_const_nhds.sub (hu.mul h₁)).eventually_ne d₁
  apply h.congr'
  refine ((((hs.and self_mem_nhdsWithin).and e₀).and e₁).and (_he₀.and _he₁)).mono ?_
  intro n hn'
  have _hd₀ := hn'.2.1
  have _hd₁ := hn'.2.2
  have hn' := hn'.1
  have hn := hn'.1.1.1
  have h₀ := hn'.1.2
  have h₁ := hn'.2
  have hn' : 0 < n := hn'.1.1.2
  obtain ⟨_, _, hw⟩ := (D n).weight_eq hn.1 (by rw [hn.2.1]; exact hn')
  rw [← h₀ ((D n).loopRegular hn.1 .retarded), ← h₁ ((D n).loopRegular hn.1 .retarded)] at hw
  exact hw.symm

private theorem diskIntegral_at_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SMul ℂ V] [CompleteSpace V] (f : ℝ → ℝ → V) (hf : DiskIntegrable 0 f) :
    diskIntegral 0 f hf = 0 := by
  have _ha := hf.angular
  have _hr := hf.radial
  simp only [diskIntegral, intervalIntegral.integral_same]

/-- On the physical radial interval, the primitive must be an actual integral
at the prescribed moving cutoff. Its values away from the interval do not
enter the observable. -/
def RepresentsDiskProfile (D : ℝ → FieldResponse) (ρ : ℝ → ℝ → ℝ) {a μ : ℝ}
    (F : ∀ X : FieldResponse, X.MomentIntegrable a μ → ℂ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
    let X := {D n with cutoff := ρ n x}
    ∃ hi : X.MomentIntegrable a μ, f n x = F X hi

private theorem disk_increment {D : ℝ → FieldResponse} {ρ : ℝ → ℝ → ℝ} {a μ : ℝ}
    (hρ : ∀ᶠ n in 𝓝[>] (0 : ℝ), ρ n (-1) = 0 ∧ ρ n 1 = (D n).cutoff)
    (F : ∀ X : FieldResponse, X.MomentIntegrable a μ → ℂ)
    (hzero : ∀ X : FieldResponse, ∀ hi, F {X with cutoff := 0} hi = 0)
    {f : ℝ → ℝ → ℂ} (hf : RepresentsDiskProfile D ρ F f) :
    ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ hi, f n 1 - f n (-1) = F (D n) hi := by
  filter_upwards [hρ, hf] with n hn he
  have h₀ := he (-1) Set.left_mem_uIcc
  have h₁ := he 1 Set.right_mem_uIcc
  rw [hn.1] at h₀
  rw [hn.2] at h₁
  obtain ⟨h0, he0⟩ := h₀
  obtain ⟨h1, he1⟩ := h₁
  intro hi
  rw [he0, he1, hzero, sub_zero]

/-- A regular single-circle boundary branch. The coordinate ρ runs through
the original disk at fixed self-energy. The mixed-pole numerators are the
angular averages of the lower-band projector and current. The diagonal
weights are p,q, with signed coherence s. For radial velocity v, charge e
and reduced Planck constant ℏ, j = e v / 2 and i = ℏ² v / (2 e).
The real factor ν is the shell density of states divided by the coefficient
of the retarded half-width in density. -/
structure RegularCircle (D : ℝ → FieldResponse) {e : ℝ} (he : e ≠ 0) (a μ ν p q s i j : ℝ)
    (ρ : ℝ → ℝ → ℝ) : Prop where
  endpoints : ∀ᶠ n in 𝓝[>] (0 : ℝ), ρ n (-1) = 0 ∧ ρ n 1 = (D n).cutoff
  pair : ∃ f, RepresentsDiskProfile D ρ (a := a) (μ := μ)
    (fun X h => X.upperPair μ h.pair) f ∧ HasRadialPole f (ν * p * q : ℝ)
  source : ∃ f, RepresentsDiskProfile D ρ (a := a) (μ := μ)
    (fun X h => X.upperSource μ h.source) f ∧ HasRadialPole f (ν * j * s : ℝ)
  trace : ∃ f, RepresentsDiskProfile D ρ (a := a) (μ := μ)
    (fun X h => X.upperTrace he μ h.trace) f ∧ HasRadialPole f (ν * i * s : ℝ)
  bare : ∀ r : Fin 2, ∃ f, RepresentsDiskProfile D ρ
    (fun X h => (X.moments he a μ h).bare r) f ∧ HasRadialPole f (![2 * ν * i * j, 0] r : ℝ)
  occupied : ∀ r, ∃ f, RepresentsDiskProfile D ρ
    (fun X h => (X.moments he a μ h).sea r) f ∧ HasOccupiedBound f

/-- The source and the measured trace are integrated separately. Their
product is BK/2 from the rank-one identity s² = pq. The antisymmetric bare
surface and both occupied traces are subleading. -/
theorem RegularCircle.limits {D : ℝ → FieldResponse} {e : ℝ} {he : e ≠ 0} {a μ ν p q s i j : ℝ}
    {ρ : ℝ → ℝ → ℝ} {w : ℂ} (h : RegularCircle D he a μ ν p q s i j ρ)
    {M : ℝ → Moments} (hM : ∀ᶠ n in 𝓝[>] (0 : ℝ),
      ∃ hi, M n = (D n).moments he a μ hi)
    (hcoh : s ^ 2 = p * q)
    (hw : Tendsto (fun n => (D n).weight μ) (𝓝[>] 0) (𝓝 w)) :
    let L := Real.pi * ν
    let K := L * p * q
    let B := 2 * L * i * j
    Moments.Limits M (𝓝[>] 0)
      ⟨w, K, (B * K / 2 : ℝ), ![B, 0], 0⟩ := by
  intro L K B
  have h₂ : (2 : ℝ) ≠ 0 := two_ne_zero
  have h₂' : (2 : ℂ) ≠ 0 := two_ne_zero
  obtain ⟨k, hk, hpk⟩ := h.pair
  obtain ⟨b, hb, hpb⟩ := h.source
  obtain ⟨t, ht, hpt⟩ := h.trace
  have hk' := disk_increment h.endpoints (a := a) (μ := μ) (fun X h => X.upperPair μ h.pair)
    (by intro X hi; simp [upperPair, moment, diskIntegral_at_zero]) hk
  have hb' := disk_increment h.endpoints (a := a) (μ := μ) (fun X h => X.upperSource μ h.source)
    (by intro X hi; simp [upperSource, moment, diskIntegral_at_zero]) hb
  have ht' := disk_increment h.endpoints (a := a) (μ := μ) (fun X h => X.upperTrace he μ h.trace) (by
    intro X hi
    simpa only [upperTrace, responseIntegral, diskConductivity, diskIntegral_at_zero, mul_zero] using!
        map_zero (({X with cutoff := 0} : FieldResponse).sheet he 0)) ht
  refine ⟨hw.congr' ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hM] with n hn
    obtain ⟨hi, heq⟩ := hn
    rw [heq]
    rfl
  · change Tendsto (fun n => (M n).k) _ (𝓝 (K : ℂ))
    have hp : Tendsto (fun n => k n 1 - k n (-1)) (𝓝[>] 0) (𝓝 (K : ℂ)) := by
      simpa only [K, L, Complex.ofReal_mul, mul_assoc] using hpk.tendsto
    apply hp.congr'
    filter_upwards [hk', hM] with n hkn hn
    obtain ⟨hi, heq⟩ := hn
    rw [heq]
    exact hkn hi
  · change Tendsto (fun n => (M n).upper) _ (𝓝 ((B * K / 2 : ℝ) : ℂ))
    have hprod : ((B * K / 2 : ℝ) : ℂ) =
        ((Real.pi : ℂ) * ((ν * j * s : ℝ) : ℂ)) * ((Real.pi : ℂ) * ((ν * i * s : ℝ) : ℂ)) := by
      have hsq : (s : ℂ) ^ 2 = (p : ℂ) * q := by exact_mod_cast hcoh
      dsimp only [B, K, L]
      push_cast
      linear_combination -((Real.pi : ℂ) ^ 2 * ν ^ 2 * i * j) * hsq
    rw [hprod]
    apply (hpb.tendsto.mul hpt.tendsto).congr'
    filter_upwards [hb', ht', hM] with n hbn htn hn
    obtain ⟨hi, heq⟩ := hn
    rw [heq]
    exact congrArg₂ (· * ·) (hbn hi) (htn hi)
  · intro r
    obtain ⟨f, hf, hpf⟩ := h.bare r
    have hf' := disk_increment h.endpoints (fun X hi => (X.moments he a μ hi).bare r)
      (by intro X hi
          simpa only [moments, responseIntegral, diskConductivity, diskIntegral_at_zero, mul_zero] using!
            map_zero (({X with cutoff := 0} : FieldResponse).sheet he r)) hf
    change Tendsto _ _ (𝓝 (![↑B, 0] r : ℂ))
    have hbare : (![↑B, 0] r : ℂ) = (Real.pi : ℂ) * ((![2 * ν * i * j, 0] r : ℝ) : ℂ) := by
      fin_cases r <;> simp [B, L]
      ring
    rw [hbare]
    apply hpf.tendsto.congr'
    filter_upwards [hf', hM] with n hfn hn
    obtain ⟨hi, heq⟩ := hn
    rw [heq]
    exact hfn hi
  · intro r
    obtain ⟨f, hf, hpf⟩ := h.occupied r
    have hf' := disk_increment h.endpoints (fun X hi => (X.moments he a μ hi).sea r) (by
      intro X hi
      simpa only [moments, LinearField.sigmaII, diskConductivity, diskIntegral_at_zero, mul_zero] using!
          map_zero (({X with cutoff := 0} : FieldResponse).sheet he r)) hf
    apply hpf.tendsto.congr'
    filter_upwards [hf', hM] with n hfn hn
    obtain ⟨hi, heq⟩ := hn
    rw [heq]
    exact hfn hi

/-- The optical identity for diagonal weights a, b and amplitudes t, u makes
the transport rate positive. The first harmonic gives C = BK/2, hence
(B + 2z)(1 - wK) = B determines both the Drude weight and the Hall angle. -/
theorem single_circle_transport {a b L B : ℝ} {t u : ℂ}
    (hL : 0 < L) (hB : 0 < B)
    (hopt : L * (a ^ 2 * Complex.normSq t + b ^ 2 * Complex.normSq u) = 1) :
    let w := t * star u
    let K := L * a * b
    let C := B * K / 2
    let z := dressed w C K
    2 * (K * w.re) ≤ 1 ∧ 1 - w * K ≠ 0 ∧ 1 - star w * K ≠ 0 ∧
      0 < B + 2 * z.re ∧
      (1 - K * w.re) * (2 * z.im) = (K * w.im) * (B + 2 * z.re) ∧
      dressed (star w) C K = star z := by
  intro w K C z
  have h₂ : (2 : ℝ) ≠ 0 := two_ne_zero
  have h₂' : (2 : ℂ) ≠ 0 := two_ne_zero
  have hrate : 2 * (K * w.re) ≤ 1 := by
    rw [← hopt]
    have h := mul_nonneg hL.le (add_nonneg (sq_nonneg (a * t.re - b * u.re))
      (sq_nonneg (a * t.im - b * u.im)))
    simp only [w, K, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
    linarith only [h]
  have hx : 0 < (1 - w * (K : ℂ)).re := by simp; linarith
  have hk : 1 - w * (K : ℂ) ≠ 0 := fun h => hx.ne' (congrArg Complex.re h)
  have hs : star (1 - w * (K : ℂ)) = 1 - star w * (K : ℂ) := by
    simp [mul_comm]
  have hk' : 1 - star w * (K : ℂ) ≠ 0 := hs ▸ star_ne_zero.mpr hk
  have hz : z * (1 - w * (K : ℂ)) = w * C := dressed_mul _ hk
  have h : ((B : ℂ) + 2 * z) * (1 - w * K) = B := by
    have hC : 2 * (C : ℂ) = (B : ℂ) * K := by dsimp only [C]; push_cast; ring
    linear_combination 2 * hz + w * hC
  refine ⟨hrate, hk, hk', ?_, ?_, ?_⟩
  · have hp : 0 < ((B : ℂ) + 2 * z).re := by
      rw [(eq_div_iff hk).mpr h, Complex.div_re]
      simpa using div_pos (mul_pos hB hx) (Complex.normSq_pos.mpr hk)
    simpa using hp
  · have e := congrArg Complex.im h
    simp at e
    linarith only [e]
  · apply mul_right_cancel₀ hk'
    rw [dressed_mul _ hk', ← hs, mul_comm (star z), ← star_mul, hz]
    simp [w, mul_comm]

open QuantumTheory.Transport in
/-- For the single Fermi circle the two local spectral densities are the
projector weights times the same density of states N. The half-width
per impurity is the imaginary part of the projected retarded T matrix
with reversed sign. These two inputs imply the optical identity. -/
theorem optical_identity {ν N p q u : ℝ} {g₀ g₁ : ℂ} (hN : 0 < N)
    (d₀ : 1 - (u : ℂ) * g₀ ≠ 0) (d₁ : 1 - (u : ℂ) * g₁ ≠ 0)
    (hi₀ : g₀.im = -Real.pi * N * p) (hi₁ : g₁.im = -Real.pi * N * q)
    (hwidth : ν * -(p * ((u : ℂ) / (1 - u * g₀)).im +
        q * ((u : ℂ) / (1 - u * g₁)).im) = N) :
    let t := (u : ℂ) / (1 - u * g₀)
    let v := (u : ℂ) / (1 - u * g₁)
    Real.pi * ν * (p ^ 2 * Complex.normSq t + q ^ 2 * Complex.normSq v) = 1 := by
  have him (g : ℂ) (hd : 1 - (u : ℂ) * g ≠ 0) :
      let t := (u : ℂ) / (1 - u * g)
      t.im = g.im * Complex.normSq t := by
    intro t
    have h : IsUnit (1 - (u : ℂ) • g) := isUnit_iff_ne_zero.mpr hd
    have ht : scalarImpurityTMatrix u g h = t := by
      rw [scalarImpurityTMatrix, ← Ring.inverse_of_isUnit h, Ring.inverse_eq_inv']
      exact (div_eq_mul_inv _ _).symm
    have e := scalarImpurityTMatrix_sub_star u g h
    simp only [ht, Complex.star_def] at e
    rw [mul_right_comm, Complex.mul_conj] at e
    have hi := congrArg Complex.im e
    simp only [Complex.sub_im, Complex.conj_im, Complex.im_ofReal_mul] at hi
    linarith only [hi]
  rw [him g₀ d₀, him g₁ d₁, hi₀, hi₁] at hwidth
  dsimp only
  apply mul_left_cancel₀ hN.ne'
  linear_combination hwidth

/-- Real component of the physical tensor times the density. -/
def scaledResponse (D : FieldResponse) {e : ℝ} (he : e ≠ 0) (a μ : ℝ) (r : Fin 2)
    (hI : D.response.SurfaceIntegrable μ D.cutoff) (hII : D.response.SeaIntegrable a μ D.cutoff) : ℝ :=
  (D.sheet he r (fun i j => D.response.sigmaI i j μ D.hbar D.cutoff (hI i j) +
    D.response.sigmaII i j a μ D.hbar D.cutoff (hII i j))).re

open InternalSpace in
private theorem lower_coherence (params : HamiltonianParameters) (r : ℝ)
    (hE : spinOrbitEnergy params r 0 ≠ 0) :
    let Q := bandProjector params .lower r 0
    (Q 0 1).im ^ 2 = (Q 0 0).re * (Q 1 1).re := by
  intro Q
  have hQ : Q * Q = Q := (bandProjector_completeOrthogonalIdempotents params r 0 hE).idem .lower
  have ht : Matrix.trace Q = 1 := trace_bandProjector params .lower r 0
  rw [Matrix.trace_fin_two] at ht
  have h := congrArg (fun A : PauliMatrix => (A 0 0).re) hQ
  have ha : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
  have hentries : (Q 0 0).im = 0 ∧ (Q 0 1).re = 0 ∧ (Q 1 0).im = -(Q 0 1).im := by
    unfold Q bandProjector spinHamiltonian
    rw [ha, pauliCombination_eq_components]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    simp [rashbaPauliCoefficients, pauliX, pauliY, pauliZ]
  obtain ⟨h₀, h₁, h₂⟩ := hentries
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re, h₀, h₁, h₂] at h
  have ht' := congrArg Complex.re ht
  rw [Complex.add_re, Complex.one_re] at ht'
  linear_combination h - (Q 0 0).re * ht'

/-- Ordered Hall angle on the unique lower-band Fermi circle. The radius,
radial velocity and projector are fixed by the clean Hamiltonian. The supplied
pole data use these same quantities. For a physical disk take the cutoff
beyond the circle and center the radial coordinate on the moving shell.
The functions M and t represent the reduced moments and physical tensor
on the indicated density and regulator ranges. Values outside those ranges
are irrelevant to the limits. -/
theorem tendsto_single_circle {D : ℝ → ℝ → FieldResponse} {a μ u ν N : ℝ}
    {M : ℝ → ℝ → Moments} {t : ℝ → Fin 2 → ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} {G₀ G₁ : ℝ}
    {params : HamiltonianParameters} {e hbar P : ℝ}
    (hm : 0 < params.effectiveMass) (hμ : |μ| < |params.exchangeSplitting|)
    (he : e ≠ 0) (hh : 0 < hbar) (hν : 0 < ν)
    (hparams : ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ η ≥ 0,
      let X := D n η
      X.params = params ∧ X.density = n ∧ X.strength = u ∧ X.charge = e ∧
        X.hbar = hbar ∧ X.cutoff = P ∧ X.broadening = η)
    (hsolutions : ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ h : (D n η).IsMetallicResponse a μ, ∃ hsea, ∀ r,
        t n r η = (D n η).scaledResponse he a μ r h.surfaceIntegrable hsea)
    (hboundary : ∀ᶠ n in 𝓝[>] (0 : ℝ), (D n 0).SolvesAt μ)
    (hreg : ∀ᶠ n in 𝓝[>] (0 : ℝ), ∃ h : RegularBoundary (D n) a μ,
      M n = fun η => (D n η).moments he a μ (h.momentIntegrable η)) :
    let r := outerFermiRadius params μ hm hμ
    have _hderiv : DifferentiableAt ℝ (fun x => bandEnergy params .lower x 0) r := by
      obtain ⟨_, _, _, _, _, _, _, hv, _⟩ := single_fermi_circle params hm hμ
      exact hv.differentiableAt
    let v := deriv (fun x => bandEnergy params .lower x 0) r
    let Q := bandProjector params .lower r 0
    let p := (Q 0 0).re
    let q := (Q 1 1).re
    let i := hbar ^ 2 * v / (2 * e)
    let j := e * v / 2
    N * v = @QuantumTheory.Transport.fullAngleMomentumMeasurePrefactor hbar ⟨hh.ne'⟩ * r →
    RegularCircle (fun n => D n 0) he a μ ν p q (Q 0 1).im i j ρ →
    (∃ f, RepresentsLoopProfile (fun n => D n 0) ρ μ 0 f ∧ HasLoopPole f (N * p) G₀) →
    (∃ f, RepresentsLoopProfile (fun n => D n 0) ρ μ 1 f ∧ HasLoopPole f (N * q) G₁) →
    let g₀ := (G₀ : ℂ) - ((N * p : ℝ) : ℂ) * Complex.I * Real.pi
    let g₁ := (G₁ : ℂ) - ((N * q : ℝ) : ℂ) * Complex.I * Real.pi
    1 - (u : ℂ) * g₀ ≠ 0 → 1 - (u : ℂ) * g₁ ≠ 0 →
    ν * -(p * ((u : ℂ) / (1 - u * g₀)).im +
        q * ((u : ℂ) / (1 - u * g₁)).im) = N →
    let w := ((u : ℂ) / (1 - u * g₀)) * star ((u : ℂ) / (1 - u * g₁))
    let K := Real.pi * ν * p * q
    let dc := fun r => (fun n => ((M n 0).total r).re) / (id : ℝ → ℝ)
    2 * (K * w.re) ≤ 1 ∧
    (∀ᶠ n in 𝓝[>] (0 : ℝ), 0 < dc 0 n ∧ (∀ᶠ η in 𝓝[>] 0, 0 < t n 0 η) ∧
      Tendsto (t n 1 / t n 0) (𝓝[>] 0) (𝓝 ((dc 1 / dc 0) n))) ∧
    ∃ S : ℝ, (1 - K * w.re) * S = K * w.im ∧
      Tendsto (dc 1 / dc 0) (𝓝[>] 0) (𝓝 S) ∧
      Tendsto (fun n => ((M n 0).total 1).re +
        (({M n 0 with w := star (M n 0).w} : Moments).total 1).re) (𝓝[>] 0) (𝓝 0) := by
  intro r hdiff v Q p q i j hN' hr hloop₀ hloop₁ g₀ g₁ d₀ d₁ hwidth w K dc
  have h₂ : (2 : ℝ) ≠ 0 := two_ne_zero
  obtain ⟨f₀, he₀, ht₀⟩ := hloop₀
  obtain ⟨f₁, he₁, ht₁⟩ := hloop₁
  have h₀ := ht₀.tendsto
  have h₁ := ht₁.tendsto
  have hi₀ : g₀.im = -Real.pi * N * p := by simp [g₀]; ring
  have hi₁ : g₁.im = -Real.pi * N * q := by simp [g₁]; ring
  obtain ⟨hd, hradius, hE, _, _, v', hv', hderiv, _⟩ := single_fermi_circle params hm hμ
  have hv : 0 < v := by rw [show v = v' from hderiv.deriv]; exact hv'
  have hN : 0 < N := by
    apply pos_of_mul_pos_left _ hv.le
    rw [hN']
    exact mul_pos (@QuantumTheory.Transport.fullAngleMomentumMeasurePrefactor_pos hbar ⟨hh.ne'⟩ hh.ne') hradius
  have hcoh := lower_coherence params r (by
    rw [hE]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg hm.le (sq_nonneg _)) hd).ne')
  have hsol : ∀ᶠ n in 𝓝[>] (0 : ℝ), (D n 0).SolvesAt μ ∧
      (D n 0).density = n ∧ (D n 0).strength = u := by
    filter_upwards [hparams, hboundary] with n hn hbn
    exact ⟨hbn, (hn 0 le_rfl).2.1, (hn 0 le_rfl).2.2.1⟩
  let B := 2 * (Real.pi * ν) * i * j
  let C := B * K / 2
  let z := dressed w C K
  have hL := mul_pos Real.pi_pos hν
  have hB : 0 < B := by
    have hij : i * j = (hbar * v / 2) ^ 2 := by
      dsimp only [i, j]
      field_simp
    unfold B
    rw [mul_assoc _ i j, hij]
    positivity
  have hopt := optical_identity hN d₀ d₁ hi₀ hi₁ hwidth
  obtain ⟨hgap, hk, hk', hpos, hratio, hstar⟩ := single_circle_transport hL hB hopt
  have hw := tendsto_weight hsol h₀ h₁
    (loop_endpoints hr.endpoints he₀) (loop_endpoints hr.endpoints he₁) d₀ d₁
  have hM : ∀ᶠ n in 𝓝[>] (0 : ℝ), ∃ hi, M n 0 = (D n 0).moments he a μ hi := by
    filter_upwards [hreg] with n hn
    obtain ⟨h, hmn⟩ := hn
    exact ⟨h.momentIntegrable 0, congrFun hmn 0⟩
  have hp := hr.limits (M := fun n => M n 0) hM hcoh hw
  have hη : ∀ᶠ n in 𝓝[>] (0 : ℝ), Moments.Limits (M n) (𝓝[>] 0) (M n 0) := by
    filter_upwards [hreg, hsol, self_mem_nhdsWithin] with n hn hs hn'
    obtain ⟨h, hmn⟩ := hn
    rw [hmn]
    exact h.limits he (by rw [hs.2.1]; exact hn')
  obtain ⟨hinner, houter⟩ := Moments.tendsto_dilution hη hp hk hpos
  have hd : B + 2 * z.re ≠ 0 := hpos.ne'
  refine ⟨hgap, ?_, 2 * z.im / (B + 2 * z.re), ?_, houter, ?_⟩
  · filter_upwards [hinner, hsolutions, hparams, hreg, self_mem_nhdsWithin] with n ht hn hpars hmn hn'
    obtain ⟨hregular, hmn⟩ := hmn
    have heq (r : Fin 2) : (fun η => ((M n η).total r).re) =ᶠ[𝓝[>] 0] t n r := by
      filter_upwards [hn, ht.2.1, self_mem_nhdsWithin] with η hy hη hη'
      have hdensity := (hpars η (le_of_lt hη')).2.1
      obtain ⟨hy, hsea, hty⟩ := hy
      rw [hmn] at hη ⊢
      rw [hty]
      exact congrArg Complex.re (hy.moments_eq_sheet (by rw [hdensity]; exact hn') he hsea hη.2 r)
    refine ⟨ht.1, ?_, ht.2.2.congr' ((heq 1).div (heq 0))⟩
    filter_upwards [heq 0, ht.2.1] with η heq' hx
    rw [← heq']
    exact hx.1
  · rw [← mul_div_assoc, div_eq_iff hd]
    exact hratio
  · have hs : Moments.Limits (fun n => {M n 0 with w := star (M n 0).w}) (𝓝[>] 0)
        ⟨star w, K, C, ![B, 0], 0⟩ :=
      ⟨hp.weight.star, hp.pair, hp.trace, hp.source, hp.occupied⟩
    have ha := (Complex.continuous_re.tendsto _).comp (hp.tendsto_total hk 1)
    have hb := (Complex.continuous_re.tendsto _).comp (hs.tendsto_total hk' 1)
    have hz : dressed (star w) C K = star z := hstar
    have hsum : ((⟨w, K, C, ![B, 0], 0⟩ : Moments).total 1).re +
        ((⟨star w, K, C, ![B, 0], 0⟩ : Moments).total 1).re = 0 := by
      simp only [Moments.total, hz]
      simp [z]
    conv_rhs => rw [← hsum]
    exact ha.add hb

end
end QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse
