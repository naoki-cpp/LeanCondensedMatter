import LeanCondensedMatter.Math.Analysis.Lorentzian.DoublePole
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Math.Analysis.Lorentzian.Pole
import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Circular
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Dilution
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Skew
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.TMatrix
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Vertex
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Model.Dispersion
import LeanCondensedMatter.Models.RashbaExchange.TMatrix
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Core.ConductivityScaling
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Transport.Keldysh.Disk
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
    ∀ n ∈ Set.Ioo 0 ε, ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (f n)
        ((Lorentzian.spectralKernel x n : ℂ) * A (x, n) +
          (n : ℂ) * (((x : ℂ) + (((1 : ℝ) * n : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * R (x, n) +
          (n : ℂ) * (((x : ℂ) + (((-1 : ℝ) * n : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * S (x, n)) x

/-- The two signed double poles integrate to zero. The mixed term gives
π times its on-shell numerator. -/
theorem HasRadialPole.tendsto {f : ℝ → ℝ → ℂ} {c : ℂ} (h : HasRadialPole f c) :
    Tendsto (fun n => f n 1 - f n (-1)) (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * c)) := by
  obtain ⟨ε, A, R, S, hε, hA, hR, hS, hc, hf⟩ := h
  have ha := Lorentzian.tendsto_integral_spectralKernel_mul A 1 one_pos ⟨ε, hε, hA⟩
  have hr := Lorentzian.tendsto_integral_width_mul_inv_sq_mul_zero R 1 1
    (by norm_num) one_pos ⟨ε, hε, hR⟩
  have hs := Lorentzian.tendsto_integral_width_mul_inv_sq_mul_zero S (-1) 1
    (by norm_num) one_pos ⟨ε, hε, hS⟩
  rw [hc, Complex.real_smul] at ha
  have ht := (ha.add hr).add hs
  rw [add_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with n hn
  have cont {g : ℝ × ℝ → ℂ} (hg : ContinuousOn g (Set.Icc (-1) 1 ×ˢ Set.Icc 0 ε)) :
      ContinuousOn (fun x => g (x, n)) (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hg.comp (by fun_prop) (fun x hx => ⟨hx, hn.1.le, hn.2.le⟩)
  have same (s : ℝ) (hsg : s ≠ 0) (g : ℝ × ℝ → ℂ)
      (hg : ContinuousOn g (Set.Icc (-1) 1 ×ˢ Set.Icc 0 ε)) :
      IntervalIntegrable (fun x : ℝ =>
        (n : ℂ) * (((x : ℂ) + ((s * n : ℝ) : ℂ) * Complex.I)⁻¹) ^ 2 * g (x, n))
        volume (-1) 1 := by
    have hne (x : ℝ) : (x : ℂ) + ((s * n : ℝ) : ℂ) * Complex.I ≠ 0 := by
      intro hz
      exact (mul_ne_zero hsg hn.1.ne') (by simpa using congrArg Complex.im hz)
    exact (ContinuousOn.mul (continuous_const.mul
      (((Complex.continuous_ofReal.add continuous_const).inv₀ hne).pow 2)).continuousOn
        (cont hg)).intervalIntegrable
  have ia : IntervalIntegrable (fun x : ℝ => (Lorentzian.spectralKernel x n : ℂ) * A (x, n))
      volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp
      (Lorentzian.continuous_spectralKernel_fixed_broadening n hn.1.ne')).continuousOn.mul
        (cont hA)).intervalIntegrable
  have ir := same 1 one_ne_zero R hR
  have is := same (-1) (by norm_num) S hS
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

/-- The shell itself is null. Off it the occupied term vanishes after
scaling by density, and a single constant dominates the entire interval. -/
theorem HasOccupiedBound.tendsto {f : ℝ → ℝ → ℂ} (h : HasOccupiedBound f) :
    Tendsto (fun n => f n 1 - f n (-1)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, g, hg⟩ := h
  have hi : Tendsto (fun n : ℝ => n) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun n => ∫ x in (-1 : ℝ)..1, g n x) (𝓝[>] 0)
      (𝓝 (∫ _ in (-1 : ℝ)..1, (0 : ℂ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact hg.mono fun _ hh => (intervalIntegrable_iff.mp hh.1).aestronglyMeasurable
    · filter_upwards [hg, self_mem_nhdsWithin] with n hn hn'
      refine Eventually.of_forall fun x hx => ?_
      have h := (hn.2 x (Set.Ioc_subset_Icc_self hx)).2
      apply le_of_mul_le_mul_left _ (show 0 < n from hn')
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
        (norm_nonneg _)).trans h
    · exact intervalIntegrable_const
    · have hzero : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
      filter_upwards [hzero] with x hx
      intro hx'
      have hpos := abs_pos.mpr hx
      have hne := hpos.ne'
      have ht : Tendsto (fun n : ℝ => n * M / |x|) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hi.mul_const M).div_const |x|
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
      filter_upwards [hg, self_mem_nhdsWithin] with n hn hn'
      rw [le_div_iff₀ hpos, mul_comm]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_of_lt hn'))
        (norm_nonneg _)).trans (hn.2 x (Set.Ioc_subset_Icc_self hx')).2
  simp only [intervalIntegral.integral_zero] at hlim
  exact hlim.congr' (hg.mono fun n hn =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => (hn.2 x hx).1) hn.1)

local notation "toOp" => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

/-- Upper-channel source and propagation coefficients read directly from
the two disk integrals. The cutoff can vary here without changing the
self-energy functions. -/
def upperSource (D : FieldResponse) (μ : ℝ) : ℂ :=
  ((toOp).symm (D.moment (D.surface 0 μ 0))) 0 1

/-- Upper propagation coefficient of the density-scaled RA pair. -/
def upperPair (D : FieldResponse) (μ : ℝ) : ℂ :=
  ((toOp).symm (D.moment (D.pair μ raising))) 0 1

/-- Scaled measured upper trace before multiplication by the source. -/
def upperTrace (D : FieldResponse) (μ : ℝ) : ℂ :=
  D.sheet 0 (fun i _ => D.responseIntegral i (D.pair μ raising))

/-- The projected moments computed from the field, with no free channel coefficients. -/
def projected (D : FieldResponse) (a μ : ℝ) : Moments :=
  let b := D.upperSource μ
  D.moments a μ ![b, -Complex.I * b] (D.upperPair μ)

private theorem projected_upper (D : FieldResponse) (a μ : ℝ) :
    (D.projected a μ).upper = D.upperSource μ * D.upperTrace μ := by
  let L := QuantumTheory.Transport.dimensionlessSheetConductivity D.charge D.hbar
  let J := D.responseIntegral 0 (D.pair μ raising)
  change (D.density : ℂ) * L (D.upperSource μ * J) =
    D.upperSource μ * ((D.density : ℂ) * L J)
  have h := map_smul L (D.upperSource μ) J
  rw [mul_left_comm (D.upperSource μ)]
  exact congrArg (fun z : ℂ => (D.density : ℂ) * z) h

/-- The actual upper entries determine all four circular coefficients. -/
theorem canonical_moments (D : FieldResponse) (μ : ℝ) (sol : D.SolvesAt μ)
    (hf : ∀ j, DiskIntegrable D.cutoff (D.surface j μ 0))
    (hg : DiskIntegrable D.cutoff (D.pair μ raising)) :
    let b := D.upperSource μ
    let k := D.upperPair μ
    ∀ j, D.CircularMoments j μ (![b, -Complex.I * b] j)
      (-star (![b, -Complex.I * b] j)) k (star k) := by
  obtain ⟨b, k, h⟩ := D.exists_circularMoments μ sol hf hg
  have hb : D.upperSource μ = b := by
    rw [upperSource, (h 0).source]
    simp [raising, lowering]
  have he : D.upperPair μ = k := by
    rw [upperPair, (h 0).upper]
    simp [raising]
  rw [hb, he]
  exact h

/-- The projection agrees with the physical tensor for an in-plane
solution of the two field equations. -/
theorem projected_eq_sheet (D : FieldResponse) (a μ : ℝ) (sol : D.SolvesAt μ)
    (hn : 0 < D.density) (hq : D.charge ≠ 0)
    (hr : ∀ j, D.IsResponseAt sol j)
    (hu : ∀ j, ∃ x y : ℂ, D.surfaceSelfEnergy j μ = x • raising + y • lowering)
    (hf : ∀ j, DiskIntegrable D.cutoff (D.surface j μ 0))
    (hg : DiskIntegrable D.cutoff (D.pair μ raising))
    (hf' : ∀ i j, DiskIntegrable D.cutoff (D.measured i (D.surface j μ 0)))
    (hg' : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair μ raising)))
    (hk : 1 - D.weight μ * D.upperPair μ ≠ 0) (r : Fin 2) :
    (D.projected a μ).total r =
      D.sheet r (fun i j => D.response.sigmaI i j μ D.hbar D.cutoff +
        D.response.sigmaII i j a μ D.hbar D.cutoff) := by
  let k := D.upperPair μ
  have h := D.canonical_moments μ sol hf hg
  have hl : 1 - star (D.weight μ) * star k ≠ 0 := by
    have hd : star (1 - D.weight μ * k) = 1 - star (D.weight μ) * star k := by
      rw [star_sub, star_one, star_mul, mul_comm]
    rw [← hd]
    exact star_ne_zero.mpr hk
  have hv := fun j => (h j).surfaceSelfEnergy_eq (hr j) hn hk hl (hu j)
  unfold projected
  exact (D.sheet_eq_total r a μ sol hq _ _ _ _ h hk hv hf' hg').symm

/-- Regularity at fixed positive density. The path can be extended
continuously outside the regulator interval of interest. These are
conditions on the kernels before momentum integration. The response
equations need only hold for positive regulators. -/
structure RegularBoundary (X : ℝ → FieldResponse) (a μ : ℝ) : Prop where
  density : ∀ η, (X η).density = (X 0).density
  hbar : ∀ η, (X η).hbar = (X 0).hbar
  charge : ∀ η, (X η).charge = (X 0).charge
  cutoff : ∀ η, (X η).cutoff = (X 0).cutoff
  scalar : Continuous (fun η => (X η).scalar μ)
  axial : Continuous (fun η => (X η).axial μ)
  source : Continuous (fun z : (ℝ × ℝ) × ℝ => (X z.1.1).surface 0 μ 0 z.1.2 z.2)
  pair : Continuous (fun z : (ℝ × ℝ) × ℝ => (X z.1.1).pair μ raising z.1.2 z.2)
  trace : Continuous (fun z : (ℝ × ℝ) × ℝ =>
    (X z.1.1).measured 0 ((X z.1.1).pair μ raising) z.1.2 z.2)
  bare : ∀ i j, Continuous (fun z : (ℝ × ℝ) × ℝ =>
    (X z.1.1).measured i ((X z.1.1).surface j μ 0) z.1.2 z.2)
  sea : ∀ i j, Continuous (fun z : (ℝ × ℝ) × ℝ =>
    (X z.1.1).response.seaKernel i j a μ (z.1.2, z.2))

/-- Positive-density boundary values follow by continuity on the finite disk.
There is no bound uniform in density in this step. -/
theorem RegularBoundary.limits {X : ℝ → FieldResponse} {a μ : ℝ}
    (h : RegularBoundary X a μ) (hn : 0 < (X 0).density) :
    Moments.Limits (fun η => (X η).projected a μ) (𝓝[>] 0) ((X 0).projected a μ) := by
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  let P := (X 0).cutoff
  let L := QuantumTheory.Transport.dimensionlessSheetConductivity (X 0).charge (X 0).hbar
  have hs (r : Fin 2) (f : ℝ → Fin 2 → Fin 2 → ℂ)
      (hf : ∀ i j, Continuous (fun η => f η i j)) :
      Continuous (fun η => (X η).sheet r (f η)) := by
    change Continuous (fun η => ((X η).density : ℂ) * (if r = 0 then
      QuantumTheory.Transport.dimensionlessSheetConductivity (X η).charge (X η).hbar (f η 0 0)
      else QuantumTheory.Transport.dimensionlessSheetConductivity (X η).charge (X η).hbar
        ((f η 0 1 - f η 1 0) / 2)))
    simp only [h.density, h.charge, h.hbar]
    split_ifs
    · exact continuous_const.mul (L.continuous.comp (hf 0 0))
    · exact continuous_const.mul (L.continuous.comp (((hf 0 1).sub (hf 1 0)).div_const 2))
  have hm (f : ℝ → ℝ → ℝ → PauliOperator)
      (hf : Continuous (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)) :
      Continuous (fun η => ((toOp).symm ((X η).moment (f η))) 0 1) := by
    have he : Continuous (toOp).symm :=
      (toOp).symm.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    have hM : Continuous (fun η => (X η).moment (f η)) := by
      simp only [moment, h.cutoff, h.density, h.hbar]
      exact (continuous_const (y := ((X 0).density : ℂ))).smul
        ((continuous_const (y := (QuantumTheory.Transport.momentumMeasurePrefactor
          (X 0).hbar : ℂ))).smul (continuous_diskIntegral P f hf))
    exact (continuous_apply 1).comp ((continuous_apply 0).comp (he.comp hM))
  have hc (f : ℝ → ℝ → ℝ → ℂ)
      (hf : Continuous (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)) :
      Continuous (fun η => diskConductivity (X η).hbar (X η).cutoff (f η)) := by
    simp only [diskConductivity, h.hbar, h.cutoff]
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
  have hb : Continuous (fun η => (X η).upperSource μ) :=
    hm (fun η => (X η).surface 0 μ 0) h.source
  have hk : Continuous (fun η => (X η).upperPair μ) :=
    hm (fun η => (X η).pair μ raising) h.pair
  have ht : Continuous (fun η => (X η).upperTrace μ) := by
    change Continuous (fun η => ((X η).density : ℂ) *
      QuantumTheory.Transport.dimensionlessSheetConductivity (X η).charge (X η).hbar
        ((X η).responseIntegral 0 ((X η).pair μ raising)))
    simp only [h.density, h.hbar, h.charge]
    exact continuous_const.mul (L.continuous.comp
      (hc (fun η => (X η).measured 0 ((X η).pair μ raising)) h.trace))
  have hu : Continuous (fun η => ((X η).projected a μ).upper) := by
    simp only [projected_upper]
    exact hb.mul ht
  refine ⟨(hw.tendsto 0).mono_left nhdsWithin_le_nhds,
    (hk.tendsto 0).mono_left nhdsWithin_le_nhds,
    (hu.tendsto 0).mono_left nhdsWithin_le_nhds, ?_, ?_⟩
  · intro r
    have hB := hs r (fun η i j => (X η).responseIntegral i ((X η).surface j μ 0))
      (fun i j => hc (fun η => (X η).measured i ((X η).surface j μ 0)) (h.bare i j))
    exact (hB.tendsto 0).mono_left nhdsWithin_le_nhds
  · intro r
    have hS := hs r (fun η i j => (X η).response.sigmaII i j a μ (X η).hbar (X η).cutoff)
      (fun i j => hc (fun η x y => (X η).response.seaKernel i j a μ (x, y)) (h.sea i j))
    exact (hS.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem tendsto_disk {D : ℝ → FieldResponse} {ρ : ℝ → ℝ → ℝ}
    (hρ : ∀ᶠ n in 𝓝[>] (0 : ℝ), ρ n (-1) = 0 ∧ ρ n 1 = (D n).cutoff)
    (f : FieldResponse → ℂ) (hf : ∀ X : FieldResponse, f {X with cutoff := 0} = 0)
    {c : ℂ} (h : HasRadialPole (fun n x => f {D n with cutoff := ρ n x}) c) :
    Tendsto (fun n => f (D n)) (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * c)) := by
  apply h.tendsto.congr'
  filter_upwards [hρ] with n hn
  rw [hn.1, hn.2, hf, sub_zero]

private theorem zero_bare (X : FieldResponse) (a μ : ℝ) (r : Fin 2) :
    (({X with cutoff := 0} : FieldResponse).projected a μ).bare r = 0 := by
  have hz : (fun i j => ({X with cutoff := 0} : FieldResponse).responseIntegral i
      (({X with cutoff := 0} : FieldResponse).surface j μ 0)) = 0 := by
    funext i j
    simp [responseIntegral, diskConductivity, diskIntegral]
  exact (congrArg (({X with cutoff := 0} : FieldResponse).sheet r) hz).trans (map_zero _)

/-- A regular retarded loop in the same radial coordinate. Subtract
the simple pole before passing to zero density. The regular remainder
determines the real principal value at the chosen finite cutoff. -/
def HasLoopPole (f : ℝ → ℝ → ℂ) (weight G : ℝ) : Prop :=
  ∃ (A : ℝ → ℂ) (R : ℝ × ℝ → ℂ), Continuous A ∧ Continuous R ∧
    A 0 = weight ∧
    (∫ x in (-1 : ℝ)..1, R (0, x)) = (G : ℂ) ∧
    ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (f n) (R (n, x) - A n * ((x : ℂ) - n * Complex.I)⁻¹) x

private theorem continuous_retarded_pole (n : ℝ) (hn : 0 < n) :
    Continuous (fun x : ℝ => ((x : ℂ) - n * Complex.I)⁻¹) := by
  refine (Complex.continuous_ofReal.sub continuous_const).inv₀ ?_
  intro x hx
  exact hn.ne' (by simpa using congrArg Complex.im hx)

private theorem integrate_retarded_pole (n : ℝ) (hn : 0 < n) :
    (∫ x in (-1 : ℝ)..1, ((x : ℂ) - n * Complex.I)⁻¹) =
      Complex.I * ((∫ x in (-1 : ℝ)..1, Lorentzian.spectralKernel x n : ℝ) : ℂ) := by
  let h := fun x : ℝ => ((x : ℂ) - n * Complex.I)⁻¹
  have hc : Continuous h := continuous_retarded_pole n hn
  have hsym : (∫ x in (-1 : ℝ)..1, h (-x)) = ∫ x in (-1 : ℝ)..1, h x := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hn' : IntervalIntegrable (fun x => h (-x)) volume (-1) 1 :=
    (hc.comp continuous_neg).intervalIntegrable _ _
  have he : (∫ x in (-1 : ℝ)..1, h x) + (∫ x in (-1 : ℝ)..1, h (-x)) =
      (2 * Complex.I) * ((∫ x in (-1 : ℝ)..1, Lorentzian.spectralKernel x n : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) hn',
      ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change h x + h (-x) = _
    dsimp only [h]
    rw [Complex.ofReal_neg, show -(x : ℂ) - n * Complex.I = -((x : ℂ) + n * Complex.I) by ring,
      inv_neg]
    linear_combination -(Lorentzian.inv_add_I_sub_inv_sub_I_eq_spectralKernel x n)
  rw [hsym] at he
  change (∫ x in (-1 : ℝ)..1, h x) = _
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h₂
  linear_combination he

/-- The real regular part and the spectral weight give the full complex
loop limit with the retarded sign. -/
theorem HasLoopPole.tendsto {f : ℝ → ℝ → ℂ} {weight G : ℝ}
    (h : HasLoopPole f weight G) :
    Tendsto (fun n => f n 1 - f n (-1)) (𝓝[>] 0)
      (𝓝 ((G : ℂ) - weight * Complex.I * Real.pi)) := by
  obtain ⟨A, R, hA, hR, hA₀, hR₀, hf⟩ := h
  have hr : Continuous (fun n => ∫ x in (-1 : ℝ)..1, R (n, x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun n x => R (n, x)) hR _ _
  have hπ := (Complex.continuous_ofReal.tendsto _).comp
    (Lorentzian.tendsto_integral_spectralKernel_symmetric 1 one_pos)
  have ht := ((hr.tendsto 0).mono_left nhdsWithin_le_nhds).sub
    (((hA.tendsto 0).mono_left nhdsWithin_le_nhds).mul (hπ.const_mul Complex.I))
  rw [hR₀, hA₀, ← mul_assoc] at ht
  apply ht.congr'
  filter_upwards [hf, self_mem_nhdsWithin] with n hfn hn
  have hn' : 0 < n := hn
  have hc := continuous_retarded_pole n hn'
  have hi : IntervalIntegrable (fun x => R (n, x)) volume (-1) 1 :=
    (hR.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hj : IntervalIntegrable
      (fun x : ℝ => A n * ((x : ℂ) - n * Complex.I)⁻¹) volume (-1) 1 :=
    ((continuous_const (y := A n)).mul hc).intervalIntegrable _ _
  change (∫ x in (-1 : ℝ)..1, R (n, x)) - A n * (Complex.I *
    ((∫ x in (-1 : ℝ)..1, Lorentzian.spectralKernel x n : ℝ) : ℂ)) = _
  rw [← integrate_retarded_pole n hn', ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi hj]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hfn (hi.sub hj)

private theorem tendsto_diagonal_loop {D : ℝ → FieldResponse} {ρ : ℝ → ℝ → ℝ}
    {μ weight G : ℝ} {i : Fin 2}
    (hρ : ∀ᶠ n in 𝓝[>] (0 : ℝ), ρ n (-1) = 0 ∧ ρ n 1 = (D n).cutoff)
    (h : HasLoopPole
      (fun n x => ({ D n with cutoff := ρ n x } : FieldResponse).loop .retarded μ i i) weight G) :
    Tendsto (fun n => (D n).loop .retarded μ i i) (𝓝[>] 0)
      (𝓝 ((G : ℂ) - weight * Complex.I * Real.pi)) := by
  apply h.tendsto.congr'
  filter_upwards [hρ] with n hn
  rw [hn.1, hn.2]
  have hz : ({D n with cutoff := 0} : FieldResponse).loop .retarded μ i i = 0 := by
    simp [loop, RashbaExchange.localGreenMatrix]
  rw [hz, sub_zero]

/-- At fixed impurity strength the resummed amplitude is continuous in
the two *self-consistent* diagonal loops away from their impurity poles. -/
theorem tendsto_weight {D : ℝ → FieldResponse} {μ u : ℝ} {g₀ g₁ : ℂ}
    (hs : ∀ᶠ n in 𝓝[>] (0 : ℝ), (D n).SolvesAt μ ∧
      (D n).density = n ∧ (D n).strength = u)
    (h₀ : Tendsto (fun n => (D n).loop .retarded μ 0 0) (𝓝[>] 0) (𝓝 g₀))
    (h₁ : Tendsto (fun n => (D n).loop .retarded μ 1 1) (𝓝[>] 0) (𝓝 g₁))
    (d₀ : 1 - (u : ℂ) * g₀ ≠ 0) (d₁ : 1 - (u : ℂ) * g₁ ≠ 0) :
    Tendsto (fun n => (D n).weight μ) (𝓝[>] 0)
      (𝓝 (((u : ℂ) / (1 - u * g₀)) * star ((u : ℂ) / (1 - u * g₁)))) := by
  have hu : Tendsto (fun _ : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 (u : ℂ)) := tendsto_const_nhds
  have h := (hu.div (tendsto_const_nhds.sub (hu.mul h₀)) d₀).mul
    (hu.div (tendsto_const_nhds.sub (hu.mul h₁)) d₁).star
  apply h.congr'
  filter_upwards [hs, self_mem_nhdsWithin] with n hn hn'
  obtain ⟨he₀, he₁, hw⟩ := (D n).weight_mul hn.1 (by rw [hn.2.1]; exact hn')
  rw [hn.2.2] at he₀ he₁ hw
  let G := (D n).loop .retarded μ
  change (u : ℂ) / (1 - u * G 0 0) * star ((u : ℂ) / (1 - u * G 1 1)) = (D n).weight μ
  apply mul_right_cancel₀ (mul_ne_zero he₀ (star_ne_zero.mpr he₁))
  rw [hw, mul_mul_mul_comm, div_mul_cancel₀ _ he₀, mul_comm (star _), ← star_mul,
    div_mul_cancel₀ _ he₁, show star (u : ℂ) = u by simp, sq]

/-- A regular single-circle boundary branch. The coordinate ρ runs through
the original disk at fixed self-energy. The mixed-pole numerators are the
angular averages of the lower-band projector and current. The diagonal
weights are p,q, with signed coherence s. For radial velocity v, charge e
and reduced Planck constant ℏ, j = e v / 2 and i = ℏ² v / (2 e).
The real factor ν is the shell density of states divided by the coefficient
of the retarded half-width in density. -/
structure RegularCircle (D : ℝ → FieldResponse) (a μ ν p q s i j : ℝ)
    (ρ : ℝ → ℝ → ℝ) : Prop where
  endpoints : ∀ᶠ n in 𝓝[>] (0 : ℝ), ρ n (-1) = 0 ∧ ρ n 1 = (D n).cutoff
  pair : HasRadialPole (fun n x => ({D n with cutoff := ρ n x} : FieldResponse).upperPair μ)
    (ν * p * q : ℝ)
  source : HasRadialPole (fun n x => ({D n with cutoff := ρ n x} : FieldResponse).upperSource μ)
    (ν * j * s : ℝ)
  trace : HasRadialPole (fun n x => ({D n with cutoff := ρ n x} : FieldResponse).upperTrace μ)
    (ν * i * s : ℝ)
  bare : ∀ r : Fin 2, HasRadialPole
    (fun n x => (({D n with cutoff := ρ n x} : FieldResponse).projected a μ).bare r)
    (![2 * ν * i * j, 0] r : ℝ)
  occupied : ∀ r, HasOccupiedBound
    (fun n x => (({D n with cutoff := ρ n x} : FieldResponse).projected a μ).sea r)

/-- The source and the measured trace are integrated separately. Their
product is BK/2 from the rank-one identity s² = pq. The antisymmetric bare
surface and both occupied traces are subleading. -/
theorem RegularCircle.limits {D : ℝ → FieldResponse} {a μ ν p q s i j : ℝ}
    {ρ : ℝ → ℝ → ℝ} {w : ℂ} (h : RegularCircle D a μ ν p q s i j ρ)
    (hcoh : s ^ 2 = p * q)
    (hw : Tendsto (fun n => (D n).weight μ) (𝓝[>] 0) (𝓝 w)) :
    let L := Real.pi * ν
    let K := L * p * q
    let B := 2 * L * i * j
    Moments.Limits (fun n => (D n).projected a μ) (𝓝[>] 0)
      ⟨w, K, (B * K / 2 : ℝ), ![B, 0], 0⟩ := by
  intro L K B
  have h₂ : (2 : ℝ) ≠ 0 := two_ne_zero
  have h₂' : (2 : ℂ) ≠ 0 := two_ne_zero
  have hk := tendsto_disk h.endpoints (fun X => X.upperPair μ)
    (by intro X; simp [upperPair, moment, diskIntegral]) h.pair
  have hb := tendsto_disk h.endpoints (fun X => X.upperSource μ)
    (by intro X; simp [upperSource, moment, diskIntegral]) h.source
  have ht := tendsto_disk h.endpoints (fun X => X.upperTrace μ) (by
    intro X
    have hz : (fun i (_ : Fin 2) => ({X with cutoff := 0} : FieldResponse).responseIntegral i
        (({X with cutoff := 0} : FieldResponse).pair μ raising)) = 0 := by
      funext i j
      simp [responseIntegral, diskConductivity, diskIntegral]
    rw [upperTrace, hz, map_zero]) h.trace
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · change Tendsto _ _ (𝓝 (K : ℂ))
    have he : (K : ℂ) = Real.pi * ((ν * p * q : ℝ) : ℂ) := by
      dsimp only [K, L]
      push_cast
      ring
    rw [he]
    exact hk
  · change Tendsto (fun n => ((D n).projected a μ).upper) _ (𝓝 ((B * K / 2 : ℝ) : ℂ))
    have he : ((B * K / 2 : ℝ) : ℂ) =
        ((Real.pi : ℂ) * ((ν * j * s : ℝ) : ℂ)) * ((Real.pi : ℂ) * ((ν * i * s : ℝ) : ℂ)) := by
      have hsq : (s : ℂ) ^ 2 = (p : ℂ) * q := by exact_mod_cast hcoh
      dsimp only [B, K, L]
      push_cast
      linear_combination -((Real.pi : ℂ) ^ 2 * ν ^ 2 * i * j) * hsq
    rw [he]
    simp only [projected_upper]
    exact hb.mul ht
  · intro r
    have hb' := tendsto_disk h.endpoints (fun X => (X.projected a μ).bare r)
      (fun X => zero_bare X a μ r) (h.bare r)
    change Tendsto _ _ (𝓝 (![↑B, 0] r : ℂ))
    have he : (![↑B, 0] r : ℂ) = (Real.pi : ℂ) * ((![2 * ν * i * j, 0] r : ℝ) : ℂ) := by
      fin_cases r <;> simp [B, L]
      ring
    rw [he]
    exact hb'
  · intro r
    have hzero (X : FieldResponse) : (({X with cutoff := 0} : FieldResponse).projected a μ).sea r = 0 := by
      have hz : (fun i j => ({X with cutoff := 0} : FieldResponse).response.sigmaII i j a μ
          X.hbar 0) = 0 := by
        funext i j
        simp [LinearField.sigmaII, diskConductivity, diskIntegral]
      exact (congrArg (({X with cutoff := 0} : FieldResponse).sheet r) hz).trans (map_zero _)
    change Tendsto (fun n => ((D n).projected a μ).sea r) _ (𝓝 (0 : ℂ))
    apply (h.occupied r).tendsto.congr'
    filter_upwards [h.endpoints] with n hn
    rw [hn.1, hn.2, hzero, sub_zero]

/-- Single-circle transport algebra. Let a and b be the diagonal weights of
the lower-band projector, t and u the two diagonal retarded amplitudes, and
L the pole mass. The optical identity fixes L through the total scattering
rate. The first angular harmonic contributes half the product of the bare
Drude and propagation residues. Thus the transport rate is strictly positive
even at equal phase. Exchanging the amplitudes conjugates the dressed term. -/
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
  have hx : 0 < 1 - K * w.re := by linarith
  have hk : 1 - w * (K : ℂ) ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp at h
    linarith
  have hs : star (1 - w * (K : ℂ)) = 1 - star w * (K : ℂ) := by
    simp [mul_comm]
  have hk' : 1 - star w * (K : ℂ) ≠ 0 := hs ▸ star_ne_zero.mpr hk
  have hz : z * (1 - w * (K : ℂ)) = w * C := dressed_mul _ hk
  have hC : 2 * C = B * K := by dsimp only [C]; ring
  have h : ((B : ℂ) + 2 * z) * (1 - w * K) = B := by
    have hC' : 2 * (C : ℂ) = (B : ℂ) * K := by exact_mod_cast hC
    linear_combination 2 * hz + w * hC'
  have hre : (B + 2 * z.re) * (1 - K * w.re) +
      (2 * z.im) * (K * w.im) = B := by
    have e := congrArg Complex.re h
    simp at e
    linarith only [e]
  have him : (1 - K * w.re) * (2 * z.im) = (K * w.im) * (B + 2 * z.re) := by
    have e := congrArg Complex.im h
    simp at e
    linarith only [e]
  refine ⟨hrate, hk, hk', ?_, him, ?_⟩
  · have he : (B + 2 * z.re) * ((1 - K * w.re) ^ 2 + (K * w.im) ^ 2) =
        B * (1 - K * w.re) := by
      linear_combination (1 - K * w.re) * hre - (K * w.im) * him
    by_contra! hle
    have hnon := mul_nonpos_of_nonpos_of_nonneg hle
      (add_nonneg (sq_nonneg (1 - K * w.re)) (sq_nonneg (K * w.im)))
    rw [he] at hnon
    exact (mul_pos hB hx).not_ge hnon
  · apply mul_right_cancel₀ hk'
    rw [dressed_mul _ hk', ← hs, mul_comm (star z), ← star_mul, hz]
    simp [w, mul_comm]

private theorem amplitude_im {u : ℝ} {g : ℂ} (hu : u ≠ 0)
    (hd : 1 - (u : ℂ) * g ≠ 0) :
    let t := (u : ℂ) / (1 - u * g)
    t.im = g.im * Complex.normSq t := by
  intro t
  have he : t * (1 - u * g) = u := div_mul_cancel₀ _ hd
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] at hre him
  rw [Complex.normSq_apply]
  apply mul_left_cancel₀ hu
  linear_combination t.re * him - t.im * hre

/-- For the single Fermi circle the two local spectral densities are the
projector weights times the same density of states N. The half-width
per impurity is the imaginary part of the projected retarded T matrix
with reversed sign. These two inputs imply the optical identity. -/
theorem optical_identity {ν N p q u : ℝ} {g₀ g₁ : ℂ} (hu : u ≠ 0) (hN : 0 < N)
    (d₀ : 1 - (u : ℂ) * g₀ ≠ 0) (d₁ : 1 - (u : ℂ) * g₁ ≠ 0)
    (hi₀ : g₀.im = -Real.pi * N * p) (hi₁ : g₁.im = -Real.pi * N * q)
    (hwidth : ν * -(p * ((u : ℂ) / (1 - u * g₀)).im +
        q * ((u : ℂ) / (1 - u * g₁)).im) = N) :
    let t := (u : ℂ) / (1 - u * g₀)
    let v := (u : ℂ) / (1 - u * g₁)
    Real.pi * ν * (p ^ 2 * Complex.normSq t + q ^ 2 * Complex.normSq v) = 1 := by
  rw [amplitude_im hu d₀, amplitude_im hu d₁, hi₀, hi₁] at hwidth
  dsimp only
  apply mul_left_cancel₀ hN.ne'
  linear_combination hwidth

/-- A supplied physical field on the occupied interval. Both local
field equations are required and the in-plane solution is measured with
integrable surface kernels. -/
structure IsMetallicResponse (D : FieldResponse) (a μ : ℝ) : Prop where
  equilibrium : ∀ E ∈ Set.uIcc a μ, D.SolvesAt E
  response : ∀ E, ∀ hE : E ∈ Set.uIcc a μ, ∀ j, D.IsResponseAt (equilibrium E hE) j
  plane : ∀ j, ∃ x y : ℂ, D.surfaceSelfEnergy j μ = x • raising + y • lowering
  surface : ∀ j, DiskIntegrable D.cutoff (D.surface j μ 0)
  pair : DiskIntegrable D.cutoff (D.pair μ raising)
  measured : ∀ i j, DiskIntegrable D.cutoff (D.measured i (D.surface j μ 0))
  upper : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair μ raising))

/-- Real component of the physical tensor times the density. -/
def scaledResponse (D : FieldResponse) (a μ : ℝ) (r : Fin 2) : ℝ :=
  (D.sheet r (fun i j => D.response.sigmaI i j μ D.hbar D.cutoff +
    D.response.sigmaII i j a μ D.hbar D.cutoff)).re

/-- Physical parameters of a regular single-circle family. The Fermi
radius r and its positive radial derivative v use the full dispersion.
The lower-band diagonal weights are (E ∓ Δ)/(2E), with signed mixing
−α_R r/(2E). The current factors and density of states refer to the same circle.
The pole coordinate runs from zero momentum to the common cutoff P. -/
structure MetallicBranch (D : ℝ → ℝ → FieldResponse) (params : HamiltonianParameters)
    (a μ u e hbar P r v N p q s i j : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop where
  mass_pos : 0 < params.effectiveMass
  resonance : |μ| < |params.exchangeSplitting|
  occupied : a < μ
  charge : e ≠ 0
  planck : 0 < hbar
  radius : 0 < r
  cutoff : r < P
  shell : bandEnergy params .lower r 0 = μ
  velocity : HasDerivAt (fun x => bandEnergy params .lower x 0) v r
  outward : 0 < v
  densityOfStates : N * v = QuantumTheory.Transport.fullAngleMomentumMeasurePrefactor hbar * r
  up : 2 * spinOrbitEnergy params r 0 * p =
    spinOrbitEnergy params r 0 - params.exchangeSplitting
  down : 2 * spinOrbitEnergy params r 0 * q =
    spinOrbitEnergy params r 0 + params.exchangeSplitting
  mixing : 2 * spinOrbitEnergy params r 0 * s = -params.rashbaVelocity * r
  source : 2 * j = e * v
  measured : 2 * e * i = hbar ^ 2 * v
  center : Tendsto (fun n => ρ n 0) (𝓝[>] 0) (𝓝 r)
  solutions : ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), (D n η).IsMetallicResponse a μ
  parameters : ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ η ≥ 0,
    let X := D n η
    X.params = params ∧ X.density = n ∧ X.strength = u ∧ X.charge = e ∧
      X.hbar = hbar ∧ X.cutoff = P ∧ X.broadening = η

private theorem MetallicBranch.shell_factors
    {D : ℝ → ℝ → FieldResponse} {params : HamiltonianParameters}
    {a μ u e hbar P r v N p q s i j : ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : MetallicBranch D params a μ u e hbar P r v N p q s i j ρ) :
    0 < N ∧ 0 < i * j ∧ s ^ 2 = p * q := by
  have hv := h.outward
  have hh := h.planck
  have hN := mul_pos (QuantumTheory.Transport.fullAngleMomentumMeasurePrefactor_pos
    hbar hh.ne') h.radius
  rw [← h.densityOfStates] at hN
  have hj : 4 * (i * j) = hbar ^ 2 * v ^ 2 := by
    linear_combination 2 * i * h.source + v * h.measured
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hle
    exact hN.not_ge (mul_nonpos_of_nonpos_of_nonneg hle hv.le)
  · linarith [show 0 < hbar ^ 2 * v ^ 2 by positivity]
  · let E := spinOrbitEnergy params r 0
    have he : E ^ 2 = (-params.rashbaVelocity * r) ^ 2 + params.exchangeSplitting ^ 2 := by
      simp [E, spinOrbitEnergy_sq, spinOrbitEnergySq, mul_pow]
    have he' : E ≠ 0 := by
      intro hz
      rw [hz] at he
      have hΔ := abs_pos.mp ((abs_nonneg μ).trans_lt h.resonance)
      nlinarith [sq_pos_of_ne_zero hΔ]
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero he'))
    rw [← mul_pow, show (2 * E) ^ 2 * (p * q) = (2 * E * p) * (2 * E * q) by ring]
    dsimp only [E]
    rw [h.mixing, h.up, h.down]
    dsimp only [E] at he
    linarith

/-- Ordered clean-limit Hall angle for a regular retarded family. The
regular parts of the two retarded loops retain the common finite cutoff.
S is determined by the transport rate, and the leading Hall coefficient
is odd under the exchange of retarded and advanced scattering amplitudes
at fixed propagators. -/
theorem tendsto_single_circle {D : ℝ → ℝ → FieldResponse} {a μ u ν N p q s i j : ℝ}
    {ρ : ℝ → ℝ → ℝ} {G₀ G₁ : ℝ}
    {params : HamiltonianParameters} {e hbar P r v : ℝ}
    (hbranch : MetallicBranch D params a μ u e hbar P r v N p q s i j ρ)
    (hr : RegularCircle (fun n => D n 0) a μ ν p q s i j ρ)
    (hν : 0 < ν) (hu : u ≠ 0)
    (hboundary : ∀ᶠ n in 𝓝[>] (0 : ℝ), (D n 0).SolvesAt μ)
    (hloop₀ : HasLoopPole (fun n x =>
      ({ D n 0 with cutoff := ρ n x } : FieldResponse).loop .retarded μ 0 0) (N * p) G₀)
    (hloop₁ : HasLoopPole (fun n x =>
      ({ D n 0 with cutoff := ρ n x } : FieldResponse).loop .retarded μ 1 1) (N * q) G₁)
    (hreg : ∀ᶠ n in 𝓝[>] (0 : ℝ), RegularBoundary (D n) a μ) :
    let g₀ := (G₀ : ℂ) - ((N * p : ℝ) : ℂ) * Complex.I * Real.pi
    let g₁ := (G₁ : ℂ) - ((N * q : ℝ) : ℂ) * Complex.I * Real.pi
    1 - (u : ℂ) * g₀ ≠ 0 → 1 - (u : ℂ) * g₁ ≠ 0 →
    ν * -(p * ((u : ℂ) / (1 - u * g₀)).im +
        q * ((u : ℂ) / (1 - u * g₁)).im) = N →
    let w := ((u : ℂ) / (1 - u * g₀)) * star ((u : ℂ) / (1 - u * g₁))
    let K := Real.pi * ν * p * q
    let M := fun n η => (D n η).projected a μ
    let dc := fun r => (fun n => ((M n 0).total r).re) / (id : ℝ → ℝ)
    let t := fun n r η => (D n η).scaledResponse a μ r
    2 * (K * w.re) ≤ 1 ∧
    (∀ᶠ n in 𝓝[>] (0 : ℝ), 0 < dc 0 n ∧ (∀ᶠ η in 𝓝[>] 0, 0 < t n 0 η) ∧
      Tendsto (t n 1 / t n 0) (𝓝[>] 0) (𝓝 ((dc 1 / dc 0) n))) ∧
    ∃ S : ℝ, (1 - K * w.re) * S = K * w.im ∧
      Tendsto (dc 1 / dc 0) (𝓝[>] 0) (𝓝 S) ∧
      Tendsto (fun n => ((M n 0).total 1).re +
        (({M n 0 with w := star (M n 0).w} : Moments).total 1).re) (𝓝[>] 0) (𝓝 0) := by
  intro g₀ g₁ d₀ d₁ hwidth w K M dc t
  have h₂ : (2 : ℝ) ≠ 0 := two_ne_zero
  have h₀ := tendsto_diagonal_loop hr.endpoints hloop₀
  have h₁ := tendsto_diagonal_loop hr.endpoints hloop₁
  have hi₀ : g₀.im = -Real.pi * N * p := by simp [g₀]; ring
  have hi₁ : g₁.im = -Real.pi * N * q := by simp [g₁]; ring
  obtain ⟨hN, hij, hcoh⟩ := hbranch.shell_factors
  have hsol : ∀ᶠ n in 𝓝[>] (0 : ℝ), (D n 0).SolvesAt μ ∧
      (D n 0).density = n ∧ (D n 0).strength = u := by
    filter_upwards [hbranch.parameters, hboundary] with n hn hbn
    exact ⟨hbn, (hn 0 le_rfl).2.1, (hn 0 le_rfl).2.2.1⟩
  let B := 2 * (Real.pi * ν) * i * j
  let C := B * K / 2
  let z := dressed w C K
  have hL := mul_pos Real.pi_pos hν
  have hB : 0 < B := by
    unfold B
    rw [mul_assoc _ i j]
    exact mul_pos (by positivity) hij
  have hopt := optical_identity hu hN d₀ d₁ hi₀ hi₁ hwidth
  obtain ⟨hgap, hk, hk', hpos, he, hstar⟩ := single_circle_transport hL hB hopt
  have hw := tendsto_weight hsol h₀ h₁ d₀ d₁
  have hp := hr.limits hcoh hw
  have hη : ∀ᶠ n in 𝓝[>] (0 : ℝ), Moments.Limits
      (fun η => (D n η).projected a μ) (𝓝[>] 0) ((D n 0).projected a μ) := by
    filter_upwards [hreg, hsol, self_mem_nhdsWithin] with n hn hs hn'
    exact hn.limits (by rw [hs.2.1]; exact hn')
  obtain ⟨hinner, houter⟩ := Moments.tendsto_dilution hη hp hk hpos
  have hd : B + 2 * z.re ≠ 0 := hpos.ne'
  refine ⟨hgap, ?_, 2 * z.im / (B + 2 * z.re), ?_, houter, ?_⟩
  · have hdil : Tendsto (fun n => 1 - (M n 0).w * (M n 0).k)
        (𝓝[>] 0) (𝓝 (1 - w * K)) :=
      tendsto_const_nhds.sub (hp.weight.mul hp.pair)
    filter_upwards [hinner, hη, hbranch.solutions, hbranch.parameters, hdil.eventually_ne hk,
        self_mem_nhdsWithin] with n ht hrn hn hpars hne hn'
    have hwidth' : Tendsto (fun η => 1 - (M n η).w * (M n η).k)
        (𝓝[>] 0) (𝓝 (1 - (M n 0).w * (M n 0).k)) :=
      tendsto_const_nhds.sub (hrn.weight.mul hrn.pair)
    have heq : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ r, ((M n η).total r).re = t n r η := by
      filter_upwards [hn, hwidth'.eventually_ne hne, self_mem_nhdsWithin] with η hy hkη hη'
      intro r
      have hposη : 0 < η := hη'
      obtain ⟨_, hden, _, hcharge, _⟩ := hpars η hposη.le
      have hdn : 0 < (D n η).density := by rw [hden]; exact hn'
      have hq : (D n η).charge ≠ 0 := by rw [hcharge]; exact hbranch.charge
      have hμ : μ ∈ Set.uIcc a μ := Set.right_mem_uIcc
      exact congrArg Complex.re ((D n η).projected_eq_sheet a μ (hy.equilibrium μ hμ)
        hdn hq (hy.response μ hμ) hy.plane hy.surface hy.pair hy.measured hy.upper hkη r)
    refine ⟨ht.1, ?_, ht.2.2.congr' ?_⟩
    · filter_upwards [heq, ht.2.1] with η hη' hp'
      rw [← hη' 0]
      exact hp'
    · filter_upwards [heq, ht.2.1] with η hη' hx
      have hx' : ((M n η).total 0).re ≠ 0 := ne_of_gt hx
      have ht' : t n 0 η ≠ 0 := (hη' 0) ▸ hx'
      change ((M n η).total 1).re / ((M n η).total 0).re = t n 1 η / t n 0 η
      rw [hη' 0, hη' 1]
  · rw [← mul_div_assoc, div_eq_iff hd]
    exact he
  · have hs : Moments.Limits (fun n => {M n 0 with w := star (M n 0).w}) (𝓝[>] 0)
        ⟨star w, K, C, ![B, 0], 0⟩ :=
      ⟨hw.star, hp.pair, hp.trace, hp.source, hp.occupied⟩
    have ha := (Complex.continuous_re.tendsto _).comp (hp.tendsto_total hk 1)
    have hb := (Complex.continuous_re.tendsto _).comp (hs.tendsto_total hk' 1)
    have hz : dressed (star w) C K = star z := hstar
    have hsum : ((⟨w, K, C, ![B, 0], 0⟩ : Moments).total 1).re +
        ((⟨star w, K, C, ![B, 0], 0⟩ : Moments).total 1).re = 0 := by
      simp only [Moments.total, hz]
      simp [z]
    have hlim : Tendsto (fun n => ((M n 0).total 1).re +
        (({M n 0 with w := star (M n 0).w} : Moments).total 1).re) (𝓝[>] 0)
        (𝓝 (((⟨w, K, C, ![B, 0], 0⟩ : Moments).total 1).re +
        ((⟨star w, K, C, ![B, 0], 0⟩ : Moments).total 1).re)) := ha.add hb
    rwa [hsum] at hlim

end
end QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse
