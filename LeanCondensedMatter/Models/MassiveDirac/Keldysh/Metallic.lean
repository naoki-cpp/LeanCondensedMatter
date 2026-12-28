import LeanCondensedMatter.Math.Analysis.Lorentzian.DoublePole
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Math.Analysis.Lorentzian.Pole
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Circular
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Conductivity
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Dilution
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.LinearField
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.TMatrix
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Vertex
import LeanCondensedMatter.Transport.Core.ConductivityScaling
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Skew
import LeanCondensedMatter.Models.MassiveDirac.Model.Onoda
import LeanCondensedMatter.Models.RashbaExchange.Model.Dispersion
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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

namespace QuantumTheory.Models.MassiveDirac.Keldysh.OnodaField

noncomputable section

open Filter MeasureTheory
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

local notation "toOp" => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

/-- Upper-channel source and propagation coefficients read directly from
the two disk integrals. The cutoff can vary here without changing the
self-energy functions. -/
def upperSource (D : OnodaField) (μ : ℝ) : ℂ :=
  ((toOp).symm (D.moment (D.surface 0 μ 0))) 0 1

def upperPair (D : OnodaField) (μ : ℝ) : ℂ :=
  ((toOp).symm (D.moment (D.pair μ raising))) 0 1

/-- Scaled measured upper trace before multiplication by the source. -/
def upperTrace (D : OnodaField) (μ : ℝ) : ℂ :=
  D.sheet 0 (fun i _ => D.responseIntegral i (D.pair μ raising))

/-- The projected moments computed from the field, with no free channel coefficients. -/
def projected (D : OnodaField) (a μ : ℝ) : Moments :=
  let b := D.upperSource μ
  D.moments a μ ![b, -Complex.I * b] (D.upperPair μ)

private theorem projected_upper (D : OnodaField) (a μ : ℝ) :
    (D.projected a μ).upper = D.upperSource μ * D.upperTrace μ := by
  let L := QuantumTheory.Transport.dimensionlessSheetConductivity D.charge D.hbar
  let J := D.responseIntegral 0 (D.pair μ raising)
  change (D.density : ℂ) * L (D.upperSource μ * J) =
    D.upperSource μ * ((D.density : ℂ) * L J)
  have h := map_smul L (D.upperSource μ) J
  rw [mul_left_comm (D.upperSource μ)]
  exact congrArg (fun z : ℂ => (D.density : ℂ) * z) h

/-- The actual upper entries determine all four circular coefficients. -/
theorem canonical_moments (D : OnodaField) (μ : ℝ) (sol : D.SolvesAt μ)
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
theorem projected_eq_sheet (D : OnodaField) (a μ : ℝ) (sol : D.SolvesAt μ)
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

private theorem tendsto_disk {D : ℝ → OnodaField} {ρ : ℝ → ℝ → ℝ}
    (hρ : ∀ᶠ n in 𝓝[>] (0 : ℝ), ρ n (-1) = 0 ∧ ρ n 1 = (D n).cutoff)
    (f : OnodaField → ℂ) (hf : ∀ X : OnodaField, f {X with cutoff := 0} = 0)
    {c : ℂ} (h : HasRadialPole (fun n x => f {D n with cutoff := ρ n x}) c) :
    Tendsto (fun n => f (D n)) (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * c)) := by
  apply h.tendsto.congr'
  filter_upwards [hρ] with n hn
  rw [hn.1, hn.2, hf, sub_zero]

private theorem zero_bare (X : OnodaField) (a μ : ℝ) (r : Fin 2) :
    (({X with cutoff := 0} : OnodaField).projected a μ).bare r = 0 := by
  have hz : (fun i j => ({X with cutoff := 0} : OnodaField).responseIntegral i
      (({X with cutoff := 0} : OnodaField).surface j μ 0)) = 0 := by
    funext i j
    simp [responseIntegral, diskConductivity, diskIntegral]
  exact (congrArg (({X with cutoff := 0} : OnodaField).sheet r) hz).trans (map_zero _)

/-- At fixed impurity strength the resummed amplitude is continuous in
the two *self-consistent* diagonal loops away from their impurity poles. -/
theorem tendsto_weight {D : ℝ → OnodaField} {μ u : ℝ} {g₀ g₁ : ℂ}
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
  have hw := ((D n).weight_eq hn.1 (by rw [hn.2.1]; exact hn')).2.2
  rw [hn.2.2] at hw
  exact hw.symm

/-- A regular single-circle boundary branch. The coordinate ρ runs through
the original disk at fixed self-energy. The mixed-pole numerators are the
angular averages of the lower-band projector and current. The diagonal
weights are p,q, with signed coherence s. For radial velocity v, charge e
and reduced Planck constant ℏ, j = e v / 2 and i = ℏ² v / (2 e).
The real factor ν is the shell density of states divided by the coefficient
of the retarded half-width in density. -/
structure RegularCircle (D : ℝ → OnodaField) (a μ ν p q s i j : ℝ)
    (ρ : ℝ → ℝ → ℝ) : Prop where
  endpoints : ∀ᶠ n in 𝓝[>] (0 : ℝ), ρ n (-1) = 0 ∧ ρ n 1 = (D n).cutoff
  coherence : s ^ 2 = p * q
  pair : HasRadialPole (fun n x => ({D n with cutoff := ρ n x} : OnodaField).upperPair μ)
    (ν * p * q : ℝ)
  source : HasRadialPole (fun n x => ({D n with cutoff := ρ n x} : OnodaField).upperSource μ)
    (ν * j * s : ℝ)
  trace : HasRadialPole (fun n x => ({D n with cutoff := ρ n x} : OnodaField).upperTrace μ)
    (ν * i * s : ℝ)
  bare : ∀ r : Fin 2, HasRadialPole
    (fun n x => (({D n with cutoff := ρ n x} : OnodaField).projected a μ).bare r)
    (![2 * ν * i * j, 0] r : ℝ)
  occupied : ∃ M : ℝ, ∀ᶠ n in 𝓝[>] (0 : ℝ), ∀ r, ‖((D n).projected a μ).sea r‖ ≤ n * M

/-- The source and the measured trace are integrated separately. Their
product is BK/2 from the rank-one identity s² = pq. The antisymmetric bare
surface and both occupied traces are subleading. -/
theorem RegularCircle.limits {D : ℝ → OnodaField} {a μ ν p q s i j : ℝ}
    {ρ : ℝ → ℝ → ℝ} {w : ℂ} (h : RegularCircle D a μ ν p q s i j ρ)
    (hw : Tendsto (fun n => (D n).weight μ) (𝓝[>] 0) (𝓝 w)) :
    let L := Real.pi * ν
    let K := L * p * q
    let B := 2 * L * i * j
    Moments.Limits (fun n => (D n).projected a μ) (𝓝[>] 0)
      ⟨w, K, (B * K / 2 : ℝ), ![B, 0], 0⟩ := by
  intro L K B
  have hk := tendsto_disk h.endpoints (fun X => X.upperPair μ)
    (by intro X; simp [upperPair, moment, diskIntegral]) h.pair
  have hb := tendsto_disk h.endpoints (fun X => X.upperSource μ)
    (by intro X; simp [upperSource, moment, diskIntegral]) h.source
  have ht := tendsto_disk h.endpoints (fun X => X.upperTrace μ) (by
    intro X
    have hz : (fun i (_ : Fin 2) => ({X with cutoff := 0} : OnodaField).responseIntegral i
        (({X with cutoff := 0} : OnodaField).pair μ raising)) = 0 := by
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
      have hsq : (s : ℂ) ^ 2 = (p : ℂ) * q := by exact_mod_cast h.coherence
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
      fin_cases r <;> simp [B, L] <;> ring
    rw [he]
    exact hb'
  · intro r
    obtain ⟨M, hM⟩ := h.occupied
    have ht₀ : Tendsto (fun n : ℝ => n * M) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun n : ℝ => n) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hi.mul_const M
    change Tendsto _ _ (𝓝 (0 : ℂ))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) (hM.mono fun _ hh => hh r) ht₀)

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
  have hz : z * (1 - w * (K : ℂ)) = w * C := div_mul_cancel₀ _ hk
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
  · dsimp only [z, dressed]
    rw [star_div₀, hs, star_mul]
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

/-- For the metallic slice the two local spectral densities are the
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

/-- Ordered clean-limit Hall angle for a regular retarded family. The
two loop limits are taken on the positive-density boundary at fixed u.
S is determined by the transport rate, and the leading Hall coefficient
is odd under the exchange of retarded and advanced scattering amplitudes
at fixed propagators. -/
theorem tendsto_single_circle {D : ℝ → ℝ → OnodaField} {a μ u ν N p q s i j : ℝ}
    {ρ : ℝ → ℝ → ℝ} {g₀ g₁ : ℂ}
    (hr : RegularCircle (fun n => D n 0) a μ ν p q s i j ρ)
    (hν : 0 < ν) (hij : 0 < i * j) (hu : u ≠ 0) (hN : 0 < N)
    (hsol : ∀ᶠ n in 𝓝[>] (0 : ℝ), (D n 0).SolvesAt μ ∧
      (D n 0).density = n ∧ (D n 0).strength = u)
    (h₀ : Tendsto (fun n => (D n 0).loop .retarded μ 0 0) (𝓝[>] 0) (𝓝 g₀))
    (h₁ : Tendsto (fun n => (D n 0).loop .retarded μ 1 1) (𝓝[>] 0) (𝓝 g₁))
    (d₀ : 1 - (u : ℂ) * g₀ ≠ 0) (d₁ : 1 - (u : ℂ) * g₁ ≠ 0)
    (hi₀ : g₀.im = -Real.pi * N * p) (hi₁ : g₁.im = -Real.pi * N * q)
    (hwidth : ν * -(p * ((u : ℂ) / (1 - u * g₀)).im +
        q * ((u : ℂ) / (1 - u * g₁)).im) = N)
    (hη : ∀ᶠ n in 𝓝[>] (0 : ℝ), Moments.Limits
      (fun η => (D n η).projected a μ) (𝓝[>] 0) ((D n 0).projected a μ)) :
    let w := ((u : ℂ) / (1 - u * g₀)) * star ((u : ℂ) / (1 - u * g₁))
    let K := Real.pi * ν * p * q
    let M := fun n η => (D n η).projected a μ
    let dc := fun r => (fun n => ((M n 0).total r).re) / (id : ℝ → ℝ)
    let t := fun n r η => ((M n η).total r).re
    2 * (K * w.re) ≤ 1 ∧
    (∀ᶠ n in 𝓝[>] (0 : ℝ), 0 < dc 0 n ∧ (∀ᶠ η in 𝓝[>] 0, 0 < t n 0 η) ∧
      Tendsto (t n 1 / t n 0) (𝓝[>] 0) (𝓝 ((dc 1 / dc 0) n))) ∧
    ∃ S : ℝ, (1 - K * w.re) * S = K * w.im ∧
      Tendsto (dc 1 / dc 0) (𝓝[>] 0) (𝓝 S) ∧
      Tendsto (fun n => ((M n 0).total 1).re +
        (({M n 0 with w := star (M n 0).w} : Moments).total 1).re) (𝓝[>] 0) (𝓝 0) := by
  intro w K M dc t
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
  have hp := hr.limits hw
  obtain ⟨hinner, houter⟩ := Moments.tendsto_dilution hη hp hk hpos
  have hd : B + 2 * z.re ≠ 0 := hpos.ne'
  refine ⟨hgap, hinner, 2 * z.im / (B + 2 * z.re), ?_, houter, ?_⟩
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
      simp [z, Complex.star_def]
    have hlim : Tendsto (fun n => ((M n 0).total 1).re +
        (({M n 0 with w := star (M n 0).w} : Moments).total 1).re) (𝓝[>] 0)
        (𝓝 (((⟨w, K, C, ![B, 0], 0⟩ : Moments).total 1).re +
        ((⟨star w, K, C, ![B, 0], 0⟩ : Moments).total 1).re)) := ha.add hb
    rwa [hsum] at hlim

end
end QuantumTheory.Models.MassiveDirac.Keldysh.OnodaField
