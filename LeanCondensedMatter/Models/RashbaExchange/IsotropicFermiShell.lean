import LeanCondensedMatter.Models.RashbaExchange.Model.Spectral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Isotropic short-range Rashba ladder in the intraband Fermi-shell approximation

[Inoue, Bauer and Molenkamp, Eqs. (6), (11), (18)–(20)](https://arxiv.org/pdf/cond-mat/0402442#page=3).
Use physical momentum, effective mass m>0, Rashba velocity a>0, zero exchange and Fermi
energy ε>0 measured from the band crossing. The probe is a uniform electric field along x;
the receiver is the conventional z-spin current along y. Charge is omitted from the vertex.
The disorder is spin-independent, isotropic and momentum independent.

This is the on-shell approximation to the retarded–advanced ladder: the weakly energy-dependent
Born width is positive and much smaller than both Fermi splittings. Only diagonal helicity Green
products enter the leading on-shell rung. Each diagonal pole contributes π/Γ times the on-shell
weight. Eq. (6) gives Γ proportional to half the sum of the two radial densities, so using the
same disorder strength in width and rung gives prefactor 2/(w₊+w₋). Each density is rₛ/|E'ₛ(rₛ)|
from the 2D radial measure. Four cardinal angles integrate the angular moments in this rung.
The transverse receiver in Eq. (18) retains the interband Green products and is proportional to
the dressed anomalous velocity, not the scalar drift part.

No convergence of the Lorentzian approximation, external-frequency limit, finite-width
conductivity identity, one-helicity regime or anisotropic scattering claim is made.
-/

namespace QuantumTheory.Models.RashbaExchange
open QuantumTheory.TwoBand InternalSpace
noncomputable section

private def shellScale (m a ε : ℝ) (_hm : 0 < m) (_hε : 0 < ε) :=
  Real.sqrt (2 * m * ε + (m * a) ^ 2)

private def radius (m a ε : ℝ) (hm : 0 < m) (hε : 0 < ε) (b : TwoBand) :=
  shellScale m a ε hm hε - bandSign b * m * a

private theorem radius_pos (m a ε : ℝ) (hm : 0 < m) (ha : 0 < a) (hε : 0 < ε)
    (b : TwoBand) : 0 < radius m a ε hm hε b := by
  have hk : m * a < shellScale m a ε hm hε := by
    apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    linarith [show 0 < 2 * m * ε by positivity]
  cases b <;> simp only [radius, bandSign_lower, bandSign_upper, neg_one_mul, one_mul] <;>
    linarith [show 0 < m * a by positivity]

private theorem axisSpinOrbitEnergy (m a r : ℝ) (hm : m ≠ 0) (ha : 0 < a) (hr : 0 < r) :
    spinOrbitEnergy ⟨m, a, 0, hm⟩ r 0 = a * r := by
  unfold spinOrbitEnergy spinOrbitEnergySq
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [← mul_pow, Real.sqrt_sq (by positivity)]

/-- The two metallic Fermi sheets have positive radius and the same positive radial velocity. -/
theorem metallicFermiShell (m a ε : ℝ) (hm : 0 < m) (ha : 0 < a) (hε : 0 < ε)
    (b : TwoBand) :
    let K := Real.sqrt (2 * m * ε + (m * a) ^ 2)
    let r := K - bandSign b * m * a
    0 < r ∧ bandEnergy ⟨m, a, 0, hm.ne'⟩ b r 0 = ε ∧
      HasDerivAt (fun x : ℝ => x ^ 2 / (2 * m) + bandSign b * a * x) (K / m) r := by
  let K := shellScale m a ε hm hε
  let r := radius m a ε hm hε b
  have hr : 0 < r := radius_pos m a ε hm ha hε b
  have hk2 : K ^ 2 = 2 * m * ε + (m * a)^2 := Real.sq_sqrt (by positivity)
  have hd : r / m + bandSign b * a = K / m := by
    dsimp [r, radius, K]
    field_simp [hm.ne']
    ring
  refine ⟨hr, ?_, ?_⟩
  · change bandEnergy ⟨m, a, 0, hm.ne'⟩ b r 0 = ε
    rw [bandEnergy, axisSpinOrbitEnergy m a r hm.ne' ha hr]
    simp only [kineticEnergy, zero_pow (by decide : 2 ≠ 0), add_zero]
    change (K - bandSign b * m * a)^2 / (2*m) + bandSign b * (a*(K - bandSign b*m*a)) = ε
    field_simp [hm.ne']
    cases b <;> simp only [bandSign_lower, bandSign_upper] <;> linear_combination hk2
  · change HasDerivAt (fun x : ℝ => x ^ 2 / (2 * m) + bandSign b * a * x) (K / m) r
    rw [← hd]
    have hp : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
      simpa using hasDerivAt_pow 2 r
    have he : (2*r)/(2*m) = r/m := by ring
    have h := (hp.div_const (2*m)).add (hasDerivAt_const_mul (x := r) (bandSign b*a))
    rw [he] at h
    exact h

private def cs : Fin 4 → ℝ := ![1, 0, -1, 0]
private def sn : Fin 4 → ℝ := ![0, 1, 0, -1]

private def proj (s : ℝ) (q : Fin 4) : PauliMatrix :=
  (1/2 : ℂ) • ((1 : PauliMatrix) + ((s * sn q : ℝ) : ℂ) • pauliX -
    ((s * cs q : ℝ) : ℂ) • pauliY)

private def vertex (v c : ℝ) (q : Fin 4) : PauliMatrix :=
  ((v * cs q : ℝ) : ℂ) • (1 : PauliMatrix) - (c : ℂ) • pauliY

private theorem proj_eq_bandProjector (m a r : ℝ) (hm : m ≠ 0) (ha : 0 < a) (hr : 0 < r)
    (b : TwoBand) (q : Fin 4) :
    proj (bandSign b) q = bandProjector ⟨m, a, 0, hm⟩ b (r * cs q) (r * sn q) := by
  have hunit : cs q ^ 2 + sn q ^ 2 = 1 := by fin_cases q <;> norm_num [cs, sn]
  have hE : spinOrbitEnergy ⟨m, a, 0, hm⟩ (r * cs q) (r * sn q) = a * r := by
    unfold spinOrbitEnergy spinOrbitEnergySq
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_pow, ← mul_add, hunit, mul_one]
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  have _hE : spinOrbitEnergy ⟨m, a, 0, hm⟩ (r * cs q) (r * sn q) ≠ 0 :=
    hE.trans_ne (mul_ne_zero ha.ne' hr.ne')
  rw [bandProjector_eq_pauliCombination, TwoBand.projectorCoefficient_eq _ _hE, hE, pauliCombination_eq_components]
  have hX : (↑(bandSign b) / ↑(a*r) : ℂ) * ↑(a*(r*sn q)) = ↑(bandSign b*sn q) := by
    exact_mod_cast (show (bandSign b / (a*r)) * (a*(r*sn q)) = bandSign b*sn q by
      field_simp [ha.ne', hr.ne'])
  have hY : (↑(bandSign b) / ↑(a*r) : ℂ) * ↑(a*(r*cs q)) = ↑(bandSign b*cs q) := by
    exact_mod_cast (show (bandSign b / (a*r)) * (a*(r*cs q)) = bandSign b*cs q by
      field_simp [ha.ne', hr.ne'])
  push_cast at hX hY
  simp [proj, Pi.smul_apply, rashbaPauliCoefficients, hX, hY, sub_eq_add_neg, add_assoc]

private def angularRung (s v c : ℝ) : PauliMatrix :=
  (1/4 : ℂ) • ∑ q : Fin 4, proj s q * vertex v c q * proj s q

private theorem angularRung_eq (b : TwoBand) (v c : ℝ) :
    angularRung (bandSign b) v c = ((-(bandSign b * v + c) / 4 : ℝ) : ℂ) • pauliY := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [angularRung, proj, vertex, cs, sn, pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.I_sq]
  all_goals ring_nf
  all_goals simp
  all_goals ring

/-- The four-angle rung uses the existing Rashba spectral projectors on an energy shell
and a velocity with parabolic mass m and trial anomalous coefficient c. -/
theorem projectedFermiShellVelocity (m a r c : ℝ) (hm : m ≠ 0) (ha : 0 < a) (hr : 0 < r)
    (b : TwoBand) :
    (1/4 : ℂ) • ∑ q : Fin 4,
      bandProjector ⟨m, a, 0, hm⟩ b (r * cs q) (r * sn q) *
        velocityOperator ⟨m, c, 0, hm⟩ 0 (r * cs q) (r * sn q) *
        bandProjector ⟨m, a, 0, hm⟩ b (r * cs q) (r * sn q) =
      ((-(bandSign b * (r/m) + c) / 4 : ℝ) : ℂ) • pauliY := by
  rw [← angularRung_eq b (r/m) c, angularRung]
  apply congrArg ((1/4 : ℂ) • ·)
  apply Finset.sum_congr rfl
  intro q _
  rw [proj_eq_bandProjector m a r hm ha hr]
  simp [vertex, velocityOperator, mul_div_right_comm]

private def density (m a ε : ℝ) (hm : 0 < m) (hε : 0 < ε) (b : TwoBand) : ℝ :=
  have _hK : 0 < shellScale m a ε hm hε := Real.sqrt_pos.2 (by positivity)
  radius m a ε hm hε b / (shellScale m a ε hm hε / m)

private theorem density_sum (m a ε : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    density m a ε hm hε .upper + density m a ε hm hε .lower = 2 * m := by
  have hk : 0 < shellScale m a ε hm hε := Real.sqrt_pos.2 (by positivity)
  simp only [density, radius, bandSign_upper, bandSign_lower]
  field_simp [hm.ne', hk.ne']
  ring

/-- The physical velocity rung in the leading intraband Fermi-shell approximation.
Each sheet carries its own radial density; the disorder normalization uses both. -/
def isotropicFermiShellRung (m a ε c : ℝ) (hm : 0 < m) (hε : 0 < ε) : PauliMatrix :=
  have _hw : density m a ε hm hε .upper + density m a ε hm hε .lower ≠ 0 :=
    (density_sum m a ε hm hε).trans_ne (mul_ne_zero two_ne_zero hm.ne')
  ((2 / (density m a ε hm hε .upper + density m a ε hm hε .lower) : ℝ) : ℂ) •
    ((density m a ε hm hε .upper : ℂ) •
      angularRung 1 (radius m a ε hm hε .upper / m) c +
    (density m a ε hm hε .lower : ℂ) •
      angularRung (-1) (radius m a ε hm hε .lower / m) c)

private theorem rung_eq (m a ε c : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    isotropicFermiShellRung m a ε c hm hε = (((2*a-c)/2 : ℝ) : ℂ) • pauliY := by
  have hk : 0 < shellScale m a ε hm hε := Real.sqrt_pos.2 (by positivity)
  have hw := density_sum m a ε hm hε
  have _hw : density m a ε hm hε .upper + density m a ε hm hε .lower ≠ 0 :=
    hw.trans_ne (mul_ne_zero two_ne_zero hm.ne')
  have hplus := angularRung_eq .upper (radius m a ε hm hε .upper / m) c
  have hminus := angularRung_eq .lower (radius m a ε hm hε .lower / m) c
  simp only [bandSign_upper, bandSign_lower] at hplus hminus
  rw [isotropicFermiShellRung, hplus, hminus]
  simp only [smul_smul, ← add_smul]
  apply congrArg (· • pauliY)
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply congrArg (fun x : ℝ => (x : ℂ))
  rw [hw]
  simp only [density, radius, bandSign_upper, bandSign_lower]
  field_simp [hm.ne', hk.ne']
  ring

/-- The bare coefficient is a; the correction is computed by the two-sheet on-shell rung
rather than imposed by a Ward condition. The unique fixed-point coefficient vanishes. -/
theorem isotropicFermiShell_vertex_cancellation (m a ε c : ℝ)
    (hm : 0 < m) (hε : 0 < ε) :
    -(c : ℂ) • pauliY = -(a : ℂ) • pauliY + isotropicFermiShellRung m a ε c hm hε ↔ c = 0 := by
  rw [rung_eq m a ε c hm hε, ← add_smul]
  constructor
  · intro h
    have h' := congrArg (fun M : PauliMatrix => (M 1 0).im) h
    norm_num [pauliY, Matrix.smul_apply, smul_eq_mul, Complex.mul_im] at h'
    linarith
  · intro h
    subst c
    simp

/-- With the fixed-point charge vertex, the transverse conventional z-spin receiver
has zero RA trace. The two Green functions are spectral combinations of the same
in-plane spin matrix; their coefficients are arbitrary, so the interband products
need not be discarded in this final trace. The scalar prefactors of the two currents
do not affect the zero. -/
theorem isotropicFermiShell_transverseTrace (m a ε c : ℝ)
    (hm : 0 < m) (hε : 0 < ε)
    (hfixed : -(c : ℂ) • pauliY = -(a : ℂ) • pauliY + isotropicFermiShellRung m a ε c hm hε)
    (px py : ℝ) (r₀ r₁ a₀ a₁ : ℂ) :
    let S := (py : ℂ) • pauliX - (px : ℂ) • pauliY
    let R := r₀ • (1 : PauliMatrix) + r₁ • S
    let A := a₀ • (1 : PauliMatrix) + a₁ • S
    Matrix.trace (pauliZ * R * (((px / m : ℝ) : ℂ) • (1 : PauliMatrix) -
      (c : ℂ) • pauliY) * A) = 0 := by
  have hc := (isotropicFermiShell_vertex_cancellation m a ε c hm hε).mp hfixed
  subst c
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pauliX, pauliY, pauliZ]
  ring

end
end QuantumTheory.Models.RashbaExchange
