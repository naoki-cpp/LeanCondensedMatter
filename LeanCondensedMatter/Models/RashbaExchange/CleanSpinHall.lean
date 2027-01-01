import LeanCondensedMatter.Models.RashbaExchange.HelicityGrid
import LeanCondensedMatter.Models.RashbaExchange.IsotropicFermiShell
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Clean two-sheet Rashba spin Hall conductivity

Sinova et al., PRL 92, 126603 (2004), in physical momentum coordinates.
At zero temperature only the annulus between the two Fermi circles contributes:
the common occupation cancels in the Lehmann numerator. We take the pointwise
clean dc limit first, then integrate. No disorder or exchange of limits is used.
-/

namespace QuantumTheory.Models.RashbaExchange.HelicityGrid

open Filter Topology LinearResponse TwoBand

noncomputable section

private theorem polarEnergy (m a r θ : ℝ) [NeZero m] (ha : 0 < a) (hr : 0 < r) :
    spinOrbitEnergy ⟨m, a, 0, NeZero.ne m⟩ (r * Real.cos θ) (r * Real.sin θ) = a * r := by
  unfold spinOrbitEnergy spinOrbitEnergySq
  simp only [mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  rw [← mul_pow, Real.sqrt_sq (by positivity)]

/-- DC contribution per dr dθ before multiplication by the continuum prefactor.
The charge q is signed. The polar Jacobian cancels the inverse radius. -/
def cleanSpinHallDensity (m a q h θ : ℝ) [NeZero m] [NeZero a] : ℝ :=
  -q * h ^ 2 / (4 * m * a) * Real.sin θ ^ 2

private theorem pairedLimit (r h : ℝ) (g c : ℂ) (hg : g ≠ 0) :
    Tendsto (fun t : ℝ => (-r * h : ℂ) / t * (Complex.I * c / (-g + Complex.I * t) +
      Complex.I * c / (g + Complex.I * t))) (𝓝[>] 0)
      (𝓝 (2 * (r : ℂ) * h * c / ((-g + Complex.I * (↑(0 : ℝ) : ℂ)) *
        (g + Complex.I * (↑(0 : ℝ) : ℂ))))) := by
  let F := fun t : ℝ => 2 * (r : ℂ) * h * c /
    ((-g + Complex.I * t) * (g + Complex.I * t))
  have hc : ContinuousAt F 0 := by
    unfold F
    apply ContinuousAt.div
    · exact continuousAt_const
    · fun_prop
    · simp [hg]
  change Tendsto _ _ (𝓝 (F 0))
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  have hd : ContinuousAt (fun t : ℝ => (-g + Complex.I * t) * (g + Complex.I * t)) 0 := by
    fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 0, (-g + Complex.I * t) * (g + Complex.I * t) ≠ 0 :=
    hd.tendsto.eventually (eventually_ne_nhds (by simp [hg]))
  filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with t ht htne
  have ht' : 0 < t := ht
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
  have hm := left_ne_zero_of_mul htne
  have hp := right_ne_zero_of_mul htne
  unfold F
  field_simp
  ring_nf
  simp [Complex.I_sq] <;> ring

/-- On a singly occupied momentum, take z = i t with t > 0. The conversion
from vector potential to electric field multiplies the response by -ℏ/t. -/
theorem tendsto_cleanSpinHallDensity (m a q h r θ : ℝ) [NeZero m] [NeZero a]
    (ha : 0 < a) (hr : 0 < r) :
    let p := fun _ : Unit => (r * Real.cos θ, r * Real.sin θ)
    let f := fun i : Unit × Fin 2 => if i.2 = 0 then (1 : ℝ) else 0
    let T := table m a q h p f (fun _ =>
      (polarEnergy m a r θ ha hr).trans_ne (mul_pos ha hr).ne')
    Tendsto (fun t : ℝ => (-r * h : ℂ) / t *
      finiteLehmannTableComplexEnergyResponse T (Complex.I * t))
      (𝓝[>] 0) (𝓝 (cleanSpinHallDensity m a q h θ : ℂ)) := by
  intro p f T
  let g : ℂ := 2 * ((a * r : ℝ) : ℂ)
  let c : ℂ := ((r * Real.sin θ / m * h * q * a *
    (a * (r * Real.sin θ) / (a * r)) / 2 : ℝ) : ℂ)
  have hg : g ≠ 0 := by unfold g; exact mul_ne_zero (by norm_num) (by exact_mod_cast (mul_pos ha hr).ne')
  let F := fun t : ℝ => 2 * (r : ℂ) * h * c /
    ((-g + Complex.I * t) * (g + Complex.I * t))
  have h0 : F 0 = (cleanSpinHallDensity m a q h θ : ℂ) := by
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have har : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hrr : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [F, g, c, cleanSpinHallDensity, Complex.ofReal_zero, mul_zero, add_zero]
    push_cast
    field_simp <;> ring
  rw [← h0]
  apply (pairedLimit r h g c hg).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hn (d : ℝ) : (d : ℂ) + Complex.I * t ≠ 0 := by
    intro he
    exact ht'.ne' (by simpa using congrArg Complex.im he)
  unfold T
  rw [spectralResponse _ _ _ _ _ _ _ _ (fun _ _ => hn _)]
  simp only [Fintype.sum_unique, p, f, polarEnergy m a r θ ha hr, ite_true,
    one_ne_zero, ↓reduceIte, sub_zero, one_mul]
  <;> rfl

/-- The Fermi annulus integral of the clean dc density is e/(8π) for q = -e. -/
theorem cleanSpinHallConductivity (m a ε e h : ℝ) [NeZero m] [NeZero a] [NeZero h]
    (hm : 0 < m) (ha : 0 < a) (hε : 0 < ε) :
    let K := Real.sqrt (2 * m * ε + (m * a) ^ 2)
    0 < K - m * a ∧
    Transport.momentumMeasurePrefactor h *
      (∫ _r in (K - m * a)..(K + m * a),
        ∫ θ in (0 : ℝ)..(2 * Real.pi), cleanSpinHallDensity m a (-e) h θ) =
      e / (8 * Real.pi) := by
  intro K
  have hinner : 0 < K - m * a := by
    simpa only [K, bandSign_upper, one_mul] using (metallicFermiShell m a ε hm ha hε .upper).1
  refine ⟨hinner, ?_⟩
  have hh := NeZero.ne h
  have hπ := Real.pi_pos
  unfold cleanSpinHallDensity Transport.momentumMeasurePrefactor
  rw [intervalIntegral.integral_const_mul, integral_sin_sq, Real.sin_zero, Real.sin_two_pi,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp <;> ring

end
end QuantumTheory.Models.RashbaExchange.HelicityGrid
