import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Operator
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.QuantumTheory.Scattering.TMatrix
import LeanCondensedMatter.Transport.Disorder.TMatrix
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Self-consistent T-matrix equation at a finite momentum cutoff

Onoda, Sugimoto and Nagaosa, arXiv:0712.0210, (17), (25)–(26), (A4), (B1).
For their fixed-p_z model, use `HamiltonianParameters` with effective mass
m > 0, Rashba velocity −v and exchange splitting −Δ₀. The Dyson shift
retains the scalar dispersion p²/(2m).
The spectral energy z includes the chemical potential, with positive imaginary
part for retarded and negative for advanced data. The physical disk uses a positive
cutoff and ℏ > 0. The algebra also applies to oriented radial intervals.

The axial ansatz is a restriction on the trial self-energy, not a uniqueness
claim. No existence, iteration convergence or zero-width limit is assumed.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.Transport InternalSpace AngularHarmonics

noncomputable section

private theorem continuous_polar_dyson_entry {X : Type*} [TopologicalSpace X]
    (H : HamiltonianParameters) (z : ℂ) (S : PauliMatrix)
    (p θ : X → ℝ) (hp : Continuous p) (hθ : Continuous θ)
    (hreg : ∀ x, IsUnit (z • (1 : PauliMatrix) -
      hamiltonian H (p x * Real.cos (θ x)) (p x * Real.sin (θ x)) - S)) (i j : Fin 2) :
    Continuous (fun x => (z • (1 : PauliMatrix) -
      hamiltonian H (p x * Real.cos (θ x)) (p x * Real.sin (θ x)) - S)⁻¹ i j) := by
  let A (x : X) := z • (1 : PauliMatrix) -
    hamiltonian H (p x * Real.cos (θ x)) (p x * Real.sin (θ x)) - S
  have hA : Continuous A := by
    unfold A hamiltonian
    simp only [kineticEnergy, pauliCombination_eq_components, rashbaPauliCoefficients]
    fun_prop
  have hc : Continuous (fun x => (A x)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hu : IsUnit (A x).det := (Matrix.isUnit_iff_isUnit_det _).mp (hreg x)
    exact (continuousAt_matrix_inv (A x) (NormedRing.inverse_continuousAt hu.unit)).comp hA.continuousAt
  exact (continuous_apply j).comp ((continuous_apply i).comp hc)

private theorem angular_integrable (H : HamiltonianParameters) (z : ℂ) (S : PauliMatrix) (p : ℝ)
    (hreg : ∀ θ : ℝ, IsUnit (z • (1 : PauliMatrix) -
      hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - S)) (i j : Fin 2) :
    IntervalIntegrable (fun θ : ℝ => (z • (1 : PauliMatrix) -
      hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - S)⁻¹ i j)
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (continuous_polar_dyson_entry H z S (fun _ => p) id continuous_const continuous_id
    hreg i j).intervalIntegrable _ _

-- The angular inverse is assumed regular only for physical momenta. Project
-- the radius to that closed interval when extending the integrand to ℝ.
private def cutoffRadius (P p : ℝ) : ℝ :=
  Set.projIcc (min 0 P) (max 0 P) min_le_max p

private theorem cutoffRadius_mem (P p : ℝ) : cutoffRadius P p ∈ Set.uIcc 0 P :=
  (Set.projIcc (min 0 P) (max 0 P) min_le_max p).property

private theorem cutoffRadius_eq {P p : ℝ} (hp : p ∈ Set.uIcc 0 P) : cutoffRadius P p = p :=
  congrArg Subtype.val (Set.projIcc_of_mem min_le_max hp)

private def radialDysonEntry (H : HamiltonianParameters) (z : ℂ) (S : PauliMatrix) (P : ℝ)
    (hreg : ∀ p ∈ Set.uIcc 0 P, ∀ θ : ℝ,
      IsUnit (z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - S))
    (i j : Fin 2) (p : ℝ) : ℂ :=
  have _ha := angular_integrable H z S _ (hreg _ (cutoffRadius_mem P p)) i j
  (p : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (z • (1 : PauliMatrix) - hamiltonian H (cutoffRadius P p * Real.cos θ)
      (cutoffRadius P p * Real.sin θ) - S)⁻¹ i j

private theorem radial_integrable (H : HamiltonianParameters) (z : ℂ) (S : PauliMatrix) (P : ℝ)
    (hreg : ∀ p ∈ Set.uIcc 0 P, ∀ θ : ℝ,
      IsUnit (z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - S))
    (i j : Fin 2) :
    IntervalIntegrable (radialDysonEntry H z S P hreg i j) MeasureTheory.volume 0 P := by
  have hc : Continuous (cutoffRadius P) := continuous_subtype_val.comp continuous_projIcc
  have _ha (p : ℝ) := angular_integrable H z S _ (hreg _ (cutoffRadius_mem P p)) i j
  have _hr (p : ℝ) := hreg _ (cutoffRadius_mem P p)
  apply Continuous.intervalIntegrable
  exact Complex.continuous_ofReal.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ) θ => (z • (1 : PauliMatrix) - hamiltonian H
        (cutoffRadius P p * Real.cos θ) (cutoffRadius P p * Real.sin θ) - S)⁻¹ i j)
      (continuous_polar_dyson_entry H z S (fun q : ℝ × ℝ => cutoffRadius P q.1)
        Prod.snd (hc.comp continuous_fst) continuous_snd
        (fun q => hreg _ (cutoffRadius_mem P q.1) q.2) i j) _ _)

/-- Zero-field Dyson loop with a supplied momentum-independent self-energy.
The angular integral and radial Jacobian implement (A4); the inverse is physical
where the Dyson shift is nonsingular. -/
def localGreenMatrix (H : HamiltonianParameters) (z : ℂ) (selfEnergy : PauliMatrix)
    (hbar cutoff : ℝ) [NeZero hbar]
    (hreg : ∀ p ∈ Set.uIcc 0 cutoff, ∀ θ : ℝ, IsUnit (z • (1 : PauliMatrix) -
      hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - selfEnergy)) : PauliMatrix := fun i j =>
  have _hr := radial_integrable H z selfEnergy cutoff hreg i j
  (momentumMeasurePrefactor hbar : ℂ) *
    ∫ p in (0 : ℝ)..cutoff, radialDysonEntry H z selfEnergy cutoff hreg i j p

/-- The adjoint of the dressed propagator at fixed physical momentum.
No axial ansatz is needed for this identity. -/
theorem star_dysonGreenMatrix (H : HamiltonianParameters) (z : ℂ) (S : PauliMatrix)
    (px py : ℝ) (h : IsUnit (z • (1 : PauliMatrix) - hamiltonian H px py - S)) :
    star ((z • (1 : PauliMatrix) - hamiltonian H px py - S)⁻¹) =
      (star z • (1 : PauliMatrix) - hamiltonian H px py - star S)⁻¹ := by
  have _hadj : IsUnit (z • (1 : PauliMatrix) - hamiltonian H px py - S).conjTranspose := h.star
  have hshift : star (z • (1 : PauliMatrix) - hamiltonian H px py - S) =
      star z • (1 : PauliMatrix) - hamiltonian H px py - star S := by
    rw [star_sub, star_sub, star_smul, star_one, (hamiltonian_isHermitian H px py).isSelfAdjoint.star_eq]
  have _hu : IsUnit (star z • (1 : PauliMatrix) - hamiltonian H px py - star S) := hshift ▸ h.star
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
    ← Matrix.star_eq_conjTranspose, hshift]

private theorem star_regular (H : HamiltonianParameters) (z : ℂ) (S : PauliMatrix) (P : ℝ)
    (hreg : ∀ p ∈ Set.uIcc 0 P, ∀ θ : ℝ,
      IsUnit (z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - S)) :
    ∀ p ∈ Set.uIcc 0 P, ∀ θ : ℝ,
      IsUnit (star z • (1 : PauliMatrix) -
        hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - star S) := by
  intro p hp θ
  simpa only [star_sub, star_smul, star_one,
    (hamiltonian_isHermitian H (p * Real.cos θ) (p * Real.sin θ)).isSelfAdjoint.star_eq]
    using (hreg p hp θ).star

/-- Taking the adjoint preserves the cutoff and the real momentum measure. -/
theorem star_localGreenMatrix (H : HamiltonianParameters) (z : ℂ) (S : PauliMatrix)
    (hbar cutoff : ℝ) [NeZero hbar]
    (hreg : ∀ p ∈ Set.uIcc 0 cutoff, ∀ θ : ℝ,
      IsUnit (z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - S)) :
    star (localGreenMatrix H z S hbar cutoff hreg) =
      localGreenMatrix H (star z) (star S) hbar cutoff (star_regular H z S cutoff hreg) := by
  funext i j
  have hs := star_regular H z S cutoff hreg
  have _hr := radial_integrable H z S cutoff hreg j i
  have ht := radial_integrable H (star z) (star S) cutoff hs i j
  have hentry (p : ℝ) : (starRingEnd ℂ) (radialDysonEntry H z S cutoff hreg j i p) =
      radialDysonEntry H (star z) (star S) cutoff hs i j p := by
    have hp := cutoffRadius_mem cutoff p
    have _ha := angular_integrable H z S _ (hreg _ hp) j i
    have hb := angular_integrable H (star z) (star S) _ (hs _ hp) i j
    have hθ (θ : ℝ) : (starRingEnd ℂ) ((z • (1 : PauliMatrix) - hamiltonian H
        (cutoffRadius cutoff p * Real.cos θ) (cutoffRadius cutoff p * Real.sin θ) - S)⁻¹ j i) =
        (star z • (1 : PauliMatrix) - hamiltonian H (cutoffRadius cutoff p * Real.cos θ)
          (cutoffRadius cutoff p * Real.sin θ) - star S)⁻¹ i j := by
      rw [← Complex.star_def, ← Matrix.star_apply, star_dysonGreenMatrix H z S _ _ (hreg _ hp θ)]
    have _hc : IntervalIntegrable (fun θ => (starRingEnd ℂ) ((z • (1 : PauliMatrix) -
        hamiltonian H (cutoffRadius cutoff p * Real.cos θ)
          (cutoffRadius cutoff p * Real.sin θ) - S)⁻¹ j i))
        MeasureTheory.volume 0 (2 * Real.pi) := hb.congr (fun θ _ => (hθ θ).symm)
    simp only [radialDysonEntry, map_mul, Complex.conj_ofReal, ← intervalIntegral.intervalIntegral_conj, hθ]
  have _hstar : IntervalIntegrable (fun p => (starRingEnd ℂ) (radialDysonEntry H z S cutoff hreg j i p))
      MeasureTheory.volume 0 cutoff := ht.congr (fun p _ => (hentry p).symm)
  rw [Matrix.star_apply]
  unfold localGreenMatrix
  dsimp only
  conv_lhs => rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← intervalIntegral.intervalIntegral_conj]
  exact congrArg ((momentumMeasurePrefactor hbar : ℂ) * ·)
    (intervalIntegral.integral_congr (fun p _ => hentry p))

private theorem polar_dyson (H : HamiltonianParameters) (z s₀ sz : ℂ) (p θ : ℝ) :
    let a := z - ((p ^ 2 / (2 * H.effectiveMass) : ℝ) : ℂ) - s₀
    let b := (H.exchangeSplitting : ℂ) + sz
    let c := ((H.rashbaVelocity * p : ℝ) : ℂ)
    let d := a ^ 2 - c ^ 2 - b ^ 2
    let x := c * (Real.sin θ : ℂ)
    let y := -c * (Real.cos θ : ℂ)
    let M := z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) -
      (s₀ • (1 : PauliMatrix) + sz • pauliZ)
    M.det = d ∧ (d ≠ 0 →
      M⁻¹ = d⁻¹ • (a • (1 : PauliMatrix) + (x • pauliX + y • pauliY + b • pauliZ))) := by
  intro a b c d x y M
  have htrig : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hden : a ^ 2 - x ^ 2 - y ^ 2 - b ^ 2 = d := by
    simp only [d, x, y, neg_mul, neg_sq, mul_pow, sub_sub, ← mul_add, htrig, mul_one]
  have hk : kineticEnergy H (p * Real.cos θ) (p * Real.sin θ) =
      p ^ 2 / (2 * H.effectiveMass) := by
    rw [kineticEnergy, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hshift : M = a • (1 : PauliMatrix) - (x • pauliX + y • pauliY + b • pauliZ) := by
    unfold M
    rw [hamiltonian, hk, pauliCombination_eq_components]
    simp only [rashbaPauliCoefficients, a, b, x, y, c, Complex.ofReal_neg, Complex.ofReal_mul]
    module
  rw [hshift, pauliShiftMatrix_det, hden]
  refine ⟨rfl, fun hd => ?_⟩
  have hd' : a ^ 2 - x ^ 2 - y ^ 2 - b ^ 2 ≠ 0 := hden.trans_ne hd
  have hinv := pauliShiftMatrix_mul_closedInverse a x y b hd'
  rw [hden] at hinv
  exact Matrix.inv_eq_right_inv hinv

private theorem angular_dyson (H : HamiltonianParameters)
    (z s₀ sz : ℂ) (p : ℝ) (i j : Fin 2) :
    let a := z - ((p ^ 2 / (2 * H.effectiveMass) : ℝ) : ℂ) - s₀
    let b := (H.exchangeSplitting : ℂ) + sz
    let c := ((H.rashbaVelocity * p : ℝ) : ℂ)
    let d := a ^ 2 - c ^ 2 - b ^ 2
    ∀ hd : d ≠ 0,
    have _hreg (θ : ℝ) : IsUnit (z • (1 : PauliMatrix) -
        hamiltonian H (p * Real.cos θ) (p * Real.sin θ) -
        (s₀ • (1 : PauliMatrix) + sz • pauliZ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
        ((polar_dyson H z s₀ sz p θ).1.trans_ne hd))
    have _hi := angular_integrable H z _ p _hreg i j
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (z • (1 : PauliMatrix) -
          hamiltonian H (p * Real.cos θ) (p * Real.sin θ) -
          (s₀ • (1 : PauliMatrix) + sz • pauliZ))⁻¹ i j) =
        ((2 * Real.pi : ℝ) : ℂ) *
          (d⁻¹ * a * (1 : PauliMatrix) i j + d⁻¹ * b * pauliZ i j) := by
  intro a b c d hd hreg hi
  let harmonics : (ℤ →₀ ℂ) :=
    Finsupp.ofQuadratic (d⁻¹ * a * (1 : PauliMatrix) i j + d⁻¹ * b * pauliZ i j)
      ![-(d⁻¹ * c * pauliY i j), 0] ![d⁻¹ * c * pauliX i j, 0]
  have _hh : IntervalIntegrable (fun θ => harmonics.fourierSum AngularHarmonics.quadraticModes θ)
      MeasureTheory.volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    simp_rw [Finsupp.fourierSum_quadratic]
    fun_prop
  refine Eq.trans ?_ (show (∫ θ in (0 : ℝ)..(2 * Real.pi), harmonics.fourierSum AngularHarmonics.quadraticModes θ) = _
    from by simpa only [Complex.real_smul, harmonics, Finsupp.ofQuadratic_zero] using harmonics.integral_fourierSum AngularHarmonics.zero_mem_quadraticModes)
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have hinv : (z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) -
      (s₀ • (1 : PauliMatrix) + sz • pauliZ))⁻¹ =
      d⁻¹ • (a • (1 : PauliMatrix) + ((c * (Real.sin θ : ℂ)) • pauliX +
        (-c * (Real.cos θ : ℂ)) • pauliY + b • pauliZ)) :=
    (polar_dyson H z s₀ sz p θ).2 hd
  rw [hinv]
  dsimp only [harmonics]
  generalize d⁻¹ = u
  simp [Finsupp.fourierSum_quadratic]
  ring

/-- Axial zero-field equations of Onoda, Sugimoto and Nagaosa, (B1a,b).
The radial Dyson denominator and the impurity determinant must both be nonzero.
The full scalar equation retains the mean potential n u I. -/
def IsAxialTMatrixSolution (H : HamiltonianParameters)
    (n u hbar cutoff : ℝ) [NeZero hbar] (z s₀ sz : ℂ) : Prop :=
  let a (p : ℝ) := z - ((p ^ 2 / (2 * H.effectiveMass) : ℝ) : ℂ) - s₀
  let b := (H.exchangeSplitting : ℂ) + sz
  let d (p : ℝ) := a p ^ 2 - ((H.rashbaVelocity * p : ℝ) : ℂ) ^ 2 - b ^ 2
  ∃ hd : ∀ p ∈ Set.uIcc 0 cutoff, d p ≠ 0,
  have ha : Continuous a := by unfold a; fun_prop
  have hw : ContinuousOn (fun p : ℝ => (p : ℂ) * (d p)⁻¹) (Set.uIcc 0 cutoff) := by
    have hdc : Continuous d := by unfold d; fun_prop
    exact Complex.continuous_ofReal.continuousOn.mul (hdc.continuousOn.inv₀ hd)
  have _h₀ : IntervalIntegrable (fun p : ℝ => (p : ℂ) * (d p)⁻¹ * a p)
      MeasureTheory.volume 0 cutoff := (hw.mul ha.continuousOn).intervalIntegrable
  have _hz : IntervalIntegrable (fun p : ℝ => (p : ℂ) * (d p)⁻¹ * b)
      MeasureTheory.volume 0 cutoff := hw.intervalIntegrable.mul_const b
  let g₀ := (fullAngleMomentumMeasurePrefactor hbar : ℂ) *
    ∫ p in (0 : ℝ)..cutoff, (p : ℂ) * (d p)⁻¹ * a p
  let gz := (fullAngleMomentumMeasurePrefactor hbar : ℂ) *
    ∫ p in (0 : ℝ)..cutoff, (p : ℂ) * (d p)⁻¹ * b
  let D := (1 - (u : ℂ) * g₀) ^ 2 - ((u : ℂ) * gz) ^ 2
  ∃ _hD : D ≠ 0,
    s₀ = n * (u : ℂ) * (1 - u * g₀) / D ∧ sz = n * (u : ℂ) * (u * gz) / D

private theorem exists_regular_iff {A B : Prop} {F : A → Prop} {G : B → Prop} (e : A ↔ B)
    (h : ∀ a b, F a ↔ G b) : (∃ a, F a) ↔ ∃ b, G b :=
  ⟨fun ⟨a, ha⟩ => ⟨e.mp a, (h a _).mp ha⟩, fun ⟨b, hb⟩ => ⟨e.mpr b, (h _ b).mpr hb⟩⟩

/-- The axial equations are equivalent to a pointwise invertible Dyson shift
throughout the disk and a self-consistent T-matrix with invertible impurity shift.
Both use the same self-energy, with b = −Δ₀ + sz on the Onoda slice. -/
theorem selfConsistentTMatrix_iff (H : HamiltonianParameters)
    (n u hbar cutoff : ℝ) [NeZero hbar] (z s₀ sz : ℂ) :
    let S := s₀ • (1 : PauliMatrix) + sz • pauliZ
    (∃ hreg : ∀ p ∈ Set.uIcc 0 cutoff, ∀ θ : ℝ,
        IsUnit (z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - S),
      let G := localGreenMatrix H z S hbar cutoff hreg
      ∃ h : IsUnit (1 - (u : ℂ) • G), S = scalarImpuritySelfEnergy n u G h) ↔
    IsAxialTMatrixSolution H n u hbar cutoff z s₀ sz := by
  intro S
  unfold IsAxialTMatrixSolution
  extract_lets -underBinder a b d
  have hdet (p θ : ℝ) :
      (z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - S).det = d p :=
    (polar_dyson H z s₀ sz p θ).1
  have hreg : (∀ p ∈ Set.uIcc 0 cutoff, ∀ θ : ℝ,
      IsUnit (z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - S)) ↔
      ∀ p ∈ Set.uIcc 0 cutoff, d p ≠ 0 := by
    simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet, forall_const]
  refine exists_regular_iff hreg ?_
  intro hM hd
  extract_lets G ha hw h₀ hz g₀ gz D
  have hG : G = g₀ • (1 : PauliMatrix) + gz • pauliZ := by
    funext i j
    have _ha := fun p hp => angular_integrable H z S p (hM p hp) i j
    have _hr := radial_integrable H z S cutoff hM i j
    have h1 : IntervalIntegrable (fun p : ℝ => (p : ℂ) * (d p)⁻¹ * a p * (1 : PauliMatrix) i j)
        MeasureTheory.volume 0 cutoff := h₀.mul_const _
    have h2 : IntervalIntegrable (fun p : ℝ => (p : ℂ) * (d p)⁻¹ * b * pauliZ i j)
        MeasureTheory.volume 0 cutoff := hz.mul_const _
    have hsum := h1.add h2
    have _hs := hsum.const_mul ((2 * Real.pi : ℝ) : ℂ)
    calc
      _ = (momentumMeasurePrefactor hbar : ℂ) * (((2 * Real.pi : ℝ) : ℂ) *
          ∫ p in (0 : ℝ)..cutoff, ((p : ℂ) * (d p)⁻¹ * a p * (1 : PauliMatrix) i j +
            (p : ℂ) * (d p)⁻¹ * b * pauliZ i j)) := by
        unfold G localGreenMatrix
        rw [← intervalIntegral.integral_const_mul (((2 * Real.pi : ℝ) : ℂ))]
        apply congrArg ((momentumMeasurePrefactor hbar : ℂ) * ·)
        apply intervalIntegral.integral_congr
        intro p hp
        have _hreg := hM _ (cutoffRadius_mem cutoff p)
        have _hproj := angular_integrable H z S _ _hreg i j
        dsimp only [radialDysonEntry, S]
        rw [cutoffRadius_eq hp, angular_dyson H z s₀ sz p i j (hd p hp)]
        generalize (d p)⁻¹ = t
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add
          h1 h2,
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g₀, gz,
          fullAngleMomentumMeasurePrefactor, Complex.ofReal_mul]
        ring
  let α : ℂ := 1 - (u : ℂ) * g₀
  let β : ℂ := (u : ℂ) * gz
  have hshift : 1 - (u : ℂ) • G = α • (1 : PauliMatrix) - β • pauliZ := by
    rw [hG]
    unfold α β
    module
  have hunit : IsUnit (1 - (u : ℂ) • G) ↔ D ≠ 0 := by
    have hdet : (α • (1 : PauliMatrix) - β • pauliZ).det = D := by
      simpa [D, α, β] using pauliShiftMatrix_det α 0 0 β
    rw [hshift, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]
  have hchannels (h : IsUnit (1 - (u : ℂ) • G)) (hD : D ≠ 0) :
      scalarImpuritySelfEnergy n u G h =
        (n * (u : ℂ) * α / D) • (1 : PauliMatrix) +
          (n * (u : ℂ) * β / D) • pauliZ := by
    have _hu : IsUnit (α • (1 : PauliMatrix) - β • pauliZ) := hshift ▸ h
    have hdet : α ^ 2 - 0 ^ 2 - 0 ^ 2 - β ^ 2 ≠ 0 := by simpa [D, α, β] using hD
    rw [scalarImpuritySelfEnergy, scalarImpurityTMatrix, ← Ring.inverse_of_isUnit h,
      ← Matrix.nonsing_inv_eq_ringInverse, hshift, Matrix.inv_eq_right_inv (by
        simpa [D, α, β] using pauliShiftMatrix_mul_closedInverse α 0 0 β hdet)]
    simp only [div_eq_mul_inv]
    generalize D⁻¹ = w
    module
  constructor
  · rintro ⟨h, heq⟩
    have hD := hunit.mp h
    rw [hchannels h hD] at heq
    have hcoords : ((s₀, Pi.single .z sz) : ℂ × (PauliAxis → ℂ)) =
        (n * (u : ℂ) * α / D, Pi.single PauliAxis.z (n * (u : ℂ) * β / D)) := by
      apply pauliAffineCoordinates.symm.injective
      change s₀ • (1 : PauliMatrix) + pauliCombination (Pi.single .z sz) =
        _ • (1 : PauliMatrix) + pauliCombination (Pi.single .z _)
      simpa [S, pauliCombination, pauliBasis] using heq
    exact ⟨hunit.mp h, congrArg Prod.fst hcoords, by
      simpa using congrArg (fun p : ℂ × (PauliAxis → ℂ) => p.2 .z) hcoords⟩
  · rintro ⟨hD, hs₀, hsz⟩
    refine ⟨hunit.mpr hD, ?_⟩
    rw [hchannels (hunit.mpr hD) hD]
    change s₀ • (1 : PauliMatrix) + sz • pauliZ = _
    rw [← hs₀, ← hsz]

/-- The adjoint of one supplied axial solution solves the opposite spectral side
with the same parameters. For positive broadening and a retarded input this
constructs the advanced solution in Eqs. (5), (12)–(13) of arXiv:cond-mat/0605580.
No uniqueness of independently chosen solutions is assumed. -/
theorem IsAxialTMatrixSolution.opposite {H : HamiltonianParameters}
    {n u hbar cutoff energy broadening : ℝ} [NeZero hbar] {side : SpectralSide} {s₀ sz : ℂ}
    (sol : IsAxialTMatrixSolution H n u hbar cutoff
      (spectralParameter side energy broadening) s₀ sz) :
    IsAxialTMatrixSolution H n u hbar cutoff
      (spectralParameter side.opposite energy broadening) (star s₀) (star sz) := by
  let z := spectralParameter side energy broadening
  let S := s₀ • (1 : PauliMatrix) + sz • pauliZ
  have hZ : star pauliZ = pauliZ := (pauliBasis_isHermitian .z).isSelfAdjoint.star_eq
  have hS : star S = star s₀ • (1 : PauliMatrix) + star sz • pauliZ := by
    unfold S
    rw [star_add, star_smul, star_smul, star_one, hZ]
  obtain ⟨hreg, h, hself⟩ := (selfConsistentTMatrix_iff H n u hbar cutoff z s₀ sz).mpr sol
  let G := localGreenMatrix H z S hbar cutoff hreg
  rw [← star_spectralParameter]
  refine (selfConsistentTMatrix_iff H n u hbar cutoff (star z) (star s₀) (star sz)).mp ?_
  rw [← hS]
  refine ⟨star_regular H z S cutoff hreg, ?_⟩
  dsimp only
  rw [← star_localGreenMatrix H z S hbar cutoff hreg]
  obtain ⟨hA, hT⟩ := star_scalarImpurityTMatrix u G h
  refine ⟨hA, ?_⟩
  change S = scalarImpuritySelfEnergy n u G h at hself
  have heq := congrArg star hself
  rw [scalarImpuritySelfEnergy, star_smul, Complex.star_def, Complex.conj_ofReal, hT] at heq
  exact heq

end
end QuantumTheory.Models.RashbaExchange
