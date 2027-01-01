import LeanCondensedMatter.Math.OperatorTheory.MatrixInverse
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.DressedCurrent
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Born.WeakDisorder
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryWeakDisorder
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundary
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryTransverseWeakDisorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Weak-disorder limits after ladder regulator removal

At fixed cutoff beyond the metallic shell, the longitudinal solved vector converges to its
dressed-current factor, while the transverse component divided by disorder strength retains
its first nonvanishing coefficient. Both limits use the same nonzero target ladder determinant.
No conductivity normalization or simultaneous regulator/disorder limit is taken here.
-/

namespace QuantumTheory.Models.MassiveDirac

open scoped NNReal

noncomputable section

open QuantumTheory.Transport
open Filter

/-- The longitudinal ladder factor has no pole in the strict metallic regime. -/
theorem weakDisorderTargetOneMinusRung_ne_zero
    (m probeEnergy : ℝ) (hmetal : |m| < probeEnergy) :
    1 - (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) : ℂ) ≠ 0 := by
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by positivity
  have hden : 0 < probeEnergy ^ 2 + 3 * m ^ 2 := by positivity
  have hreal :
      1 - continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
          m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) ≠ 0 := by
    rw [one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      m probeEnergy (ne_of_gt hsum)]
    exact div_ne_zero (ne_of_gt hden)
      (mul_ne_zero (by norm_num) (ne_of_gt hsum))
  simpa using Complex.ofReal_ne_zero.mpr hreal

private theorem weakDisorderTargetLadderDeterminant_ne_zero
    (m probeEnergy : ℝ) (hmetal : |m| < probeEnergy) :
    (1 - Matrix.planarRotationBlock ((![(continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
            m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) : ℂ), 0] : Fin 2 → ℂ))).det ≠ 0 := by
  simpa [Matrix.det_one_sub_planarRotationBlock, Matrix.cons_val_zero, Matrix.cons_val_one] using
    pow_ne_zero 2 (weakDisorderTargetOneMinusRung_ne_zero m probeEnergy hmetal)

/-- The canonical zero-broadening ladder determinant is nonzero for all sufficiently small positive
disorder strengths. -/
theorem eventually_finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary_ne_zero_disorder_zero
    (v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    ∀ᶠ disorderStrength : ℝ in nhdsWithin 0 (Set.Ioi 0),
      finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
        v m probeEnergy disorderStrength hbar pMax ≠ 0 := by
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  letI : NeZero v := ⟨hvelocity⟩
  have hrung :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
      v m probeEnergy hbar pMax hmetal hcutoff
  have hdet := Matrix.tendsto_det_one_sub_planarRotationBlock hrung
  simpa [finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary] using
    hdet.eventually_ne (weakDisorderTargetLadderDeterminant_ne_zero m probeEnergy hmetal)

/-- At fixed cutoff beyond the metallic shell, the canonical zero-broadening solved ladder vector
converges to the longitudinal dressed-current factor
`2 (ε² + m²) / (ε² + 3 m²)` with vanishing raw transverse component. This is the repository-oriented
weak-disorder realization of the diagonal factor `F` in Ado et al., EPL 111, 37004 (2015), Eq. (11).
-/
theorem tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_disorder_zero
    (v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
          v m probeEnergy disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        ((![(((2 * (probeEnergy ^ 2 + m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)), 0] : Fin 2 → ℂ))) := by
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  letI : NeZero v := ⟨hvelocity⟩
  have hrung :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
      v m probeEnergy hbar pMax hmetal hcutoff
  let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal)
  let targetRung := (![κ, 0] : Fin 2 → ℂ)
  have hdet := weakDisorderTargetLadderDeterminant_ne_zero m probeEnergy hmetal
  have hsolved :
      Tendsto
        (fun disorderStrength : ℝ =>
          finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
            v m probeEnergy disorderStrength hbar pMax)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (inPlaneLadderSolvedVector targetRung)) := by
    exact tendsto_inPlaneLadderSolvedVector hrung hdet
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 :=
    ne_of_gt (by positivity)
  have _hk : 1 - κ ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m probeEnergy hmetal
  have _hreal : 1 - continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mp
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    exact _hk
  have hfactorReal :=
    inv_one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
      m probeEnergy hden
  have hfactor :
      (1 - κ)⁻¹ =
        (((2 * (probeEnergy ^ 2 + m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) := by
    have hcast := congrArg Complex.ofReal hfactorReal
    push_cast at hcast
    simpa [κ] using hcast
  have htarget :
      inPlaneLadderSolvedVector targetRung =
        (![(((2 * (probeEnergy ^ 2 + m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)), 0] : Fin 2 → ℂ) := by
    simpa only [targetRung, inPlaneLadderSolvedVector_zero_transverse κ hdet, hfactor]
  simpa only [htarget] using hsolved

/-- The longitudinal action of the canonical zero-broadening solved ladder has the explicit
weak-disorder coefficient needed by the downstream scaled Středa conductivity limit. -/
theorem tendsto_finiteCutoffContinuumBornDysonLongitudinalLadderActionZeroBroadeningBoundary_disorder_zero
    (v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        ((Matrix.planarRotationBlock (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
            v m probeEnergy disorderStrength hbar pMax)).mulVec (finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
            v m probeEnergy disorderStrength hbar pMax)) 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (((probeEnergy ^ 2 - m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) := by
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  letI : NeZero v := ⟨hvelocity⟩
  have hsolved :=
    tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_disorder_zero
      v m probeEnergy hbar pMax hmetal hcutoff
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 :=
    ne_of_gt (by positivity)
  have htarget :
      (((2 * (probeEnergy ^ 2 + m ^ 2) /
        (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) - 1 =
        (((probeEnergy ^ 2 - m ^ 2) /
          (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ) := by
    exact_mod_cast (show
      2 * (probeEnergy ^ 2 + m ^ 2) / (probeEnergy ^ 2 + 3 * m ^ 2) - 1 =
        (probeEnergy ^ 2 - m ^ 2) / (probeEnergy ^ 2 + 3 * m ^ 2) by
      field_simp [hden]
      ring)
  have hlimit := (tendsto_pi_nhds.mp hsolved 0).sub_const (1 : ℂ)
  simp only [Matrix.cons_val_zero, htarget] at hlimit
  apply Tendsto.congr' ?_ hlimit
  filter_upwards
    [eventually_finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary_ne_zero_disorder_zero
      v m probeEnergy hbar pMax hmetal hcutoff] with disorderStrength hdet
  have hfixed := congrArg (fun coefficients : (Fin 2 → ℂ) => coefficients 0)
    (inPlaneLadderSolvedVector_eq_add
      (finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
        v m probeEnergy disorderStrength hbar pMax) hdet)
  simp only [Pi.add_apply, Matrix.cons_val_zero] at hfixed
  apply sub_eq_iff_eq_add.mpr
  simpa only [finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary,
    add_comm] using hfixed

/-- The transverse component of the zero-broadening dressed-current vector carries the same first
nonvanishing weak-disorder coefficient as the transverse ladder action. In the repository
`Gᴿ Γ Gᴬ` orientation, this is the scaled transverse coefficient entering the dressed-current
structure compared with Ado et al., EPL 111, 37004 (2015), Eq. (11). The retarded/advanced-order
sign and disorder-normalization conversion to Ado's `F² B` convention remain downstream. -/
theorem tendsto_finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary_y_div_disorder_zero
    (v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
            v m probeEnergy disorderStrength hbar pMax 1 /
          (disorderStrength : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (((4 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (v ^ 2 * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ))) := by
  have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
  letI : NeZero v := ⟨hvelocity⟩
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  let rung := fun disorderStrength : ℝ =>
    finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
      v m probeEnergy disorderStrength hbar pMax
  let κ : ℝ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal)
  let targetRung : Fin 2 → ℂ := (![(κ : ℂ), 0] : Fin 2 → ℂ)
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have hden : 0 < probeEnergy ^ 2 + 3 * m ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (ne_of_gt hprobe), sq_nonneg m]
  have hrung : Tendsto rung l (nhds targetRung) := by
    simpa [rung, l, targetRung, κ] using
      tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_disorder_zero
        v m probeEnergy hbar pMax hmetal hcutoff
  have hdet0 : (1 - Matrix.planarRotationBlock targetRung).det ≠ 0 := by
    simpa only [targetRung, κ] using
      weakDisorderTargetLadderDeterminant_ne_zero m probeEnergy hmetal
  have hdet := Matrix.tendsto_det_one_sub_planarRotationBlock hrung
  have hslope :=
    tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_y_div_disorder_zero
      v m probeEnergy hbar pMax hmetal hcutoff
  have hscale : ∀ᶠ w : ℝ in nhdsWithin 0 (Set.Ioi 0), (w : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact Complex.ofReal_ne_zero.mpr (show 0 < w from hw).ne'
  have hclosed := tendsto_inPlaneLadderSolvedVector_y_div hscale hslope hdet hdet0
  have _hk : 1 - (κ : ℂ) ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m probeEnergy hmetal
  have _hκ : 1 - κ ≠ 0 := by
    apply Complex.ofReal_ne_zero.mp
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using _hk
  have hdetInv :
      ((1 - Matrix.planarRotationBlock targetRung).det)⁻¹ =
        (((2 * (probeEnergy ^ 2 + m ^ 2) / (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ)) ^ 2 := by
    simpa [targetRung, κ, Matrix.det_one_sub_planarRotationBlock, Matrix.cons_val_zero, Matrix.cons_val_one, ← inv_pow] using
      congrArg (fun x : ℝ => ((x : ℂ) ^ 2))
        (inv_one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
          m probeEnergy (ne_of_gt hden))
  have htarget :
      (((Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m /
          (v ^ 2 * (probeEnergy ^ 2 + m ^ 2)) : ℝ) : ℂ)) /
          (1 - Matrix.planarRotationBlock targetRung).det =
        (((4 * Real.pi * fullAngleMomentumMeasurePrefactor hbar * probeEnergy * m *
          (probeEnergy ^ 2 + m ^ 2) /
          (v ^ 2 * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) := by
    rw [div_eq_mul_inv, hdetInv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    field_simp [hvelocity, ne_of_gt hsum, ne_of_gt hden]
    ring
  simpa only [finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary, rung, htarget]
    using hclosed

/-- Relative to the diagonal-only vertex evaluated at the *same* width and disorder,
the longitudinal feedback is quadratic in disorder and its transverse companion is
linear. The constants come from the integrated rung, not from the target vertex.
The curried filter removes the external width first at fixed positive disorder. -/
theorem tendsto_bornDysonDressedCurrent_diagonalCorrection_ordered
    (v m E ℏ : ℝ) (P : ℝ≥0) [NeZero ℏ]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let S (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonLadderSolvedVector v m E q.2 q.1 ℏ P
    let F (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonRetardedAdvancedLongitudinalCurrentFactor
      v m E q.2 q.1 ℏ P
    let a := 1 - (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal) : ℂ)
    let b : ℂ := ((Real.pi * fullAngleMomentumMeasurePrefactor ℏ * E * m /
      (v ^ 2 * (E ^ 2 + m ^ 2)) : ℝ) : ℂ)
    Tendsto (fun q => (S q 0 - F q) / (q.1 : ℂ) ^ 2) (l.curry l) (nhds (-b ^ 2 / a ^ 3)) ∧
      Tendsto (fun q => S q 1 / (q.1 : ℂ)) (l.curry l) (nhds (b / a ^ 2)) := by
  have hv := velocity_ne_zero_of_cutoff hmetal hcut
  letI : NeZero v := ⟨hv⟩
  intro l S F a b
  let R (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonCurrentRungVector v m E q.2 q.1 ℏ P
  let A (q : ℝ × ℝ) := 1 - R q 0
  let D (q : ℝ × ℝ) := (1 - Matrix.planarRotationBlock (R q)).det
  have ha : a ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  have hA : Tendsto A (l.curry l) (nhds a) := tendsto_const_nhds.sub
    (finiteCutoffBornDyson_ordered_fourierData v m E ℏ P hmetal hcut).1
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) l :=
    Filter.tendsto_fst.mono_left Filter.curry_le_prod
  have hwpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 := hw self_mem_nhdsWithin
  have hw0 : Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ)) (l.curry l) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hw.mono_right inf_le_left)
  have hB : Tendsto (fun q => R q 1 / (q.1 : ℂ)) (l.curry l) (nhds b) := by
    have hren : Tendsto (fun W => finiteCutoffContinuumBornBoundaryRealRenormalization
        v m E W ℏ P) l (nhds 0) := by
      have h : ContinuousAt (fun W => finiteCutoffContinuumBornBoundaryRealRenormalization
          v m E W ℏ P) 0 := by unfold finiteCutoffContinuumBornBoundaryRealRenormalization; fun_prop
      simpa [finiteCutoffContinuumBornBoundaryRealRenormalization] using h.tendsto.mono_left
        (show l ≤ nhds 0 from inf_le_left)
    have hb :=
      tendsto_finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary_y_div_disorder_zero
        v m E ℏ P hmetal hcut
    rw [tendsto_nhds]
    intro s hs hs0
    change ∀ᶠ q : ℝ × ℝ in l.curry l, R q 1 / (q.1 : ℂ) ∈ s
    rw [eventually_curry_iff]
    have hpos : ∀ᶠ W in l, 0 < W := self_mem_nhdsWithin
    refine (hb.eventually (hs.mem_nhds hs0)).mp ?_
    refine (hpos.and (hren.eventually (Iio_mem_nhds zero_lt_one))).mono ?_
    intro W hdata
    have hW := hdata.1
    have hrenW := hdata.2
    intro hbW
    let regime : FixedCutoffMetallicBornRegime := ⟨v, m, E, W, ℏ, P, (NeZero.ne ℏ), hW, hmetal, hcut⟩
    have h := tendsto_pi_nhds.mp
      (tendsto_finiteCutoffContinuumBornDysonCurrentRungVector_broadening_zero_of_boundary_realRenormalization_lt_one
        regime hrenW) 1
    exact (h.div_const (W : ℂ)) (hs.mem_nhds hbW)
  have hy0 : Tendsto (fun q => R q 1) (l.curry l) (nhds 0) := by
    have h := hB.mul hw0
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hwpos] with q hq
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hq.ne')
  have hD : Tendsto D (l.curry l) (nhds (a ^ 2)) := by
    simpa only [D, Matrix.det_one_sub_planarRotationBlock, A, zero_pow (by decide : 2 ≠ 0), add_zero]
      using (hA.pow 2).add (hy0.pow 2)
  have hd := pow_ne_zero 2 ha
  refine ⟨?_, ?_⟩
  · have h := ((hB.pow 2).neg).div (hA.mul hD) (mul_ne_zero ha hd)
    rw [show a * a ^ 2 = a ^ 3 by ring] at h
    have _hAD : ∀ᶠ q in l.curry l, A q * D q ≠ 0 :=
      ((hA.eventually_ne ha).and (hD.eventually_ne hd)).mono fun _ hq => mul_ne_zero hq.1 hq.2
    apply h.congr'
    change ∀ᶠ q in l.curry l, -(R q 1 / (q.1 : ℂ)) ^ 2 / (A q * D q) =
      (S q 0 - F q) / (q.1 : ℂ) ^ 2
    refine ((hwpos.and (hA.eventually_ne ha)).and (hD.eventually_ne hd)).mono ?_
    intro q hdata
    have hq := hdata.1.1
    have hAq := hdata.1.2
    have hDq := hdata.2
    rw [show S q 0 = A q / D q from inPlaneLadderSolvedVector_apply_x (R q) hDq]
    rw [show F q = (A q)⁻¹ from ite_eq_left hAq]
    field_simp [hAq, hDq, Complex.ofReal_ne_zero.mpr hq.ne']
    simp only [D, Matrix.det_one_sub_planarRotationBlock, A]
    ring
  · exact tendsto_inPlaneLadderSolvedVector_y_div
      (hwpos.mono fun _ h => Complex.ofReal_ne_zero.mpr h.ne') hB hD hd

private theorem tendsto_scaled_current_error {ι : Type*} {l : Filter ι}
    (s : Fin 2) (e v : ℝ) (S : ι → (Fin 2 → ℂ)) (F w : ι → ℂ) (k : ℂ)
    (hw : ∀ᶠ q in l, w q ≠ 0)
    (hx : Tendsto (fun q => (S q 0 - F q) / w q) l (nhds 0))
    (hy : Tendsto (fun q => S q 1 / w q) l (nhds k)) :
    Tendsto (fun q => (w q)⁻¹ •
      (inPlaneCurrentOperator e v ((Matrix.planarRotationBlock (S q)).transpose s) -
        F q • currentOperator s e v)) l
      (nhds (inPlaneCurrentOperator e v
        ((Matrix.planarRotationBlock ((![0, k] : Fin 2 → ℂ))).transpose s))) := by
  let J := fun i => currentOperator i e v
  fin_cases s
  · have h := (hx.smul (tendsto_const_nhds (x := J 0))).add
      (hy.smul (tendsto_const_nhds (x := J 1)))
    change Tendsto (fun q => (w q)⁻¹ • ((S q 0 • J 0 + S q 1 • J 1) - F q • J 0))
      _ (nhds ((0 : ℂ) • J 0 + k • J 1))
    apply h.congr'
    filter_upwards [hw] with q hq
    rw [add_sub_right_comm, ← sub_smul, smul_add, smul_smul, smul_smul]
    simp only [div_eq_inv_mul]
  · have h := (hy.neg.smul (tendsto_const_nhds (x := J 0))).add
      (hx.smul (tendsto_const_nhds (x := J 1)))
    change Tendsto (fun q => (w q)⁻¹ • ((-(S q 1) • J 0 + S q 0 • J 1) - F q • J 1))
      _ (nhds ((-k) • J 0 + (0 : ℂ) • J 1))
    apply h.congr'
    filter_upwards [hw] with q hq
    rw [add_sub_assoc, ← sub_smul, smul_add, smul_smul, smul_smul]
    simp only [div_eq_inv_mul, mul_neg]

/-- In either physical source direction, deleting the transverse ladder channel makes
an operator-norm error of order `W`. After division by `W` only the perpendicular
current survives (with opposite signs for the two source columns). This concerns the
source vertex before insertion between Green functions, not the full Hall integral. -/
theorem tendsto_bornDysonDressedSource_sub_longitudinal_div_disorder
    (s : Fin 2) (e v m E ℏ : ℝ) (P : ℝ≥0) [NeZero ℏ]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    have _hv : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let Γ (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
      s e v m E q.2 q.1 ℏ P
    let F (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonRetardedAdvancedLongitudinalCurrentFactor
      v m E q.2 q.1 ℏ P
    let a := 1 - (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m E (sq_add_sq_ne_zero_of_metallic hmetal) : ℂ)
    let b : ℂ := ((Real.pi * fullAngleMomentumMeasurePrefactor ℏ * E * m /
      (v ^ 2 * (E ^ 2 + m ^ 2)) : ℝ) : ℂ)
    Tendsto (fun q => (q.1 : ℂ)⁻¹ • (Γ q - F q • currentOperator s e v)) (l.curry l)
      (nhds (inPlaneCurrentOperator e v
        ((Matrix.planarRotationBlock ((![0, (b / a ^ 2)] : Fin 2 → ℂ))).transpose s))) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  intro l Γ F a b
  let S (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonLadderSolvedVector v m E q.2 q.1 ℏ P
  obtain ⟨hx, hy⟩ := tendsto_bornDysonDressedCurrent_diagonalCorrection_ordered v m E ℏ P hmetal hcut
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) l :=
    Filter.tendsto_fst.mono_left Filter.curry_le_prod
  have hw0 : Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ)) (l.curry l) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hw.mono_right inf_le_left)
  have hx' : Tendsto (fun q => (S q 0 - F q) / (q.1 : ℂ)) (l.curry l) (nhds 0) := by
    have h := hx.mul hw0
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [show ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 from hw self_mem_nhdsWithin] with q hq
    change (S q 0 - F q) / (q.1 : ℂ)^2 * (q.1 : ℂ) = _
    field_simp [Complex.ofReal_ne_zero.mpr hq.ne']
  have hwpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 := hw self_mem_nhdsWithin
  have _ha : a ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  exact tendsto_scaled_current_error s e v S F (fun q => (q.1 : ℂ)) (b / a ^ 2)
    (hwpos.mono fun _ h => Complex.ofReal_ne_zero.mpr h.ne') hx' hy

end

end QuantumTheory.Models.MassiveDirac
