import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.TraceBridge
import LeanCondensedMatter.Transport.Disorder.FiniteSiteTrace

set_option linter.style.header false

/-!
# Exact finite disorder versus the massive-Dirac Born-Dyson RA surface candidate

This comparison uses an *arbitrary* exact finite disorder ensemble on the Dirac Hilbert space
and the pointwise finite-cutoff Born-Dyson propagators and RA ladder vertex. For the massive-Dirac
RA trace and the ladder approximation, compare Ado et al.,
[Eq. (2)](https://arxiv.org/pdf/1504.03658#page=2) and
[Eqs. (9)–(11)](https://arxiv.org/pdf/1504.03658#page=4). Their rung is ordered
advanced–current–retarded and Eq. (11) retains transverse mixing only once; the comparison
below uses the untruncated in-plane solution of the model's retarded–current–advanced rung.

It exposes the difference between the exact ensemble-averaged two-Green RA trace and the
model's RA-dressed/bare-same-side surface trace. There are three independent residuals:
left/right mean-Green mismatch, connected two-Green vertex mismatch, and the bare same-side
RR/AA remainder. No smallness of these residuals is assumed. The finite ensemble is not
identified with the continuum scalar impurity law or a self-consistent Born closure.

This is pointwise in momentum and regulated energy. No conductivity, Fermi-sea, contact,
momentum integration, or weak-disorder/zero-broadening limit is identified.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport ContinuousLinearMap

variable {Ω : Type*} [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := DiracHilbert) (Ω := Ω))

/-- Exact pointwise difference from the model's RA-dressed, bare-same-side Středa surface
candidate. The last term is the explicitly retained same-side remainder, not an additional
vertex correction. The remaining trace isolates independent one-particle and connected
two-particle approximation errors without assuming their smallness. -/
theorem averagedTwoGreenTrace_sub_bornDysonSurface_eq_residuals
    (measured source : Fin 2)
    (e v m px py probeEnergy broadening disorderStrength hbar pMax : ℝ) :
    let measuredCurrent := currentOperator measured e v
    let sourceCurrent := currentOperator source e v
    let retarded := finiteCutoffContinuumBornDysonGreenOperator
      .retarded v m px py probeEnergy broadening disorderStrength hbar pMax
    let advanced := finiteCutoffContinuumBornDysonGreenOperator
      .advanced v m px py probeEnergy broadening disorderStrength hbar pMax
    let dressed := finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
      source e v m probeEnergy broadening disorderStrength hbar pMax
    ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        probeEnergy broadening probeEnergy (-broadening)
        measuredCurrent sourceCurrent -
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceTraceBridge
        measured source e v m px py probeEnergy broadening disorderStrength hbar pMax =
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (measuredCurrent *
          ((ensemble.averagedGreenOfRegulator probeEnergy broadening -
              retarded) * sourceCurrent *
                ensemble.averagedGreenOfRegulator probeEnergy (-broadening) +
            retarded * sourceCurrent *
              (ensemble.averagedGreenOfRegulator probeEnergy (-broadening) - advanced) +
            ensemble.connectedTwoGreenInsertionOfRegulators
              probeEnergy broadening probeEnergy (-broadening) sourceCurrent -
            retarded * (dressed - sourceCurrent) * advanced)) +
      sameSideVertexTraceRemainder measuredCurrent sourceCurrent retarded advanced := by
  intro measuredCurrent sourceCurrent retarded advanced dressed
  change _ - (twoGreenVertexTraceKernel measuredCurrent retarded dressed advanced -
    sameSideVertexTraceRemainder measuredCurrent sourceCurrent retarded advanced) = _
  rw [sub_sub_eq_add_sub, add_sub_right_comm,
    ensemble.averagedTwoGreenVertexTraceKernelOfRegulators_sub_dressed_eq]

/-- In the two-component massive-Dirac Hilbert space, the exact disorder-connected
Hall-current trace (x-measured, y-sourced) is quadratically bounded at opposite nonzero
signed regulators. The factor two is the physical orbital/spinor-space dimension, not a
momentum-volume normalization. The comparator uses *exact mean* propagators, not supplied
Born-Dyson Green operators or dressed vertices. -/
theorem norm_averagedHallCurrentTrace_sub_meanProduct_le_uniformPotential_sq
    (e v energy broadening potentialBound : ℝ)
    (hbroadening : broadening ≠ 0)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energy broadening energy (-broadening)
        (currentOperator 0 e v) (currentOperator 1 e v) -
      twoGreenVertexTraceKernel (currentOperator 0 e v)
        (ensemble.averagedGreenOfRegulator energy broadening)
        (currentOperator 1 e v)
        (ensemble.averagedGreenOfRegulator energy (-broadening))‖ ≤
      (2 * ‖currentOperator 0 e v‖) *
        (((|broadening|⁻¹) ^ 2 * potentialBound) *
          ‖currentOperator 1 e v‖ *
          ((|broadening|⁻¹) ^ 2 * potentialBound)) := by
  have hrank : Module.finrank ℂ DiracHilbert = 2 := by
    simp [DiracHilbert]
  have hboundTrace :=
    ensemble.norm_averagedTwoGreenTrace_sub_meanProduct_le_uniformPotential_sq
      energy broadening energy (-broadening) hbroadening
      (by simpa using hbroadening)
      (currentOperator 0 e v) (currentOperator 1 e v)
      potentialBound hpotential
  simpa only [hrank, Nat.cast_ofNat, abs_neg] using hboundTrace


/-- Explicit pointwise error bound for the exact finite-ensemble massive-Dirac two-Green
trace versus the finite-cutoff Born–Dyson dressed RA, bare-same-side Středa *candidate*.

The terms are respectively the mean retarded propagator mismatch, mean advanced mismatch,
the exact connected insertion minus the supplied ladder dressing, and the RR/AA same-side
contribution. None is silently discarded or assumed small. This is not a full Hall
conductivity estimate. -/
theorem norm_averagedTwoGreenTrace_sub_bornDysonSurface_le_residuals
    (measured source : Fin 2)
    (e v m px py probeEnergy broadening disorderStrength hbar pMax : ℝ)
    (hbroadening : broadening ≠ 0) :
    let measuredCurrent := currentOperator measured e v
    let sourceCurrent := currentOperator source e v
    let retarded := finiteCutoffContinuumBornDysonGreenOperator
      .retarded v m px py probeEnergy broadening disorderStrength hbar pMax
    let advanced := finiteCutoffContinuumBornDysonGreenOperator
      .advanced v m px py probeEnergy broadening disorderStrength hbar pMax
    let dressed := finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
      source e v m probeEnergy broadening disorderStrength hbar pMax
    ‖ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        probeEnergy broadening probeEnergy (-broadening)
        measuredCurrent sourceCurrent -
      finiteCutoffContinuumBornDysonRetardedAdvancedDressedSurfaceTraceBridge
        measured source e v m px py probeEnergy broadening disorderStrength hbar pMax‖ ≤
      (2 * ‖measuredCurrent‖) *
        (‖ensemble.averagedGreenOfRegulator probeEnergy broadening - retarded‖ *
            ‖sourceCurrent‖ * |broadening|⁻¹ +
          ‖retarded‖ * ‖sourceCurrent‖ *
            ‖ensemble.averagedGreenOfRegulator probeEnergy (-broadening) - advanced‖ +
          ‖ensemble.connectedTwoGreenInsertionOfRegulators
                probeEnergy broadening probeEnergy (-broadening) sourceCurrent -
              retarded * (dressed - sourceCurrent) * advanced‖) +
        ‖sameSideVertexTraceRemainder measuredCurrent sourceCurrent retarded advanced‖ := by
  intro measuredCurrent sourceCurrent retarded advanced dressed
  change ‖_ - (twoGreenVertexTraceKernel measuredCurrent retarded dressed advanced -
    sameSideVertexTraceRemainder measuredCurrent sourceCurrent retarded advanced)‖ ≤ _
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  simpa only [DiracHilbert, finrank_euclideanSpace_fin, Nat.cast_ofNat, abs_neg] using
    ensemble.norm_averagedTwoGreenTrace_sub_dressed_le_residuals
      probeEnergy broadening probeEnergy (-broadening) (neg_ne_zero.mpr hbroadening)
      measuredCurrent sourceCurrent retarded dressed advanced

/-- Realize a coefficient column on the two physical currents. Rotating the source also
rotates its transverse component, so the y-source column starts with a minus sign. -/
private def currentColumn (source : Fin 2) (e v : ℝ) :
    InPlaneCoefficientVector →ₗ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert) where
  toFun z := inPlaneCurrentOperator e v ((Matrix.planarRotationBlock z).transpose source)
  map_add' x y := by
    let jx := currentOperator 0 e v
    let jy := currentOperator 1 e v
    fin_cases source
    · change (x 0 + y 0) • jx + (x 1 + y 1) • jy =
        (x 0 • jx + x 1 • jy) + (y 0 • jx + y 1 • jy)
      simp only [add_smul]
      abel
    · change (-(x 1 + y 1)) • jx + (x 0 + y 0) • jy =
        ((-x 1) • jx + x 0 • jy) + ((-y 1) • jx + y 0 • jy)
      simp only [neg_add_rev, add_smul]
      abel
  map_smul' k x := by
    let jx := currentOperator 0 e v
    let jy := currentOperator 1 e v
    fin_cases source
    · change (k * x 0) • jx + (k * x 1) • jy = k • (x 0 • jx + x 1 • jy)
      rw [smul_add, mul_smul, mul_smul]
    · change (-(k * x 1)) • jx + (k * x 0) • jy = k • ((-x 1) • jx + x 0 • jy)
      rw [← mul_neg, smul_add, mul_smul, mul_smul]

private theorem currentColumn_bare (source : Fin 2) (e v : ℝ) :
    currentColumn source e v inPlaneLadderBareXSource = currentOperator source e v := by
  fin_cases source
  · change (1 : ℂ) • currentOperator 0 e v + (0 : ℂ) • currentOperator 1 e v = currentOperator 0 e v
    rw [one_smul, zero_smul, add_zero]
  · change (-(0 : ℂ)) • currentOperator 0 e v + (1 : ℂ) • currentOperator 1 e v = currentOperator 1 e v
    rw [neg_zero, zero_smul, one_smul, zero_add]

/-- Two impurities on each branch of the fixed-regulator trace: the adjacent and nested site
pairings compared to the actual Born–Dyson propagators and the two-component dressed source.
Subtracting the second Dyson remainder on each branch isolates its single insertion. Subtracting
the bare, one-rung, and three-rung remainder from the source isolates its two-rung insertion.

The finite covariance need not be the continuum integral: `sigmaGap` is its single-branch mismatch
and `rungGap` the difference of one rung on physical in-plane currents. Neither is assumed small or
zero. Counting iterations of the *dressed* continuum rung is not a Taylor expansion in disorder
strength. No other placement in the fourth-order trace, or the same-side remainder of the
surface response, is discarded by this comparison. -/
theorem two_two_site_pairings_eq_bornDyson_terms_with_residuals
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : S → DiracHilbert →L[ℂ] DiracHilbert) (u : Ω → S → ℝ) (variance : ℝ)
    (hV : ∀ ω, (ensemble.impurityPotential ω).1 = ∑ a, (u ω a : ℂ) • P a)
    (hpair : ∀ a b, ensemble.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (measured source : Fin 2) (e v m px py energy η strength hbar pMax : ℝ)
    (hbase : ensemble.baseHamiltonian.1 = hamiltonianOperator v m px py)
    (hη : 0 < η) (hstrength : 0 ≤ strength) (hcut : 0 ≤ pMax)
    (hdet : inPlaneLadderDeterminant
      (finiteCutoffContinuumBornDysonCurrentRungVector v m energy η strength hbar pMax) ≠ 0) :
    let g := fun side : SpectralSide => ensemble.freeGreenOfRegulator energy (side.regulator η)
    let G := fun side => finiteCutoffContinuumBornDysonGreenOperator
      side v m px py energy η strength hbar pMax
    let sigmaB := fun side => finiteCutoffContinuumBornSelfEnergy side v m energy η strength hbar pMax
    let sigmaGap := fun side => ensemble.secondMoment (g side) - sigmaB side
    let B := fun side => G side - g side - (g side * sigmaB side)^2 * G side +
      g side * sigmaGap side * g side
    let R := g .retarded
    let A := g .advanced
    let X := currentOperator measured e v
    let Y := currentOperator source e v
    let W := fourBlockTrace P (A * X * R) R (R * Y * A) A
    let L := ensemble.retardedAdvancedLadderCLM R A
    let r := finiteCutoffContinuumBornDysonCurrentRungVector v m energy η strength hbar pMax
    let K := inPlaneLadderCLM r
    let J := fun c => inPlaneCurrentOperator e v ((Matrix.planarRotationBlock c).transpose source)
    let b := inPlaneLadderBareXSource
    let c := inPlaneLadderSolvedVector r
    let Γ := finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
      source e v m energy η strength hbar pMax
    let rungGap := fun z => J (K z) - L (J z)
    ((∑ a, ∑ b, (variance : ℂ)^2 * W a b b a), (∑ a, ∑ b, (variance : ℂ)^2 * W a a b b)) =
      (twoGreenVertexTraceKernel X (B .retarded) Y (B .advanced),
       twoGreenVertexTraceKernel X R
         (Γ - Y - J (K b) - J (K (K (K c))) - L (rungGap b) - rungGap (K b)) A) := by
  intro g G sigmaB sigmaGap B R A X Y W L r K J b c Γ rungGap
  have hB (s : SpectralSide) : B s = g s * ensemble.secondMoment (g s) * g s := by
    let D := algebraMap ℂ (DiracHilbert →L[ℂ] DiracHilbert) (spectralParameter s energy η) -
      hamiltonianOperator v m px py
    have hg : g s * D = 1 := by
      change resolvent ensemble.baseHamiltonian.1 _ * D = 1
      rw [hbase]
      exact resolvent_spectralParameterOfRegulator_mul_spectralShift _
        (hamiltonianOperator_isSelfAdjoint v m px py) energy (s.regulator η) (s.regulator_ne_zero hη.ne')
    have hG : (D - sigmaB s) * G s = 1 :=
      finiteCutoffContinuumBornDysonShiftOperator_mul_greenOperator s v m px py energy η strength
        hbar pMax hη.ne' (finiteCutoffContinuumBornDysonDenominator_ne_zero s v m px py energy η
          strength hbar pMax hη.ne' hstrength hcut)
    have h := congrArg ((g s) * ·) hG
    simp only [sub_mul, mul_sub, ← mul_assoc, hg, one_mul, mul_one] at h
    have hstep : G s = g s + g s * sigmaB s * G s := sub_eq_iff_eq_add.mp h
    have hnext := congrArg ((g s * sigmaB s) * ·) hstep
    have hfirst : G s - g s - (g s * sigmaB s)^2 * G s = g s * sigmaB s * g s := by
      apply sub_eq_iff_eq_add.mpr
      apply sub_eq_iff_eq_add.mpr
      calc
        G s = g s + (g s * sigmaB s) * G s := hstep
        _ = g s + (g s * sigmaB s) * (g s + (g s * sigmaB s) * G s) :=
          congrArg (g s + ·) hnext
        _ = _ := by simp only [mul_add, pow_two, mul_assoc]; abel
    change G s - g s - (g s * sigmaB s)^2 * G s + g s * (ensemble.secondMoment (g s) - sigmaB s) * g s = _
    rw [hfirst, mul_sub, sub_mul]
    abel
  have hadd (x y : InPlaneCoefficientVector) : J (x + y) = J x + J y :=
    (currentColumn source e v).map_add _ _
  have hb : J b = Y := currentColumn_bare source e v
  have hc : c = b + K c := inPlaneLadderSolvedVector_fixedPoint r hdet
  have h₀ := congrArg J hc
  have h₁ := congrArg (fun z => J (K z)) hc
  have h₂ := congrArg (fun z => J (K (K z))) hc
  simp only [map_add, hadd, hb] at h₀ h₁ h₂
  have hsource : Γ - Y - J (K b) - J (K (K (K c))) - L (rungGap b) - rungGap (K b) = L (L Y) := by
    change J c - Y - J (K b) - J (K (K (K c))) - L (J (K b) - L (J b)) -
      (J (K (K b)) - L (J (K b))) = L (L Y)
    rw [h₀, h₁, h₂, hb, map_sub]
    abel
  rw [hB, hB, hsource]
  exact ensemble.two_two_noncrossing_site_pairings_eq_born_and_ladder P u variance hV hpair X R Y A

private theorem norm_resummed_sub_column_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (j : InPlaneCoefficientVector →ₗ[ℂ] V) (r : InPlaneCoefficientVector)
    (hdet : inPlaneLadderDeterminant r ≠ 0) (L : V →L[ℂ] V) (hsmall : ‖L‖ < 1) :
    let c := inPlaneLadderSolvedVector r
    let d : InPlaneCoefficientVector →ₗ[ℂ] V := j.comp (inPlaneLadderCLM r).toLinearMap -
      L.toLinearMap.comp j
    ‖resummedLadderVertex L (isUnit_one_sub_of_norm_lt_one hsmall) (j inPlaneLadderBareXSource) -
      j c‖ ≤ (‖c 0‖ * ‖d (inPlaneCoefficientVector 1 0)‖ +
        ‖c 1‖ * ‖d (inPlaneCoefficientVector 0 1)‖) / (1 - ‖L‖) := by
  intro c d
  let b := inPlaneLadderBareXSource
  let t := inPlaneCoefficientVector 0 1
  let K := inPlaneLadderCLM r
  let Y := j b
  let U := resummedLadderVertex L (isUnit_one_sub_of_norm_lt_one hsmall) Y
  have hdec : c = c 0 • b + c 1 • t := by
    funext i
    fin_cases i <;> simp [b, t, inPlaneLadderBareXSource, inPlaneCoefficientVector]
  have hgap : ‖d c‖ ≤ ‖c 0‖ * ‖d b‖ + ‖c 1‖ * ‖d t‖ := by
    calc
      ‖d c‖ = ‖c 0 • d b + c 1 • d t‖ := congrArg norm
        ((congrArg d hdec).trans (by rw [map_add, map_smul, map_smul]))
      _ ≤ _ := by simpa only [norm_smul] using norm_add_le (c 0 • d b) (c 1 • d t)
  have hc : j c = Y + j (K c) := by
    have h := congrArg j (inPlaneLadderSolvedVector_fixedPoint r hdet)
    exact h.trans (j.map_add _ _)
  have hU : U = Y + L U := (eq_resummedLadderVertex_iff _ _ _ _).mp rfl
  have hdiff : U - j c = L (U - j c) - d c := by
    change U - j c = L (U - j c) - (j (K c) - L (j c))
    rw [map_sub]
    calc
      U - j c = (Y + L U) - (Y + j (K c)) := congrArg₂ (· - ·) hU hc
      _ = _ := by abel
  have hnorm : ‖U - j c‖ ≤ ‖L‖ * ‖U - j c‖ + ‖d c‖ :=
    (congrArg norm hdiff).le.trans ((norm_sub_le _ _).trans
      (add_le_add (L.le_opNorm _) le_rfl))
  change ‖U - j c‖ ≤ (‖c 0‖ * ‖d b‖ + ‖c 1‖ * ‖d t‖) / (1 - ‖L‖)
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).2
  linarith only [hnorm, hgap]

/-- All-rung stability against the two *bare-column* mismatches. The finite rung uses the
ensemble's actual second moment and its free retarded and advanced propagators; the model
rung uses the cutoff transverse Born–Dyson momentum integral. They need not agree, nor
must the finite rung preserve the in-plane span. The two tests include errors *outside*
that span. A unit continuum determinant and strict **finite** contraction suffice.
The factor `(1 - ‖L‖)⁻¹` is not a uniform DC or weak-disorder bound. -/
theorem norm_resummedFreeLadder_sub_bornDysonDressedSource_le_column_gaps
    (source : Fin 2) (e v m energy η strength hbar pMax : ℝ)
    (hdet : inPlaneLadderDeterminant
      (finiteCutoffContinuumBornDysonCurrentRungVector v m energy η strength hbar pMax) ≠ 0) :
    let R := ensemble.freeGreenOfRegulator energy η
    let A := ensemble.freeGreenOfRegulator energy (-η)
    let L := ensemble.retardedAdvancedLadderCLM R A
    let r := finiteCutoffContinuumBornDysonCurrentRungVector v m energy η strength hbar pMax
    let K := inPlaneLadderCLM r
    let J := fun z => inPlaneCurrentOperator e v ((Matrix.planarRotationBlock z).transpose source)
    let gap := fun z => J (K z) - L (J z)
    let c := inPlaneLadderSolvedVector r
    ∀ hsmall : ‖L‖ < 1,
      ‖resummedLadderVertex L (isUnit_one_sub_of_norm_lt_one hsmall) (currentOperator source e v) -
        finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
          source e v m energy η strength hbar pMax‖ ≤
        (‖c 0‖ * ‖gap (inPlaneCoefficientVector 1 0)‖ +
          ‖c 1‖ * ‖gap (inPlaneCoefficientVector 0 1)‖) / (1 - ‖L‖) := by
  intro R A L r K J gap c hsmall
  have h := norm_resummed_sub_column_le (currentColumn source e v) r hdet L hsmall
  rw [currentColumn_bare] at h
  exact h

end

end QuantumTheory.Models.MassiveDirac
