import LeanCondensedMatter.QuantumTheory.Disorder.Resolvent
import LeanCondensedMatter.QuantumTheory.Disorder.Finite
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.Math.Analysis.PowerSeries.AnalyticTaylor
import LeanCondensedMatter.Math.Analysis.PowerSeries.Neumann
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonInsertion
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonPartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.ContinuousDyson
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.OneBodyVertex
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.MatsubaraEquation
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.TwoPointTrace
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.PartitionFactorization
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.style.header false

/-!
# Connected expansion for a fixed static one-body potential

In the energy basis of the clean generator, ε includes the chemical-potential
shift. For each fixed potential, the fermionic two-point function has the
ordered impurity insertions of [Brouwer, Eqs. (4.42)–(4.44)](https://muellergroup.lassp.cornell.edu/Basic_Training_Spring_2013/Field_Theory_files/brouwer_notes.pdf).
Units are ℏ = 1. All insertions in a coefficient use the same matrix V.
-/

namespace SecondQuantization.Fermionic

open Common Filter
open scoped Matrix.Norms.Operator Topology

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Fourier transform of the normalized trace with the fermionic minus sign.
The equation of motion supplies a right inverse, hence also invertibility.
The argument applies at complex coupling wherever the partition function is nonzero. -/
theorem matsubara_twoPoint_eq_resolvent (ε : Mode → ℝ) (V : Matrix Mode Mode ℂ)
    (β ν : ℝ) (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = -1)
    (lam : ℂ) (hZ : analyticDysonPartitionFunction (fermionEnergy ε) β
      (ladderInteractionOn Finset.univ create annihilate NumberConservingVertexLabel.localLeg
        (oneBodyVertex V)) lam ≠ 0) :
    let W := ladderInteractionOn Finset.univ create annihilate NumberConservingVertexLabel.localLeg
      (oneBodyVertex V)
    let K := Matrix.diagonal (fun k => (ε k : ℂ)) + lam • V
    let z := Complex.I * (ν : ℂ)
    let G := Matrix.of fun i j => -(∫ t in (0 : ℝ)..β, Complex.exp (z * (t : ℂ)) *
      analyticNormalizedTwoInsertionTrace (fermionEnergy ε) W
        (finiteContinuousOperatorAlgEquiv (annihilate i)) (finiteContinuousOperatorAlgEquiv (create j)) β t lam)
    IsUnit (algebraMap ℂ (Matrix Mode Mode ℂ) z - K) ∧ G = resolvent K z := by
  intro W K z G
  have _hint (i j : Mode) := intervalIntegrable_analyticNormalizedTwoInsertionTrace (fermionEnergy ε) W
    (finiteContinuousOperatorAlgEquiv (annihilate i)) (finiteContinuousOperatorAlgEquiv (create j)) β
    (fun t => Complex.exp (z * (t : ℂ))) (by fun_prop) lam
  let L := finiteContinuousOperatorAlgEquiv (Config := Occupation Mode)
  have hCAR (i j : Mode) : L (annihilate i) * L (create j) + L (create j) * L (annihilate i) =
      if i = j then 1 else 0 := by
    simpa only [ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add, ← Module.End.one_eq_id,
      map_add, map_mul, apply_ite L, map_one, map_zero] using congrArg L (anticomm_annihilate_create i j)
  have hcomm (i : Mode) :
      let H := continuousInteractingHamiltonian (fermionEnergy ε) W lam
      L (annihilate i) * H - H * L (annihilate i) = ∑ k, K i k • L (annihilate k) := by
    have h := congrArg L (annihilate_commutator_oneBody ε V lam i)
    simp only [map_add, map_sub, map_smul, map_mul, map_sum] at h
    exact h
  have hmul : (algebraMap ℂ (Matrix Mode Mode ℂ) z - K) * G = 1 := by
    ext i j
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.one_apply]
    exact fermionicMatsubara_equation (fermionEnergy ε) W (fun k => L (annihilate k)) (L (create j))
      β ν lam K j hphase hZ (fun k => hCAR k j) hcomm i
  exact ⟨IsUnit.of_mul_eq_one _ hmul,
    (Matrix.inv_eq_right_inv hmul).symm.trans (Matrix.nonsing_inv_eq_ringInverse _)⟩

private theorem fermion_phase (β : ℝ) (hβ : 0 < β) (m : ℤ) :
    let ν := (2 * (m : ℝ) + 1) * Real.pi / β
    Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = -1 := by
  intro ν
  rw [mul_assoc, ← Complex.ofReal_mul, show ν * β = _ from div_mul_cancel₀ _ hβ.ne']
  push_cast
  rw [show Complex.I * ((2 * (m : ℂ) + 1) * (Real.pi : ℂ)) =
    (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- Each connected two-point coefficient at fermionic frequency ν is the
corresponding ordered term of the resolvent expansion. The integral carries
the overall Green-function minus sign. No average over V is taken. -/
theorem integral_connectedSourceDysonCoefficient_oneBody
    (ε : Mode → ℝ) (V : Matrix Mode Mode ℂ) (β : ℝ) (hβ : 0 < β)
    (m : ℤ) (i j : Mode) (n : ℕ) :
    let ν := (2 * (m : ℝ) + 1) * Real.pi / β
    let G₀ := resolvent (Matrix.diagonal (fun k => (ε k : ℂ))) (Complex.I * (ν : ℂ))
    let f := fun t : ℝ => Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
      connectedSourceDysonCoefficient (K := 1) ε β (oneBodyVertex V)
        (twoPointExternalLabels i j) (twoPointExternalTimes t 0) n
    IntervalIntegrable f MeasureTheory.volume 0 β ∧
      -(∫ t in (0 : ℝ)..β, f t) = (G₀ * (V * G₀) ^ n) i j := by
  intro ν G₀ f
  let z := Complex.I * (ν : ℂ)
  let D := Matrix.diagonal (fun k => (ε k : ℂ))
  let S := algebraMap ℂ (Matrix Mode Mode ℂ) z - D
  let W := ladderInteractionOn Finset.univ create annihilate NumberConservingVertexLabel.localLeg
    (oneBodyVertex V)
  let A := finiteContinuousOperatorAlgEquiv (annihilate i)
  let B := finiteContinuousOperatorAlgEquiv (create j)
  let w (t : ℝ) := Complex.exp (z * (t : ℂ))
  let F (t : ℝ) := analyticNormalizedTwoInsertionTrace (fermionEnergy ε) W A B β t
  have _hint := intervalIntegrable_analyticNormalizedTwoInsertionTrace (fermionEnergy ε) W A B β w
    (by unfold w; fun_prop)
  let J (lam : ℂ) := ∫ t in (0 : ℝ)..β, w t * F t lam
  have hTaylor :=
    analyticAt_and_coeff_taylorSeries_integral_analyticNormalizedTwoInsertionTrace
      (fermionEnergy ε) W A B hβ.le w (by unfold w; fun_prop) n
  have hc := hTaylor.1
  have hcoeff := hTaylor.2.2
  have heq : Set.EqOn (fun t => w t * PowerSeries.coeff n (PowerSeries.taylorSeries (F t)))
      f (Set.uIcc 0 β) := by
    rw [Set.uIcc_of_le hβ.le]
    intro t ht
    dsimp only [F, W, A, B]
    rw [taylorSeries_twoPointTrace_eq_connected ε β t ht.1 ht.2,
      connectedSourceDysonSeries, PowerSeries.coeff_mk]
  have hregular := eventually_analyticDysonPartitionFunction_ne_zero (fermionEnergy ε) hβ.le W
  have hzero := (matsubara_twoPoint_eq_resolvent ε V β ν (fermion_phase β hβ m) 0
    hregular.self_of_nhds).1
  have hS : IsUnit S := by simpa only [zero_smul, add_zero] using hzero
  obtain ⟨p, hp, hpcoeff⟩ := spectrum.hasFPowerSeriesAt_inverse_affine S V hS
  let L := -(Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have hj : HasFPowerSeriesAt J (L.compFormalMultilinearSeries p) 0 := by
    obtain ⟨r, hr⟩ := hp
    apply (L.comp_hasFPowerSeriesOnBall hr).hasFPowerSeriesAt.congr
    filter_upwards [hregular] with lam hlam
    have h := congrArg (fun X : Matrix Mode Mode ℂ => -(X i j))
      (matsubara_twoPoint_eq_resolvent ε V β ν (fermion_phase β hβ m) lam hlam).2
    change -Ring.inverse (S - lam • V) i j = J lam
    rw [show S - lam • V = algebraMap ℂ (Matrix Mode Mode ℂ) z - (D + lam • V) by
      rw [sub_add_eq_sub_sub]]
    simpa only [Matrix.of_apply, neg_neg] using! h.symm
  have hvalue : PowerSeries.coeff n (PowerSeries.taylorSeries J) =
      -(G₀ * (V * G₀) ^ n) i j := by
    rw [PowerSeries.taylorSeries_eq_mk_of_hasFPowerSeriesAt hj, PowerSeries.coeff_mk]
    change -(p.coeff n) i j = _
    rw [hpcoeff]
    rfl
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 β :=
    hc.congr (heq.mono Set.uIoc_subset_uIcc)
  refine ⟨hfi, ?_⟩
  rw [← intervalIntegral.integral_congr heq, ← hcoeff, hvalue, neg_neg]

/-- The finite disorder average of the connected order-two coefficient is
the clean propagator on both sides of the raw second moment. Centering
removes the first-order term. Both insertions see the
same sample, and thermal normalization precedes the disorder average. -/
theorem average_connected_twoPoint_order_two
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype Ω]
    (D : QuantumTheory.FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (U : Matrix Mode Mode ℂ ≃ₐ[ℂ] (H →L[ℂ] H)) (ε : Mode → ℝ) (μ β : ℝ)
    (hclean : U (Matrix.diagonal (fun k => (ε k : ℂ))) =
      D.baseHamiltonian.1 - algebraMap ℂ (H →L[ℂ] H) (μ : ℂ))
    (hβ : 0 < β) (m : ℤ) :
    let ν := (2 * (m : ℝ) + 1) * Real.pi / β
    let G₀ := D.freeGreenOfRegulator μ ν
    let V := fun ω => U.symm (D.impurityPotential ω).1
    let F := fun ω i j (t : ℝ) => Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
      connectedSourceDysonCoefficient (K := 1) ε β (oneBodyVertex (V ω))
        (twoPointExternalLabels i j) (twoPointExternalTimes t 0) 2
    D.average (fun ω => U (Matrix.of fun i j => -(∫ t in (0 : ℝ)..β, F ω i j t))) =
      G₀ * D.secondMoment G₀ * G₀ := by
  intro ν G₀ V F
  let R := resolvent (Matrix.diagonal (fun k => (ε k : ℂ))) (Complex.I * (ν : ℂ))
  have hR : U R = G₀ := by
    unfold R G₀ QuantumTheory.FiniteDisorderEnsemble.freeGreenOfRegulator resolvent
    rw [map_ringInverse, map_sub, AlgHomClass.commutes, hclean,
      QuantumTheory.spectralParameterOfRegulator, mul_comm (ν : ℂ), map_add]
    congr 1
    abel
  have _hint (ω : Ω) (i j : Mode) : IntervalIntegrable (F ω i j) MeasureTheory.volume 0 β :=
    (integral_connectedSourceDysonCoefficient_oneBody ε (V ω) β hβ m i j 2).1
  have hs (ω : Ω) :
      (Matrix.of fun i j => -(∫ t in (0 : ℝ)..β, F ω i j t)) = R * (V ω * R) ^ 2 := by
    ext i j
    exact (integral_connectedSourceDysonCoefficient_oneBody ε (V ω) β hβ m i j 2).2
  rw [D.secondMoment_eq_average]
  refine Eq.trans ?_ (D.map_average (ContinuousLinearMap.mulLeftRight ℂ _ G₀ G₀).toLinearMap
    (fun ω => (D.impurityPotential ω).1 * G₀ * (D.impurityPotential ω).1)).symm
  apply congrArg D.average
  funext ω
  rw [hs, map_mul, map_pow, map_mul, hR, show U (V ω) = _ from U.apply_symm_apply _]
  change G₀ * ((D.impurityPotential ω).1 * G₀) ^ 2 =
    G₀ * ((D.impurityPotential ω).1 * G₀ * (D.impurityPotential ω).1) * G₀
  simp only [pow_two, mul_assoc]

end

end SecondQuantization.Fermionic
