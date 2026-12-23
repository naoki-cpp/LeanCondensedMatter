import LeanCondensedMatter.Models.RashbaExchange.RealSpaceHopping
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.Euclidean
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.Transport.OnsagerCasimir

set_option linter.style.header false

/-! # Reciprocal finite Rashba spin and charge displacement forces

Spin time reversal is `iσ_y K`, not coordinate conjugation alone.
The spin-independent potential and the geometric Rashba hopping are even;
the site-dependent exchange along z reverses sign. The conjugate spin force
couples to the position times spin, so the measured current is its full time
derivative, not the conventional velocity-spin vertex alone. We set ℏ and the
charge coupled to the scalar position force to one. See Shi et al.,
[Eq. (5) and reciprocal forces](https://arxiv.org/abs/cond-mat/0503505).
-/

namespace QuantumTheory.Models.RashbaExchange.ForceReciprocity
open SpinfulModes LinearResponse Transport ContinuousLinearMap
open scoped BigOperators Matrix
noncomputable section

variable {Site : Type*}

private abbrev Ix (S : Type*) := SpinfulMode S
private abbrev Space (S : Type*) [Fintype S] := EuclideanSpace ℂ (Ix S)

private def flip (x : Ix Site) : Ix Site := toLex ((ofLex x).1, Fin.rev (ofLex x).2)
@[simp] private theorem rev_zero : Fin.rev (0 : Fin 2) = 1 := rfl
@[simp] private theorem rev_one : Fin.rev (1 : Fin 2) = 0 := rfl

private def phase (x : Ix Site) : ℂ := if (ofLex x).2 = 0 then 1 else -1

@[simp] private theorem flip_flip (x : Ix Site) : flip (flip x) = x := by
  change toLex ((ofLex x).1, Fin.rev (Fin.rev (ofLex x).2)) = x
  simp

private def flipEquiv : Ix Site ≃ Ix Site := ⟨flip, flip, flip_flip, flip_flip⟩

@[simp] private theorem phase_flip (x : Ix Site) : phase (flip x) = -phase x := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (toLex : Site × Fin 2 ≃ Ix Site).surjective x
  fin_cases j <;> norm_num [phase, flip]

@[simp] private theorem phase_mul (x : Ix Site) : phase x * phase x = 1 := by
  simp [phase]; split_ifs <;> simp

@[simp] private theorem star_phase (x : Ix Site) : star (phase x) = phase x := by
  unfold phase; split_ifs <;> simp

@[simp] private theorem norm_phase (x : Ix Site) : ‖phase x‖ = 1 := by
  unfold phase; split_ifs <;> simp

variable [Fintype Site]

private def thetaApply (v : Space Site) : Space Site :=
  WithLp.toLp 2 fun i => phase i * star (v (flip i))

private theorem thetaApply_sq (v : Space Site) : thetaApply (thetaApply v) = -v := by
  apply PiLp.ext; intro i
  change phase i * star (phase (flip i) * star (v (flip (flip i)))) = -v i
  simp [← mul_assoc (phase i)]

/-- Physical spin-half reversal in real-space spin coordinates. -/
def spinTimeReversal : Space Site ≃ₗᵢ⋆[ℂ] Space Site where
  toFun := thetaApply
  invFun := fun v => -thetaApply v
  left_inv v := by change -thetaApply (thetaApply v) = v; rw [thetaApply_sq, neg_neg]
  right_inv v := by
    have h : thetaApply (-thetaApply v) = -thetaApply (thetaApply v) := by
      apply PiLp.ext; intro i; simp [thetaApply]
    rw [h, thetaApply_sq, neg_neg]
  map_add' v w := by apply PiLp.ext; intro i; simp [thetaApply,mul_add]
  map_smul' z v := by
    apply PiLp.ext; intro i; simp [thetaApply, smul_eq_mul, mul_left_comm]
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt ?_
    change ∑ i, ‖phase i * star (v (flip i))‖ ^ 2 = _
    simp only [norm_mul, norm_phase, one_mul, norm_star]
    exact (flipEquiv (Site := Site)).sum_comp (fun i => ‖v i‖ ^ 2)

variable [DecidableEq Site]

private abbrev op := Matrix.toEuclideanCLM (n := Ix Site) (𝕜 := ℂ)

private theorem transform (A B : Matrix (Ix Site) (Ix Site) ℂ)
    (h : ∀ i j, phase i * star (A (flip i) (flip j)) = B i j * phase j) :
    (spinTimeReversal (Site := Site)).conjugateOperator (op A) = op B := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (spinTimeReversal (Site := Site)).surjective v
  rw [LinearIsometryEquiv.conjugateOperator_apply]
  apply PiLp.ext; intro i
  change phase i * star (∑ j, A (flip i) j * x j) = ∑ j, B i j * (phase j * star (x (flip j)))
  rw [star_sum, Finset.mul_sum, ← (flipEquiv (Site := Site)).sum_comp (fun j => phase i * star (A (flip i) j * x j))]
  apply Finset.sum_congr rfl; intro j _
  change phase i * star (A (flip i) (flip j) * x (flip j)) = _
  rw [star_mul, mul_comm (star (x (flip j))), ← mul_assoc, h, mul_assoc]

variable (geometry : Site → ℝ × ℝ) (bond : Site → Site → Option (ℝ × ℝ))
variable (onsite : Site → ℝ)

private abbrev forward (M : Site → ℝ) : Matrix (Ix Site) (Ix Site) ℂ :=
  realSpaceRashbaForwardAmplitude geometry bond onsite M

omit [Fintype Site] in
private theorem forward_reverse (M : Site → ℝ) (i j : Ix Site) :
    star (forward geometry bond onsite M (flip i) (flip j)) =
      phase i * phase j * forward geometry bond onsite (-M) i j := by
  obtain ⟨⟨u,a⟩,rfl⟩ := (toLex : Site × Fin 2 ≃ Ix Site).surjective i
  obtain ⟨⟨v,b⟩,rfl⟩ := (toLex : Site × Fin 2 ≃ Ix Site).surjective j
  by_cases huv : u = v
  · subst v
    fin_cases a <;> fin_cases b <;>
      norm_num [forward, realSpaceRashbaForwardAmplitude, flip, phase, 
        InternalSpace.pauliZ, Matrix.one_apply, Complex.star_def]
  · cases hb : bond u v with
    | none =>
      fin_cases a <;> fin_cases b <;>
        simp [forward, realSpaceRashbaForwardAmplitude, flip, phase, huv, hb]
    | some tc =>
      rcases tc with ⟨t,c⟩
      fin_cases a <;> fin_cases b <;>
        norm_num [forward, realSpaceRashbaForwardAmplitude, flip, phase, huv, hb,
          rashbaBondBlock, InternalSpace.pauliX, InternalSpace.pauliY, Matrix.one_apply,
          Complex.star_def] <;> ring

/-- The Hilbert-space Hamiltonian uses exactly the forward amplitude plus its
adjoint from `realSpaceRashbaHopping`. -/
def realSpaceSystem (M : Site → ℝ) : BoundedFreeSystem (Space Site) where
  hamiltonian := ⟨op (forward geometry bond onsite M + star (forward geometry bond onsite M)),
    IsSelfAdjoint.map (op (Site := Site)) (IsSelfAdjoint.add_star_self _)⟩
  hbar := 1
  hbar_pos := by norm_num

/-- No second model is substituted: the canonical single-particle amplitudes
are those of the repository's finite Rashba hopping, including both bond orientations. -/
theorem realSpaceSystem_hamiltonian_eq_hopping (M : Site → ℝ) :
    (realSpaceSystem geometry bond onsite M).hamiltonian.1 =
      op (fun i j => (realSpaceRashbaHopping geometry bond onsite M).amplitude i j) := by
  apply congrArg (op (Site := Site))
  ext i j
  exact (LinearMap.ofFiniteAmplitudes_apply _ i j).symm

private theorem hamiltonian_reverse (M : Site → ℝ) :
    (spinTimeReversal (Site := Site)).conjugateOperator (realSpaceSystem geometry bond onsite M).hamiltonian.1 =
      (realSpaceSystem geometry bond onsite (-M)).hamiltonian.1 := by
  apply transform
  intro i j
  have h := forward_reverse geometry bond onsite M i j
  have hr := congrArg star (forward_reverse geometry bond onsite M j i)
  simp only [star_mul, star_star, star_phase] at hr
  change phase i * star (forward geometry bond onsite M (flip i) (flip j) +
    star (forward geometry bond onsite M (flip j) (flip i))) =
    (forward geometry bond onsite (-M) i j + star (forward geometry bond onsite (-M) j i)) * phase j
  rw [star_add, star_star, h, hr]
  linear_combination ((phase j * forward geometry bond onsite (-M) i j) +
    (phase j * star (forward geometry bond onsite (-M) j i))) * (phase_mul i)

private def coordinate (i : Bool) (x : Ix Site) : ℝ :=
  if i then (geometry (ofLex x).1).2 * (if (ofLex x).2 = 0 then 1/2 else -1/2)
  else (geometry (ofLex x).1).1

private def parity (i : Bool) : ℝ := if i then -1 else 1

private def displacement (i : Bool) : Observable (Space Site) :=
  ⟨op (Matrix.diagonal (fun x => (coordinate geometry i x : ℂ))), by
    apply IsSelfAdjoint.map (op (Site := Site))
    apply Matrix.IsHermitian.isSelfAdjoint
    apply Matrix.IsHermitian.ext; intro x y
    by_cases h : x = y <;> simp [Matrix.diagonal, h, Ne.symm]⟩

private theorem displacement_reverse (i : Bool) :
    (spinTimeReversal (Site := Site)).conjugateOperator (displacement geometry i).1 =
      (parity i : ℂ) • (displacement geometry i).1 := by
  unfold displacement
  rw [← map_smul]
  apply transform; intro a b
  by_cases h : a = b
  · subst b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
    obtain ⟨⟨s,k⟩,rfl⟩ := (toLex : Site × Fin 2 ≃ Ix Site).surjective a
    cases i <;> fin_cases k <;> norm_num [phase, flip, coordinate, parity, Complex.star_def] <;> ring
  · have nh : flip a ≠ flip b := fun e => h (by simpa using congrArg flip e)
    simp [Matrix.diagonal, Matrix.smul_apply, h, nh]

private theorem gibbs_reverse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H] (Θ : H ≃ₗᵢ⋆[ℂ] H)
    (A B : Observable H) (β : ℝ) (h : Θ.conjugateOperator A.1 = B.1) :
    Θ.conjugateOperator (gibbsState A β).op = (gibbsState B β).op := by
  have he : Θ.conjugateOperator (gibbsOp A β) = gibbsOp B β := by
    rw [gibbsOp_eq_exp, gibbsOp_eq_exp, Θ.conjugateOperator_exp]
    exact congrArg NormedSpace.exp (by
      calc
        Θ.conjugateOperator ((-β) • A.1) = (-β) • Θ.conjugateOperator A.1 :=
          Θ.conjugateOperatorReal.map_smul _ _
        _ = _ := congrArg ((-β) • ·) h)
  have hz : gibbsPartitionFunction B β = gibbsPartitionFunction A β := by
    apply Complex.ofReal_injective
    have e := Θ.conjugateOperator_trace (isTraceClass_of_finiteDimensional _)
      (isTraceClass_of_finiteDimensional _) he
    have id (K : Observable H) : (gibbsPartitionFunction K β : ℂ) =
        (isTraceClass_of_finiteDimensional (gibbsOp K β)).trace := IsTraceClass.coe_realTrace _ _
    simpa only [← id A, ← id B, Complex.star_def, Complex.conj_ofReal] using e
  rw [gibbsState_op, gibbsState_op, hz]
  exact (Θ.conjugateOperatorReal.map_smul _ _).trans (congrArg ((gibbsPartitionFunction A β)⁻¹ • ·) he)

/-- The exchange texture is reversed at every site. Both displacement forces
use the same finite Gibbs ensemble convention and volume normalization. -/
def reciprocityData [Nonempty Site] (β : ℝ) :
    KuboTimeReversalData (Site → ℝ) Bool (Space Site) where
  reverse := Neg.neg
  system := realSpaceSystem geometry bond onsite
  hbar := 1
  system_hbar _ := rfl
  density M := gibbsState (realSpaceSystem geometry bond onsite M).hamiltonian β
  density_stationary M := commute_gibbsState_op _ β (Commute.refl _)
  timeReversal := spinTimeReversal
  hamiltonian_reverse := hamiltonian_reverse geometry bond onsite
  density_reverse M := gibbs_reverse _ _ _ β (hamiltonian_reverse geometry bond onsite M)
  observable _ := displacement geometry
  parity := parity
  parity_sign i := by cases i <;> simp [parity]
  observable_reverse _ := displacement_reverse geometry

/-- The y-directed proper z-spin current induced by an x-directed charge
force equals minus the reversed-exchange x-charge current induced by the spin
force. Both channels include the displacement's induced contact. No assertion
equates this normalization to a Peierls vector-potential channel or takes a
DC/thermodynamic limit. -/
theorem spinChargeForceResponse_eq_neg_chargeSpinForceResponse
    [Nonempty Site] (β : ℝ) (M : Site → ℝ) (volume : PositiveVolume)
    (ω η : ℝ) (hη : 0 < η) :
    let D := reciprocityData geometry bond onsite β
    let R := fun m i j =>
      (ResponseChannel.ofDisplacement 1 (D.system m).hamiltonian.1
        (D.observable m i).1 (D.observable m j).1 1).infiniteTimeAdiabaticResponse
        (freePropagatorGroup (D.system m)) 1 (D.density m).toNormalizedFunctional ω η /
        (volume.volume : ℂ)
    R M true false = -R (-M) false true := by
  intro D R
  have h := D.displacementForceResponse_reverse volume ω η hη M true false
  change R M true false = Complex.ofReal ((-1 : ℝ) * 1) * R (-M) false true at h
  simpa only [mul_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using h

end
end QuantumTheory.Models.RashbaExchange.ForceReciprocity
