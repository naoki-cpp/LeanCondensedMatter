import LeanCondensedMatter.QuantumTheory.Disorder.Dynamics
import LeanCondensedMatter.Transport.Disorder.CollisionIntegral.Kernel
import LeanCondensedMatter.Transport.Disorder.Born
import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.QuantumTheory.Disorder.Resolvent
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import LeanCondensedMatter.QuantumTheory.GreenFunction.Spectral
import LeanCondensedMatter.QuantumTheory.Disorder.Finite
import LeanCondensedMatter.Transport.Analysis.BornTransitionRate
import LeanCondensedMatter.QuantumTheory.Dynamics.Eigenstate
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Math.LinearAlgebra.FiniteCollision
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Born collision in a clean energy eigenbasis

The switched collision integral determines transition rates and their
self-energy and ladder sum rules at fixed positive switching rate.
-/

namespace QuantumTheory.FiniteDisorderEnsemble

open QuantumTheory.Transport

open QuantumTheory.LinearResponse MeasureTheory
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

local notation "Op" => (H →L[ℂ] H)

/-- Born transition rate with a disorder-averaged squared matrix element.
Its physical interpretation assumes positive `ℏ` and switching rate. -/
noncomputable def regularizedBornTransitionRate
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (hne : hbar ≠ 0) (b : OrthonormalBasis ι ℂ H)
    (energy : ι → ℝ) (m n : ι) : ℝ :=
  regularizedBornRate hbar η hne (energy m - energy n)
    (∑ ω, ensemble.law.weights ω *
      ‖inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n))‖ ^ 2)

/-- The regularized Born transition weights are nonnegative. -/
theorem regularizedBornTransitionRate_nonneg
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (hne : hbar ≠ 0) (hη : 0 ≤ η) (b : OrthonormalBasis ι ℂ H)
    (energy : ι → ℝ) (m n : ι) :
    0 ≤ ensemble.regularizedBornTransitionRate hbar η hne b energy m n := by
  unfold regularizedBornTransitionRate regularizedBornRate
  exact mul_nonneg (mul_nonneg (by positivity) (Lorentzian.spectralKernel_nonneg _ _ hη))
    (Finset.sum_nonneg fun ω _ => mul_nonneg (ensemble.law.weights_nonneg ω) (sq_nonneg _))

/-- At positive width the support of the Born kernel is determined by impurity
matrix elements on configurations of positive probability, not energy matching.
Compare the diagonal part of Culcer, Sekine and MacDonald, arXiv:1612.06865,
Eq. (27): their on-shell delta is replaced here by a strictly positive Lorentzian. -/
theorem regularizedBornTransitionRate_pos_iff
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (hhbar : 0 < hbar) (hη : 0 < η)
    (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ) (m n : ι) :
    0 < ensemble.regularizedBornTransitionRate hbar η hhbar.ne' b energy m n ↔
      ∃ ω, 0 < ensemble.law.weights ω ∧
        inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n)) ≠ 0 := by
  simp only [regularizedBornTransitionRate, regularizedBornRate, Lorentzian.spectralKernel, ite_eq_right hη.ne']
  rw [mul_pos_iff_of_pos_left (by positivity), Finset.sum_pos_iff_of_nonneg
    (fun ω _ => mul_nonneg (ensemble.law.weights_nonneg ω) (sq_nonneg _))]
  simp only [Finset.mem_univ, true_and, mul_pos_iff, not_lt_of_ge
    (sq_nonneg (_ : ℝ)), and_false, or_false, sq_pos_iff, norm_ne_zero_iff]

/-- Self-adjoint impurity potentials and even Lorentzian detuning give
symmetric transition rates, including degenerate energies. -/
theorem regularizedBornTransitionRate_symm
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (hne : hbar ≠ 0) (b : OrthonormalBasis ι ℂ H)
    (energy : ι → ℝ) (m n : ι) :
    ensemble.regularizedBornTransitionRate hbar η hne b energy m n =
      ensemble.regularizedBornTransitionRate hbar η hne b energy n m := by
  have hgap : (energy n - energy m) / hbar = -((energy m - energy n) / hbar) := by ring
  have hnorm (ω : Ω) :
      ‖inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n))‖ =
        ‖inner ℂ (b n) ((ensemble.impurityPotential ω).1 (b m))‖ := by
    have hsym := (ensemble.impurityPotential ω).2.isSymmetric
    simpa only [ContinuousLinearMap.coe_coe, hsym.apply_clm, starRingEnd_apply, norm_star] using
      congrArg norm (hsym.conj_inner_sym (b m) (b n))
  simp only [regularizedBornTransitionRate, regularizedBornRate, hgap,
    Lorentzian.spectralKernel, neg_sq, hnorm]

/-- At fixed switching rate the total Born weight is `−2/ℏ` times the imaginary
part of the Born self-energy at energy half-width `ℏη`. Compare Piraud, Pezzé and
Sanchez-Palencia, arXiv:1211.5872, Eqs. (11), (38)–(41). This finite sum
includes the initial state; it is not a transport rate or a decay law. -/
theorem sum_regularizedBornTransitionRate_eq_neg_im_bornSelfEnergyOfRegulator
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (hhbar : 0 < hbar) (hη : 0 < η)
    (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i) (n : ι) :
    ∑ m, ensemble.regularizedBornTransitionRate hbar η hhbar.ne' b energy m n =
      -(2 / hbar) * (inner ℂ (b n)
        (bornSelfEnergyOfRegulator ensemble.baseHamiltonian ensemble.secondMoment (energy n) (hbar * η) (b n))).im := by
  have hG (m : ι) := resolvent_spectralParameterOfRegulator_apply_eigenvector
    _ ensemble.baseHamiltonian.2 (heigen m) (energy n) (hbar * η) (mul_pos hhbar hη).ne'
  rw [bornSelfEnergyOfRegulator,
    ensemble.inner_secondMoment_of_diagonal b _ _ hG, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have _hne := (Complex.normSq_pos.mpr (spectralParameterOfRegulator_sub_real_ne_zero
    (energy n) (hbar * η) (energy m) (mul_pos hhbar hη).ne')).ne'
  rw [regularizedBornTransitionRate, regularizedBornRate_eq_inv_normSq _ _ _ _ _ hhbar hη,
    ← spectralParameterOfRegulator,
    Complex.im_mul_ofReal, Complex.inv_im, Complex.sub_im, spectralParameterOfRegulator_im,
    Complex.ofReal_im, sub_zero, div_eq_mul_inv (-(hbar * η)), ← mul_assoc (-(2 / hbar)),
    ← mul_assoc (-(2 / hbar)), neg_mul_neg, show 2 / hbar * (hbar * η) = 2 * η by field_simp]

/-- Gain from a diagonal input is one clean retarded–advanced rung of the
same second moment, with both resolvents evaluated at `Eₙ`. Compare the
Born vertex in Piraud et al., arXiv:1211.5872, Eqs. (48)–(49), and the
on-shell gain in Culcer et al., arXiv:1612.06865, Eq. (27). No resummation
or diagonal closure is assumed. -/
theorem sum_regularizedBornTransitionRate_mul_eq_retardedAdvancedLadderCLM
    {ι : Type*} [Fintype ι] (hbar η : ℝ) (hhbar : 0 < hbar) (hη : 0 < η)
    (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Op) (f : ι → ℂ) (hdiag : ∀ i, A (b i) = f i • b i) (n : ι) :
    ∑ m, (ensemble.regularizedBornTransitionRate hbar η hhbar.ne' b energy m n : ℂ) * f m =
      2 * (η : ℂ) * inner ℂ (b n) (retardedAdvancedLadderCLM ensemble.secondMoment
        (ensemble.freeGreenOfRegulator (energy n) (hbar * η))
        (ensemble.freeGreenOfRegulator (energy n) (-(hbar * η))) A (b n)) := by
  let z := spectralParameterOfRegulator (energy n) (hbar * η)
  have hwidth := (mul_pos hhbar hη).ne'
  have hz (m : ι) : z - (energy m : ℂ) ≠ 0 :=
    spectralParameterOfRegulator_sub_real_ne_zero _ _ _ hwidth
  have _hsq (m : ι) := (Complex.normSq_pos.mpr (hz m)).ne'
  have hX (m : ι) :
      (ensemble.freeGreenOfRegulator (energy n) (hbar * η) * A *
        ensemble.freeGreenOfRegulator (energy n) (-(hbar * η))) (b m) =
      ((((Complex.normSq (z - (energy m : ℂ)))⁻¹ : ℝ) : ℂ) * f m) • b m := by
    let d := (z - (energy m : ℂ))⁻¹
    have hR : ensemble.freeGreenOfRegulator (energy n) (hbar * η) (b m) = d • b m :=
      resolvent_spectralParameterOfRegulator_apply_eigenvector _ ensemble.baseHamiltonian.2
        (heigen m) _ _ hwidth
    have hA : ensemble.freeGreenOfRegulator (energy n) (-(hbar * η)) (b m) =
        starRingEnd ℂ d • b m := by
      have hstar : starRingEnd ℂ (z - (energy m : ℂ)) =
          spectralParameterOfRegulator (energy n) (-(hbar * η)) - (energy m : ℂ) := by
        simp only [z, map_sub, starRingEnd_apply, star_spectralParameterOfRegulator]
        rfl
      unfold d
      rw [map_inv₀, hstar]
      exact resolvent_spectralParameterOfRegulator_apply_eigenvector _ ensemble.baseHamiltonian.2
        (heigen m) _ _ (neg_ne_zero.mpr hwidth)
    simp only [mul_apply_eq_comp, hA, map_smul, hdiag, hR, smul_smul]
    rw [← Complex.normSq_inv, ← Complex.mul_conj]
    change (starRingEnd ℂ d * (f m * d)) • b m = (d * starRingEnd ℂ d * f m) • b m
    congr 1
    ac_rfl
  rw [retardedAdvancedLadderCLM_apply, ensemble.inner_secondMoment_of_diagonal b _ _ hX,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [regularizedBornTransitionRate, regularizedBornRate_eq_inv_normSq _ _ _ _ _ hhbar hη, ← spectralParameterOfRegulator]
  dsimp only [z]
  push_cast
  ring

/-- Energy-basis matrix elements of the regularized Born collision integral
for arbitrary bounded input. The inner commutator is a matrix product
difference with the Laplace-transformed impurity. No diagonal input,
nondegeneracy, or secular approximation is required. Both intermediate
state sums and both complex detunings are retained. -/
theorem inner_regularizedBornCollisionIntegral
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Op) (m l : ι) :
    let v := fun ω i j => inner ℂ (b i) ((ensemble.impurityPotential ω).1 (b j))
    let a := fun i j => inner ℂ (b i) (A (b j))
    let r := fun i j => ((η : ℂ) + Complex.I * (((energy i - energy j) / hbar : ℝ) : ℂ))⁻¹
    let k := fun ω i j => ∑ n : ι,
      (r i n * v ω i n * a n j - a i n * (r n j * v ω n j))
    inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b l)) =
      ((1 / hbar ^ 2 : ℝ) : ℂ) * ensemble.average (fun ω =>
        ∑ n : ι, (v ω m n * k ω n l - k ω m n * v ω n l)) := by
  intro v a r k
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let W : Ω → Op := fun ω =>
    backwardHeisenbergLaplaceTransform system η hη (ensemble.impurityPotential ω).1
  let F : Ω → Op := fun ω => ⁅(ensemble.impurityPotential ω).1, (⁅W ω, A⁆)⁆
  let L : Op →L[ℂ] ℂ := (innerSL ℂ (b m)).comp (ContinuousLinearMap.apply ℂ H (b l))
  change L (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A) = _
  rw [ensemble.regularizedBornCollisionIntegral_eq_laplaceTransform hbar hbar_pos η hη,
    map_smul]
  change ((1 / hbar ^ 2 : ℝ) : ℂ) • L (ensemble.average F) = _
  rw [show L (ensemble.average F) = ensemble.average (fun ω => L (F ω)) from
    ensemble.map_average L.toLinearMap F]
  have hW (ω : Ω) (i j : ι) : inner ℂ (b i) (W ω (b j)) = r i j * v ω i j :=
    inner_backwardHeisenbergLaplaceTransform_of_eigenvectors system (b j) (b i)
      (energy j) (energy i) (heigen j) (heigen i) (ensemble.impurityPotential ω).1 η hη
  have hk (ω : Ω) (i j : ι) :
      inner ℂ (b i) ((⁅W ω, A⁆ : Op) (b j)) = k ω i j := by
    change inner ℂ (b i) ((W ω * A - A * W ω) (b j)) = _
    simp only [sub_apply, inner_sub_right, b.inner_clm_mul_eq_sum,
      ← Finset.sum_sub_distrib, hW, k, a]
  have hpoint (ω : Ω) : L (F ω) =
      ∑ n : ι, (v ω m n * k ω n l - k ω m n * v ω n l) := by
    let V := (ensemble.impurityPotential ω).1
    let C : Op := ⁅W ω, A⁆
    change inner ℂ (b m) ((V * C - C * V) (b l)) = _
    simp only [sub_apply, inner_sub_right, b.inner_clm_mul_eq_sum,
      ← Finset.sum_sub_distrib, C, hk, v, V]
  simp only [hpoint, smul_eq_mul]

/-- Matrix elements of the regularized Born collision integral on real diagonal input.
The occupation differences follow from the inner commutator; no separate
self-adjointness proof is needed. The off-diagonal output is the finite-width
counterpart of Culcer, Sekine and MacDonald (2017), Eq. (48), not a secular projection. -/
theorem inner_regularizedBornCollisionIntegral_of_diagonal
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Op) (occupation : ι → ℝ)
    (hdiag : ∀ i, A (b i) = (occupation i : ℂ) • b i) (m l : ι) :
    inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b l)) =
      ∑ n : ι, ((1 / hbar ^ 2 : ℝ) : ℂ) *
        inner ℂ (b m) (ensemble.secondMoment (InnerProductSpace.rankOne ℂ (b n) (b n)) (b l)) *
        ((((occupation l : ℂ) - (occupation n : ℂ)) *
          ((η : ℂ) + Complex.I * (((energy n - energy l) / hbar : ℝ) : ℂ))⁻¹) -
          (((occupation n : ℂ) - (occupation m : ℂ)) *
          ((η : ℂ) + Complex.I * (((energy m - energy n) / hbar : ℝ) : ℂ))⁻¹)) := by
  classical
  let v := fun (ω : Ω) (i j : ι) => inner ℂ (b i) ((ensemble.impurityPotential ω).1 (b j))
  let a := fun (i j : ι) => inner ℂ (b i) (A (b j))
  let r := fun (i j : ι) => ((η : ℂ) + Complex.I * (((energy i - energy j) / hbar : ℝ) : ℂ))⁻¹
  let k := fun (ω : Ω) (i j : ι) => ∑ n : ι,
    (r i n * v ω i n * a n j - a i n * (r n j * v ω n j))
  have ha (i j : ι) : a i j = if i = j then (occupation j : ℂ) else 0 := by
    simp only [a, hdiag j, inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) i j]
    split <;> simp
  have hk (ω : Ω) (i j : ι) :
      k ω i j = ((occupation j : ℂ) - (occupation i : ℂ)) * (r i j * v ω i j) := by
    rw [sub_mul]
    simp [k, ha, Finset.sum_sub_distrib, mul_ite, ite_mul]
    ac_rfl
  have h := ensemble.inner_regularizedBornCollisionIntegral hbar hbar_pos η hη
    b energy heigen A m l
  change inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b l)) =
    ((1 / hbar ^ 2 : ℝ) : ℂ) * ensemble.average (fun ω =>
      ∑ n : ι, (v ω m n * k ω n l - k ω m n * v ω n l)) at h
  rw [h]
  simp_rw [hk]
  have hpoint (ω : Ω) :
      (∑ n : ι, (v ω m n * (((occupation l : ℂ) - (occupation n : ℂ)) *
          (r n l * v ω n l)) -
        (((occupation n : ℂ) - (occupation m : ℂ)) * (r m n * v ω m n)) * v ω n l)) =
      ∑ n : ι, (v ω m n * v ω n l) *
        ((((occupation l : ℂ) - (occupation n : ℂ)) * r n l) -
          (((occupation n : ℂ) - (occupation m : ℂ)) * r m n)) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_sub]
    congr 1 <;> ac_rfl
  simp_rw [hpoint, ensemble.inner_secondMoment_rankOne]
  simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  dsimp only [v, r]
  ac_rfl

/-- On diagonal input the diagonal collision term is loss minus gain,
the negative of `finiteCollision` (Culcer, Sekine and MacDonald, Eq. (27)).
The switching rate `η > 0` gives energy half-width `ℏη` in Eq. (26);
no zero-rate continuum limit is taken. -/
theorem inner_regularizedBornCollisionIntegral_diag
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Op) (occupation : ι → ℝ)
    (hdiag : ∀ i, A (b i) = (occupation i : ℂ) • b i) (m : ι) :
    inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b m)) =
      -((finiteCollision (ensemble.regularizedBornTransitionRate hbar η hbar_pos.ne' b energy)
        occupation m : ℝ) : ℂ) := by
  classical
  rw [ensemble.inner_regularizedBornCollisionIntegral_of_diagonal hbar hbar_pos η hη
    b energy heigen A occupation hdiag m m]
  simp only [finiteCollision, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hP (i : ι) : InnerProductSpace.rankOne ℂ (b n) (b n) (b i) =
      (if n = i then (1 : ℂ) else 0) • b i := by
    by_cases hi : n = i <;> simp [InnerProductSpace.rankOne_apply, b.inner_eq_ite, hi]
  rw [ensemble.inner_secondMoment_of_diagonal b _ _ hP (b m),
    ensemble.regularizedBornTransitionRate_symm hbar η hbar_pos.ne' b energy m n,
    regularizedBornTransitionRate, regularizedBornRate]
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  have _hneg : (η : ℂ) + Complex.I * -(((energy n - energy m) / hbar : ℝ) : ℂ) ≠ 0 := by
    intro h
    exact hη.ne' (by simpa using congrArg Complex.re h)
  rw [← neg_sub (energy n) (energy m), neg_div, Complex.ofReal_neg, mul_neg,
    ← sub_eq_add_neg, ← neg_sub (occupation m : ℂ) (occupation n : ℂ), neg_mul,
    sub_neg_eq_add, ← mul_add, Lorentzian.inv_rate_add_I_add_inv_rate_sub_I_eq_two_spectralKernel _ _ hη.ne']
  push_cast
  ring

/-- Error from replacing `X` by a real diagonal `A` in the diagonal Born output.
The norm `‖X - A‖` measures the coherence alone only if `A` is the diagonal part of `X`.
The estimate at fixed switching rate is not uniform as that rate tends to zero. -/
theorem norm_inner_regularizedBornCollisionIntegral_add_finiteCollision_le
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (A : Op) (occupation : ι → ℝ)
    (hdiag : ∀ i, A (b i) = (occupation i : ℂ) • b i)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (X : Op) (m : ι) :
    ‖inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη X (b m)) +
      ((finiteCollision (ensemble.regularizedBornTransitionRate hbar η hbar_pos.ne' b energy)
        occupation m : ℝ) : ℂ)‖ ≤ 4 * M ^ 2 / (hbar ^ 2 * η) * ‖X - A‖ := by
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let V := fun ω => (ensemble.impurityPotential ω).1
  let W := fun ω => backwardHeisenbergLaplaceTransform system η hη (V ω)
  have hw (ω : Ω) : ‖W ω‖ ≤ (1 / η) * M := by
    have hi := integrableOn_backwardHeisenbergLaplaceIntegrand system η hη (V ω)
    have _hn : Integrable (fun t : ℝ => ‖Complex.exp (-(η : ℂ) * (t : ℂ)) •
        heisenbergEvolution (freePropagatorGroup system) (-t) (V ω)‖)
        (volume.restrict (Set.Ioi 0)) := hi.norm
    have hnorm (t : ℝ) : ‖Complex.exp (-(η : ℂ) * (t : ℂ)) •
        heisenbergEvolution (freePropagatorGroup system) (-t) (V ω)‖ =
        Real.exp (-η * t) * ‖V ω‖ := by
      rw [norm_smul, norm_heisenbergEvolution]
      simp [Complex.norm_exp]
    have _hdecay : Integrable (fun t => Real.exp (-η * t)) (volume.restrict (Set.Ioi 0)) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0
    have _hexp : Integrable (fun t : ℝ => Real.exp (-η * t) * ‖V ω‖)
        (volume.restrict (Set.Ioi 0)) := _hdecay.mul_const _
    refine (norm_integral_le_integral_norm _).trans ?_
    have he : (∫ t : ℝ in Set.Ioi 0, ‖Complex.exp (-(η : ℂ) * (t : ℂ)) •
        heisenbergEvolution (freePropagatorGroup system) (-t) (V ω)‖) =
        (1 / η) * ‖V ω‖ := by
      simp_rw [hnorm]
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hη)]
      simp
    exact he.le.trans (mul_le_mul_of_nonneg_left (hpotential ω) (by positivity))
  have havg := ensemble.norm_average_impurity_lie_le (fun ω => ⁅W ω, X - A⁆) M
    (2 * (1 / η * M) * ‖X - A‖) hpotential (fun ω => norm_lie_le_of_le _ _ (hw ω) le_rfl)
  let K := ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη
  rw [← sub_neg_eq_add, ← ensemble.inner_regularizedBornCollisionIntegral_diag
    hbar hbar_pos η hη b energy heigen A occupation hdiag m, ← inner_sub_right]
  change ‖inner ℂ (b m) ((K X - K A) (b m))‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.norm_eq_one, one_mul]
  refine ((K X - K A).le_opNorm (b m)).trans ?_
  rw [b.orthonormal.norm_eq_one, mul_one]
  simp only [K, ensemble.regularizedBornCollisionIntegral_eq_laplaceTransform
    hbar hbar_pos η hη]
  rw [← smul_sub, ← map_sub]
  change ‖((1 / hbar ^ 2 : ℝ) : ℂ) • ensemble.average
    (fun ω => ⁅V ω, ⁅W ω, X⁆⁆ - ⁅V ω, ⁅W ω, A⁆⁆)‖ ≤ _
  simp only [← lie_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 1 / hbar ^ 2 by positivity)]
  exact (mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ 1 / hbar ^ 2)).trans_eq (by ring)

end

end QuantumTheory.FiniteDisorderEnsemble
