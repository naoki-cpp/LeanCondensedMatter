import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.Heisenberg
import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra
import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option linter.style.header false
set_option linter.style.openClassical false

/-!
# Imaginary-time evolution under a diagonal free Hamiltonian

For any configuration type `Config` and real energy function `energy : Config → ℝ`, this module
defines the basis-diagonal evolution

`|n⟩ ↦ exp(τ E(n)) |n⟩`

on `AlgebraicFock Config`. The one-parameter group acts by conjugation
`A(τ) = e^{τH₀} A e^{-τH₀}`. The parameter has inverse-energy units so that `τ E(n)` is
dimensionless. Each matrix entry is multiplied by a nonzero scalar, preserving each column's
support.

An operator carrying a fixed real energy shift is an eigenoperator of this evolution and obeys
the corresponding commutation law.

This is a direct basis-diagonal construction, not an operator exponential on a completed normed
space. Fermionic and bosonic imaginary-time evolutions specialize it using their respective free
energy functions.
-/

namespace SecondQuantization
namespace Common

open scoped Classical

variable {Config : Type*}

/-- Product of the scalar time factors of a finite sequence. -/
noncomputable def sequenceTimeFactor {Label : Type*} {n : ℕ}
    (f : Label → ℝ → ℂ) (q : Fin n → Label) (τ : Fin n → ℝ) : ℂ :=
  ∏ i, f (q i) (τ i)

/-- Continuous scalar factors give a jointly continuous sequence time factor. -/
theorem continuous_sequenceTimeFactor {Label : Type*} {n : ℕ}
    (f : Label → ℝ → ℂ) (hf : ∀ q, Continuous (f q)) (q : Fin n → Label) :
    Continuous (sequenceTimeFactor f q) := by
  unfold sequenceTimeFactor
  exact continuous_finsetProd _ fun i _ => (hf (q i)).comp (continuous_apply i)

/-- **The algebraic, basis-diagonal realization of `e^{τH₀}`** for a free Hamiltonian diagonal in
the `basisState` eigenbasis with eigenvalue `energy`. It is the specialization of the canonical
`Finsupp.diagonalOperator` representation to eigenvalues `c ↦ exp (τ * energy c)`. -/
noncomputable def diagonalEvolution (energy : Config → ℝ) (τ : ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  Finsupp.diagonalOperator fun c => Complex.exp ((τ * energy c : ℝ) : ℂ)

theorem diagonalEvolution_basisState (energy : Config → ℝ) (τ : ℝ) (c : Config) :
    diagonalEvolution energy τ (basisState c) =
      Complex.exp ((τ * energy c : ℝ) : ℂ) • basisState c :=
  Finsupp.diagonalOperator_single _ c

/-- **`e^{0·H₀} = 1`.** -/
@[simp]
theorem diagonalEvolution_zero (energy : Config → ℝ) :
    diagonalEvolution energy 0 = 1 := by
  simp [diagonalEvolution, ← Pi.one_def]

/-- **The one-parameter group law**, `e^{τH₀} e^{τ'H₀} = e^{(τ+τ')H₀}`. -/
theorem diagonalEvolution_add (energy : Config → ℝ) (τ τ' : ℝ) :
    diagonalEvolution energy τ * diagonalEvolution energy τ' =
      diagonalEvolution energy (τ + τ') := by
  simp only [diagonalEvolution, ← map_mul, add_mul, Complex.ofReal_add, Complex.exp_add]
  rfl

/-- **`e^{τH₀}` and `e^{-τH₀}` are mutually inverse.** -/
@[simp]
theorem diagonalEvolution_comp_neg (energy : Config → ℝ) (τ : ℝ) :
    diagonalEvolution energy τ * diagonalEvolution energy (-τ) = 1 := by
  simp [diagonalEvolution_add]

@[simp]
theorem diagonalEvolution_neg_comp (energy : Config → ℝ) (τ : ℝ) :
    diagonalEvolution energy (-τ) * diagonalEvolution energy τ = 1 := by
  simp [diagonalEvolution_add]

/-- Diagonal evolution as a linear automorphism, with inverse parameter `-τ`. -/
noncomputable def diagonalEvolutionEquiv (energy : Config → ℝ) (τ : ℝ) :
    AlgebraicFock Config ≃ₗ[ℂ] AlgebraicFock Config where
  __ := diagonalEvolution energy τ
  invFun := diagonalEvolution energy (-τ)
  left_inv x := DFunLike.congr_fun (diagonalEvolution_neg_comp energy τ) x
  right_inv x := DFunLike.congr_fun (diagonalEvolution_comp_neg energy τ) x

/-! ## Algebraic Heisenberg-type evolution of a general operator -/

/-- Unbundled composition formula for diagonal Heisenberg conjugation. -/
theorem heisenbergEvolve_eq_comp (energy : Config → ℝ) (τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    heisenbergEvolve (diagonalEvolutionEquiv energy) τ A =
      diagonalEvolution energy τ * (A * diagonalEvolution energy (-τ)) := rfl

@[simp]
theorem heisenbergEvolve_zero (energy : Config → ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    heisenbergEvolve (diagonalEvolutionEquiv energy) 0 A = A := by simp [heisenbergEvolve_eq_comp]

/-- Successive imaginary-time conjugations add their times, including negative times. -/
theorem heisenbergEvolve_add (energy : Config → ℝ) (s t : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    heisenbergEvolve (diagonalEvolutionEquiv energy) s (heisenbergEvolve (diagonalEvolutionEquiv energy) t A) =
      heisenbergEvolve (diagonalEvolutionEquiv energy) (s + t) A := by
  simp only [heisenbergEvolve_eq_comp, neg_add_rev, ← diagonalEvolution_add, mul_assoc]

/-! ## Matrix coefficients -/

/-- **`diagonalEvolution`'s matrix coefficients**: diagonal, `exp(τ · energy n)` on the diagonal
and `0` off it — the algebraic content of "`diagonalEvolution` acts on each basis state by a
scalar". Specialized to `energy := freeEigenvalue`/`fermionEnergy`, `τ := -β`, the same formula
provides the basis-diagonal Gibbs-weight coefficients. -/
theorem matrixCoeff_diagonalEvolution_eq_ite (energy : Config → ℝ) (τ : ℝ) (m n : Config) :
    matrixCoeff (diagonalEvolution energy τ) m n =
      if m = n then Complex.exp ((τ * energy n : ℝ) : ℂ) else 0 :=
  matrixCoeff_diagonalOperator _ m n

/-- Left composition by a diagonal evolution rescales a matrix coefficient by the output
configuration's exponential weight. -/
theorem matrixCoeff_diagonalEvolution_comp
    (energy : Config → ℝ) (τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (m n : Config) :
    matrixCoeff (diagonalEvolution energy τ * A) m n =
      Complex.exp ((τ * energy m : ℝ) : ℂ) * matrixCoeff A m n := rfl

/-- **`heisenbergEvolve`'s matrix coefficients**: `A(τ)`'s `(m, n)` entry is `A`'s own `(m, n)`
entry, rescaled by `exp(τ(energy m - energy n))` — the interaction-picture matrix-coefficient
formula, for an arbitrary configuration type. -/
theorem matrixCoeff_heisenbergEvolve (energy : Config → ℝ) (τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (m n : Config) :
    matrixCoeff (heisenbergEvolve (diagonalEvolutionEquiv energy) τ A) m n =
      Complex.exp ((τ * (energy m - energy n) : ℝ) : ℂ) * matrixCoeff A m n := by
  simp only [heisenbergEvolve_eq_comp, matrixCoeff, basisState, diagonalEvolution,
    Finsupp.diagonalOperator_mul_mul_diagonalOperator_single_apply, ← Complex.exp_add,
    ← Complex.ofReal_add, neg_mul, ← sub_eq_add_neg, mul_sub]

/-- Every basis-diagonal operator is fixed by diagonal Heisenberg evolution. -/
theorem heisenbergEvolve_diagonalOperator (energy : Config → ℝ) (τ : ℝ) (a : Config → ℂ) :
    heisenbergEvolve (diagonalEvolutionEquiv energy) τ (Finsupp.diagonalOperator a) = Finsupp.diagonalOperator a := by
  apply matrixCoeff_ext
  intro m n
  by_cases h : m = n <;> simp [matrixCoeff_heisenbergEvolve, matrixCoeff_diagonalOperator, h]

/-- An eigenoperator of conjugation intertwines the diagonal evolution up to the same
scalar. No thermal interpretation or exchange statistics are required. -/
theorem diagonalEvolution_mul_of_heisenbergEvolve_eq_smul
    {energy : Config → ℝ} {τ : ℝ} {C : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config}
    {z : ℂ} (hC : heisenbergEvolve (diagonalEvolutionEquiv energy) τ C = z • C) :
    diagonalEvolution energy τ * C = z • (C * diagonalEvolution energy τ) := by
  have h := congrArg (fun f => f * diagonalEvolution energy τ) hC
  simpa only [heisenbergEvolve_eq_comp, mul_assoc, diagonalEvolution_neg_comp,
    mul_one, smul_mul_assoc] using h


/-! ## Interaction-picture operators -/

/-- The interaction-picture operator for a diagonal unperturbed Hamiltonian. -/
noncomputable def interactionPicture (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  heisenbergEvolve (diagonalEvolutionEquiv energy) τ V

/-- Ordered product of interaction-picture operators at their respective times. -/
noncomputable def sequenceInteractionPicture {Label : Type*} {n : ℕ}
    (energy : Config → ℝ) (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (q : Fin n → Label) (times : Fin n → ℝ) : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  (List.ofFn fun i => interactionPicture energy (A (q i)) (times i)).prod

/-- Scalar evolution factors separate from an ordered interaction-picture product. -/
theorem sequenceInteractionPicture_eq_smul {Label : Type*} {n : ℕ}
    (energy : Config → ℝ) (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (f : Label → ℝ → ℂ)
    (h : ∀ τ a, heisenbergEvolve (diagonalEvolutionEquiv energy) τ (A a) = f a τ • A a)
    (q : Fin n → Label) (τ : Fin n → ℝ) :
    sequenceInteractionPicture energy A q τ =
      sequenceTimeFactor f q τ • (List.ofFn fun i => A (q i)).prod := by
  simp only [sequenceInteractionPicture, interactionPicture, sequenceTimeFactor,
    h]
  exact ScalarExchange.prod_ofFn_smul _ _

/-- At zero imaginary time, the interaction picture is the original operator. -/
@[simp]
theorem interactionPicture_zero (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    interactionPicture energy V 0 = V :=
  heisenbergEvolve_zero energy V

/-- The support of each basis column is unchanged by imaginary-time conjugation. -/
theorem support_interactionPicture_basisState (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) (n : Config) :
    (interactionPicture energy V τ (basisState n)).support = (V (basisState n)).support := by
  ext m
  simp only [Finsupp.mem_support_iff]
  change matrixCoeff (heisenbergEvolve (diagonalEvolutionEquiv energy) τ V) m n ≠ 0 ↔ matrixCoeff V m n ≠ 0
  simp [matrixCoeff_heisenbergEvolve, Complex.exp_ne_zero]

/-- Every interaction-picture matrix coefficient is continuous in imaginary time. -/
theorem continuous_matrixCoeff_interactionPicture (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (m n : Config) :
    Continuous (fun τ : ℝ => matrixCoeff (interactionPicture energy V τ) m n) := by
  simp only [interactionPicture, matrixCoeff_heisenbergEvolve]
  fun_prop


/-! ## Energy-shift eigenoperators -/

/-- Sum the mode commutators on the finite union of the two occupation supports
and the distinguished mode. This also covers infinitely many available modes. -/
theorem carriesShift_occupationEnergy {Mode : Type*} [DecidableEq Mode]
    [OccupationBasis Mode Config] (ε : Mode → ℝ) (j : Mode) (q : ℝ)
    (A : Module.End ℂ (AlgebraicFock Config))
    (h : ∀ i, ⁅Finsupp.diagonalOperator
        (fun n : Config => (OccupationBasis.occupation n i : ℂ)), A⁆ =
      ((if i = j then q else 0 : ℝ) : ℂ) • A) :
    Finsupp.CarriesShift (occupationEnergy ε) A (q * ε j) := by
  intro m n hmn
  let S := insert j (OccupationBasis.support (Mode := Mode) m ∪
    OccupationBasis.support (Mode := Mode) n)
  have hsum (x : Config) (hx : OccupationBasis.support (Mode := Mode) x ⊆ S) :
      occupationEnergy ε x = ∑ i ∈ S, (OccupationBasis.occupation x i : ℝ) * ε i := by
    apply Finset.sum_subset hx
    intro i _ hi
    have hz : OccupationBasis.occupation x i = 0 :=
      not_ne_iff.mp (mt (OccupationBasis.mem_support_iff x i).mpr hi)
    rw [hz, Nat.cast_zero, zero_mul]
  rw [hsum m (by intro i hi; simp [S, hi]), hsum n (by intro i hi; simp [S, hi])]
  have he (i : Mode) : (OccupationBasis.occupation m i : ℝ) =
      (OccupationBasis.occupation n i : ℝ) + (if i = j then q else 0) := by
    have hs := (Finsupp.carriesShift_iff_lie_diagonalOperator
      (fun x : Config => (OccupationBasis.occupation x i : ℂ)) A _).mpr (h i)
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact hs m n hmn
  simp only [he, add_mul, Finset.sum_add_distrib]
  have hj : j ∈ S := by simp [S]
  simp [ite_mul, hj]

/-- A real energy shift gives the free Hamiltonian commutator on the algebraic domain. -/
theorem lie_diagonalOperator_of_carriesShift {energy : Config → ℝ} {q : ℝ}
    {A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config}
    (h : Finsupp.CarriesShift energy A q) :
    ⁅Finsupp.diagonalOperator (fun n => (energy n : ℂ)), A⁆ = (q : ℂ) • A :=
  (Finsupp.carriesShift_iff_lie_diagonalOperator (fun n => (energy n : ℂ)) A _).mp
    (h.map Complex.ofRealHom.toAddMonoidHom)

/-- The weak Heisenberg equation on the finite-support domain, with arbitrary
configuration set and no bound on the energy function. -/
theorem hasDerivAt_matrixCoeff_heisenbergEvolve (energy : Config → ℝ)
    (A : Module.End ℂ (AlgebraicFock Config)) (m n : Config) (t : ℝ) :
    HasDerivAt (fun s => matrixCoeff (heisenbergEvolve (diagonalEvolutionEquiv energy) s A) m n)
      (matrixCoeff (heisenbergEvolve (diagonalEvolutionEquiv energy) t
        ⁅Finsupp.diagonalOperator (fun i => (energy i : ℂ)), A⁆) m n) t := by
  have he : matrixCoeff ⁅Finsupp.diagonalOperator (fun i => (energy i : ℂ)), A⁆ m n =
      ((energy m : ℂ) - energy n) * matrixCoeff A m n := by
    let d := fun i => (energy i : ℂ)
    change (Finsupp.diagonalOperator d (A (Finsupp.single n 1)) -
      A (Finsupp.diagonalOperator d (Finsupp.single n 1))) m =
        (d m - d n) * A (Finsupp.single n 1) m
    rw [Finsupp.sub_apply, Finsupp.diagonalOperator_single, map_smul, Finsupp.smul_apply,
      Finsupp.diagonalOperator_apply, smul_eq_mul, sub_mul]
  simp only [matrixCoeff_heisenbergEvolve, he, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.exp_eq_exp_ℂ]
  simpa only [Complex.real_smul, mul_assoc] using
    (hasDerivAt_exp_smul_const ((energy m : ℂ) - energy n) t).mul_const (matrixCoeff A m n)

/-- The commutator criterion on the algebraic domain, including unbounded free generators. -/
theorem heisenbergEvolve_eq_smul_of_lie
    (energy : Config → ℝ) (q τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hA : ⁅Finsupp.diagonalOperator (fun n => (energy n : ℂ)), A⁆ = (q : ℂ) • A) :
    heisenbergEvolve (diagonalEvolutionEquiv energy) τ A = Complex.exp ((τ : ℂ) * (q : ℂ)) • A := by
  apply matrixCoeff_ext
  intro m n
  exact eval_evolve_of_lie (heisenbergEvolve (diagonalEvolutionEquiv energy)) _ A
    (matrixCoeffLinear m n) (q : ℂ) (heisenbergEvolve_zero energy A) hA
    (hasDerivAt_matrixCoeff_heisenbergEvolve energy A m n) τ

section

variable {Mode : Type*} [DecidableEq Mode] [OccupationBasis Mode Config] {s : Statistics}
    (a : ExchangeAlgebra s Mode (Module.End ℂ (AlgebraicFock Config)))
    (hN : ∀ i, a.create i * a.annihilate i = Finsupp.diagonalOperator
      (fun n : Config => (OccupationBasis.occupation n i : ℂ)))

include hN in
/-- The mode-number commutators give the signed energy shift of either ladder operator.
Only the occupied modes of the two configurations and the affected mode enter the sum. -/
theorem ExchangeAlgebra.carriesShift_ladderOperator (ε : Mode → ℝ) (C : LadderLabel Mode) :
    Finsupp.CarriesShift (occupationEnergy ε)
      (C.ladderOperator a.create a.annihilate) (C.energyShift ε) := by
  cases C with
  | creation j =>
    simpa only [LadderLabel.ladderOperator, LadderLabel.energyShift, one_mul] using
      carriesShift_occupationEnergy ε j 1 (a.create j) (by
        intro i
        rw [← hN i, Ring.lie_def, a.number_create]
        split <;> simp)
  | annihilation j =>
    simpa only [LadderLabel.ladderOperator, LadderLabel.energyShift, neg_one_mul] using
      carriesShift_occupationEnergy ε j (-1) (a.annihilate j) (by
        intro i
        rw [← hN i, Ring.lie_def, a.number_annihilate]
        split <;> simp)

include hN in
/-- Free conjugation multiplies a ladder operator by `exp(τ ΔE)` for both CAR and CCR.
Creation has ΔE = εᵢ and annihilation has ΔE = −εᵢ. -/
theorem ExchangeAlgebra.heisenbergEvolve_ladderOperator
    (ε : Mode → ℝ) (τ : ℝ) (C : LadderLabel Mode) :
    heisenbergEvolve (diagonalEvolutionEquiv (occupationEnergy ε)) τ
        (C.ladderOperator a.create a.annihilate) =
      Complex.exp ((τ : ℂ) * (C.energyShift (G := ℝ) ε : ℂ)) • C.ladderOperator a.create a.annihilate :=
  heisenbergEvolve_eq_smul_of_lie (occupationEnergy ε) (C.energyShift ε) τ _
    (lie_diagonalOperator_of_carriesShift (a.carriesShift_ladderOperator hN ε C))

end

/-- If H = K + D in a common eigenbasis, an eigenoperator of conjugation by
exp(τD) acquires just its scalar factor when changing from K to H.
For D = μN the factor is one on number-conserving operators. -/
theorem heisenbergEvolve_of_split (H K D : Config → ℝ) (τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (c : ℂ)
    (hsplit : ∀ n, H n = K n + D n)
    (hA : heisenbergEvolve (diagonalEvolutionEquiv D) τ A = c • A) :
    heisenbergEvolve (diagonalEvolutionEquiv H) τ A =
      c • heisenbergEvolve (diagonalEvolutionEquiv K) τ A := by
  rw [← map_smul, ← hA]
  apply matrixCoeff_ext
  intro m n
  rw [matrixCoeff_heisenbergEvolve, matrixCoeff_heisenbergEvolve,
    matrixCoeff_heisenbergEvolve, ← mul_assoc, ← Complex.exp_add,
    ← Complex.ofReal_add, hsplit m, hsplit n,
    show τ * (K m + D m - (K n + D n)) = τ * (K m - K n) + τ * (D m - D n) by ring]

/-- A fixed real support shift intertwines the operator with diagonal evolution, with the
corresponding scalar exponential. -/
theorem diagonalEvolution_comp_of_carriesShift
    (energy : Config → ℝ) (q τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hA : Finsupp.CarriesShift energy A q) :
    diagonalEvolution energy τ * A =
      Complex.exp ((τ : ℂ) * (q : ℂ)) • (A * diagonalEvolution energy τ) :=
  diagonalEvolution_mul_of_heisenbergEvolve_eq_smul
    (heisenbergEvolve_eq_smul_of_lie energy q τ A
      (lie_diagonalOperator_of_carriesShift hA))

end Common
end SecondQuantization
