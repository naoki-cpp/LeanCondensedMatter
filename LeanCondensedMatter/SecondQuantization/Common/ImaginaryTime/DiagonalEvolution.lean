import LeanCondensedMatter.Math.Analysis.ODE.Linear
import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra
import LeanCondensedMatter.SecondQuantization.Common.Algebra.OccupationBasis
import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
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

/-- Heisenberg and interaction pictures on any invariant complex vector space.
Take the propagator of the full or free generator respectively. -/
noncomputable def heisenbergEvolve {E : Type*} [AddCommGroup E] [Module ℂ E]
    (U : ℝ → E ≃ₗ[ℂ] E) (τ : ℝ) : Module.End ℂ E ≃ₐ[ℂ] Module.End ℂ E :=
  (U τ).conjAlgEquiv ℂ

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

/-- A finite ordered product of eigenoperators evolves with the sum of their energy shifts.
The operators need not commute, and the number of factors is arbitrary. -/
theorem heisenbergEvolve_prod_ofFn_eq_smul
    {B : Type*} [Ring B] [Algebra ℂ B] (α : B ≃ₐ[ℂ] B) (τ : ℝ) {n : ℕ}
    (A : Fin n → B)
    (δ : Fin n → ℝ)
    (h : ∀ i, α (A i) =
      Complex.exp ((τ : ℂ) * (δ i : ℂ)) • A i) :
    α (List.ofFn A).prod =
      Complex.exp ((τ : ℂ) * ((∑ i, δ i : ℝ) : ℂ)) • (List.ofFn A).prod := by
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, h]
  rw [ScalarExchange.prod_ofFn_smul, ← Complex.exp_sum, ← Finset.mul_sum]
  push_cast
  rfl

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
      sequenceTimeFactor f q τ • orderedOperatorProduct A q := by
  simp only [sequenceInteractionPicture, interactionPicture, sequenceTimeFactor,
    orderedOperatorProduct, h]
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

section

variable {Mode : Type*} [DecidableEq Mode] [OccupationBasis Mode Config] {s : Statistics}
    (a : ExchangeAlgebra s Mode (Module.End ℂ (AlgebraicFock Config)))
    (hN : ∀ i, a.create i * a.annihilate i = Finsupp.diagonalOperator
      (fun n : Config => (OccupationBasis.occupation n i : ℂ)))

include hN in
/-- Energy raised by creation, derived from the exchange relations. -/
theorem ExchangeAlgebra.carriesShift_create (ε : Mode → ℝ) (j : Mode) :
    Finsupp.CarriesShift (occupationEnergy ε) (a.create j) (ε j) := by
  simpa only [one_mul] using carriesShift_occupationEnergy ε j 1 (a.create j) (by
    intro i
    rw [← hN i]
    rw [Ring.lie_def]
    rw [a.number_create]
    split <;> simp)

include hN in
/-- Energy lowered by annihilation, derived from the exchange relations. -/
theorem ExchangeAlgebra.carriesShift_annihilate (ε : Mode → ℝ) (j : Mode) :
    Finsupp.CarriesShift (occupationEnergy ε) (a.annihilate j) (-ε j) := by
  simpa only [neg_one_mul] using carriesShift_occupationEnergy ε j (-1) (a.annihilate j) (by
    intro i
    rw [← hN i]
    rw [Ring.lie_def]
    rw [a.number_annihilate]
    split <;> simp)

end

/-- A real energy shift gives the free Hamiltonian commutator on the algebraic domain. -/
theorem lie_diagonalOperator_of_carriesShift {energy : Config → ℝ} {q : ℝ}
    {A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config}
    (h : Finsupp.CarriesShift energy A q) :
    ⁅Finsupp.diagonalOperator (fun n => (energy n : ℂ)), A⁆ = (q : ℂ) • A :=
  (Finsupp.carriesShift_iff_lie_diagonalOperator (fun n => (energy n : ℂ)) A _).mp
    (h.map Complex.ofRealHom.toAddMonoidHom)

/-- On an invariant algebraic domain it suffices to differentiate scalar matrix
elements. Neither the generator nor the observable needs an operator norm. -/
theorem eval_evolve_of_lie {B : Type*} [Ring B] [Algebra ℂ B]
    (α : ℝ → B ≃ₐ[ℂ] B) (K A : B) (φ : B →ₗ[ℂ] ℂ) (q : ℂ)
    (h0 : α 0 A = A) (hA : ⁅K, A⁆ = q • A)
    (hd : ∀ t, HasDerivAt (fun s => φ (α s A)) (φ (α t ⁅K, A⁆)) t) (τ : ℝ) :
    φ (α τ A) = Complex.exp ((τ : ℂ) * q) * φ A := by
  have h (t : ℝ) : HasDerivAt (fun s => φ (α s A)) (q • φ (α t A)) t := by
    simpa only [hA, map_smul] using hd t
  simpa only [h0, Complex.real_smul, Complex.exp_eq_exp_ℂ, smul_eq_mul] using
    NormedSpace.eq_exp_smul_initial_of_hasDerivAt q (fun s => φ (α s A)) h τ

/-- The weak Heisenberg equation on the finite-support domain, with arbitrary
configuration set and no bound on the energy function. -/
theorem hasDerivAt_matrixCoeff_heisenbergEvolve (energy : Config → ℝ)
    (A : Module.End ℂ (AlgebraicFock Config)) (m n : Config) (t : ℝ) :
    HasDerivAt (fun s => matrixCoeff (heisenbergEvolve (diagonalEvolutionEquiv energy) s A) m n)
      (matrixCoeff (heisenbergEvolve (diagonalEvolutionEquiv energy) t
        ⁅Finsupp.diagonalOperator (fun i => (energy i : ℂ)), A⁆) m n) t := by
  have he : matrixCoeff ⁅Finsupp.diagonalOperator (fun i => (energy i : ℂ)), A⁆ m n =
      ((energy m : ℂ) - energy n) * matrixCoeff A m n := by
    unfold matrixCoeff basisState
    rw [← lie_skew, LinearMap.neg_apply, Finsupp.neg_apply,
      Finsupp.lie_diagonalOperator_single_apply, ← neg_mul, neg_sub]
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
