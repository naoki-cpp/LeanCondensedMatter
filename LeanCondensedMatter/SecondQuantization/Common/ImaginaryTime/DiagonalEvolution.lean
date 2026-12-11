import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option linter.style.header false
set_option linter.style.openClassical false

/-!
# Imaginary-time evolution under a diagonal free Hamiltonian

For any configuration type `Config` and real energy function `energy : Config → ℝ`, this module
defines the basis-diagonal evolution

`|n⟩ ↦ exp(τ E(n)) |n⟩`

on `AlgebraicFock Config`. It proves the one-parameter composition law, mutual inversion of
positive and negative imaginary times, and the algebraic Heisenberg evolution
`A(τ) = e^{τH₀} A e^{-τH₀}`.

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
  apply linearMap_ext_basisState
  intro c
  simp [diagonalEvolution_basisState, Module.End.one_eq_id]

/-- **The one-parameter semigroup law**, `e^{τH₀} e^{τ'H₀} = e^{(τ+τ')H₀}`. -/
theorem diagonalEvolution_add (energy : Config → ℝ) (τ τ' : ℝ) :
    diagonalEvolution energy τ * diagonalEvolution energy τ' =
      diagonalEvolution energy (τ + τ') := by
  rw [diagonalEvolution, diagonalEvolution, diagonalEvolution, ← map_mul]
  congr 1
  funext c
  rw [Pi.mul_apply, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **`e^{τH₀}` and `e^{-τH₀}` are mutually inverse.** -/
@[simp]
theorem diagonalEvolution_comp_neg (energy : Config → ℝ) (τ : ℝ) :
    diagonalEvolution energy τ * diagonalEvolution energy (-τ) = 1 := by
  rw [diagonalEvolution_add]
  simp

@[simp]
theorem diagonalEvolution_neg_comp (energy : Config → ℝ) (τ : ℝ) :
    diagonalEvolution energy (-τ) * diagonalEvolution energy τ = 1 := by
  rw [diagonalEvolution_add]
  simp

/-- Diagonal evolution as a linear automorphism, with inverse parameter `-τ`. -/
noncomputable def diagonalEvolutionEquiv (energy : Config → ℝ) (τ : ℝ) :
    AlgebraicFock Config ≃ₗ[ℂ] AlgebraicFock Config where
  __ := diagonalEvolution energy τ
  invFun := diagonalEvolution energy (-τ)
  left_inv x := by
    change (diagonalEvolution energy (-τ) * diagonalEvolution energy τ) x = x
    rw [diagonalEvolution_neg_comp]
    rfl
  right_inv x := by
    change (diagonalEvolution energy τ * diagonalEvolution energy (-τ)) x = x
    rw [diagonalEvolution_comp_neg]
    rfl

/-! ## Algebraic Heisenberg-type evolution of a general operator -/

/-- **The algebraic imaginary-time (Heisenberg-type) evolution of operators under the diagonal
free Hamiltonian**, bundled as Mathlib's canonical conjugation algebra equivalence. Applying it to
`A` gives `A(τ) := e^{τH₀} A e^{-τH₀}`. This is an algebraic-Fock construction, not a
completed-Hilbert-space operator exponential. -/
noncomputable def heisenbergEvolve (energy : Config → ℝ) (τ : ℝ) :
    (AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) ≃ₐ[ℂ]
      (AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :=
  (diagonalEvolutionEquiv energy τ).conjAlgEquiv ℂ

/-- Unbundled composition formula for diagonal Heisenberg conjugation. -/
theorem heisenbergEvolve_eq_comp (energy : Config → ℝ) (τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    heisenbergEvolve energy τ A =
      diagonalEvolution energy τ * (A * diagonalEvolution energy (-τ)) := by
  apply LinearMap.ext
  intro x
  rfl

/-- A finite ordered product of eigenoperators evolves with the sum of their energy shifts.
The operators need not commute, and the number of factors is arbitrary. -/
theorem heisenbergEvolve_prod_ofFn_eq_smul
    (energy : Config → ℝ) (τ : ℝ) {n : ℕ}
    (A : Fin n → (AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (δ : Fin n → ℝ)
    (h : ∀ i, heisenbergEvolve energy τ (A i) =
      Complex.exp ((τ : ℂ) * (δ i : ℂ)) • A i) :
    heisenbergEvolve energy τ (List.ofFn A).prod =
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
      if m = n then Complex.exp ((τ * energy n : ℝ) : ℂ) else 0 := by
  simpa only [diagonalEvolution] using
    matrixCoeff_diagonalOperator (fun c => Complex.exp ((τ * energy c : ℝ) : ℂ)) m n

/-- Left composition by a diagonal evolution rescales a matrix coefficient by the output
configuration's exponential weight. -/
theorem matrixCoeff_diagonalEvolution_comp
    (energy : Config → ℝ) (τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (m n : Config) :
    matrixCoeff (diagonalEvolution energy τ * A) m n =
      Complex.exp ((τ * energy m : ℝ) : ℂ) * matrixCoeff A m n := by
  rw [matrixCoeff, Module.End.mul_eq_comp, LinearMap.comp_apply, diagonalEvolution, Finsupp.diagonalOperator_apply]
  rfl

/-- **`heisenbergEvolve`'s matrix coefficients**: `A(τ)`'s `(m, n)` entry is `A`'s own `(m, n)`
entry, rescaled by `exp(τ(energy m - energy n))` — the interaction-picture matrix-coefficient
formula, for an arbitrary configuration type. -/
theorem matrixCoeff_heisenbergEvolve (energy : Config → ℝ) (τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (m n : Config) :
    matrixCoeff (heisenbergEvolve energy τ A) m n =
      Complex.exp ((τ * (energy m - energy n) : ℝ) : ℂ) * matrixCoeff A m n := by
  rw [heisenbergEvolve_eq_comp, matrixCoeff]
  change ((Finsupp.diagonalOperator (fun c : Config => Complex.exp ((τ * energy c : ℝ) : ℂ)) *
    (A * Finsupp.diagonalOperator (fun c : Config => Complex.exp (((-τ) * energy c : ℝ) : ℂ)))) :
      (Config →₀ ℂ) →ₗ[ℂ] (Config →₀ ℂ)) (Finsupp.single n 1) m =
    Complex.exp ((τ * (energy m - energy n) : ℝ) : ℂ) * A (Finsupp.single n 1) m
  rw [Finsupp.diagonalOperator_mul_mul_diagonalOperator_single_apply, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Every basis-diagonal operator is fixed by diagonal Heisenberg evolution. -/
theorem heisenbergEvolve_diagonalOperator (energy : Config → ℝ) (τ : ℝ) (a : Config → ℂ) :
    heisenbergEvolve energy τ (Finsupp.diagonalOperator a) = Finsupp.diagonalOperator a := by
  apply matrixCoeff_ext
  intro m n
  simp only [matrixCoeff_heisenbergEvolve, matrixCoeff_diagonalOperator]
  by_cases h : m = n <;> simp [h]

/-! ## The KMS-type commutation relation, for an operator with a known eigenvalue shift -/

/-- **The KMS-type relation**: if a linear map `C` picks up an exponential eigenvalue-shift factor
`e^{qτ}` under `heisenbergEvolve` (as every `create`/`annihilate` operator does, with `q` the
eigenvalue shift `∓ε_i`), then `e^{τH₀}` and `C` satisfy `e^{τH₀} C = e^{qτ} C e^{τH₀}` — the exact
statistics-agnostic algebraic ingredient the finite-temperature Bloch–de Dominicis theorem's
KMS-rotation step needs (`ĉ_α e^{-βĤ} = e^{-βξ_α} e^{-βĤ} ĉ_α` in the project's physics reference
notes, `quantum-statistical-mechanics.tex`'s "product-of-KMS-state-and-ladder-op"), obtained purely
by rearranging the already-proved semigroup law and mutual inversion
(`diagonalEvolution_neg_comp`) — no new physical input beyond the eigenvalue-shift hypothesis
`hC`, and in particular no dependence on the concrete occupation-state type or exchange statistics.
Both `Fermionic.imaginaryTimeEvolve_annihilate`/`_create` and
`Bosonic.imaginaryTimeEvolve_annihilate`/`_create` supply exactly this hypothesis (with
`q := -ε i`/`q := ε i` respectively), so this single `Common/` lemma gives the KMS relation for
`create`/`annihilate` in both statistics at once. -/
theorem diagonalEvolution_comp_eq_smul_comp_diagonalEvolution
    (energy : Config → ℝ) (τ q : ℝ) (C : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hC : heisenbergEvolve energy τ C = Complex.exp ((q * τ : ℝ) : ℂ) • C) :
    diagonalEvolution energy τ * C =
      Complex.exp ((q * τ : ℝ) : ℂ) • (C * diagonalEvolution energy τ) := by
  have h := congrArg (fun f => f * diagonalEvolution energy τ) hC
  simpa only [heisenbergEvolve_eq_comp, mul_assoc, diagonalEvolution_neg_comp,
    mul_one, smul_mul_assoc] using h


/-! ## Interaction-picture operators -/

/-- The interaction-picture operator for a basis-diagonal free energy. -/
noncomputable def interactionPicture (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  heisenbergEvolve energy τ V

/-- Ordered product of interaction-picture operators at their respective times. -/
noncomputable def sequenceInteractionPicture {Label : Type*} {n : ℕ}
    (energy : Config → ℝ) (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (q : Fin n → Label) (times : Fin n → ℝ) : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  (List.ofFn fun i => interactionPicture energy (A (q i)) (times i)).prod

/-- Scalar evolution factors separate from an ordered interaction-picture product. -/
theorem sequenceInteractionPicture_eq_smul {Label : Type*} {n : ℕ}
    (energy : Config → ℝ) (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (f : Label → ℝ → ℂ)
    (h : ∀ τ a, heisenbergEvolve energy τ (A a) = f a τ • A a)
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
    interactionPicture energy V 0 = V := by
  simp [interactionPicture, heisenbergEvolve_eq_comp]

/-- Diagonal imaginary-time evolution changes coefficients but does not create new output basis
states in a fixed matrix column. -/
theorem support_interactionPicture_basisState_subset (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) (n : Config) :
    (interactionPicture energy V τ (basisState n)).support ⊆
      (V (basisState n)).support := by
  intro m hm
  rw [Finsupp.mem_support_iff] at hm ⊢
  change matrixCoeff (interactionPicture energy V τ) m n ≠ 0 at hm
  change matrixCoeff V m n ≠ 0
  rw [interactionPicture, matrixCoeff_heisenbergEvolve] at hm
  exact fun hzero => hm (by simp [hzero])

/-- Every interaction-picture matrix coefficient is continuous in imaginary time. -/
theorem continuous_matrixCoeff_interactionPicture (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (m n : Config) :
    Continuous (fun τ : ℝ => matrixCoeff (interactionPicture energy V τ) m n) := by
  simp only [interactionPicture, matrixCoeff_heisenbergEvolve]
  fun_prop


/-! ## Energy-shift eigenoperators -/

/-- A fixed real support shift makes an operator an eigenoperator of diagonal Heisenberg evolution. -/
theorem heisenbergEvolve_eq_smul_of_carriesShift
    (energy : Config → ℝ) (q τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hA : Finsupp.CarriesShift energy A q) :
    heisenbergEvolve energy τ A = Complex.exp ((τ : ℂ) * (q : ℂ)) • A := by
  apply matrixCoeff_ext
  intro m n
  rw [matrixCoeff_heisenbergEvolve]
  change Complex.exp ((τ * (energy m - energy n) : ℝ) : ℂ) * matrixCoeff A m n =
    matrixCoeffLinear m n (Complex.exp ((τ : ℂ) * (q : ℂ)) • A)
  rw [map_smul, matrixCoeffLinear_apply]
  by_cases hmn : matrixCoeff A m n = 0
  · simp [hmn]
  · have hshift := hA m n hmn
    have hdiff : energy m - energy n = q := by linarith
    rw [hdiff]
    push_cast
    simp [smul_eq_mul]

/-- Real support-shift eigenoperators satisfy the corresponding KMS-type commutation relation with
the diagonal evolution. -/
theorem diagonalEvolution_comp_of_carriesShift
    (energy : Config → ℝ) (q τ : ℝ)
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hA : Finsupp.CarriesShift energy A q) :
    diagonalEvolution energy τ * A =
      Complex.exp ((τ : ℂ) * (q : ℂ)) • (A * diagonalEvolution energy τ) := by
  have hevol :
      heisenbergEvolve energy τ A = Complex.exp ((q * τ : ℝ) : ℂ) • A := by
    have h := heisenbergEvolve_eq_smul_of_carriesShift energy q τ A hA
    simpa [mul_comm] using h
  have hcomp := diagonalEvolution_comp_eq_smul_comp_diagonalEvolution energy τ q A hevol
  simpa [mul_comm] using hcomp

end Common
end SecondQuantization
