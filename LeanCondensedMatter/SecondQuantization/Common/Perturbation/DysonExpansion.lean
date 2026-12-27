import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Finite-order Dyson coefficients

For a diagonal unperturbed Hamiltonian and an algebraic interaction, every finite Dyson order reaches only
finitely many configurations from a fixed basis state. This finite reachable support defines the
statistics-independent recursion

`D₀(τ) = id`,  `Dₙ₊₁(τ) = -∫ σ in 0..τ, V_I(σ) ∘ Dₙ(σ)`

coefficientwise on arbitrary configuration types.

The construction is algebraic and finite-order. It does not assume boundedness, completed-space
Bochner integrability, convergence of the infinite Dyson series, or identification with an operator
exponential. For finite configuration types, the same coefficients satisfy the coefficientwise
operator-integral equation.

For each nonempty sequence, coordinate zero is the outermost integration variable and its
operator is the leftmost factor. For negative endpoints the iterated integrals are oriented;
coordinate zero need not be the largest time.
-/

namespace SecondQuantization
namespace Common

variable {Config : Type*}

/-- Applying an interaction-picture insertion to a vector supported at one reachable order produces
only configurations reachable at the next order. -/
theorem support_interactionPicture_apply_subset_reachableSupport_succ
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (τ : ℝ) (order : ℕ) (n : Config) (x : AlgebraicFock Config)
    (hx : x.support ⊆ Finsupp.reachableSupport V order n) :
    (interactionPicture energy V τ x).support ⊆ Finsupp.reachableSupport V (order + 1) n :=
  Finsupp.support_apply_subset_reachableSupport_succ (interactionPicture energy V τ) V
    (fun k => (support_interactionPicture_basisState energy V τ k).subset) order n x hx

/-- The canonical finite-order Dyson coefficient on an arbitrary configuration type.
Each successor integrates the individual matrix coordinates on its finite reachable support. -/
noncomputable def dysonCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    ℕ → ℝ → (AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
  | 0, _ => LinearMap.id
  | order + 1, τ =>
      Finsupp.lift (AlgebraicFock Config) ℂ Config (fun n =>
        -(Finsupp.indicator (Finsupp.reachableSupport V (order + 1) n) fun m _ =>
          ∫ σ in (0 : ℝ)..τ,
            interactionPicture energy V σ (dysonCoeff energy V order σ (basisState n)) m))

@[simp]
theorem dysonCoeff_zero (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    dysonCoeff energy V 0 τ = LinearMap.id := rfl

private theorem dysonCoeff_succ_basisState (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (n : Config) :
    dysonCoeff energy V (order + 1) τ (basisState n) =
      -(Finsupp.indicator (Finsupp.reachableSupport V (order + 1) n) fun m _ =>
        ∫ σ in (0 : ℝ)..τ,
          interactionPicture energy V σ (dysonCoeff energy V order σ (basisState n)) m) := by
  rw [dysonCoeff]
  simp [basisState, Finsupp.lift_apply, Finsupp.sum_single_index]

/-- Every finite-order operator column is supported in the corresponding reachable set. -/
theorem support_dysonCoeff_basisState_subset_reachableSupport (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (n : Config) :
    (dysonCoeff energy V order τ (basisState n)).support ⊆ Finsupp.reachableSupport V order n := by
  cases order with
  | zero => simp [basisState, Finsupp.reachableSupport]
  | succ order =>
      rw [dysonCoeff_succ_basisState]
      rw [Finsupp.support_neg]
      apply Finsupp.support_indicator_subset

/-- Matrix-coordinate form of the recursive Dyson equation on a basis input. -/
theorem dysonCoeff_succ_basisState_apply (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (m n : Config) :
    dysonCoeff energy V (order + 1) τ (basisState n) m =
      - ∫ σ in (0 : ℝ)..τ,
          interactionPicture energy V σ
            (dysonCoeff energy V order σ (basisState n)) m := by
  rw [dysonCoeff_succ_basisState, Finsupp.neg_apply]
  by_cases hm : m ∈ Finsupp.reachableSupport V (order + 1) n
  · rw [Finsupp.indicator_of_mem hm]
  · rw [Finsupp.indicator_of_notMem hm]
    have hzero (σ : ℝ) :
        interactionPicture energy V σ (dysonCoeff energy V order σ (basisState n)) m = 0 :=
      Finsupp.notMem_support_iff.mp fun h => hm
        (support_interactionPicture_apply_subset_reachableSupport_succ energy V σ order n _
          (support_dysonCoeff_basisState_subset_reachableSupport energy V order σ n) h)
    simp only [hzero, intervalIntegral.integral_zero]

private theorem continuous_matrixCoeff_dysonCoeff_and_mul
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (order : ℕ) :
    (∀ m n, Continuous (fun τ : ℝ => matrixCoeff (dysonCoeff energy V order τ) m n)) ∧
      (∀ m n, Continuous (fun τ : ℝ => matrixCoeff
        (interactionPicture energy V τ * dysonCoeff energy V order τ) m n)) := by
  induction order with
  | zero =>
      refine ⟨fun _ _ => continuous_const, fun m n => ?_⟩
      simpa only [dysonCoeff_zero, ← Module.End.one_eq_id, mul_one] using
        continuous_matrixCoeff_interactionPicture energy V m n
  | succ order ih =>
      have hc (m n : Config) :
          Continuous (fun τ : ℝ => matrixCoeff (dysonCoeff energy V (order + 1) τ) m n) := by
        simp only [matrixCoeff, dysonCoeff_succ_basisState_apply]
        exact (intervalIntegral.continuous_primitive (ih.2 m n).intervalIntegrable 0).neg
      refine ⟨hc, fun m n => ?_⟩
      let S := Finsupp.reachableSupport V (order + 1) n
      refine (continuous_finsetSum S (fun j _ =>
        (continuous_matrixCoeff_interactionPicture energy V m j).mul (hc j n))).congr ?_
      intro τ
      exact (Finsupp.linearMap_apply_eq_finsetSum_of_support_subset
        (interactionPicture energy V τ) (dysonCoeff energy V (order + 1) τ (basisState n)) S
        (support_dysonCoeff_basisState_subset_reachableSupport energy V (order + 1) τ n) m).symm

/-- Every matrix coefficient of a finite-order Dyson coefficient is continuous in imaginary time,
without requiring a finite ambient configuration type. -/
theorem continuous_matrixCoeff_dysonCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (order : ℕ) (m n : Config) :
    Continuous (fun τ : ℝ => matrixCoeff (dysonCoeff energy V order τ) m n) :=
  (continuous_matrixCoeff_dysonCoeff_and_mul energy V order).1 m n

/-- Each matrix coefficient of the Dyson recursion integrand is continuous. The column only
uses the finite reachable support at this order; the configuration type may be infinite. -/
theorem continuous_matrixCoeff_interactionPicture_mul_dysonCoeff
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (m n : Config) :
    Continuous (fun τ : ℝ =>
      matrixCoeff (interactionPicture energy V τ * dysonCoeff energy V order τ) m n) :=
  (continuous_matrixCoeff_dysonCoeff_and_mul energy V order).2 m n

/-! ## Finite sums with scalar interaction-picture evolution -/

section SequenceExpansion

variable {Label : Type*}

/-- Scalar ordered-simplex coefficient of a fixed sequence. -/
noncomputable def dysonSequenceCoeff {n : ℕ}
    (f : Label → ℝ → ℂ) (g : Label → ℂ) (q : Fin n → Label) (t : ℝ) : ℂ :=
  ((-1 : ℂ) ^ n * ∏ i, g (q i)) *
    intervalIntegral.orderedSimplexIntegral n t (sequenceTimeFactor f q)

private theorem continuous_dysonSequenceCoeff {n : ℕ}
    (f : Label → ℝ → ℂ) (g : Label → ℂ) (hf : ∀ q, Continuous (f q))
    (q : Fin n → Label) : Continuous (dysonSequenceCoeff f g q) := by
  unfold dysonSequenceCoeff
  exact continuous_const.mul
    (intervalIntegral.continuous_orderedSimplexIntegral_of_continuous n id
      (fun (_ : ℝ) τ => sequenceTimeFactor f q τ) continuous_id
      ((continuous_sequenceTimeFactor f hf q).comp continuous_snd))

/-- Prepending a vertex gives the outer-time recursion for a fixed-sequence Dyson coefficient. -/
private theorem dysonSequenceCoeff_cons {n : ℕ}
    (f : Label → ℝ → ℂ) (g : Label → ℂ)
    (q0 : Label) (q : Fin n → Label) (t : ℝ) :
    dysonSequenceCoeff f g (Fin.cons q0 q) t =
      -∫ σ in (0 : ℝ)..t,
        (g q0 * f q0 σ) *
          dysonSequenceCoeff f g q σ := by
  simp only [dysonSequenceCoeff, intervalIntegral.orderedSimplexIntegral_succ,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro σ _
  have hfactor : (fun rest : Fin n → ℝ =>
      sequenceTimeFactor f (Fin.cons q0 q) (Fin.cons σ rest)) =
      fun rest => f q0 σ * sequenceTimeFactor f q rest := by
    funext rest
    simp [sequenceTimeFactor, Fin.prod_univ_succ]
  dsimp only
  rw [hfactor, intervalIntegral.orderedSimplexIntegral_smul]
  ring

/-- If the interaction-picture operator is a finite sum of fixed operators with
continuous scalar coefficients, every finite Dyson coefficient expands into ordered
sequences of those operators. Neither the label type nor the operators need describe
quartic vertices, and the configuration type need not be finite. -/
theorem dysonCoeff_eq_sum_sequences [Fintype Label]
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (f : Label → ℝ → ℂ) (g : Label → ℂ) (hf : ∀ q, Continuous (f q))
    (hV : ∀ τ, interactionPicture energy V τ = ∑ q, (g q * f q τ) • A q) :
    ∀ (n : ℕ) (t : ℝ), dysonCoeff energy V n t =
      ∑ q : Fin n → Label, dysonSequenceCoeff f g q t • orderedOperatorProduct A q := by
  classical
  intro n
  induction n with
  | zero =>
      intro t
      rw [dysonCoeff_zero]
      have huniq : Unique (Fin 0 → Label) := Pi.uniqueOfIsEmpty _
      rw [Fintype.sum_unique]
      simp [dysonSequenceCoeff, orderedOperatorProduct, sequenceTimeFactor,
        Module.End.one_eq_id]
  | succ n ih =>
      intro t
      -- Reindex in the endomorphism algebra before taking matrix coefficients.
      have hcomp (σ : ℝ) :
          interactionPicture energy V σ * dysonCoeff energy V n σ =
            ∑ q : Fin (n + 1) → Label,
              ((g (q 0) * f (q 0) σ) * dysonSequenceCoeff f g (Fin.tail q) σ) •
                orderedOperatorProduct A q := by
        rw [hV σ, ih σ, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Label)) _ _ ?_
        intro p
        rw [smul_mul_smul_comm]
        simp only [orderedOperatorProduct, List.ofFn_succ, List.prod_cons]
        rfl
      apply matrixCoeff_ext
      intro m k
      change dysonCoeff energy V (n + 1) t (basisState k) m = _
      rw [dysonCoeff_succ_basisState_apply]
      change -∫ σ in (0 : ℝ)..t,
          matrixCoeffLinear m k (interactionPicture energy V σ * dysonCoeff energy V n σ) =
        matrixCoeffLinear m k _
      simp only [hcomp, map_sum, map_smul, smul_eq_mul, matrixCoeffLinear_apply]
      rw [intervalIntegral.integral_finsetSum, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun q _ => ?_
        have hcoeff := dysonSequenceCoeff_cons f g (q 0) (Fin.tail q) t
        rw [Fin.cons_self_tail] at hcoeff
        rw [intervalIntegral.integral_mul_const, hcoeff, neg_mul]
      · intro q _
        exact (((continuous_const.mul (hf (q 0))).mul
          (continuous_dysonSequenceCoeff f g hf (Fin.tail q))).mul
          continuous_const).intervalIntegrable 0 t

/-- Finite scalar-weighted sums of eigenoperators satisfy the sequence expansion. -/
theorem dysonCoeff_sum_smul_eq_sum_sequences [Fintype Label]
    (energy : Config → ℝ) (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (f : Label → ℝ → ℂ) (g : Label → ℂ) (hf : ∀ a, Continuous (f a))
    (h : ∀ τ a, heisenbergEvolve (diagonalEvolutionEquiv energy) τ (A a) = f a τ • A a) :
    ∀ (n : ℕ) (t : ℝ), dysonCoeff energy (∑ a, g a • A a) n t =
      ∑ q : Fin n → Label, dysonSequenceCoeff f g q t • orderedOperatorProduct A q := by
  refine dysonCoeff_eq_sum_sequences energy _ A f g hf ?_
  intro τ
  change heisenbergEvolve (diagonalEvolutionEquiv energy) τ (∑ a, g a • A a) = _
  simp only [map_sum, map_smul, h, smul_smul]

/-- A finitely supported sum of eigenoperators has the same sequence expansion,
without requiring a finite ambient label type. -/
theorem dysonCoeff_finset_sum_smul_eq_sum_sequences
    (energy : Config → ℝ) (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (support : Finset Label) (f : Label → ℝ → ℂ) (g : Label → ℂ)
    (hf : ∀ a, Continuous (f a))
    (h : ∀ τ a, heisenbergEvolve (diagonalEvolutionEquiv energy) τ (A a) = f a τ • A a) :
    ∀ (n : ℕ) (t : ℝ), dysonCoeff energy (∑ a ∈ support, g a • A a) n t =
      ∑ q : Fin n → ↥support, dysonSequenceCoeff f g (fun i => (q i : Label)) t •
        orderedOperatorProduct A (fun i => (q i : Label)) := by
  classical
  rw [Finset.sum_subtype support (fun _ => Iff.rfl) (fun a => g a • A a)]
  exact dysonCoeff_sum_smul_eq_sum_sequences energy
    (fun a : ↥support => A a) (fun a : ↥support => f a) (fun a : ↥support => g a)
    (fun a => hf a) (fun τ a => h τ a)

end SequenceExpansion

end Common
end SecondQuantization
