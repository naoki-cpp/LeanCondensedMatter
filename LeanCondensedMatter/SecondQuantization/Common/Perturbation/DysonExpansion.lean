import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteOperatorIntegral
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
exponential. Each integral uses the reachable support of its input column.

For each nonempty sequence, coordinate zero is the outermost integration variable and its
operator is the leftmost factor. For negative endpoints the iterated integrals are oriented;
coordinate zero need not be the largest time.
-/

namespace SecondQuantization
namespace Common

variable {Config : Type*}

-- The induction invariant supplies integrability *before* the next integral is formed.
-- Finite column support turns left multiplication into a fixed finite sum.
private theorem continuous_interaction_mul (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    {D : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config} {S : Config → Finset Config}
    (hs : ∀ t n, (D t (basisState n)).support ⊆ S n)
    (hc : ∀ m n, Continuous (fun t => matrixCoeff (D t) m n)) (m n : Config) :
    Continuous (fun t => matrixCoeff (interactionPicture energy V t * D t) m n) := by
  refine (continuous_finsetSum (S n) (fun j _ =>
    (continuous_matrixCoeff_interactionPicture energy V m j).mul (hc j n))).congr ?_
  intro t
  exact (Finsupp.linearMap_apply_eq_finsetSum_of_support_subset
    (interactionPicture energy V t) (D t (basisState n)) (S n) (hs t n) m).symm

private noncomputable def dysonFamily (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (k : ℕ) :
    {D : ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config //
      (∀ t n, (D t (basisState n)).support ⊆ Finsupp.reachableSupport V k n) ∧
      ∀ m n, Continuous (fun t => matrixCoeff (D t) m n)} := by
  induction k with
  | zero =>
      exact ⟨fun _ => LinearMap.id, fun _ _ => by simp [basisState, Finsupp.reachableSupport],
        fun _ _ => continuous_const⟩
  | succ k prev =>
      let F := fun t => interactionPicture energy V t * prev.val t
      have hc : ∀ m n, Continuous (fun t => matrixCoeff (F t) m n) :=
        continuous_interaction_mul energy V prev.property.1 prev.property.2
      have hs (t : ℝ) (n : Config) :
          (F t (basisState n)).support ⊆ Finsupp.reachableSupport V (k + 1) n :=
        Finsupp.support_apply_subset_reachableSupport_succ (interactionPicture energy V t) V
          (fun j => (support_interactionPicture_basisState energy V t j).subset)
          k n _ (prev.property.1 t n)
      refine ⟨fun t => -operatorIntervalIntegralOn (Finsupp.reachableSupport V (k + 1)) F 0 t
        (fun m n => (hc m n).intervalIntegrable 0 t), ?_, ?_⟩
      · intro t n
        rw [LinearMap.neg_apply, operatorIntervalIntegralOn_basisState, Finsupp.support_neg]
        apply Finsupp.support_indicator_subset
      · intro m n
        refine (intervalIntegral.continuous_primitive
          (μ := MeasureTheory.volume) (hc m n).intervalIntegrable 0).neg.congr ?_
        intro t
        exact congrArg Neg.neg (matrixCoeff_operatorIntervalIntegralOn
          (fun i j => (hc i j).intervalIntegrable 0 t) (fun s _ => hs s) m n).symm

/-- Finite-order Dyson coefficient on an arbitrary configuration type. Each step
integrates continuous matrix coordinates on the finite reachable support. -/
noncomputable def dysonCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (k : ℕ) :
    ℝ → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  (dysonFamily energy V k).val

@[simp]
theorem dysonCoeff_zero (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    dysonCoeff energy V 0 τ = LinearMap.id := rfl

/-- Every finite-order operator column is supported in the corresponding reachable set. -/
theorem support_dysonCoeff_basisState_subset_reachableSupport (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (n : Config) :
    (dysonCoeff energy V order τ (basisState n)).support ⊆ Finsupp.reachableSupport V order n :=
  (dysonFamily energy V order).property.1 τ n

/-- Each matrix entry is continuous without any finiteness assumption on the ambient space. -/
theorem continuous_matrixCoeff_dysonCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (order : ℕ) (m n : Config) :
    Continuous (fun τ : ℝ => matrixCoeff (dysonCoeff energy V order τ) m n) :=
  (dysonFamily energy V order).property.2 m n

/-- Continuity of the integrand follows from the uniform column support at this order. -/
theorem continuous_matrixCoeff_interactionPicture_mul_dysonCoeff
    (energy : Config → ℝ) (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (m n : Config) :
    Continuous (fun τ : ℝ =>
      matrixCoeff (interactionPicture energy V τ * dysonCoeff energy V order τ) m n) :=
  continuous_interaction_mul energy V (support_dysonCoeff_basisState_subset_reachableSupport energy V order)
    (continuous_matrixCoeff_dysonCoeff energy V order) m n

theorem dysonCoeff_succ (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (order : ℕ) (τ : ℝ) :
    dysonCoeff energy V (order + 1) τ =
      -operatorIntervalIntegralOn (Finsupp.reachableSupport V (order + 1))
        (fun σ => interactionPicture energy V σ * dysonCoeff energy V order σ) 0 τ
        (fun m n =>
          (continuous_matrixCoeff_interactionPicture_mul_dysonCoeff energy V order m n).intervalIntegrable 0 τ) := rfl

theorem support_interactionPicture_mul_dysonCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (order : ℕ) (σ : ℝ) (n : Config) :
    ((interactionPicture energy V σ * dysonCoeff energy V order σ) (basisState n)).support ⊆
      Finsupp.reachableSupport V (order + 1) n :=
  Finsupp.support_apply_subset_reachableSupport_succ (interactionPicture energy V σ) V
    (fun k => (support_interactionPicture_basisState energy V σ k).subset) order n _
    (support_dysonCoeff_basisState_subset_reachableSupport energy V order σ n)

/-- Matrix-coordinate form of the recursive Dyson equation on a basis input. -/
theorem dysonCoeff_succ_basisState_apply (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (m n : Config) :
    dysonCoeff energy V (order + 1) τ (basisState n) m =
      - ∫ σ in (0 : ℝ)..τ,
          matrixCoeff (interactionPicture energy V σ * dysonCoeff energy V order σ) m n := by
  rw [dysonCoeff_succ, LinearMap.neg_apply, Finsupp.neg_apply]
  exact congrArg Neg.neg (matrixCoeff_operatorIntervalIntegralOn
    (F := fun σ => interactionPicture energy V σ * dysonCoeff energy V order σ)
    (S := Finsupp.reachableSupport V (order + 1)) (a := 0) (b := τ)
    (fun i j => (continuous_matrixCoeff_interactionPicture_mul_dysonCoeff energy V order i j).intervalIntegrable 0 τ)
    (fun σ _ => support_interactionPicture_mul_dysonCoeff energy V order σ) m n)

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
    (hf : ∀ a, Continuous (f a)) (q0 : Label) (q : Fin n → Label) (t : ℝ) :
    dysonSequenceCoeff f g (Fin.cons q0 q) t =
      -∫ σ in (0 : ℝ)..t,
        (g q0 * f q0 σ) *
          dysonSequenceCoeff f g q σ := by
  have hboundary := (intervalIntegral.Continuous.measurableLocallyBounded
    (continuous_sequenceTimeFactor f hf (Fin.cons q0 q))).intervalIntegrable_orderedSimplexIntegral_boundary t
  have _hi := (((continuous_const (y := g q0)).mul (hf q0)).mul
    (continuous_dysonSequenceCoeff f g hf q)).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  conv_lhs => unfold dysonSequenceCoeff
  simp only [intervalIntegral.orderedSimplexIntegral_succ n t
      (sequenceTimeFactor f (Fin.cons q0 q)) hboundary,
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
  have htime := intervalIntegral.Continuous.measurableLocallyBounded (continuous_sequenceTimeFactor f hf q)
  rw [hfactor, intervalIntegral.orderedSimplexIntegral_smul n σ (f q0 σ) _ htime, dysonSequenceCoeff]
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
      ∑ q : Fin n → Label, dysonSequenceCoeff f g q t • (List.ofFn fun i => A (q i)).prod := by
  classical
  intro n
  induction n with
  | zero =>
      intro t
      rw [dysonCoeff_zero]
      have huniq : Unique (Fin 0 → Label) := Pi.uniqueOfIsEmpty _
      rw [Fintype.sum_unique]
      simp [dysonSequenceCoeff, sequenceTimeFactor,
        Module.End.one_eq_id]
  | succ n ih =>
      intro t
      -- Reindex in the endomorphism algebra before taking matrix coefficients.
      have hcomp (σ : ℝ) :
          interactionPicture energy V σ * dysonCoeff energy V n σ =
            ∑ q : Fin (n + 1) → Label,
              ((g (q 0) * f (q 0) σ) * dysonSequenceCoeff f g (Fin.tail q) σ) •
                (List.ofFn fun i => A (q i)).prod := by
        rw [hV σ, ih σ, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Label)) _ _ ?_
        intro p
        rw [smul_mul_smul_comm]
        simp only [List.ofFn_succ, List.prod_cons]
        rfl
      apply matrixCoeff_ext
      intro m k
      change dysonCoeff energy V (n + 1) t (basisState k) m = _
      rw [dysonCoeff_succ_basisState_apply]
      have _hi := (continuous_matrixCoeff_interactionPicture_mul_dysonCoeff energy V n m k).intervalIntegrable
        (μ := MeasureTheory.volume) 0 t
      have _hlinear : IntervalIntegrable (fun σ =>
          matrixCoeffLinear m k (interactionPicture energy V σ * dysonCoeff energy V n σ))
          MeasureTheory.volume 0 t := _hi
      change -∫ σ in (0 : ℝ)..t,
          matrixCoeffLinear m k (interactionPicture energy V σ * dysonCoeff energy V n σ) =
        matrixCoeffLinear m k _
      have hscalar (q : Fin (n + 1) → Label) : IntervalIntegrable (fun σ =>
          g (q 0) * f (q 0) σ * dysonSequenceCoeff f g (Fin.tail q) σ) MeasureTheory.volume 0 t :=
        ((continuous_const.mul (hf (q 0))).mul
          (continuous_dysonSequenceCoeff f g hf (Fin.tail q))).intervalIntegrable 0 t
      have hq (q : Fin (n + 1) → Label) : IntervalIntegrable (fun σ =>
          g (q 0) * f (q 0) σ * dysonSequenceCoeff f g (Fin.tail q) σ *
            matrixCoeff (List.ofFn fun i => A (q i)).prod m k) MeasureTheory.volume 0 t :=
        (hscalar q).mul_const _
      have _hsum : IntervalIntegrable (fun σ => ∑ q : Fin (n + 1) → Label,
          g (q 0) * f (q 0) σ * dysonSequenceCoeff f g (Fin.tail q) σ *
            matrixCoeff (List.ofFn fun i => A (q i)).prod m k) MeasureTheory.volume 0 t := by
        exact ⟨MeasureTheory.integrable_finsetSum _ (fun q _ => (hq q).1),
          MeasureTheory.integrable_finsetSum _ (fun q _ => (hq q).2)⟩
      simp only [hcomp, map_sum, map_smul, smul_eq_mul, matrixCoeffLinear_apply]
      rw [intervalIntegral.integral_finsetSum, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun q _ => ?_
        have hcoeff := dysonSequenceCoeff_cons f g hf (q 0) (Fin.tail q) t
        rw [Fin.cons_self_tail] at hcoeff
        rw [intervalIntegral.integral_mul_const, hcoeff, neg_mul]
      · exact fun q _ => hq q

/-- Finite scalar-weighted sums of eigenoperators satisfy the sequence expansion. -/
theorem dysonCoeff_sum_smul_eq_sum_sequences [Fintype Label]
    (energy : Config → ℝ) (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (f : Label → ℝ → ℂ) (g : Label → ℂ) (hf : ∀ a, Continuous (f a))
    (h : ∀ τ a, heisenbergEvolve (diagonalEvolutionEquiv energy) τ (A a) = f a τ • A a) :
    ∀ (n : ℕ) (t : ℝ), dysonCoeff energy (∑ a, g a • A a) n t =
      ∑ q : Fin n → Label, dysonSequenceCoeff f g q t • (List.ofFn fun i => A (q i)).prod := by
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
        (List.ofFn fun i => A (q i : Label)).prod := by
  classical
  rw [Finset.sum_subtype support (fun _ => Iff.rfl) (fun a => g a • A a)]
  exact dysonCoeff_sum_smul_eq_sum_sequences energy
    (fun a : ↥support => A a) (fun a : ↥support => f a) (fun a : ↥support => g a)
    (fun a => hf a) (fun τ a => h τ a)

end SequenceExpansion

end Common
end SecondQuantization
