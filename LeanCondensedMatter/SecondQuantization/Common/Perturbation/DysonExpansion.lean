import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.Math.Analysis.Calculus.FinsuppIntegral
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Finite-order Dyson coefficients

For a basis-diagonal free energy and an algebraic interaction, every finite Dyson order reaches only
finitely many configurations from a fixed basis state. This finite reachable support defines the
statistics-independent recursion

`D₀(τ) = id`,  `Dₙ₊₁(τ) = -∫ σ in 0..τ, V_I(σ) ∘ Dₙ(σ)`

coefficientwise on arbitrary configuration types.

The construction is algebraic and finite-order. It does not assume boundedness, completed-space
Bochner integrability, convergence of the infinite Dyson series, or identification with an operator
exponential. For finite configuration types, the same coefficients satisfy the coefficientwise
operator-integral equation.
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
    (support_interactionPicture_basisState_subset energy V τ) order n x hx

private noncomputable def dysonBasis (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    ℕ → ℝ → Config → AlgebraicFock Config
  | 0, _, n => basisState n
  | order + 1, τ, n =>
      - Finsupp.finiteSupportIntervalIntegral (Finsupp.reachableSupport V (order + 1) n)
          (fun σ => interactionPicture energy V σ (dysonBasis energy V order σ n)) 0 τ

private theorem support_dysonBasis_subset_reachableSupport (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    ∀ order τ n, (dysonBasis energy V order τ n).support ⊆ Finsupp.reachableSupport V order n := by
  intro order
  induction order with
  | zero =>
      intro τ n
      simp [dysonBasis, basisState, Finsupp.reachableSupport]
  | succ order ih =>
      intro τ n
      simp only [dysonBasis]
      simpa using Finsupp.support_finiteSupportIntervalIntegral_subset
        (Finsupp.reachableSupport V (order + 1) n)
        (fun σ => interactionPicture energy V σ (dysonBasis energy V order σ n))
        0 τ

/-- The canonical finite-order Dyson coefficient on an arbitrary configuration type. -/
noncomputable def dysonCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (order : ℕ) (τ : ℝ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  Finsupp.lift (AlgebraicFock Config) ℂ Config (dysonBasis energy V order τ)

private theorem dysonCoeff_basisState (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (n : Config) :
    dysonCoeff energy V order τ (basisState n) = dysonBasis energy V order τ n := by
  change Finsupp.lift _ ℂ _ (dysonBasis energy V order τ) (Finsupp.single n 1) = _
  simp [Finsupp.lift_apply, Finsupp.sum_single_index]

@[simp]
theorem dysonCoeff_zero (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (τ : ℝ) :
    dysonCoeff energy V 0 τ = LinearMap.id := by
  apply linearMap_ext_basisState
  intro n
  simp [dysonCoeff_basisState, dysonBasis]

/-- Matrix-coordinate form of the recursive Dyson equation on a basis input. -/
theorem dysonCoeff_succ_basisState_apply (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (m n : Config) :
    dysonCoeff energy V (order + 1) τ (basisState n) m =
      - ∫ σ in (0 : ℝ)..τ,
          interactionPicture energy V σ
            (dysonCoeff energy V order σ (basisState n)) m := by
  simp only [dysonCoeff_basisState]
  simp only [dysonBasis]
  change - Finsupp.finiteSupportIntervalIntegral (Finsupp.reachableSupport V (order + 1) n)
      (fun σ => interactionPicture energy V σ (dysonBasis energy V order σ n))
      0 τ m = _
  rw [Finsupp.finiteSupportIntervalIntegral_apply]
  intro σ
  exact support_interactionPicture_apply_subset_reachableSupport_succ energy V σ order n
    (dysonBasis energy V order σ n)
    (support_dysonBasis_subset_reachableSupport energy V order σ n)

/-- Every finite-order operator column is supported in the corresponding reachable set. -/
theorem support_dysonCoeff_basisState_subset_reachableSupport (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (order : ℕ) (τ : ℝ) (n : Config) :
    (dysonCoeff energy V order τ (basisState n)).support ⊆ Finsupp.reachableSupport V order n := by
  rw [dysonCoeff_basisState]
  exact support_dysonBasis_subset_reachableSupport energy V order τ n

/-- Every matrix coefficient of a finite-order Dyson coefficient is continuous in imaginary time,
without requiring a finite ambient configuration type. -/
theorem continuous_matrixCoeff_dysonCoeff (energy : Config → ℝ)
    (V : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) (order : ℕ) (m n : Config) :
    Continuous (fun τ : ℝ => matrixCoeff (dysonCoeff energy V order τ) m n) := by
  change Continuous (fun τ : ℝ => dysonCoeff energy V order τ (basisState n) m)
  induction order generalizing m n with
  | zero =>
      simp only [dysonCoeff_zero, LinearMap.id_apply]
      exact continuous_const
  | succ order ih =>
      simp only [dysonCoeff_succ_basisState_apply]
      have hcont : Continuous (fun σ : ℝ =>
          interactionPicture energy V σ
            (dysonCoeff energy V order σ (basisState n)) m) := by
        let S := Finsupp.reachableSupport V order n
        have heq : (fun σ : ℝ => interactionPicture energy V σ
              (dysonCoeff energy V order σ (basisState n)) m) =
            (fun σ : ℝ => ∑ k ∈ S,
              matrixCoeff (interactionPicture energy V σ) m k *
                dysonCoeff energy V order σ (basisState n) k) := by
          funext σ
          exact Finsupp.linearMap_apply_eq_finsetSum_of_support_subset
            (interactionPicture energy V σ)
            (dysonCoeff energy V order σ (basisState n)) S
            (support_dysonCoeff_basisState_subset_reachableSupport energy V order σ n) m
        rw [heq]
        exact continuous_finsetSum S fun k _ =>
          (continuous_matrixCoeff_interactionPicture energy V m k).mul (ih k n)
      exact (intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0).neg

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
  have hsimplex :
      intervalIntegral.orderedSimplexIntegral (n + 1) t
          (sequenceTimeFactor f (Fin.cons q0 q)) =
        ∫ σ in (0 : ℝ)..t,
          f q0 σ *
            intervalIntegral.orderedSimplexIntegral n σ
              (sequenceTimeFactor f q) := by
    rw [intervalIntegral.orderedSimplexIntegral_succ]
    apply intervalIntegral.integral_congr
    intro σ _
    calc
      intervalIntegral.orderedSimplexIntegral n σ
          (fun rest => sequenceTimeFactor f (Fin.cons q0 q)
            (Fin.cons σ rest)) =
        intervalIntegral.orderedSimplexIntegral n σ
          (fun rest =>
            f q0 σ * sequenceTimeFactor f q rest) := by
              apply intervalIntegral.orderedSimplexIntegral_congr
              intro rest
              simp [sequenceTimeFactor, Fin.prod_univ_succ]
      _ = f q0 σ *
          intervalIntegral.orderedSimplexIntegral n σ
            (sequenceTimeFactor f q) :=
        intervalIntegral.orderedSimplexIntegral_smul n σ
          (f q0 σ) (sequenceTimeFactor f q)
  simp only [dysonSequenceCoeff]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [hsimplex]
  have hrewrite :
      (fun σ : ℝ =>
        (g q0 * f q0 σ) *
          (((-1 : ℂ) ^ n * ∏ i, g (q i)) *
            intervalIntegral.orderedSimplexIntegral n σ
              (sequenceTimeFactor f q))) =
      (fun σ : ℝ =>
        (g q0 * ((-1 : ℂ) ^ n * ∏ i, g (q i))) *
          (f q0 σ *
            intervalIntegral.orderedSimplexIntegral n σ
              (sequenceTimeFactor f q))) := by
    funext σ
    ring
  rw [hrewrite, intervalIntegral.integral_const_mul]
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
      apply matrixCoeff_ext
      intro m k
      change dysonCoeff energy V (n + 1) t (basisState k) m =
        matrixCoeff (∑ q : Fin (n + 1) → Label,
          dysonSequenceCoeff f g q t • orderedOperatorProduct A q) m k
      rw [dysonCoeff_succ_basisState_apply]
      change -∫ σ in (0 : ℝ)..t,
          matrixCoeff ((interactionPicture energy V σ).comp
            (dysonCoeff energy V n σ)) m k =
        matrixCoeff (∑ q : Fin (n + 1) → Label,
          dysonSequenceCoeff f g q t • orderedOperatorProduct A q) m k
      let e := Fin.consEquiv (fun _ : Fin (n + 1) => Label)
      have hcomp (σ : ℝ) :
          (interactionPicture energy V σ).comp (dysonCoeff energy V n σ) =
            ∑ q0 : Label, ∑ q' : Fin n → Label,
              ((g q0 * f q0 σ) * dysonSequenceCoeff f g q' σ) •
                orderedOperatorProduct A (Fin.cons q0 q') := by
        rw [hV σ, ih σ]
        ext x
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
          Finsupp.finsetSum_apply, orderedOperatorProduct, List.ofFn_succ,
          Fin.cons_zero, Fin.cons_succ, List.prod_cons, Module.End.mul_eq_comp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q0 _ => ?_
        refine Finset.sum_congr rfl fun q' _ => ?_
        simp [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_smul, mul_assoc]
        ring
      have hpoint (σ : ℝ) :
          matrixCoeff ((interactionPicture energy V σ).comp
            (dysonCoeff energy V n σ)) m k =
            ∑ q : Fin (n + 1) → Label,
              ((g (q 0) * f (q 0) σ) * dysonSequenceCoeff f g (Fin.tail q) σ) *
                matrixCoeff (orderedOperatorProduct A q) m k := by
        rw [hcomp σ]
        change (matrixCoeffLinear m k)
          (∑ q0 : Label, ∑ q' : Fin n → Label,
            ((g q0 * f q0 σ) * dysonSequenceCoeff f g q' σ) •
              orderedOperatorProduct A (Fin.cons q0 q')) = _
        rw [map_sum]
        simp only [map_sum, map_smul, matrixCoeffLinear_apply, smul_eq_mul]
        rw [← Fintype.sum_prod_type']
        rw [← Equiv.sum_comp e (fun q : Fin (n + 1) → Label =>
          ((g (q 0) * f (q 0) σ) * dysonSequenceCoeff f g (Fin.tail q) σ) *
            matrixCoeff (orderedOperatorProduct A q) m k)]
        refine Finset.sum_congr rfl fun p _ => ?_
        obtain ⟨q0, q'⟩ := p
        rfl
      simp_rw [hpoint]
      have hintegrability (q : Fin (n + 1) → Label) :
          IntervalIntegrable
            (fun σ : ℝ =>
              ((g (q 0) * f (q 0) σ) * dysonSequenceCoeff f g (Fin.tail q) σ) *
                matrixCoeff (orderedOperatorProduct A q) m k)
            MeasureTheory.volume 0 t :=
        ((((continuous_const.mul (hf (q 0))).mul
          (continuous_dysonSequenceCoeff f g hf (Fin.tail q))).mul
          continuous_const).intervalIntegrable 0 t)
      rw [intervalIntegral.integral_finsetSum (fun q _ => hintegrability q)]
      change _ = matrixCoeffLinear m k _
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, matrixCoeffLinear_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [intervalIntegral.integral_mul_const]
      have hcoeff := dysonSequenceCoeff_cons f g (q 0) (Fin.tail q) t
      rw [Fin.cons_self_tail] at hcoeff
      rw [hcoeff]
      ring

/-- Finite scalar-weighted sums of eigenoperators satisfy the sequence expansion. -/
theorem dysonCoeff_sum_smul_eq_sum_sequences [Fintype Label]
    (energy : Config → ℝ) (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (f : Label → ℝ → ℂ) (g : Label → ℂ) (hf : ∀ a, Continuous (f a))
    (h : ∀ τ a, heisenbergEvolve energy τ (A a) = f a τ • A a) :
    ∀ (n : ℕ) (t : ℝ), dysonCoeff energy (∑ a, g a • A a) n t =
      ∑ q : Fin n → Label, dysonSequenceCoeff f g q t • orderedOperatorProduct A q := by
  refine dysonCoeff_eq_sum_sequences energy _ A f g hf ?_
  intro τ
  change heisenbergEvolve energy τ (∑ a, g a • A a) = _
  simp only [map_sum, map_smul, h, smul_smul]

/-- A finitely supported sum of eigenoperators has the same sequence expansion,
without requiring a finite ambient label type. -/
theorem dysonCoeff_finset_sum_smul_eq_sum_sequences
    (energy : Config → ℝ) (A : Label → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (support : Finset Label) (f : Label → ℝ → ℂ) (g : Label → ℂ)
    (hf : ∀ a, Continuous (f a))
    (h : ∀ τ a, heisenbergEvolve energy τ (A a) = f a τ • A a) :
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
