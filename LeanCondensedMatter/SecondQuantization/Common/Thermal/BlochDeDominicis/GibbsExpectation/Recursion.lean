import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.ExpectationRecursion
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.GibbsTracePeel
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsCoordinate
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

set_option linter.style.header false

/-!
# Finite Gibbs peeling and expectation pairing recursion

A two-operator product is already a contraction. Only a position with at least three later
operators can lead a longer even sublist. At each such position we require a thermal
eigenoperator with nonzero denominator and scalar exchange brackets with later positions.
Finiteness alone does not imply Wick factorization.
-/

namespace SecondQuantization
namespace Common

/-!
## Finite Gibbs indexed peel and four-point specialization

The normalized peel identity specializes the finite Gibbs trace relation to an indexed sum.
The four-point formula then follows from the indexed peel and normalized two-point identities.
It allows a general complex exchange factor `ζ` satisfying `ζ² = 1`, independently of the
statistics-indexed arbitrary-length recursion below.
-/

section

variable {Config : Type*} [Fintype Config] [Nonempty Config]

/-- The normalized peel identity, as an indexed `Finset.sum`. -/
theorem finiteGibbsExpectation_peel_indexed (energy : Config → ℝ) (β q1 : ℝ) (ζ : ℂ)
    (C1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (l : List ((AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) × ℂ))
    (hC1 : heisenbergEvolve (diagonalEvolutionEquiv energy) (-β) C1 = Complex.exp ((q1 * (-β) : ℝ) : ℂ) • C1)
    (hcomm : ∀ p ∈ l, ScalarExchange.qCommutator ζ C1 p.1 =
      p.2 • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (hne : (1 : ℂ) - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ) ≠ 0) :
    finiteGibbsExpectation energy β (C1 * (List.prod (l.map Prod.fst))) =
      (∑ j : Fin l.length, ζ ^ (j : ℕ) * (l[(j : ℕ)]'j.isLt).2 *
          finiteGibbsExpectation energy β (List.prod ((l.eraseIdx j).map Prod.fst))) /
        (1 - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ)) := by
  obtain ⟨_, _, h⟩ := normalizedTsumTrace_eq_peel_div energy β q1 ζ C1 l hC1 hcomm
    Summable.of_finite Summable.of_finite (finite_tsumTrace_diagonalEvolution_ne_zero energy β) hne
  have _hZ := traceFock_diagonalEvolution_ne_zero energy β
  simpa only [tsumTrace_eq_traceFock, ← finiteGibbsExpectation_eq_trace_div,
    ScalarExchange.peelSum, map_sum, map_smul, smul_eq_mul] using h

/-- The normalized contraction in Gaudin (1960), p. 90, following Eq. (2).
The scalar bracket is divided by `1 - ζ exp(β q₁)`, with nonzero denominator required. -/
theorem finiteGibbsExpectation_comp_eq_div_of_qCommutator (energy : Config → ℝ) (β q1 : ℝ)
    (ζ c1j : ℂ) (C1 Cj : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hC1 : heisenbergEvolve (diagonalEvolutionEquiv energy) (-β) C1 = Complex.exp ((q1 * (-β) : ℝ) : ℂ) • C1)
    (hcomm : ScalarExchange.qCommutator ζ C1 Cj =
      c1j • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (hne : (1 : ℂ) - ζ * Complex.exp ((q1 * β : ℝ) : ℂ) ≠ 0) :
    finiteGibbsExpectation energy β (C1 * Cj) =
      c1j / (1 - ζ * Complex.exp ((q1 * β : ℝ) : ℂ)) := by
  have _hne : (1 : ℂ) - ζ * Complex.exp ((q1 : ℂ) * (β : ℂ)) ≠ 0 := by
    rwa [← Complex.ofReal_mul]
  have hs : (1 : ℂ) - ζ ^ [(Cj, c1j)].length * Complex.exp ((q1 * β : ℝ) : ℂ) ≠ 0 := by
    simpa using hne
  have h := finiteGibbsExpectation_peel_indexed energy β q1 ζ C1 [(Cj, c1j)]
    hC1 (by simpa using hcomm) hs
  simpa [Fin.sum_univ_one, show finiteGibbsExpectation energy β 1 = 1 from
    finiteGibbsExpectation_id energy β] using h

/-- The wrapped exchange denominator is the two-point denominator whenever
`ζ ^ (m + 1) = ζ`. Only the head operator needs the exchange and rotation hypotheses. -/
private theorem finiteGibbsExpectation_firstPair {m : ℕ} (energy : Config → ℝ) (β q : ℝ)
    (ζ : ℂ) (A : Module.End ℂ (AlgebraicFock Config))
    (tail : Fin (m + 1) → Module.End ℂ (AlgebraicFock Config)) (c : Fin (m + 1) → ℂ)
    (hA : heisenbergEvolve (diagonalEvolutionEquiv energy) (-β) A = Complex.exp ((q * (-β) : ℝ) : ℂ) • A)
    (hc : ∀ j, ScalarExchange.qCommutator ζ A (tail j) = c j • 1)
    (hz : ζ ^ (m + 1) = ζ) (hne : 1 - ζ * Complex.exp ((q * β : ℝ) : ℂ) ≠ 0) :
    finiteGibbsExpectation energy β (A * (List.ofFn tail).prod) =
      ∑ j : Fin (m + 1), ζ ^ (j : ℕ) * finiteGibbsExpectation energy β (A * tail j) *
        finiteGibbsExpectation energy β (List.ofFn (fun i => tail (j.succAbove i))).prod := by
  let t := fun i => (tail i, c i)
  have hs : (1 : ℂ) - ζ ^ (List.ofFn t).length * Complex.exp ((q * β : ℝ) : ℂ) ≠ 0 := by
    simpa only [List.length_ofFn, hz] using hne
  have h := finiteGibbsExpectation_peel_indexed energy β q ζ A (List.ofFn t) hA
    (List.forall_mem_ofFn_iff.mpr hc) hs
  rw [show ζ ^ (List.ofFn t).length = ζ by simpa using hz, div_eq_inv_mul] at h
  apply Eq.trans (by simpa only [List.map_ofFn, Function.comp_def, t] using h)
  simpa only [List.map_ofFn, Function.comp_def, t] using!
    BlochDeDominicis.indexedPeel_sum_eq_firstPair ζ _ Prod.snd
      (fun p => finiteGibbsExpectation energy β (A * p.1))
      (fun l => finiteGibbsExpectation energy β (l.map Prod.fst).prod) t (fun j => by
        rw [← div_eq_inv_mul]
        exact (finiteGibbsExpectation_comp_eq_div_of_qCommutator energy β q ζ
          (c j) A (tail j) hA (hc j) hne).symm)

/-- Four-point Wick expansion assuming exchange relations only with the first operator. -/
theorem finiteGibbsExpectation_four_point (energy : Config → ℝ) (β q1 : ℝ)
    (ζ c12 c13 c14 : ℂ)
    (C1 C2 C3 C4 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hC1 : heisenbergEvolve (diagonalEvolutionEquiv energy) (-β) C1 = Complex.exp ((q1 * (-β) : ℝ) : ℂ) • C1)
    (hcomm12 : C1 * C2 - ζ • (C2 * C1) =
      c12 • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (hcomm13 : C1 * C3 - ζ • (C3 * C1) =
      c13 • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (hcomm14 : C1 * C4 - ζ • (C4 * C1) =
      c14 • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (hζ2 : ζ ^ 2 = 1)
    (hne : (1 : ℂ) - ζ * Complex.exp ((q1 * β : ℝ) : ℂ) ≠ 0) :
    finiteGibbsExpectation energy β (C1 * (C2 * (C3 * C4))) =
      finiteGibbsExpectation energy β (C1 * C2) *
          finiteGibbsExpectation energy β (C3 * C4) +
        ζ * finiteGibbsExpectation energy β (C1 * C3) *
          finiteGibbsExpectation energy β (C2 * C4) +
        finiteGibbsExpectation energy β (C1 * C4) *
          finiteGibbsExpectation energy β (C2 * C3) := by
  have hc (j : Fin 3) : ScalarExchange.qCommutator ζ C1 (![C2,C3,C4] j) =
      ![c12,c13,c14] j • 1 := by fin_cases j <;> first | exact hcomm12 | exact hcomm13 | exact hcomm14
  have h := finiteGibbsExpectation_firstPair energy β q1 ζ C1 _ _ hC1 hc
    (by rw [pow_succ, hζ2, one_mul]) hne
  simpa [Fin.sum_univ_succ, List.ofFn_succ, Fin.succAbove, hζ2, add_assoc] using h

end

namespace BlochDeDominicis

variable {Config : Type*} [Fintype Config] [Nonempty Config]

/-- The finite Gibbs expectation, together with its KMS first-pair recurrence, as an implementation
of the generic Bloch–de Dominicis recursion contract. -/
noncomputable def finiteGibbsExpectationRecursion (s : Statistics)
    (energy : Config → ℝ) (β : ℝ) :
    ExpectationPairingRecursion
      (AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) s where
  expectation := fun l => finiteGibbsExpectation energy β l.prod
  pairValue := fun A B => finiteGibbsExpectation energy β (A * B)
  admissible := fun n C => ∀ i : Fin (2 * n), i.val + 3 < 2 * n → ∃ q : ℝ,
    heisenbergEvolve (diagonalEvolutionEquiv energy) (-β) (C i) = Complex.exp ((q * (-β) : ℝ) : ℂ) • C i ∧
    (1 : ℂ) - (s.zetaInt : ℂ) * Complex.exp ((q * β : ℝ) : ℂ) ≠ 0 ∧
    ∀ j, i < j → ∃ c : ℂ, ScalarExchange.qCommutator (s.zetaInt : ℂ) (C i) (C j) =
      c • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
  expectation_nil := finiteGibbsExpectation_id energy β
  admissible_erase := by
    intro n C h j i hi
    obtain ⟨q, hC, hne, hcomm⟩ := h (j.succAbove i).succ (by
      unfold Fin.succAbove
      split <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega)
    exact ⟨q, hC, hne, fun k hk => hcomm _ (Fin.strictMono_succ (Fin.strictMono_succAbove j hk))⟩
  expectation_succ := by
    intro m C h
    by_cases hm : m = 0
    · subst m
      simp [List.ofFn_succ, show finiteGibbsExpectation energy β 1 = 1 from
        finiteGibbsExpectation_id energy β]
    obtain ⟨q, hC, hne, hcomm⟩ := h 0 (by simp; omega)
    choose c hcomm0 using fun j : Fin (2 * m + 1) => hcomm j.succ j.succ_pos
    rw [List.ofFn_succ, List.prod_cons]
    exact finiteGibbsExpectation_firstPair energy β q _ (C 0) _ c hC hcomm0
      (by simpa using zetaInt_pow_eq_of_mod_two_eq s (a := 2 * m + 1) (b := 1) (by omega)) hne

open Combinatorics

/-- **Finite-configuration Gibbs specialization of the Bloch–de Dominicis pairing theorem.** The original linked-diagram
and finite-temperature pairing development is C. Bloch and C. de Dominicis, *Nuclear Physics*
**7**, 459–479 (1958),
[doi:10.1016/0029-5582(58)90285-2](https://doi.org/10.1016/0029-5582(58)90285-2).
For the unified bosonic/fermionic thermal Wick argument motivating this pairing formula, see M. Gaudin, *Nuclear
Physics* **15**, 89–91 (1960),
[doi:10.1016/0029-5582(60)90285-6](https://doi.org/10.1016/0029-5582(60)90285-6). This theorem is
the finite-Gibbs recursion specialization; it does not claim the infinite-volume
or interacting-state generality of the original diagrammatic development. -/
theorem finiteGibbsExpectation_prod_eq_sum_pairing (s : Statistics)
    (energy : Config → ℝ) (β : ℝ) :
    ∀ (n : ℕ) (C : Fin (2 * n) → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config),
      (∀ i : Fin (2 * n), i.val + 3 < 2 * n → ∃ q : ℝ,
          heisenbergEvolve (diagonalEvolutionEquiv energy) (-β) (C i) = Complex.exp ((q * (-β) : ℝ) : ℂ) • C i ∧
          (1 : ℂ) - (s.zetaInt : ℂ) * Complex.exp ((q * β : ℝ) : ℂ) ≠ 0 ∧
          ∀ j, i < j → ∃ c : ℂ, ScalarExchange.qCommutator (s.zetaInt : ℂ) (C i) (C j) =
            c • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)) →
      finiteGibbsExpectation energy β (List.prod (List.ofFn C)) =
        ∑ pairing : Pairing n,
          pairing.weight s *
            ∏ pr ∈ pairing.pairs,
              finiteGibbsExpectation energy β (C pr.1 * C pr.2) := by
  exact (finiteGibbsExpectationRecursion s energy β).bloch_de_dominicis

end BlochDeDominicis
end Common
end SecondQuantization
