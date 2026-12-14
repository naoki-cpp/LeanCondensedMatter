import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.ExpectationRecursion
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsCoordinate
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.NormalizedTwoPointTrace
import LeanCondensedMatter.SecondQuantization.Common.Algebra.ExchangeAlgebra
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.Unnormalized.PeelFirstTrace

set_option linter.style.header false

/-!
# Finite Gibbs peeling and expectation pairing recursion

The finite Gibbs expectation satisfies the first-pair recurrence on operator families with
the stated evolution, scalar exchange and nonvanishing hypotheses. It does not follow from
a finite configuration space alone that every operator family obeys Wick factorization.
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

/-- The normalized contraction in Gaudin (1960), p. 90, following Eq. (2).
The scalar bracket is divided by `1 - ζ exp(β q₁)`, with nonzero denominator required. -/
theorem finiteGibbsExpectation_comp_eq_div_of_qCommutator (energy : Config → ℝ) (β q1 : ℝ)
    (ζ c1j : ℂ) (C1 Cj : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hC1 : heisenbergEvolve energy (-β) C1 = Complex.exp ((q1 * (-β) : ℝ) : ℂ) • C1)
    (hcomm : ScalarExchange.qCommutator ζ C1 Cj =
      c1j • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (hne : (1 : ℂ) - ζ * Complex.exp ((q1 * β : ℝ) : ℂ) ≠ 0) :
    finiteGibbsExpectation energy β (C1 * Cj) =
      c1j / (1 - ζ * Complex.exp ((q1 * β : ℝ) : ℂ)) := by
  classical
  rw [finiteGibbsExpectation_eq_trace_div]
  have hZ : Finsupp.tsumTrace (diagonalEvolution energy (-β)) ≠ 0 := by
    simpa only [tsumTrace_eq_traceFock] using
      traceFock_diagonalEvolution_ne_zero energy β
  simpa only [tsumTrace_eq_traceFock] using
    normalizedTsumTrace_comp_eq_div_of_qCommutator energy β q1 ζ c1j C1 Cj
      hC1 hcomm Summable.of_finite Summable.of_finite hZ hne

/-- The normalized peel identity, as an indexed `Finset.sum`. -/
theorem finiteGibbsExpectation_peel_indexed (energy : Config → ℝ) (β q1 : ℝ) (ζ : ℂ)
    (C1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (l : List ((AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) × ℂ))
    (hC1 : heisenbergEvolve energy (-β) C1 = Complex.exp ((q1 * (-β) : ℝ) : ℂ) • C1)
    (hcomm : ∀ p ∈ l, ScalarExchange.qCommutator ζ C1 p.1 =
      p.2 • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config))
    (hne : (1 : ℂ) - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ) ≠ 0) :
    finiteGibbsExpectation energy β (C1 * (List.prod (l.map Prod.fst))) =
      (∑ j : Fin l.length, ζ ^ (j : ℕ) * (l[(j : ℕ)]'j.isLt).2 *
          finiteGibbsExpectation energy β (List.prod ((l.eraseIdx j).map Prod.fst))) /
        (1 - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ)) := by
  have hpeel :
      finiteGibbsExpectation energy β (C1 * (List.prod (l.map Prod.fst))) =
        finiteGibbsExpectation energy β (ScalarExchange.peelSum Prod.fst Prod.snd ζ l) /
          (1 - ζ ^ l.length * Complex.exp ((q1 * β : ℝ) : ℂ)) := by
    have h := tsumTrace_diagonalEvolution_comp_peel energy β q1 ζ C1 l hC1
      hcomm Summable.of_finite Summable.of_finite
    simp only [tsumTrace_eq_traceFock] at h
    apply (eq_div_iff hne).2
    rw [finiteGibbsExpectation_eq_trace_div, finiteGibbsExpectation_eq_trace_div,
      mul_comm, ← mul_div_assoc, h]
  rw [hpeel]
  simp only [finiteGibbsExpectation, ScalarExchange.peelSum, map_sum, map_smul, smul_eq_mul]

/-- Four-point Wick expansion assuming exchange relations only with the first operator. -/
theorem finiteGibbsExpectation_four_point (energy : Config → ℝ) (β q1 : ℝ)
    (ζ c12 c13 c14 : ℂ)
    (C1 C2 C3 C4 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (hC1 : heisenbergEvolve energy (-β) C1 = Complex.exp ((q1 * (-β) : ℝ) : ℂ) • C1)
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
  have hζ3 : ζ ^ 3 = ζ := by rw [pow_succ, hζ2, one_mul]
  have hpeel := finiteGibbsExpectation_peel_indexed energy β q1 ζ C1
    [(C2, c12), (C3, c13), (C4, c14)] hC1
    (by
      intro p hp
      fin_cases hp
      · exact hcomm12
      · exact hcomm13
      · exact hcomm14)
    (by simpa [hζ3] using hne)
  have pair := fun c B h =>
    finiteGibbsExpectation_comp_eq_div_of_qCommutator energy β q1 ζ c C1 B hC1 h hne
  rw [pair c12 C2 hcomm12, pair c13 C3 hcomm13, pair c14 C4 hcomm14]
  convert hpeel using 1
  · simp
  · simp [Fin.sum_univ_succ, hζ3, hζ2]
    ring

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
  admissible := fun n C => ∃ (q : Fin (2 * n) → ℝ) (c : Fin (2 * n) → Fin (2 * n) → ℂ),
    (∀ i, heisenbergEvolve energy (-β) (C i) =
      Complex.exp ((q i * (-β) : ℝ) : ℂ) • C i) ∧
    (∀ i j, i ≠ j → ScalarExchange.qCommutator (s.zetaInt : ℂ) (C i) (C j) =
      c i j • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)) ∧
    (∀ i, (1 : ℂ) - (s.zetaInt : ℂ) * Complex.exp ((q i * β : ℝ) : ℂ) ≠ 0)
  expectation_nil := by
    simpa [Module.End.one_eq_id] using finiteGibbsExpectation_id energy β
  admissible_erase := by
    rintro n C ⟨q, c, hC, hcomm, hne⟩ j
    exact ⟨fun i => q ((j.succAbove i).succ), fun i i' => c ((j.succAbove i).succ)
      ((j.succAbove i').succ), fun i => hC _, fun i i' h => hcomm _ _
        (fun heq => h (Fin.succAbove_right_injective (Fin.succ_injective _ heq))),
      fun i => hne _⟩
  expectation_succ := by
    rintro m C ⟨q, c, hC, hcomm, hne⟩
    rw [List.ofFn_succ, List.prod_cons]
    let tail := fun i : Fin (2 * m + 1) => (C i.succ, c 0 i.succ)
    have hcomm0 (j : Fin (2 * m + 1)) := hcomm 0 j.succ (Ne.symm (Fin.succ_ne_zero j))
    have hzl : (s.zetaInt : ℂ) ^ (List.ofFn tail).length = (s.zetaInt : ℂ) := by
      simpa using zetaInt_pow_eq_of_mod_two_eq s (a := 2 * m + 1) (b := 1) (by omega)
    have hpeel := finiteGibbsExpectation_peel_indexed energy β (q 0) (s.zetaInt : ℂ)
      (C 0) (List.ofFn tail) (hC 0)
      (by
        intro p hp
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact hcomm0 i)
      (by rw [hzl]; exact hne 0)
    rw [hzl, div_eq_inv_mul] at hpeel
    have hfirst := indexedPeel_sum_eq_firstPair (s.zetaInt : ℂ)
      (1 - (s.zetaInt : ℂ) * Complex.exp ((q 0 * β : ℝ) : ℂ))⁻¹ Prod.snd
      (fun p => finiteGibbsExpectation energy β (C 0 * p.1))
      (fun rest => finiteGibbsExpectation energy β (rest.map Prod.fst).prod)
      tail (fun j => by
        rw [← div_eq_inv_mul]
        exact (finiteGibbsExpectation_comp_eq_div_of_qCommutator energy β (q 0) (s.zetaInt : ℂ)
          (c 0 j.succ) (C 0) (C j.succ) (hC 0) (hcomm0 j) (hne 0)).symm)
    simpa only [List.map_ofFn, Function.comp_def, tail] using! hpeel.trans hfirst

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
    ∀ (n : ℕ) (C : Fin (2 * n) → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
      (q : Fin (2 * n) → ℝ) (c : Fin (2 * n) → Fin (2 * n) → ℂ),
      (∀ i, heisenbergEvolve energy (-β) (C i) = Complex.exp ((q i * (-β) : ℝ) : ℂ) • C i) →
      (∀ i j, i ≠ j → ScalarExchange.qCommutator (s.zetaInt : ℂ) (C i) (C j) =
        c i j • (1 : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)) →
      (∀ i, (1 : ℂ) - (s.zetaInt : ℂ) * Complex.exp ((q i * β : ℝ) : ℂ) ≠ 0) →
      finiteGibbsExpectation energy β (List.prod (List.ofFn C)) =
        ∑ pairing : Pairing n,
          pairing.weight s *
            ∏ pr ∈ pairing.pairs,
              finiteGibbsExpectation energy β (C pr.1 * C pr.2) := by
  intro n C q c hC hcomm hne
  exact (finiteGibbsExpectationRecursion s energy β).bloch_de_dominicis
    n C ⟨q, c, hC, hcomm, hne⟩


end BlochDeDominicis
end Common
end SecondQuantization
