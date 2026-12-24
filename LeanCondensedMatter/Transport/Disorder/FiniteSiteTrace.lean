import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Transport.Disorder.TwoGreenTrace
import LeanCondensedMatter.Math.Analysis.Fourier.FiniteCyclic
import LeanCondensedMatter.Transport.Analysis.MomentumGrid
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Site resolution of the fourth-order two-Green trace

At fixed nonzero regulators the ordered two-Green resolvent expansion has five
fourth-order terms. For a finite local scalar potential these terms are traces of
loops through four sites; each site can carry an internal space of any finite rank.
The two ordered current blocks are `A X R` and `R Y A`, not the same dressing.
For periodic lattices the site blocks are inverse Fourier coefficients; their
fixed-window limit uses the cutoff momentum grid at fixed regulator.
-/

namespace QuantumTheory.Transport

open ContinuousLinearMap
open scoped BigOperators

noncomputable section

/-- With an explicitly supplied fourth-moment Wick identity, the two noncrossing pairings
of four cyclic positions retain their own trace weights. The crossing `(13)(24)` for
site-diagonal pair moments instead identifies opposite positions and evaluates the
existing X or Ψ kernel. This is a finite fourth-order trace calculation with supplied
propagators, not an equality with a resummed ladder or the full conductivity. -/
theorem average_fourth_impurityTraceWord_eq_noncrossing_add_crossed
    {ι : Type*} [Fintype ι]
    {H Ω S R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype Ω] [Fintype S] [DecidableEq S] [Neg R]
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (u : Ω → S → ℝ) (variance : ℝ)
    (hpair : ∀ a b, ens.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (hfour : ∀ a b c d,
      ens.average (fun ω => (u ω a : ℂ) * u ω b * u ω c * u ω d) =
        ens.scalarPairMoment u a b * ens.scalarPairMoment u c d +
          ens.scalarPairMoment u a c * ens.scalarPairMoment u b d +
          ens.scalarPairMoment u a d * ens.scalarPairMoment u b c)
    (diagram : GaussianCrossedDiagram) (separation : S → S → R)
    (hsep : ∀ a b, separation b a = -separation a b)
    (greenR greenA : R → Matrix ι ι ℂ) (current : Fin 2 → R → Matrix ι ι ℂ) :
    let W := fun a b c d => gaussianCrossedTraceWord diagram greenR greenA current
      (separation a b) (separation b c) (separation c d) (separation d a)
    let C := ens.scalarPairMoment u
    ens.average (fun ω => ∑ a, ∑ b, ∑ c, ∑ d,
        ((u ω a : ℂ) * u ω b * u ω c * u ω d) * W a b c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, (C a b * C c d + C a d * C b c) * W a b c d) +
        ∑ a, ∑ b, (variance : ℂ) ^ 2 *
          gaussianCrossedTraceKernel diagram greenR greenA current (separation a b) := by
  let W := fun a b c d => gaussianCrossedTraceWord diagram greenR greenA current
      (separation a b) (separation b c) (separation c d) (separation d a)
  have h (a b : S) :
      W a b a b = gaussianCrossedTraceKernel diagram greenR greenA current (separation a b) := by
    simp only [W, gaussianCrossedTraceKernel, hsep a b]
  simpa only [← pow_two, h] using ens.average.map_fourth_moment_sum_of_wick
    (fun ω i => (u ω i : ℂ)) (ens.scalarPairMoment u) (fun _ => (variance : ℂ)) hpair hfour W

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- All five placements of four impurities in the ordered `Tr(X R Y A)` expansion,
with the last insertion followed cyclically by the measured current. The first and last
terms have no insertion on the retarded or advanced branch, respectively. -/
def quarticTwoGreenSiteWord (P : S → H →L[ℂ] H) (X R Y A : H →L[ℂ] H)
    (a b c d : S) : ℂ :=
  let F := fun B C D E => fourBlockTrace P B C D E a b c d
  let Jx := A * X * R
  let Jy := R * Y * A
  F (Jx * Y * A) A A A + F Jx Jy A A + F Jx R Jy A + F Jx R R Jy +
    F (Jy * X * R) R R R

/-- The crossing contraction of the five-word coefficient has two endpoint words plus X
and Ψ when each actual matrix block is represented by its site separation. The mirror
of the three-retarded-impurity term is obtained by swapping the two surviving sites.
No continuum identification or ladder approximation is used. See [Ado et al.,
Eqs. (13)–(14)](https://arxiv.org/pdf/1504.03658) for the kernel convention. -/
theorem quarticTwoGreenSiteWord_crossing_eq_endpoints_add_gaussianCrossed
    [Fintype S] [CompleteSpace H] {ι T : Type*} [Fintype ι] [DecidableEq ι] [Neg T]
    (embed : S → EuclideanSpace ℂ ι →L[ℂ] H) (proj : S → H →L[ℂ] EuclideanSpace ℂ ι)
    (hP : ∀ i, IsSelfAdjoint ((embed i).comp (proj i)))
    (X R Y A : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hA : star R = A)
    (sep : S → S → T) (hsep : ∀ a b, sep b a = -sep a b)
    (gR gA : T → Matrix ι ι ℂ) (J : Fin 2 → T → Matrix ι ι ℂ)
    (hr : ∀ a b, matrixBlock embed proj R a b = gR (sep a b))
    (ha : ∀ a b, matrixBlock embed proj A a b = gA (sep a b))
    (hx : ∀ a b, matrixBlock embed proj (A * X * R) a b = J 0 (sep a b))
    (hy : ∀ a b, matrixBlock embed proj (R * Y * A) a b = J 1 (sep a b)) :
    let P := fun i => (embed i).comp (proj i)
    (∑ a, ∑ b, quarticTwoGreenSiteWord P X R Y A a b a b) =
      (∑ a, ∑ b, (fourBlockTrace P (A * X * R * Y * A) A A A a b a b +
        fourBlockTrace P (R * Y * A * X * R) R R R a b a b)) +
      ∑ a, ∑ b, (gaussianCrossedTraceKernel .x gR gA J (sep a b) +
        gaussianCrossedTraceKernel .psi gR gA J (sep a b)) := by
  let P := fun i => (embed i).comp (proj i)
  let F := fun B C D E (a b : S) => fourBlockTrace P B C D E a b a b
  let Jx := A * X * R
  let Jy := R * Y * A
  let amp := fun a b => Matrix.trace (J 0 (sep a b) * gR (-sep a b) * gR (sep a b) * J 1 (-sep a b))
  have h₂ (a b : S) : F Jx R Jy A a b = gaussianCrossedTraceKernel .x gR gA J (sep a b) := by
    rw [show F Jx R Jy A a b = _ from fourBlockTrace_eq_matrix_trace embed proj Jx R Jy A a b a b]
    simp only [Jx, Jy, hx, hy, hr, ha, hsep a b, gaussianCrossedTraceKernel, gaussianCrossedTraceWord]
  have h₃ (a b : S) : F Jx R R Jy a b = amp a b := by
    rw [show F Jx R R Jy a b = _ from fourBlockTrace_eq_matrix_trace embed proj Jx R R Jy a b a b]
    simp only [Jx, Jy, hx, hy, hr, hsep a b, amp]
  have ha' : star A = R := by rw [← hA, star_star]
  have hjx : star Jx = Jx := by simp only [Jx, star_mul, hA, ha', hX.star_eq, mul_assoc]
  have hjy : star Jy = Jy := by simp only [Jy, star_mul, hA, ha', hY.star_eq, mul_assoc]
  have h₁ (a b : S) : F Jx Jy A A b a = star (amp a b) := by
    rw [← h₃]
    dsimp only [F, fourBlockTrace]
    rw [← finiteDimensionalOperatorTrace_star]
    simp only [star_mul, hjx, hjy, hA, P, (hP _).star_eq]
    simpa only [mul_assoc, P] using finiteDimensionalOperatorTrace_mul_comm
      (P b * Jx * P a) (Jy * P b * A * P a * A)
  have hm : (∑ a, ∑ b, F Jx Jy A A a b) = ∑ a, ∑ b, star (amp a b) := by
    rw [Finset.sum_comm]
    simp only [h₁]
  have hW (a b : S) : quarticTwoGreenSiteWord P X R Y A a b a b =
      F (Jx * Y * A) A A A a b + F Jx Jy A A a b + F Jx R Jy A a b +
        F Jx R R Jy a b + F (Jy * X * R) R R R a b := rfl
  change (∑ a, ∑ b, quarticTwoGreenSiteWord P X R Y A a b a b) = _
  simp_rw [hW]
  simp only [Finset.sum_add_distrib, hm, h₂, h₃, gaussianCrossedTraceKernel, gaussianCrossedTraceWord]
  have reorder (e m x t f : ℂ) : e + m + x + t + f = (e + f) + (x + (t + m)) := by abel
  exact reorder _ _ _ _ _

namespace FiniteDisorderEnsemble

variable {Ω : Type*} [CompleteSpace H] [Fintype Ω] [Fintype S] [DecidableEq S]

/-- The two noncrossing contractions with two local impurities on each branch,
in the cyclic site convention of `fourBlockTrace`. Pairing `(bc)(da)` gives one
second-moment Born insertion on each branch; pairing `(ab)(cd)` gives exactly
two applications of the retarded–advanced ladder map. These are individual
fixed-order identities, not a replacement of the full response by a resummation. -/
theorem two_two_noncrossing_site_pairings_eq_born_and_ladder
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (P : S → H →L[ℂ] H) (u : Ω → S → ℝ) (variance : ℝ)
    (hV : ∀ ω, (ens.impurityPotential ω).1 = ∑ a, (u ω a : ℂ) • P a)
    (hpair : ∀ a b, ens.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (X R Y A : H →L[ℂ] H) :
    let W := fourBlockTrace P (A * X * R) R (R * Y * A) A
    let L := ens.retardedAdvancedLadderCLM R A
    ((∑ a, ∑ b, (variance : ℂ)^2 * W a b b a), (∑ a, ∑ b, (variance : ℂ)^2 * W a a b b)) =
      (twoGreenVertexTraceKernel X (R * ens.secondMoment R * R) Y (A * ens.secondMoment A * A),
        twoGreenVertexTraceKernel X R (L (L Y)) A) := by
  let Jx := A * X * R
  let Jy := R * Y * A
  let W := fourBlockTrace P Jx R Jy A
  have hb (a b) : W a b b a = finiteDimensionalOperatorTrace
      (X * (R * (P b * R * P b) * R) * Y * (A * (P a * A * P a) * A)) := by
    simpa only [W, fourBlockTrace, Jx, Jy, mul_assoc] using finiteDimensionalOperatorTrace_mul_comm
      (P a * A) (X * R * P b * R * P b * R * Y * A * P a * A)
  have hl (a b) : W a a b b = finiteDimensionalOperatorTrace
      (X * R * (P a * (R * (P b * (R * Y * A) * P b) * A) * P a) * A) := by
    simpa only [W, fourBlockTrace, Jx, Jy, mul_assoc] using finiteDimensionalOperatorTrace_mul_comm
      (P a * A) (X * R * P a * R * P b * R * Y * A * P b * A)
  change ((∑ a, ∑ b, (variance : ℂ)^2 * W a b b a), (∑ a, ∑ b, (variance : ℂ)^2 * W a a b b)) = _
  simp only [hb, hl, retardedAdvancedLadderCLM_apply,
    secondMoment_eq_diagonal_site_sum ens P u variance hV hpair, twoGreenVertexTraceKernel,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, map_sum,
    map_smul, smul_eq_mul, pow_two, mul_assoc]
  congr 1
  exact Finset.sum_comm

/-- The fourth-order coefficient of the averaged ordered retarded–advanced trace at fixed
nonzero regulator, resolved into the two noncrossing contractions and the opposite-site
contraction. The fourth Wick moment is a separate assumption, not a consequence of the
two-point covariance. All five placements contribute, including the all-on-one-branch words;
this does not identify the entire coefficient with the leading continuum crossed conductivity. -/
theorem averagedTwoGreenTrace_fourthOrder_of_site_wick
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (P : S → H →L[ℂ] H) (u : Ω → S → ℝ) (variance : ℝ)
    (hV : ∀ ω, (ens.impurityPotential ω).1 = ∑ a, (u ω a : ℂ) • P a)
    (hpair : ∀ a b, ens.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (hfour : ∀ a b c d,
      ens.average (fun ω => (u ω a : ℂ) * u ω b * u ω c * u ω d) =
        ens.scalarPairMoment u a b * ens.scalarPairMoment u c d +
          ens.scalarPairMoment u a c * ens.scalarPairMoment u b d +
          ens.scalarPairMoment u a d * ens.scalarPairMoment u b c)
    (energy η : ℝ) (hη : 0 < η) (X Y : H →L[ℂ] H) :
    let V := fun ω => (ens.impurityPotential ω).1
    let R := ens.freeGreenOfRegulator energy η
    let A := ens.freeGreenOfRegulator energy (-η)
    let C := ens.scalarPairMoment u
    let W := quarticTwoGreenSiteWord P X R Y A
    ∃ rem : ℝ → ℂ, ContinuousAt rem 0 ∧
      rem 0 =
        (∑ a, ∑ b, ∑ c, ∑ d, (C a b * C c d + C a d * C b c) * W a b c d) +
          ∑ a, ∑ b, (variance : ℂ)^2 * W a b a b ∧
      ∀ t : ℝ, ens.average (fun ω => twoGreenVertexTraceKernel X
          (resolvent (ens.baseHamiltonian.1 + t • V ω) (spectralParameterOfRegulator energy η))
          Y (resolvent (ens.baseHamiltonian.1 + t • V ω) (spectralParameterOfRegulator energy (-η)))) =
        ens.average (fun ω => ∑ p ∈ Finset.range 4, ∑ q ∈ Finset.range (4 - p),
          (t : ℂ) ^ (p + q) * twoGreenVertexTraceKernel X ((R * V ω)^p * R) Y ((A * V ω)^q * A)) +
          (t : ℂ)^4 * rem t := by
  let R := ens.freeGreenOfRegulator energy η
  let A := ens.freeGreenOfRegulator energy (-η)
  let W := quarticTwoGreenSiteWord P X R Y A
  choose r hr0 hr4 hr using
    fun ω => ens.configurationTwoGreenTrace_fourthOrder energy η energy (-η)
      hη.ne' (neg_ne_zero.mpr hη.ne') ω X Y
  refine ⟨fun t => ens.average (fun ω => r ω t), ?_, ?_, fun t => ?_⟩
  · exact LinearMap.tendsto_finiteWeightedAverage ens.law.weights (f := r) (a := fun ω => r ω 0) hr0
  · have he (ω : Ω) : r ω 0 = ∑ a, ∑ b, ∑ c, ∑ d,
        ((u ω a : ℂ) * u ω b * u ω c * u ω d) * W a b c d := by
      rw [hr4 ω]
      let V := (ens.impurityPotential ω).1
      let v := fun a => (u ω a : ℂ)
      let F := fun B C D E => finiteDimensionalOperatorTrace (V * B * V * C * V * D * V * E)
      have hex (B C D E : H →L[ℂ] H) : F B C D E =
          ∑ a, ∑ b, ∑ c, ∑ d, (v a * v b * v c * v d) * fourBlockTrace P B C D E a b c d := by
        have hv : V = ∑ a, v a • P a := hV ω
        simpa only [F, hv] using trace_four_weighted_insertions v P B C D E
      change (∑ p ∈ Finset.range 5, twoGreenVertexTraceKernel X ((R * V) ^ p * R)
          Y ((A * V) ^ (4 - p) * A)) = ∑ a, ∑ b, ∑ c, ∑ d, (v a * v b * v c * v d) * W a b c d
      let Jx := A * X * R
      let Jy := R * Y * A
      calc
        _ = F (Jx * Y * A) A A A + F Jx Jy A A + F Jx R Jy A + F Jx R R Jy +
            F (Jy * X * R) R R R := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSubDiff,
            pow_succ, pow_zero, one_mul, twoGreenVertexTraceKernel, F, Jx, Jy]
          have rotate (U Z : H →L[ℂ] H) := finiteDimensionalOperatorTrace_mul_comm U Z
          congr 1
          · congr 1
            · congr 1
              · congr 1
                · simpa only [mul_assoc] using rotate (X * R * Y * A * V * A * V * A * V * A) (V * A)
                · simpa only [mul_assoc] using rotate (X * R * V * R * Y * A * V * A * V * A) (V * A)
              · simpa only [mul_assoc] using rotate (X * R * V * R * V * R * Y * A * V * A) (V * A)
            · simpa only [mul_assoc] using rotate (X * R * V * R * V * R * V * R * Y * A) (V * A)
          · simpa only [mul_assoc] using rotate (X * R * V * R * V * R * V * R) (V * R * Y * A)
        _ = _ := by
          simp only [hex, W, quarticTwoGreenSiteWord, mul_add, Finset.sum_add_distrib, Jx, Jy]
    simp only [he]
    simpa only [← pow_two] using ens.average.map_fourth_moment_sum_of_wick
      (fun ω i => (u ω i : ℂ)) (ens.scalarPairMoment u) (fun _ => (variance : ℂ)) hpair hfour W
  · simp only [hr]
    exact (ens.average.map_add _ _).trans (congrArg (_ + ·) (ens.average.map_smul ((t : ℂ)^4) _))

end FiniteDisorderEnsemble

end

end QuantumTheory.Transport

namespace QuantumTheory.Transport.FiniteSiteFourier

open ContinuousLinearMap FiniteFourier
open scoped BigOperators ComplexConjugate

noncomputable section

variable {K ι : Type*} [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι]

variable [AddCommGroup K]

/-- Trace of the actual four local projectors and four Fourier multipliers. The
matrix product follows the oriented site loop, including its return to the first site. -/
theorem fourSiteTrace_multipliers (B C D E : K → Matrix ι ι ℂ) (a b c d : AddChar K ℂ) :
    fourBlockTrace (fun s : AddChar K ℂ => (characterFiberEmbedding (ι := ι) s).comp (characterFiberEmbedding s).adjoint)
      (matrixMultiplier B) (matrixMultiplier C) (matrixMultiplier D) (matrixMultiplier E) a b c d =
      Matrix.trace (inverseFourierCoeff B (a - b) * inverseFourierCoeff C (b - c) * inverseFourierCoeff D (c - d) * inverseFourierCoeff E (d - a)) := by
  simpa only [matrixBlock, characterFiberBlock_matrixMultiplier] using fourBlockTrace_eq_matrix_trace
    (characterFiberEmbedding (K := K) (ι := ι)) (fun s => (characterFiberEmbedding s).adjoint)
    (matrixMultiplier B) (matrixMultiplier C) (matrixMultiplier D) (matrixMultiplier E) a b c d

private theorem sum_bijective_rows {S : Type*} [Fintype S] (sep : S → S → S)
    (hsep : ∀ x, Function.Bijective (sep x)) (f : S → ℂ) :
    (∑ a, ∑ b, f (sep a b)) = (Fintype.card S : ℂ) * ∑ s, f s := by
  simp_rw [show ∀ a, (∑ b, f (sep a b)) = ∑ s, f s from fun a =>
    (Equiv.ofBijective (sep a) (hsep a)).sum_comp f]
  simp

/-- The white-noise weight `g/a` per orthonormal site of cell area `a`, trace per area
`1/(N a)`, and four physical Fourier blocks each scaled by `a` give exactly
`g² · a` after the `N` translations of each separation are counted. This is a
finite normalization identity, not a continuum or cell-size limit. -/
theorem whiteNoise_crossed_tracePerArea
    {S : Type*} [Fintype S] [Nonempty S] (sep : S → S → S)
    (hsep : ∀ x, Function.Bijective (sep x))
    (g a : ℝ) (ha : a ≠ 0) (K : S → ℂ) :
    ((g / a : ℝ) : ℂ)^2 / (((Fintype.card S : ℝ) * a : ℝ) : ℂ) *
        (∑ x, ∑ y, (a : ℂ)^4 * K (sep x y)) =
      (g : ℂ)^2 * ∑ r, (a : ℂ) * K r := by
  classical
  rw [sum_bijective_rows sep hsep (fun r => (a : ℂ)^4 * K r),
    ← Finset.mul_sum Finset.univ K ((a : ℂ)^4), ← Finset.mul_sum Finset.univ K (a : ℂ)]
  push_cast
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hn : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The unweighted crossed-site sum of any four momentum symbols. Each displacement
occurs once for each possible origin; the remaining sum is over actual lattice
displacements, not a continuum measure. -/
theorem opposite_site_sum (B C D E : K → Matrix ι ι ℂ) :
    (∑ a : AddChar K ℂ, ∑ b : AddChar K ℂ,
      fourBlockTrace (fun s : AddChar K ℂ => (characterFiberEmbedding (ι := ι) s).comp (characterFiberEmbedding s).adjoint)
        (matrixMultiplier B) (matrixMultiplier C) (matrixMultiplier D) (matrixMultiplier E) a b a b) =
      (Fintype.card (AddChar K ℂ) : ℂ) * ∑ s : AddChar K ℂ,
        Matrix.trace (inverseFourierCoeff B s * inverseFourierCoeff C (-s) * inverseFourierCoeff D s * inverseFourierCoeff E (-s)) := by
  simp only [fourSiteTrace_multipliers]
  simpa only [neg_sub] using sum_bijective_rows (fun a b : AddChar K ℂ => a - b)
    (fun a => (Equiv.subLeft a).bijective)
    (fun s => Matrix.trace (inverseFourierCoeff B s * inverseFourierCoeff C (-s) * inverseFourierCoeff D s * inverseFourierCoeff E (-s)))

/-- All five placements of a local scalar impurity in the ordered two-Green trace,
now with explicit inverse Fourier matrices at every displacement. The measured and
source current symbols are `A X R` and `R Y A`. The all-on-one-branch terms remain
at both ends; no continuum or ladder approximation is used.
[Ado et al., Eqs. (13)–(14)](https://arxiv.org/pdf/1504.03658#page=4)
motivate the mixed-branch loop topology. -/
theorem quartic_site_sum (X R Y A : K → Matrix ι ι ℂ) :
    let P := fun s : AddChar K ℂ => (characterFiberEmbedding (ι := ι) s).comp (characterFiberEmbedding s).adjoint
    let Jx := A * X * R
    let Jy := R * Y * A
    let F := fun B C D E : K → Matrix ι ι ℂ =>
      (Fintype.card (AddChar K ℂ) : ℂ) * ∑ s : AddChar K ℂ,
        Matrix.trace (inverseFourierCoeff B s * inverseFourierCoeff C (-s) * inverseFourierCoeff D s * inverseFourierCoeff E (-s))
    (∑ a : AddChar K ℂ, ∑ b : AddChar K ℂ,
      quarticTwoGreenSiteWord P (matrixMultiplier X) (matrixMultiplier R) (matrixMultiplier Y) (matrixMultiplier A) a b a b) =
      F (Jx * Y * A) A A A + F Jx Jy A A + F Jx R Jy A + F Jx R R Jy + F (Jy * X * R) R R R := by
  simp only [quarticTwoGreenSiteWord, Finset.sum_add_distrib, ← map_mul matrixMultiplier, opposite_site_sum]

end
end QuantumTheory.Transport.FiniteSiteFourier

namespace QuantumTheory.Transport.FiniteSiteFourier

open Filter
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem tendsto_trace {L : Filter ℕ} {f : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}
    (hf : Tendsto f L (𝓝 A)) : Tendsto (fun n => Matrix.trace (f n)) L (𝓝 (Matrix.trace A)) :=
  (continuous_id.matrix_trace : Continuous (Matrix.trace : Matrix ι ι ℂ → ℂ)).continuousAt.tendsto.comp hf

/-- Inner limit of an actual normalized finite-site crossed trace on any fixed
finite window of integer displacements: measured current `A X R`, source
current `R Y A`, and the conjugate Ψ word. The input symbols are fixed.
Here `w` is the scalar weight of the mixed contraction (e.g. `g²`);
no endpoints, displacement refinement, or regulator limit is implied. -/
theorem tendsto_crossed_finite_displacement_sum (d : GaussianCrossedDiagram)
    (M : ℕ) [NeZero M] (R ℏ : ℝ) (hR : 0 ≤ R) (hℏ : ℏ ≠ 0) (hNyquist : 2 * R < M)
    (X G Y A : (Fin 2 → ℝ) → Matrix ι ι ℂ)
    (hX : Continuous X) (hG : Continuous G) (hY : Continuous Y) (hA : Continuous A)
    (w : ℂ) (s : Finset (ℤ × ℤ)) :
    let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
    let K n := physicalCutoffKernel (ι := ι) M n R ℏ
    let P (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (z : ℤ × ℤ) :=
      polarCutoffKernel R ℏ B ![a * (z.1 : ℝ), a * (z.2 : ℝ)]
    Tendsto (fun n : ℕ => (w * (a : ℂ) ^ 2) * ∑ z ∈ s,
      gaussianCrossedTraceKernel d (K n G) (K n A) ![K n (A * X * G), K n (G * Y * A)] z)
      atTop (𝓝 ((w * (a : ℂ) ^ 2) * ∑ z ∈ s,
        gaussianCrossedTraceKernel d (P G) (P A) ![P (A * X * G), P (G * Y * A)] z)) := by
  let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
  let K n := physicalCutoffKernel (ι := ι) M n R ℏ
  let P (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (z : ℤ × ℤ) := polarCutoffKernel R ℏ B ![a * (z.1 : ℝ), a * (z.2 : ℝ)]
  have conv (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (hB : Continuous B) (z : ℤ × ℤ) :
      Tendsto (fun n => K n B z) atTop (𝓝 (P B z)) :=
    tendsto_physicalCutoffKernel M R ℏ hR hℏ hNyquist B hB z
  have hJx : Continuous (A * X * G) := (hA.matrix_mul hX).matrix_mul hG
  have hJy : Continuous (G * Y * A) := (hG.matrix_mul hY).matrix_mul hA
  have point (z : ℤ × ℤ) : Tendsto (fun n => gaussianCrossedTraceKernel d
      (K n G) (K n A) ![K n (A * X * G), K n (G * Y * A)] z) atTop
      (𝓝 (gaussianCrossedTraceKernel d (P G) (P A) ![P (A * X * G), P (G * Y * A)] z)) := by
    have hjx := conv (A * X * G) hJx z
    have hgr := conv G hG (-z)
    cases d with
    | x =>
      exact tendsto_trace (((hjx.mul hgr).mul (conv (G * Y * A) hJy z)).mul (conv A hA (-z)))
    | psi =>
      have h := tendsto_trace (((hjx.mul hgr).mul (conv G hG z)).mul (conv (G * Y * A) hJy (-z)))
      exact h.add (Complex.continuous_conj.continuousAt.tendsto.comp h)
  exact (tendsto_finsetSum s (fun z _ => point z)).const_mul (w * (a : ℂ) ^ 2)

end
end QuantumTheory.Transport.FiniteSiteFourier
