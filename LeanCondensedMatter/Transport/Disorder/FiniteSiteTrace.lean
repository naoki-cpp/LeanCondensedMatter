import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Transport.Disorder.TwoGreenTrace

set_option linter.style.header false

/-!
# Site resolution of the fourth-order two-Green trace

At fixed nonzero regulators the ordered two-Green resolvent expansion has five
fourth-order terms. For a finite local scalar potential these terms are traces of
loops through four sites; each site can carry an internal space of any finite rank.
The two ordered current blocks are `A X R` and `R Y A`, not the same dressing.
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
    let W := impurityTraceWord diagram separation greenR greenA current
    let C := ens.scalarPairMoment u
    ens.average (fun ω => ∑ a, ∑ b, ∑ c, ∑ d,
        ((u ω a : ℂ) * u ω b * u ω c * u ω d) * W a b c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, (C a b * C c d + C a d * C b c) * W a b c d) +
        ∑ a, ∑ b, (variance : ℂ) ^ 2 *
          gaussianCrossedTraceKernel diagram greenR greenA current (separation a b) := by
  let W := impurityTraceWord diagram separation greenR greenA current
  have h (a b : S) :
      W a b a b = gaussianCrossedTraceKernel diagram greenR greenA current (separation a b) := by
    cases diagram <;> simp only [W, impurityTraceWord, gaussianCrossedTraceKernel, hsep a b]
  simpa only [← pow_two, h] using ens.average.map_fourth_moment_sum_of_wick
    (fun ω i => (u ω i : ℂ)) (ens.scalarPairMoment u) (fun _ => (variance : ℂ)) hpair hfour W

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Four local impurity insertions separated by independent ordered propagator/current blocks. -/
def fourSiteTrace (P : S → H →L[ℂ] H) (B C D E : H →L[ℂ] H) (a b c d : S) : ℂ :=
  finiteDimensionalOperatorTrace (P a * B * P b * C * P c * D * P d * E)

/-- Matrix of the block from site `j` to site `i` in the supplied internal coordinates. -/
def siteMatrixBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (embed : S → EuclideanSpace ℂ ι →L[ℂ] H) (proj : S → H →L[ℂ] EuclideanSpace ℂ ι)
    (M : H →L[ℂ] H) (i j : S) : Matrix ι ι ℂ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm ((proj i).comp (M.comp (embed j)))

/-- Resolving a local insertion through its full internal fiber gives a trace of four
internal matrix blocks. No rank-one replacement, translation symmetry, or inversion law
for the blocks is required. -/
theorem fourSiteTrace_eq_matrix_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (embed : S → EuclideanSpace ℂ ι →L[ℂ] H) (proj : S → H →L[ℂ] EuclideanSpace ℂ ι)
    (B C D E : H →L[ℂ] H) (a b c d : S) :
    let block := siteMatrixBlock embed proj
    fourSiteTrace (fun i => (embed i).comp (proj i)) B C D E a b c d =
      Matrix.trace (block B a b * block C b c * block D c d * block E d a) := by
  dsimp only
  rw [← finiteDimensionalOperatorTrace_toEuclideanCLM]
  simp only [siteMatrixBlock, map_mul, StarAlgEquiv.apply_symm_apply]
  let P := fun i => (embed i).comp (proj i)
  let T := B * P b * C * P c * D * P d * E
  exact LinearMap.trace_comp_comm' (R := ℂ) ((proj a).comp T).toLinearMap (embed a).toLinearMap

/-- All five placements of four impurities in the ordered `Tr(X R Y A)` expansion,
with the last insertion followed cyclically by the measured current. The first and last
terms have no insertion on the retarded or advanced branch, respectively. -/
def quarticTwoGreenSiteWord (P : S → H →L[ℂ] H) (X R Y A : H →L[ℂ] H)
    (a b c d : S) : ℂ :=
  let F := fun B C D E => fourSiteTrace P B C D E a b c d
  let Jx := A * X * R
  let Jy := R * Y * A
  F (Jx * Y * A) A A A + F Jx Jy A A + F Jx R Jy A + F Jx R R Jy +
    F (Jy * X * R) R R R

private theorem expandFourSiteTrace [Fintype S] (u : S → ℂ) (P : S → H →L[ℂ] H)
    (B C D E : H →L[ℂ] H) :
    let V := ∑ a, u a • P a
    finiteDimensionalOperatorTrace (V * B * V * C * V * D * V * E) =
      ∑ a, ∑ b, ∑ c, ∑ d, (u a * u b * u c * u d) * fourSiteTrace P B C D E a b c d := by
  dsimp only
  -- Expand the right-associated word from its first insertion, without permuting sites.
  simp only [fourSiteTrace, mul_assoc]
  simp only [↓Finset.sum_mul, ↓Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]

/-- The actual quartic coefficient selected by
`configurationTwoGreenTrace_fourthOrder` equals the site sum of all five words.
Finite-site projectors may have arbitrary rank; the only needed assumption is the
local scalar decomposition of the potential. -/
theorem quarticTwoGreenTrace_eq_site_sum [Fintype S] (u : S → ℂ) (P : S → H →L[ℂ] H)
    (X R Y A V : H →L[ℂ] H) (hV : V = ∑ a, u a • P a) :
    (∑ p ∈ Finset.range 5, twoGreenVertexTraceKernel X ((R * V) ^ p * R)
        Y ((A * V) ^ (4 - p) * A)) =
      ∑ a, ∑ b, ∑ c, ∑ d, (u a * u b * u c * u d) *
        quarticTwoGreenSiteWord P X R Y A a b c d := by
  let F := fun B C D E => finiteDimensionalOperatorTrace (V * B * V * C * V * D * V * E)
  have hex (B C D E : H →L[ℂ] H) : F B C D E =
      ∑ a, ∑ b, ∑ c, ∑ d, (u a * u b * u c * u d) * fourSiteTrace P B C D E a b c d := by
    subst V
    exact expandFourSiteTrace u P B C D E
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
      simp only [hex, quarticTwoGreenSiteWord, mul_add, Finset.sum_add_distrib, Jx, Jy]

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
    (hr : ∀ a b, siteMatrixBlock embed proj R a b = gR (sep a b))
    (ha : ∀ a b, siteMatrixBlock embed proj A a b = gA (sep a b))
    (hx : ∀ a b, siteMatrixBlock embed proj (A * X * R) a b = J 0 (sep a b))
    (hy : ∀ a b, siteMatrixBlock embed proj (R * Y * A) a b = J 1 (sep a b)) :
    let P := fun i => (embed i).comp (proj i)
    (∑ a, ∑ b, quarticTwoGreenSiteWord P X R Y A a b a b) =
      (∑ a, ∑ b, (fourSiteTrace P (A * X * R * Y * A) A A A a b a b +
        fourSiteTrace P (R * Y * A * X * R) R R R a b a b)) +
      ∑ a, ∑ b, (gaussianCrossedTraceKernel .x gR gA J (sep a b) +
        gaussianCrossedTraceKernel .psi gR gA J (sep a b)) := by
  let P := fun i => (embed i).comp (proj i)
  let F := fun B C D E (a b : S) => fourSiteTrace P B C D E a b a b
  let Jx := A * X * R
  let Jy := R * Y * A
  let amp := fun a b => Matrix.trace (J 0 (sep a b) * gR (-sep a b) * gR (sep a b) * J 1 (-sep a b))
  have h₂ (a b : S) : F Jx R Jy A a b = gaussianCrossedTraceKernel .x gR gA J (sep a b) := by
    rw [show F Jx R Jy A a b = _ from fourSiteTrace_eq_matrix_trace embed proj Jx R Jy A a b a b]
    simp only [Jx, Jy, hx, hy, hr, ha, hsep a b, gaussianCrossedTraceKernel]
  have h₃ (a b : S) : F Jx R R Jy a b = amp a b := by
    rw [show F Jx R R Jy a b = _ from fourSiteTrace_eq_matrix_trace embed proj Jx R R Jy a b a b]
    simp only [Jx, Jy, hx, hy, hr, hsep a b, amp]
  have ha' : star A = R := by rw [← hA, star_star]
  have hjx : star Jx = Jx := by simp only [Jx, star_mul, hA, ha', hX.star_eq, mul_assoc]
  have hjy : star Jy = Jy := by simp only [Jy, star_mul, hA, ha', hY.star_eq, mul_assoc]
  have h₁ (a b : S) : F Jx Jy A A b a = star (amp a b) := by
    rw [← h₃]
    dsimp only [F, fourSiteTrace]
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
  simp only [Finset.sum_add_distrib, hm, h₂, h₃, gaussianCrossedTraceKernel]
  have reorder (e m x t f : ℂ) : e + m + x + t + f = (e + f) + (x + (t + m)) := by abel
  exact reorder _ _ _ _ _

namespace FiniteDisorderEnsemble

variable {Ω : Type*} [CompleteSpace H] [Fintype Ω] [Fintype S] [DecidableEq S]

/-- The two noncrossing contractions with two local impurities on each branch,
in the cyclic site convention of `fourSiteTrace`. Pairing `(bc)(da)` gives one
second-moment Born insertion on each branch; pairing `(ab)(cd)` gives exactly
two applications of the retarded–advanced ladder map. These are individual
fixed-order identities, not a replacement of the full response by a resummation. -/
theorem two_two_noncrossing_site_pairings_eq_born_and_ladder
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (P : S → H →L[ℂ] H) (u : Ω → S → ℝ) (variance : ℝ)
    (hV : ∀ ω, (ens.impurityPotential ω).1 = ∑ a, (u ω a : ℂ) • P a)
    (hpair : ∀ a b, ens.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (X R Y A : H →L[ℂ] H) :
    let W := fourSiteTrace P (A * X * R) R (R * Y * A) A
    let L := ens.retardedAdvancedLadderCLM R A
    ((∑ a, ∑ b, (variance : ℂ)^2 * W a b b a), (∑ a, ∑ b, (variance : ℂ)^2 * W a a b b)) =
      (twoGreenVertexTraceKernel X (R * ens.secondMoment R * R) Y (A * ens.secondMoment A * A),
        twoGreenVertexTraceKernel X R (L (L Y)) A) := by
  let Jx := A * X * R
  let Jy := R * Y * A
  let W := fourSiteTrace P Jx R Jy A
  have hb (a b) : W a b b a = finiteDimensionalOperatorTrace
      (X * (R * (P b * R * P b) * R) * Y * (A * (P a * A * P a) * A)) := by
    simpa only [W, fourSiteTrace, Jx, Jy, mul_assoc] using finiteDimensionalOperatorTrace_mul_comm
      (P a * A) (X * R * P b * R * P b * R * Y * A * P a * A)
  have hl (a b) : W a a b b = finiteDimensionalOperatorTrace
      (X * R * (P a * (R * (P b * (R * Y * A) * P b) * A) * P a) * A) := by
    simpa only [W, fourSiteTrace, Jx, Jy, mul_assoc] using finiteDimensionalOperatorTrace_mul_comm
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
  · change ContinuousAt (fun t => ∑ ω, (ens.probability ω : ℂ) * r ω t) 0
    exact tendsto_finsetSum _ fun ω _ => continuousAt_const.mul (hr0 ω)
  · have he (ω : Ω) : r ω 0 = ∑ a, ∑ b, ∑ c, ∑ d,
        ((u ω a : ℂ) * u ω b * u ω c * u ω d) * W a b c d :=
      (hr4 ω).trans (quarticTwoGreenTrace_eq_site_sum (fun a => (u ω a : ℂ)) P
        X R Y A _ (hV ω))
    simp only [he]
    simpa only [← pow_two] using ens.average.map_fourth_moment_sum_of_wick
      (fun ω i => (u ω i : ℂ)) (ens.scalarPairMoment u) (fun _ => (variance : ℂ)) hpair hfour W
  · simp only [hr]
    exact (ens.average.map_add _ _).trans (congrArg (_ + ·) (ens.average.map_smul ((t : ℂ)^4) _))

end FiniteDisorderEnsemble

end

end QuantumTheory.Transport
