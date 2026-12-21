import LeanCondensedMatter.Transport.Disorder.FiniteSiteTrace
import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.RealSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Finite-site Hall comparison

The fixed-regulator impurity expansion selects the retarded–advanced part of the
actual finite Bastin response, after taking its Hall-antisymmetric part. The cutoff
primitive and sea integral remain at this stage. The Gaussian crossing uses ordered
vertices `A X R` and `R Y A`, with the two all-on-one-branch words retained.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.Transport
open scoped BigOperators
open ContinuousLinearMap

noncomputable section

variable {H Ω S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Fintype Ω] [Fintype S] [DecidableEq S]

private def scaleHamiltonian (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (t : ℝ) (ω : Ω) : H →L[ℂ] H :=
  ens.baseHamiltonian.1 + t • (ens.impurityPotential ω).1

private def hallCutoffSea (K X Y : H →L[ℂ] H) (μ η lo : ℝ) : ℂ :=
  -(regularizedStredaSurfacePrimitiveTrace K X Y lo η -
    regularizedStredaSurfacePrimitiveTrace K Y X lo η) / 2 +
  ((∫ E in lo..μ, regularizedStredaIITraceKernel K X Y E η) -
    (∫ E in lo..μ, regularizedStredaIITraceKernel K Y X E η)) / 2

private theorem zeroTemperatureBastin_hall_eq_RA_add_cutoff_sea (K X Y : H →L[ℂ] H)
    (hK : IsSelfAdjoint K) (μ η lo hi : ℝ) (hη : 0 < η) (hμ : μ ∈ Set.Icc lo hi) :
    let f := fun E => (zeroTemperatureOccupation μ E : ℂ)
    (regularizedTracedBastinEnergyIntegral K X Y η lo hi f -
      regularizedTracedBastinEnergyIntegral K Y X η lo hi f) / 2 =
      (twoGreenVertexTraceKernel X (retardedResolvent K μ η) Y (advancedResolvent K μ η) -
        twoGreenVertexTraceKernel Y (retardedResolvent K μ η) X (advancedResolvent K μ η)) / 2 +
      hallCutoffSea K X Y μ η lo := by
  dsimp only
  rw [regularizedTracedBastinEnergyIntegral_zeroTemperatureOccupation hK hη hμ X Y,
    regularizedTracedBastinEnergyIntegral_zeroTemperatureOccupation hK hη hμ Y X]
  have h := suppliedGreenStredaIPrimitiveTraceKernel_antisymm X Y
    (retardedResolvent K μ η) (advancedResolvent K μ η)
  rw [← regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen,
    ← regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen] at h
  unfold hallCutoffSea
  linear_combination h

/-- On the same finite impurity Hamiltonians, the Hall-antisymmetric strict-step
Bastin integral minus its actual cutoff and sea terms has the fourth-order RA
expansion. The coefficient is determined by the continuous remainder at zero and
retains every branch placement and all three Wick contractions.

The variance is the second moment of the supplied real site amplitudes; the
fourth-moment rule is an independent hypothesis. Neither `η → 0` nor a
zero-temperature limit of a finite-temperature Peierls channel is used. -/
theorem finiteSiteBastinHall_fourthOrder_of_site_wick
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (P : S → H →L[ℂ] H) (u : Ω → S → ℝ) (variance : ℝ)
    (hV : ∀ ω, (ens.impurityPotential ω).1 = ∑ a, (u ω a : ℂ) • P a)
    (hpair : ∀ a b, ens.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (hfour : ∀ a b c d, ens.average (fun ω => (u ω a : ℂ) * u ω b * u ω c * u ω d) =
        ens.scalarPairMoment u a b * ens.scalarPairMoment u c d +
          ens.scalarPairMoment u a c * ens.scalarPairMoment u b d +
          ens.scalarPairMoment u a d * ens.scalarPairMoment u b c)
    (μ η lo hi : ℝ) (hη : 0 < η) (hμ : μ ∈ Set.Icc lo hi) (X Y : H →L[ℂ] H) :
    let V := fun ω => (ens.impurityPotential ω).1
    let R := ens.freeGreenOfRegulator μ η
    let A := ens.freeGreenOfRegulator μ (-η)
    let C := ens.scalarPairMoment u
    let W := fun a b c d => (quarticTwoGreenSiteWord P X R Y A a b c d -
      quarticTwoGreenSiteWord P Y R X A a b c d) / 2
    let L := fun t X Y => ens.average (fun ω =>
      ∑ p ∈ Finset.range 4, ∑ q ∈ Finset.range (4 - p),
        (t : ℂ) ^ (p + q) * twoGreenVertexTraceKernel X ((R * V ω)^p * R)
          Y ((A * V ω)^q * A))
    ∃ rem : ℝ → ℂ, ContinuousAt rem 0 ∧
      rem 0 =
        (∑ a, ∑ b, ∑ c, ∑ d, (C a b * C c d + C a d * C b c) * W a b c d) +
          ∑ a, ∑ b, (variance : ℂ)^2 * W a b a b ∧
      ∀ t : ℝ, ens.average (fun ω =>
          let K := scaleHamiltonian ens t ω
          let f := fun E => (zeroTemperatureOccupation μ E : ℂ)
          (regularizedTracedBastinEnergyIntegral K X Y η lo hi f -
            regularizedTracedBastinEnergyIntegral K Y X η lo hi f) / 2 -
            hallCutoffSea K X Y μ η lo) =
        (L t X Y - L t Y X) / 2 + (t : ℂ)^4 * rem t := by
  obtain ⟨rx, hcx, hx₀, hx⟩ := ens.averagedTwoGreenTrace_fourthOrder_of_site_wick
    P u variance hV hpair hfour μ η hη X Y
  obtain ⟨ry, hcy, hy₀, hy⟩ := ens.averagedTwoGreenTrace_fourthOrder_of_site_wick
    P u variance hV hpair hfour μ η hη Y X
  refine ⟨fun t => (rx t - ry t) / 2, (hcx.sub hcy).div_const _, ?_, fun t => ?_⟩
  · dsimp only
    rw [hx₀, hy₀, add_sub_add_comm, add_div]
    simp only [← mul_div_assoc, mul_sub]
    simp_rw [← Finset.sum_sub_distrib, Finset.sum_div]
  · have hh (ω : Ω) :
        IsSelfAdjoint (scaleHamiltonian ens t ω) :=
      ens.baseHamiltonian.2.add
        (IsSelfAdjoint.smul (show IsSelfAdjoint t from rfl) (ens.impurityPotential ω).2)
    simp_rw [zeroTemperatureBastin_hall_eq_RA_add_cutoff_sea _ _ _ (hh _) μ η lo hi hη hμ,
      add_sub_cancel_right]
    simp only [retardedResolvent, advancedResolvent, spectralResolvent_retarded_ofRegulator,
      spectralResolvent_advanced_ofRegulator, scaleHamiltonian]
    let F := fun X Y (ω : Ω) => twoGreenVertexTraceKernel X
      (resolvent (scaleHamiltonian ens t ω) (spectralParameterOfRegulator μ η))
      Y (resolvent (scaleHamiltonian ens t ω) (spectralParameterOfRegulator μ (-η)))
    change ens.average (fun ω => (F X Y ω - F Y X ω) / 2) = _
    have havg : ens.average (fun ω => (F X Y ω - F Y X ω) / 2) =
        (ens.average (F X Y) - ens.average (F Y X)) / 2 := by
      have hf : (fun ω => (F X Y ω - F Y X ω) / 2) =
          ((2 : ℂ)⁻¹) • (F X Y - F Y X) := by
        funext ω
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
      rw [hf, map_smul, map_sub, smul_eq_mul, div_eq_inv_mul]
    rw [havg]
    dsimp only [F, scaleHamiltonian]
    rw [hx, hy]
    ring

private theorem diagonal_noncrossing_contractions (C : S → S → ℂ) (v : ℂ)
    (hpair : ∀ a b, C a b = if b = a then v else 0) (W : S → S → S → S → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, (C a b * C c d + C a d * C b c) * W a b c d) =
      (∑ a, ∑ b, v ^ 2 * W a b b a) + (∑ a, ∑ b, v ^ 2 * W a a b b) := by
  simp only [add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;>
    simp only [hpair, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pow_two]

/-- Resolve the very same fourth-order RA coefficient of the finite strict-step
Bastin Hall trace into named impurity topologies. Only the two-plus-two noncrossing
words become one Born insertion per branch and a two-rung ladder. The other four
noncrossing placements remain in the residual. The crossing retains both all-on-one-
branch words and evaluates its three mixed placements by the finite X and Ψ kernels.

The two Hall orders use separately matched finite blocks `A X R` and `R Y A`.
Neither the cutoff and sea terms removed to isolate this RA coefficient, nor the
other branch placements, are asserted to vanish. Compare [Ado et al., Eqs. (13)–(14)](https://arxiv.org/pdf/1504.03658#page=4);
there is no identification with the dressed continuum kernels or a regulator limit. -/
theorem finiteSiteBastinHall_fourthOrder_eq_born_ladder_and_crossed
    {D : Type*} [Neg D]
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (embed : S → EuclideanSpace ℂ (Fin 2) →L[ℂ] H)
    (proj : S → H →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hP : ∀ a, IsSelfAdjoint ((embed a).comp (proj a)))
    (u : Ω → S → ℝ) (variance : ℝ)
    (hV : ∀ ω, (ens.impurityPotential ω).1 = ∑ a, (u ω a : ℂ) • (embed a).comp (proj a))
    (hpair : ∀ a b, ens.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (hfour : ∀ a b c d, ens.average (fun ω => (u ω a : ℂ) * u ω b * u ω c * u ω d) =
        ens.scalarPairMoment u a b * ens.scalarPairMoment u c d +
          ens.scalarPairMoment u a c * ens.scalarPairMoment u b d +
          ens.scalarPairMoment u a d * ens.scalarPairMoment u b c)
    (μ η lo hi : ℝ) (hη : 0 < η) (hμ : μ ∈ Set.Icc lo hi)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (sep : S → S → D) (hsep : ∀ a b, sep b a = -sep a b)
    (gR gA : D → Matrix (Fin 2) (Fin 2) ℂ) (J : Bool → Fin 2 → D → Matrix (Fin 2) (Fin 2) ℂ)
    (hr : ∀ a b, siteMatrixBlock embed proj (ens.freeGreenOfRegulator μ η) a b = gR (sep a b))
    (ha : ∀ a b, siteMatrixBlock embed proj (ens.freeGreenOfRegulator μ (-η)) a b = gA (sep a b))
    (hm : ∀ (s : Bool) a b, siteMatrixBlock embed proj
      (ens.freeGreenOfRegulator μ (-η) * (if s then Y else X) * ens.freeGreenOfRegulator μ η)
      a b = J s 0 (sep a b))
    (hs : ∀ (s : Bool) a b, siteMatrixBlock embed proj
      (ens.freeGreenOfRegulator μ η * (if s then X else Y) * ens.freeGreenOfRegulator μ (-η))
      a b = J s 1 (sep a b)) :
    let P := fun a => (embed a).comp (proj a)
    let R := ens.freeGreenOfRegulator μ η
    let A := ens.freeGreenOfRegulator μ (-η)
    let C := ens.scalarPairMoment u
    let N := fun a b c d => C a b * C c d + C a d * C b c
    let L := ens.retardedAdvancedLadderCLM R A
    let W := fun B D => quarticTwoGreenSiteWord P B R D A
    let W₂ := fun B D => fourSiteTrace P (A * B * R) R (R * D * A) A
    let rest := fun B D => ∑ a, ∑ b, ∑ c, ∑ d, N a b c d * (W B D a b c d - W₂ B D a b c d)
    let ends := fun B D => ∑ a, ∑ b, (fourSiteTrace P (A * B * R * D * A) A A A a b a b +
      fourSiteTrace P (R * D * A * B * R) R R R a b a b)
    let cross := fun (s : Bool) => ∑ a, ∑ b,
      (gaussianCrossedTraceKernel .x gR gA (J s) (sep a b) +
        gaussianCrossedTraceKernel .psi gR gA (J s) (sep a b))
    let all := fun (s : Bool) =>
      let B := if s then Y else X
      let D := if s then X else Y
      twoGreenVertexTraceKernel B (R * ens.secondMoment R * R) D (A * ens.secondMoment A * A) +
        twoGreenVertexTraceKernel B R (L (L D)) A + rest B D + (variance : ℂ)^2 * (ends B D + cross s)
    let low := fun (t : ℝ) B D => ens.average (fun ω =>
      ∑ p ∈ Finset.range 4, ∑ q ∈ Finset.range (4 - p),
        (t : ℂ) ^ (p + q) *
          twoGreenVertexTraceKernel B ((R * (ens.impurityPotential ω).1)^p * R)
            D ((A * (ens.impurityPotential ω).1)^q * A))
    ∃ rem : ℝ → ℂ, ContinuousAt rem 0 ∧ rem 0 = (all false - all true) / 2 ∧
      ∀ t : ℝ, ens.average (fun ω =>
          let K := scaleHamiltonian ens t ω
          let f := fun E => (zeroTemperatureOccupation μ E : ℂ)
          (regularizedTracedBastinEnergyIntegral K X Y η lo hi f -
            regularizedTracedBastinEnergyIntegral K Y X η lo hi f) / 2 -
            hallCutoffSea K X Y μ η lo) =
        (low t X Y - low t Y X) / 2 + (t : ℂ)^4 * rem t := by
  intro P R A C N L W W₂ rest ends cross all low
  obtain ⟨rem, hcont, hvalue, hrem⟩ :=
    finiteSiteBastinHall_fourthOrder_of_site_wick ens P u variance hV hpair hfour μ η lo hi hη hμ X Y
  let Q := fun B D =>
    (∑ a, ∑ b, ∑ c, ∑ d, N a b c d * W B D a b c d) +
      ∑ a, ∑ b, (variance : ℂ)^2 * W B D a b a b
  have hraw : rem 0 = (Q X Y - Q Y X) / 2 := by
    rw [hvalue]
    simp only [Q, N, W, ← mul_div_assoc, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib]
    ring
  have hA : star R = A :=
    star_resolvent_spectralParameterOfRegulator ens.baseHamiltonian.1 ens.baseHamiltonian.2 μ η
  have hclassified (s : Bool) : Q (if s then Y else X) (if s then X else Y) = all s := by
    let B := if s then Y else X
    let D := if s then X else Y
    have hB : IsSelfAdjoint B := by cases s <;> assumption
    have hD : IsSelfAdjoint D := by cases s <;> assumption
    have hcross :
        (∑ a, ∑ b, W B D a b a b) = ends B D + cross s :=
      quarticTwoGreenSiteWord_crossing_eq_endpoints_add_gaussianCrossed
        embed proj hP B R D A hB hD hA sep hsep gR gA (J s) hr ha (hm s) (hs s)
    have htwo := ens.two_two_noncrossing_site_pairings_eq_born_and_ladder P u variance hV hpair B R D A
    have hsplit :
        (∑ a, ∑ b, ∑ c, ∑ d, N a b c d * W B D a b c d) =
          rest B D + (∑ a, ∑ b, (variance : ℂ)^2 * W₂ B D a b b a) +
            (∑ a, ∑ b, (variance : ℂ)^2 * W₂ B D a a b b) := by
      have hii := diagonal_noncrossing_contractions C (variance : ℂ) hpair (W₂ B D)
      rw [add_assoc, ← hii]
      simp only [rest, N, mul_sub, Finset.sum_sub_distrib, sub_add_cancel]
    change Q B D = _
    dsimp only [Q, all]
    rw [hsplit,
      show (∑ a, ∑ b, (variance : ℂ)^2 * W₂ B D a b b a) = _ from congrArg Prod.fst htwo,
      show (∑ a, ∑ b, (variance : ℂ)^2 * W₂ B D a a b b) = _ from congrArg Prod.snd htwo]
    simp only [← Finset.mul_sum, hcross]
    change _ = twoGreenVertexTraceKernel B (R * ens.secondMoment R * R) D (A * ens.secondMoment A * A) +
      twoGreenVertexTraceKernel B R (L (L D)) A + rest B D + (variance : ℂ)^2 * (ends B D + cross s)
    abel
  refine ⟨rem, hcont, ?_, hrem⟩
  rw [hraw, show Q X Y = all false from hclassified false,
    show Q Y X = all true from hclassified true]

private def fourMatrixBlockDefect (B C D E b c d e : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  Matrix.trace ((B - b) * C * D * E) + Matrix.trace (b * (C - c) * D * E) +
    Matrix.trace (b * c * (D - d) * E) + Matrix.trace (b * c * d * (E - e))

private theorem trace_four_blocks_sub (B C D E b c d e : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (B * C * D * E) - Matrix.trace (b * c * d * e) =
      fourMatrixBlockDefect B C D E b c d e := by
  simp only [fourMatrixBlockDefect, sub_mul, mul_sub, Matrix.trace_sub]
  abel

/-- Difference between two ordered crossed kernels, expanded so that each
trace contains one explicit block difference. The arguments are finite retarded,
advanced and ordered current blocks, followed by their reference blocks. -/
def gaussianCrossedBlockDefect (diagram : GaussianCrossedDiagram)
    (gR gA R A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J j : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 2 → ℝ) : ℂ :=
  match diagram with
  | .x => fourMatrixBlockDefect (J 0 r) (gR (-r)) (J 1 r) (gA (-r))
      (j 0 r) (R (-r)) (j 1 r) (A (-r))
  | .psi =>
    let z := fourMatrixBlockDefect (J 0 r) (gR (-r)) (gR r) (J 1 (-r))
      (j 0 r) (R (-r)) (R r) (j 1 (-r))
    z + (starRingEnd ℂ) z

private theorem gaussianCrossedTraceKernel_eq_reference_add_defect (diagram : GaussianCrossedDiagram)
    (gR gA R A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J j : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 2 → ℝ) :
    gaussianCrossedTraceKernel diagram gR gA J r =
      gaussianCrossedTraceKernel diagram R A j r + gaussianCrossedBlockDefect diagram gR gA R A J j r := by
  apply sub_eq_iff_eq_add'.mp
  cases diagram <;>
    simp only [gaussianCrossedBlockDefect, gaussianCrossedTraceKernel,
      ← trace_four_blocks_sub, map_sub]
  abel

/-- The error in using the physical model's Born-Dyson Fourier blocks in place of
the actual finite-site Green and ordered current blocks. Each traced error term
contains one explicit block difference. In Ψ the retarded block occurs twice. -/
def finiteSiteGaussianCrossedBlockDefect (diagram : GaussianCrossedDiagram)
    (v m μ η g hbar pMax : ℝ) (gR gA : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 2 → ℝ) : ℂ :=
  let R := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix .retarded v m μ η g hbar pMax
  let A := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix .advanced v m μ η g hbar pMax
  let j := fun i => finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
    i v m μ η g hbar pMax
  gaussianCrossedBlockDefect diagram gR gA R A J j r

/-- A direct comparison between the spinor blocks from the finite-site crossing
contraction and the existing massive-Dirac crossed trace kernel. In particular
the source-block residual compares the finite `R Y A` orientation with the
model's Eq. (14) `A (F σy) R`; equal vertex order is not an input. Bare-to-Born,
dressing and discretization discrepancies need not vanish. -/
theorem finiteSiteGaussianCrossedTraceKernel_eq_model_add_blockDefect
    (diagram : GaussianCrossedDiagram) (v m μ η g hbar pMax : ℝ)
    (gR gA : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 2 → ℝ) :
    gaussianCrossedTraceKernel diagram gR gA J r =
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel diagram v m μ η g hbar pMax r +
        finiteSiteGaussianCrossedBlockDefect diagram v m μ η g hbar pMax gR gA J r := by
  exact gaussianCrossedTraceKernel_eq_reference_add_defect diagram gR gA _ _ J _ r

omit [DecidableEq S] in
/-- In the finite-site crossing contraction, the existing model kernels account
for the three mixed placements up to their block defects. The two all-on-one-branch
endpoint traces do not enter the model X/Ψ kernel. The input block identities
express translation-invariant finite spinor matrix blocks, not equality of any
finite and continuum response. -/
theorem finiteSiteCrossing_eq_endpoints_add_massiveDiracCrossed
    (embed : S → EuclideanSpace ℂ (Fin 2) →L[ℂ] H)
    (proj : S → H →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hP : ∀ i, IsSelfAdjoint ((embed i).comp (proj i)))
    (X R Y A : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hA : star R = A)
    (sep : S → S → (Fin 2 → ℝ)) (hsep : ∀ a b, sep b a = -sep a b)
    (gR gA : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J : Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hr : ∀ a b, siteMatrixBlock embed proj R a b = gR (sep a b))
    (ha : ∀ a b, siteMatrixBlock embed proj A a b = gA (sep a b))
    (hx : ∀ a b, siteMatrixBlock embed proj (A * X * R) a b = J 0 (sep a b))
    (hy : ∀ a b, siteMatrixBlock embed proj (R * Y * A) a b = J 1 (sep a b))
    (v m μ η g hbar pMax : ℝ) :
    let P := fun i => (embed i).comp (proj i)
    (∑ a, ∑ b, quarticTwoGreenSiteWord P X R Y A a b a b) =
      (∑ a, ∑ b, (fourSiteTrace P (A * X * R * Y * A) A A A a b a b +
        fourSiteTrace P (R * Y * A * X * R) R R R a b a b)) +
      ∑ a, ∑ b, ∑ d : GaussianCrossedDiagram,
        (finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel d v m μ η g hbar pMax (sep a b) +
          finiteSiteGaussianCrossedBlockDefect d v m μ η g hbar pMax gR gA J (sep a b)) := by
  dsimp only
  rw [quarticTwoGreenSiteWord_crossing_eq_endpoints_add_gaussianCrossed
    embed proj hP X R Y A hX hY hA sep hsep gR gA J hr ha hx hy]
  simp only [sum_gaussianCrossedDiagram,
    finiteSiteGaussianCrossedTraceKernel_eq_model_add_blockDefect _ v m μ η g hbar pMax]

/-- The actual finite strict-step Bastin Hall response, after isolating its
retarded–advanced part by subtracting the cutoff primitive and sea integral,
has the stated fourth-order coefficient. The same configuration average
is used for the response and every lower-order term. -/
def HasFiniteSiteBastinHallRAFourthCoefficient
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω)) (μ η lo hi : ℝ)
    (X Y : H →L[ℂ] H) (coefficient : ℂ) : Prop :=
  let R := ens.freeGreenOfRegulator μ η
  let A := ens.freeGreenOfRegulator μ (-η)
  let low := fun (t : ℝ) B D => ens.average (fun ω =>
    ∑ p ∈ Finset.range 4, ∑ q ∈ Finset.range (4 - p),
      (t : ℂ) ^ (p + q) *
        twoGreenVertexTraceKernel B ((R * (ens.impurityPotential ω).1)^p * R)
          D ((A * (ens.impurityPotential ω).1)^q * A))
  ∃ rem : ℝ → ℂ, ContinuousAt rem 0 ∧ rem 0 = coefficient ∧
    ∀ t : ℝ, ens.average (fun ω =>
        let K := scaleHamiltonian ens t ω
        let f := fun E => (zeroTemperatureOccupation μ E : ℂ)
        (regularizedTracedBastinEnergyIntegral K X Y η lo hi f -
          regularizedTracedBastinEnergyIntegral K Y X η lo hi f) / 2 -
          hallCutoffSea K X Y μ η lo) =
      (low t X Y - low t Y X) / 2 + (t : ℂ)^4 * rem t

/-- The finite ordered Born, two-rung ladder, remaining noncrossing placements,
and two crossed endpoint words, plus a supplied unweighted sum of the mixed X/Ψ
traces. For the diagonal-covariance specialization, the crossed and noncrossing
pair contractions have the same square of the site variance. -/
def finiteSiteOrderedRAFourthTopology
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω)) (P : S → H →L[ℂ] H)
    (C : S → S → ℂ) (variance μ η : ℝ) (B D : H →L[ℂ] H) (cross : ℂ) : ℂ :=
  let R := ens.freeGreenOfRegulator μ η
  let A := ens.freeGreenOfRegulator μ (-η)
  let L := ens.retardedAdvancedLadderCLM R A
  let rest := ∑ a, ∑ b, ∑ c, ∑ d, (C a b * C c d + C a d * C b c) *
    (quarticTwoGreenSiteWord P B R D A a b c d -
      fourSiteTrace P (A * B * R) R (R * D * A) A a b c d)
  let ends := ∑ a, ∑ b, (fourSiteTrace P (A * B * R * D * A) A A A a b a b +
    fourSiteTrace P (R * D * A * B * R) R R R a b a b)
  twoGreenVertexTraceKernel B (R * ens.secondMoment R * R) D (A * ens.secondMoment A * A) +
    twoGreenVertexTraceKernel B R (L (L D)) A + rest + (variance : ℂ)^2 * (ends + cross)

/-- On the same finite strict-step Bastin Hall response, replace the mixed
crossed terms by the actual massive-Dirac finite-cutoff model kernels plus
their explicit block defects. The model axes are permuted **only** in the
swapped orientation; the finite measured and source blocks already come
from their own ordered products. The other placements (including both
crossed endpoints), Born and ladder, cutoff and sea are unchanged.
No block defect is assumed small and no continuum limit is claimed. -/
theorem finiteSiteBastinHall_fourthOrder_eq_massiveDirac_add_blockDefects
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (embed : S → EuclideanSpace ℂ (Fin 2) →L[ℂ] H)
    (proj : S → H →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hP : ∀ a, IsSelfAdjoint ((embed a).comp (proj a)))
    (u : Ω → S → ℝ) (variance : ℝ)
    (hV : ∀ ω, (ens.impurityPotential ω).1 = ∑ a, (u ω a : ℂ) • (embed a).comp (proj a))
    (hpair : ∀ a b, ens.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (hfour : ∀ a b c d, ens.average (fun ω => (u ω a : ℂ) * u ω b * u ω c * u ω d) =
        ens.scalarPairMoment u a b * ens.scalarPairMoment u c d +
          ens.scalarPairMoment u a c * ens.scalarPairMoment u b d +
          ens.scalarPairMoment u a d * ens.scalarPairMoment u b c)
    (μ η lo hi : ℝ) (hη : 0 < η) (hμ : μ ∈ Set.Icc lo hi)
    (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (sep : S → S → (Fin 2 → ℝ)) (hsep : ∀ a b, sep b a = -sep a b)
    (gR gA : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (J : Bool → Fin 2 → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ)
    (hr : ∀ a b, siteMatrixBlock embed proj (ens.freeGreenOfRegulator μ η) a b = gR (sep a b))
    (ha : ∀ a b, siteMatrixBlock embed proj (ens.freeGreenOfRegulator μ (-η)) a b = gA (sep a b))
    (hm : ∀ (s : Bool) a b, siteMatrixBlock embed proj
      (ens.freeGreenOfRegulator μ (-η) * (if s then Y else X) * ens.freeGreenOfRegulator μ η)
      a b = J s 0 (sep a b))
    (hs : ∀ (s : Bool) a b, siteMatrixBlock embed proj
      (ens.freeGreenOfRegulator μ η * (if s then X else Y) * ens.freeGreenOfRegulator μ (-η))
      a b = J s 1 (sep a b))
    (v m g hbar pMax : ℝ) :
    let P := fun a => (embed a).comp (proj a)
    let C := ens.scalarPairMoment u
    let R := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix .retarded v m μ η g hbar pMax
    let A := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix .advanced v m μ η g hbar pMax
    let j := fun (s : Bool) (i : Fin 2) => finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
      (if s then 1 - i else i) v m μ η g hbar pMax
    let model := fun s d r => gaussianCrossedTraceKernel d R A (j s) r +
      gaussianCrossedBlockDefect d gR gA R A (J s) (j s) r
    let cross := fun s => ∑ a, ∑ b, (model s .x (sep a b) + model s .psi (sep a b))
    HasFiniteSiteBastinHallRAFourthCoefficient ens μ η lo hi X Y
      ((finiteSiteOrderedRAFourthTopology ens P C variance μ η X Y (cross false) -
        finiteSiteOrderedRAFourthTopology ens P C variance μ η Y X (cross true)) / 2) := by
  intro P C R A j model cross
  obtain ⟨rem, hcont, hcoef, hrem⟩ := finiteSiteBastinHall_fourthOrder_eq_born_ladder_and_crossed
    ens embed proj hP u variance hV hpair hfour μ η lo hi hη hμ X Y hX hY sep hsep gR gA J hr ha hm hs
  let finite := fun (s : Bool) => ∑ a, ∑ b,
    (gaussianCrossedTraceKernel .x gR gA (J s) (sep a b) +
      gaussianCrossedTraceKernel .psi gR gA (J s) (sep a b))
  have hfinite : rem 0 =
      (finiteSiteOrderedRAFourthTopology ens P C variance μ η X Y (finite false) -
        finiteSiteOrderedRAFourthTopology ens P C variance μ η Y X (finite true)) / 2 := hcoef
  have hmodel (s : Bool) (d : GaussianCrossedDiagram) (r : Fin 2 → ℝ) :
      gaussianCrossedTraceKernel d gR gA (J s) r = model s d r := by
    cases s
    · exact finiteSiteGaussianCrossedTraceKernel_eq_model_add_blockDefect d v m μ η g hbar pMax gR gA (J false) r
    · exact gaussianCrossedTraceKernel_eq_reference_add_defect d gR gA R A (J true) (j true) r
  have hcross (s : Bool) : finite s = cross s := by
    simp only [finite, cross, hmodel]
  refine ⟨rem, hcont, ?_, hrem⟩
  rw [hfinite, hcross false, hcross true]

end

end QuantumTheory.Models.MassiveDirac
