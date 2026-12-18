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



private def fourMatrixBlockDefect (B C D E b c d e : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  Matrix.trace ((B - b) * C * D * E) + Matrix.trace (b * (C - c) * D * E) +
    Matrix.trace (b * c * (D - d) * E) + Matrix.trace (b * c * d * (E - e))

private theorem trace_four_blocks_sub (B C D E b c d e : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (B * C * D * E) - Matrix.trace (b * c * d * e) =
      fourMatrixBlockDefect B C D E b c d e := by
  simp only [fourMatrixBlockDefect, sub_mul, mul_sub, Matrix.trace_sub]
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
  match diagram with
  | .x => fourMatrixBlockDefect (J 0 r) (gR (-r)) (J 1 r) (gA (-r))
      (j 0 r) (R (-r)) (j 1 r) (A (-r))
  | .psi =>
    let z := fourMatrixBlockDefect (J 0 r) (gR (-r)) (gR r) (J 1 (-r))
      (j 0 r) (R (-r)) (R r) (j 1 (-r))
    z + (starRingEnd ℂ) z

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
  apply sub_eq_iff_eq_add'.mp
  cases diagram <;>
    simp only [finiteSiteGaussianCrossedBlockDefect,
      finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel, gaussianCrossedTraceKernel,
      ← trace_four_blocks_sub, map_sub]; abel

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

/-- The white-noise weight `g/a` per orthonormal site of cell area `a`, trace per area
`1/(N a)`, and four physical Fourier blocks each scaled by `a` give exactly
`g² · a` after the `N` translations of each separation are counted. This is a
finite normalization identity, not a continuum or cell-size limit. -/
theorem finiteSiteCrossed_whiteNoise_tracePerArea
    {S : Type*} [Fintype S] [Nonempty S] (sep : S → S → S)
    (hsep : ∀ x, Function.Bijective (sep x))
    (g a : ℝ) (ha : a ≠ 0) (K : S → ℂ) :
    ((g / a : ℝ) : ℂ)^2 / (((Fintype.card S : ℝ) * a : ℝ) : ℂ) *
        (∑ x, ∑ y, (a : ℂ)^4 * K (sep x y)) =
      (g : ℂ)^2 * ∑ r, (a : ℂ) * K r := by
  classical
  have he (x : S) : (∑ y, (a : ℂ)^4 * K (sep x y)) = ∑ r, (a : ℂ)^4 * K r :=
    (Equiv.ofBijective (sep x) (hsep x)).sum_comp (fun r => (a : ℂ)^4 * K r)
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hn : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end

end QuantumTheory.Models.MassiveDirac
