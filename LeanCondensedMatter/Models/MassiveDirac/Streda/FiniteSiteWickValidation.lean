import LeanCondensedMatter.Models.MassiveDirac.Streda.FiniteSiteHallComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.style.header false

/-!
# Finite-site Wick moment validation

Two independent three-point variables give a finite static ensemble that matches the
centered Gaussian pair and fourth moments, but not the sixth moment. The same random
configuration supplies every insertion. The fourth-order input is Isserlis's three
pairings, not a law deduced from the variance: another finite centered ensemble has
the same pair moments, but a different fourth moment.

The matched witness instantiates the actual finite-site strict-step Bastin theorem.
Neither a Gaussian law nor the full metallic crossed conductivity is asserted.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteSiteWickValidation

open QuantumTheory.Transport
open scoped BigOperators

noncomputable section

/-- The two sites choose their static amplitudes independently. -/
abbrev Configuration := Fin 3 × Fin 3

/-- The fourth-moment-matched marginal has amplitudes `-1,0,1`; the comparison
marginal has `-2/3,0,2/3`. -/
def amplitude (matched : Bool) (q : Fin 3) : ℝ :=
  if q = 1 then 0 else (if q = 0 then -1 else 1) * (if matched then 1 else 2 / 3)

private def weight (matched : Bool) (q : Fin 3) : ℝ :=
  if q = 1 then (if matched then 2 / 3 else 1 / 4) else
    (if matched then 1 / 6 else 3 / 8)

/-- One configuration supplies a single static amplitude at each site. -/
def siteAmplitude (matched : Bool) (q : Configuration) (a : Fin 2) : ℝ :=
  amplitude matched (if a = 0 then q.1 else q.2)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem isSelfAdjoint_siteTerm (matched : Bool) (q : Configuration)
    (P : Fin 2 → Observable H) (a : Fin 2) :
    IsSelfAdjoint ((siteAmplitude matched q a : ℂ) • (P a).1) :=
  (show IsSelfAdjoint (siteAmplitude matched q a : ℂ) by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]).smul (P a).2

/-- Normalized product ensemble acting on supplied self-adjoint site operators.
This allows rank-two spinor site fibers without any rank-one restriction. -/
def ensemble (matched : Bool) (base : Observable H) (P : Fin 2 → Observable H) :
    FiniteDisorderEnsemble (H := H) (Ω := Configuration) where
  baseHamiltonian := base
  impurityPotential q := ⟨∑ a, (siteAmplitude matched q a : ℂ) • (P a).1, by
    rw [Fin.sum_univ_two]
    exact (isSelfAdjoint_siteTerm matched q P 0).add (isSelfAdjoint_siteTerm matched q P 1)⟩
  law := {
    weights := Finsupp.equivFunOnFinite.symm fun q => weight matched q.1 * weight matched q.2
    nonneg q := by
      cases matched <;> by_cases h₁ : q.1 = 1 <;> by_cases h₂ : q.2 = 1 <;>
        norm_num [weight, h₁, h₂]
    total := by
      cases matched <;>
        norm_num [Finsupp.sum_fintype, weight, Fintype.sum_prod_type, Fin.sum_univ_three] }

variable (base : Observable H) (P : Fin 2 → Observable H)

private theorem average_apply (matched : Bool) (f : Configuration → ℂ) :
    (ensemble matched base P).average f =
      ∑ q, ((weight matched q.1 * weight matched q.2 : ℝ) : ℂ) * f q := rfl

/-- Both finite laws are centered at each site. -/
theorem average_siteAmplitude_eq_zero (matched : Bool) (a : Fin 2) :
    (ensemble matched base P).average (fun q => (siteAmplitude matched q a : ℂ)) = 0 := by
  cases matched <;> fin_cases a <;> rw [average_apply] <;>
    apply Complex.ext <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, weight, siteAmplitude, amplitude]

/-- Both finite laws have the same site-diagonal covariance `1/3`. -/
theorem pairMoment_eq (matched : Bool) (a b : Fin 2) :
    (ensemble matched base P).scalarPairMoment (siteAmplitude matched) a b =
      if b = a then (1 : ℂ) / 3 else 0 := by
  cases matched <;> fin_cases a <;> fin_cases b <;>
    rw [FiniteDisorderEnsemble.scalarPairMoment, average_apply] <;>
    apply Complex.ext <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, weight, siteAmplitude, amplitude]

/-- The first finite law realizes the actual three-pair fourth rule for all two-site labels. -/
theorem fourthMoment_eq_pairings (a b c d : Fin 2) :
    let ens := ensemble true base P
    let u := siteAmplitude true
    let C := ens.scalarPairMoment u
    ens.average (fun q => (u q a : ℂ) * u q b * u q c * u q d) =
      C a b * C c d + C a c * C b d + C a d * C b c := by
  dsimp only
  simp only [pairMoment_eq]
  rw [average_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, weight, siteAmplitude, amplitude]

/-- The second law, despite its identical covariance, fails the diagonal fourth rule. -/
theorem comparison_fourthMoment (a : Fin 2) :
    (ensemble false base P).average (fun q => (siteAmplitude false q a : ℂ)^4) = 4 / 27 := by
  fin_cases a <;> rw [average_apply] <;> apply Complex.ext <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, weight, siteAmplitude, amplitude]

/-- The comparison ensemble fails the Wick identity with four insertions at one site. -/
theorem comparison_not_fourthPairing (a : Fin 2) :
    let ens := ensemble false base P
    let C := ens.scalarPairMoment (siteAmplitude false) a a
    ens.average (fun q => (siteAmplitude false q a : ℂ)^4) ≠ 3 * C^2 := by
  dsimp only
  rw [comparison_fourthMoment, pairMoment_eq, ite_eq_left rfl]
  intro h
  have hr := congrArg Complex.re h
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply] at hr

/-- The matched sixth moment is not the centered Gaussian value `15 (1/3)^3 = 5/9`. -/
theorem matched_sixthMoment (a : Fin 2) :
    (ensemble true base P).average (fun q => (siteAmplitude true q a : ℂ)^6) = 1 / 3 := by
  fin_cases a <;> rw [average_apply] <;> apply Complex.ext <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, weight, siteAmplitude, amplitude]

-- Exercise the actual Hall/Bastin endpoint with the finite ensemble, not a parallel expansion.
example [FiniteDimensional ℂ H] (μ η lo hi : ℝ) (hη : 0 < η) (hμ : μ ∈ Set.Icc lo hi)
    (X Y : H →L[ℂ] H) :=
  finiteSiteBastinHall_fourthOrder_of_site_wick (ensemble true base P) (fun a => (P a).1)
    (siteAmplitude true) (1 / 3) (fun _ => rfl)
    (fun a b => by simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      pairMoment_eq base P true a b)
    (fourthMoment_eq_pairings base P) μ η lo hi hη hμ X Y

end
end QuantumTheory.Models.MassiveDirac.FiniteSiteWickValidation
