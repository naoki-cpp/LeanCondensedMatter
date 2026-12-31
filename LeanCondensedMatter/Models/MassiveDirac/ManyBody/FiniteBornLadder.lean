import LeanCondensedMatter.Transport.Disorder.Ladder
import LeanCondensedMatter.Models.MassiveDirac.ManyBody.FiniteGridResponse
import LeanCondensedMatter.Transport.Disorder.SCBA
import LeanCondensedMatter.Transport.Disorder.Streda
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.QuadraticResponse

set_option linter.style.header false

/-!
# Finite SCBA ladder comparison for massive-Dirac Fock transport

The dressed source is the inverse ladder shift applied to the bare current.
The SCBA solution and the ladder use the same disorder second moment.
Only the RA trace is replaced. The exact RR/AA, sea and endpoint terms remain.
The Fock limit requires decay of the integrated propagator and connected vertex
residuals, which can include crossed contributions.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.LinearResponse QuantumTheory.Transport
open MeasureTheory Filter
open scoped BigOperators Topology

noncomputable section

variable {Grid Ω Mode : Type*} [Fintype Grid] [Fintype Ω]
variable [Fintype Mode]

local notation "Spinor" => EuclideanSpace ℂ (Fin 2 × Grid)
local notation "Op" => Spinor →L[ℂ] Spinor
local notation "Ensemble" => FiniteDisorderEnsemble (H := Spinor) (Ω := Ω)

variable [LinearOrder Mode]

set_option maxHeartbeats 600000 in
-- The sample basis and the two regulator-dependent response families elaborate together.
/-- If the integrated residual vanishes, replacing the RA term preserves the
finite-grid Fock comparison. This requires control of the connected insertion
as well as the two mean Green functions. No thermodynamic limit is taken. -/
theorem tendsto_finiteGridFockConductivity_quenched_sub_BornLadder
    {α : Type*} (L : Filter α) (η Γ : α → ℝ)
    (hpos : ∀ x, 0 < η x) (hη : Tendsto η L (nhdsWithin 0 (Set.Ioi 0)))
    (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
    (vol : PositiveVolume) (D : Ensemble)
    (b : Ω → OrthonormalBasis Mode ℂ Spinor) (ε : Ω → Mode → ℝ)
    (px py : Grid → ℝ) (e v m β μ : ℝ)
    (C : Ω → Op)
    (hbase : D.baseHamiltonian.1 = finiteGridHamiltonian px py v m 0)
    (hε : ∀ s i, (D.configurationHamiltonian s).1 (b s i) = (ε s i : ℂ) • b s i)
    (measured source : Fin 2) (hbar : ℝ) (hhbar : 0 < hbar)
    (a d radius : ℝ) (hr : 0 < radius)
    (hgap : ∀ s i j, ε s i ≠ ε s j → 2 * radius < |ε s i - ε s j|)
    (hl : ∀ s i, a ≤ ε s i - radius) (hu : ∀ s i, ε s i + radius ≤ d)
    (hblock : ∀ s i j, ε s i = ε s j →
      inner ℂ (b s i) (finiteGridCurrent measured e v (b s j)) = 0)
    (hstatic : ∀ s, let T := finiteGridConductivityTable (b s) (ε s) measured source e v β μ (C s)
      finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) 0 0 T.lehmann + T.contact = 0)
    (had : a ≤ d) (S : ∀ (x : α) (E : ℝ), D.FiniteSCBASolution E (Γ x))
    (hunit : ∀ x E, IsUnit (1 - retardedAdvancedLadderCLM D.secondMoment
      ((S x E).green .retarded) ((S x E).green .advanced))) :
    let X : Op := finiteGridCurrent measured e v
    let Y : Op := finiteGridCurrent source e v
    let f := SecondQuantization.Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β
    let f' := fun E : ℝ => Complex.ofReal (deriv f E)
    let R := fun x E => (S x E).green .retarded
    let A := fun x E => (S x E).green .advanced
    let Z := fun x E => (↑((hunit x E).unit⁻¹) : Op →L[ℂ] Op) Y
    let bound := fun x E => ‖f' E‖ *
      (((Module.finrank ℂ Spinor : ℝ) * ‖X‖) *
        D.twoGreenInsertionResidualBound E (Γ x) E (-(Γ x))
          (neg_ne_zero.mpr (S x E).broadening_pos.ne') Y (R x E) (Z x E) (A x E))
    let trace := fun x E => twoGreenVertexTraceKernel X (R x E) (Z x E) (A x E)
    ∀ hi : ∀ x, IntervalIntegrable (fun E => f' E *
      (D.averagedTwoGreenVertexTraceKernelOfRegulators E (Γ x) E (-(Γ x)) X Y - trace x E)) volume a d,
    let correction := fun x => D.retardedAdvancedCorrection (Γ x) X Y a d f' (trace x) (hi x)
    let bastin := fun x => D.average (fun s => regularizedTracedBastinEnergyIntegral
      (D.configurationHamiltonian s).1 X Y (Γ x) a d (fun E => (f E : ℂ))
      (D.configurationHamiltonian s).2 (S x a).broadening_pos
      (SecondQuantization.Fermionic.Transport.intervalIntegrable_fermiWeight β μ a d))
    let pref := bastinStredaTraceConductivityPrefactor hbar / vol.volume
    (∀ x, IntervalIntegrable (bound x) volume a d) →
    Tendsto (fun x => ∫ E in a..d, bound x E) L (nhds 0) →
    Tendsto (fun x =>
      (D.average (fun s => finiteGridFockConductivity vol (b s) (ε s) px py e v m β μ
        (D.impurityPotential s).1 (C s) (D.impurityPotential s).2 measured source hbar hhbar 0
        (η x) (hpos x))).re - pref * (bastin x + correction x).re)
      L (nhds 0) := by
  intro X Y f f' R A Z bound trace hi correction bastin pref hint hsmall
  have hf (E : ℝ) : DifferentiableAt ℝ f E :=
    SecondQuantization.Fermionic.Transport.differentiableAt_fermiWeight β μ E
  have hc : Tendsto correction L (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hsmall
    exact .of_forall fun x => D.norm_retardedAdvancedCorrection_le (Γ x)
      (S x a).broadening_pos.ne' X Y a d had f' (R x) (Z x) (A x) (hi x) (hint x)
  have hs (s : Ω) : (D.configurationHamiltonian s).1 =
      finiteGridHamiltonian px py v m (D.impurityPotential s).1 := by
    change D.baseHamiltonian.1 + (D.impurityPotential s).1 = _
    rw [hbase]
    simp [finiteGridHamiltonian]
  have h := tendsto_finiteGridFockConductivity_quenched_sub_bastin L η Γ hpos hη
    (fun x => (S x a).broadening_pos) hΓ vol
    D.law.weights b ε px py e v m β μ (fun s => (D.impurityPotential s).1) C
    (fun s => (D.impurityPotential s).2) (fun s i => by rw [← hs]; exact hε s i)
    measured source hbar hhbar a d radius hr hgap hl hu hblock hstatic
  have hre : Tendsto (fun x => pref * (correction x).re) L (nhds 0) := by
    simpa [Function.comp_def] using ((Complex.continuous_re.tendsto 0).comp hc).const_mul pref
  have hdiff := h.sub hre
  rw [sub_zero] at hdiff
  refine hdiff.congr' (.of_forall fun x => ?_)
  simp only [Complex.add_re, mul_add, sub_add_eq_sub_sub]
  congr 1
  have reSum (g : Ω → ℂ) : (∑ s, g s).re = ∑ s, (g s).re := by
    simpa only [Complex.reCLM_apply] using map_sum Complex.reCLM g Finset.univ
  simp only [bastin, FiniteDisorderEnsemble.average, LinearMap.finiteWeightedAverage,
    LinearMap.finiteWeightedSum_apply, smul_eq_mul, reSum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro s _
  let H : {A : Op // IsSelfAdjoint A} :=
    ⟨_, finiteGridHamiltonian_isSelfAdjoint px py v m _ (D.impurityPotential s).2⟩
  have heq : H = D.configurationHamiltonian s := Subtype.ext (hs s).symm
  have hi := SecondQuantization.Fermionic.Transport.intervalIntegrable_fermiWeight β μ a d
  have hb := regularizedTracedBastinEnergyIntegral_conjStarAlgEquiv (b s).repr
    H.1 X Y (Γ x) a d (fun E => (f E : ℂ)) H.2 (S x a).broadening_pos hi
  have hcast := congrArg (fun K : {A : Op // IsSelfAdjoint A} =>
    regularizedTracedBastinEnergyIntegral K.1 X Y (Γ x) a d (fun E => (f E : ℂ))
      K.2 (S x a).broadening_pos hi) heq
  erw [hb.trans hcast]
  ring

end

end QuantumTheory.Models.MassiveDirac
