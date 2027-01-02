import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.Heisenberg

set_option linter.style.header false

/-!
# Imaginary-time evolution of ordered ladder products

Each vertex label can carry an ordered family of creation and annihilation operators of its own width. The scalar
evolution of its product is determined by the sum of the individual energy shifts,
independently of the number of operators or particle statistics.
-/

namespace SecondQuantization
namespace Common

/-- The two fixed external times in their canonical external-event order. -/
def twoPointExternalTimes (τ τ' : ℝ) : Fin 2 → ℝ :=
  fun e => if e = 0 then τ else τ'

@[simp]
theorem twoPointExternalTimes_zero (τ τ' : ℝ) : twoPointExternalTimes τ τ' 0 = τ := by
  simp [twoPointExternalTimes]

@[simp]
theorem twoPointExternalTimes_one (τ τ' : ℝ) : twoPointExternalTimes τ τ' 1 = τ' := by
  simp [twoPointExternalTimes]

/-- Assign each elementary external leg to its time-local bilinear. -/
def pairedExternalOwner (e : Fin 4) : Fin 2 :=
  if e.val < 2 then 0 else 1

/-- The four external times of two bilinears in fixed creation-annihilation order. -/
def pairedExternalTimes (τ τ' : ℝ) : Fin 4 → ℝ :=
  twoPointExternalTimes τ τ' ∘ pairedExternalOwner

noncomputable section

variable {Mode Label : Type*} {width : Label → ℕ}

/-- Conversion from evolution by H − μN to evolution by H for one ladder
insertion. A constant dispersion μ gives the signed shift ±μ for either statistics. -/
noncomputable def ladderChemicalPotentialFactor (μ τ : ℝ) (label : LadderLabel Mode) : ℂ :=
  Complex.exp ((τ : ℂ) * (label.energyShift (G := ℝ) (fun _ => μ) : ℂ))

/-- The chemical-potential factors of insertions at independent imaginary times. -/
noncomputable def insertionChemicalPotentialFactor {ι : Type*} [Fintype ι]
    (μ : ℝ) (labels : ι → LadderLabel Mode) (times : ι → ℝ) : ℂ :=
  ∏ i, ladderChemicalPotentialFactor μ (times i) (labels i)

/-- Scalar imaginary-time factor of an ordered family of ladder operators. -/
noncomputable def vertexTimeFactor (ε : Mode → ℝ)
    (legs : ∀ q : Label, Fin (width q) → LadderLabel Mode) (q : Label) (τ : ℝ) : ℂ :=
  Complex.exp ((τ : ℂ) * (LadderLabel.totalEnergyShift (G := ℝ) ε (legs q) : ℂ))

/-- The scalar time factor of each vertex is continuous. -/
theorem continuous_vertexTimeFactor (ε : Mode → ℝ)
    (legs : ∀ q : Label, Fin (width q) → LadderLabel Mode) (q : Label) :
    Continuous (vertexTimeFactor ε legs q) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)

/-- A vertex assembled from ladder eigenoperators evolves with the total energy shift
of its ordered operators. The number of operators is arbitrary. -/
theorem heisenbergEvolve_ladderProduct
    {B : Type*} [Ring B] [Algebra ℂ B] (α : B ≃ₐ[ℂ] B) (ε : Mode → ℝ)
    (create annihilate : Mode → B)
    (legs : ∀ q : Label, Fin (width q) → LadderLabel Mode) (q : Label) (τ : ℝ)
    (hevolve : ∀ C : LadderLabel Mode, α (C.ladderOperator create annihilate) =
      Complex.exp ((τ : ℂ) * (C.energyShift (G := ℝ) ε : ℂ)) • C.ladderOperator create annihilate) :
    α (ladderProduct create annihilate (List.ofFn (legs q))) =
      vertexTimeFactor ε legs q τ •
        ladderProduct create annihilate (List.ofFn (legs q)) := by
  simp only [ladderProduct, List.map_ofFn, Function.comp_def]
  exact heisenbergEvolve_prod_ofFn_eq_smul α τ
    (fun l => (legs q l).ladderOperator create annihilate)
    (fun l => (legs q l).energyShift ε) (fun l => hevolve (legs q l))

end
end Common
end SecondQuantization
