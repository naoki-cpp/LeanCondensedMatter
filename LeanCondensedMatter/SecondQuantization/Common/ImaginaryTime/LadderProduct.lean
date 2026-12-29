import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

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
  Complex.exp ((τ : ℂ) * (label.energyShift (fun _ => μ) : ℂ))

/-- The chemical-potential factors of insertions at independent imaginary times. -/
noncomputable def insertionChemicalPotentialFactor {ι : Type*} [Fintype ι]
    (μ : ℝ) (labels : ι → LadderLabel Mode) (times : ι → ℝ) : ℂ :=
  ∏ i, ladderChemicalPotentialFactor μ (times i) (labels i)

/-- Only the time-weighted sum of the signed shifts enters the exponent. -/
theorem insertionChemicalPotentialFactor_eq_exp_sum {ι : Type*} [Fintype ι]
    (μ : ℝ) (labels : ι → LadderLabel Mode) (times : ι → ℝ) :
    insertionChemicalPotentialFactor μ labels times =
      Complex.exp (∑ i, (times i : ℂ) * ((labels i).energyShift (fun _ => μ) : ℂ)) := by
  simp only [insertionChemicalPotentialFactor, ladderChemicalPotentialFactor, Complex.exp_sum]

/-- Scalar imaginary-time factor of an ordered family of ladder operators. -/
noncomputable def vertexTimeFactor (ε : Mode → ℝ)
    (legs : ∀ q : Label, Fin (width q) → LadderLabel Mode) (q : Label) (τ : ℝ) : ℂ :=
  Complex.exp ((τ : ℂ) * (LadderLabel.totalEnergyShift ε (legs q) : ℂ))

/-- The scalar time factor of each vertex is continuous. -/
theorem continuous_vertexTimeFactor (ε : Mode → ℝ)
    (legs : ∀ q : Label, Fin (width q) → LadderLabel Mode) (q : Label) :
    Continuous (vertexTimeFactor ε legs q) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)

/-- A labelled ladder operator inherits the free-evolution law of its creation or
annihilation operator, independently of statistics. -/
theorem heisenbergEvolve_ladderOperator
    {B : Type*} [Ring B] [Algebra ℂ B] (α : B ≃ₐ[ℂ] B) (ε : Mode → ℝ)
    (create annihilate : Mode → B)
    (τ : ℝ) (field : LadderLabel Mode)
    (hcreate : ∀ i, α (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ i, α (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    α (field.ladderOperator create annihilate) =
      Complex.exp ((τ : ℂ) * (field.energyShift ε : ℂ)) •
        field.ladderOperator create annihilate := by
  cases field with
  | creation i => exact hcreate i
  | annihilation i =>
      simpa only [LadderLabel.ladderOperator, LadderLabel.energyShift,
        Complex.ofReal_neg, mul_neg, neg_mul] using hannihilate i

/-- Shifting the one-particle dispersion changes a ladder eigenoperator by its
signed chemical-potential factor for either statistics. -/
theorem heisenbergEvolve_ladderOperator_sub_chemicalPotential
    {B : Type*} [Ring B] [Algebra ℂ B] (α : (Mode → ℝ) → B ≃ₐ[ℂ] B)
    (create annihilate : Mode → B) (ε : Mode → ℝ) (μ τ : ℝ) (l : LadderLabel Mode)
    (hc : ∀ η i, α η (create i) = Complex.exp ((τ : ℂ) * (η i : ℂ)) • create i)
    (ha : ∀ η i, α η (annihilate i) = Complex.exp (-(τ : ℂ) * (η i : ℂ)) • annihilate i) :
    α ε (l.ladderOperator create annihilate) =
      ladderChemicalPotentialFactor μ τ l •
        α (fun i => ε i - μ) (l.ladderOperator create annihilate) := by
  have h (η : Mode → ℝ) :=
    heisenbergEvolve_ladderOperator (α η) η create annihilate τ l (hc η) (ha η)
  have hshift : l.energyShift (fun _ => μ) + l.energyShift (fun i => ε i - μ) =
      l.energyShift ε := by
    cases l <;> simp only [LadderLabel.energyShift] <;> ring
  rw [h ε, h (fun i => ε i - μ), ladderChemicalPotentialFactor, smul_smul,
    ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, hshift]

/-- A vertex assembled from ladder eigenoperators evolves with the total energy shift
of its ordered operators. The number of operators is arbitrary. -/
theorem heisenbergEvolve_ladderProduct
    {B : Type*} [Ring B] [Algebra ℂ B] (α : B ≃ₐ[ℂ] B) (ε : Mode → ℝ)
    (create annihilate : Mode → B)
    (legs : ∀ q : Label, Fin (width q) → LadderLabel Mode) (q : Label) (τ : ℝ)
    (hcreate : ∀ i, α (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ i, α (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    α (ladderProduct create annihilate (List.ofFn (legs q))) =
      vertexTimeFactor ε legs q τ •
        ladderProduct create annihilate (List.ofFn (legs q)) := by
  simp only [ladderProduct, List.map_ofFn, Function.comp_def]
  exact heisenbergEvolve_prod_ofFn_eq_smul α τ
    (fun l => (legs q l).ladderOperator create annihilate)
    (fun l => (legs q l).energyShift ε) (fun l =>
      heisenbergEvolve_ladderOperator α ε create annihilate τ (legs q l)
        hcreate hannihilate)

/-- The interaction-picture evolution of a number-conserving vertex is unchanged
by a uniform chemical-potential shift, for any ladder representation with the
energy-shift laws for the free Hamiltonian. -/
theorem interactionPicture_numberConservingVertex_sub_chemicalPotential
    {B : Type*} [Ring B] [Algebra ℂ B] (α : (Mode → ℝ) → B ≃ₐ[ℂ] B)
    (create annihilate : Mode → B)
    (ε : Mode → ℝ) (μ τ : ℝ) {k : ℕ} (q : NumberConservingVertexLabel Mode k)
    (hcreate : ∀ η i, α η (create i) =
      Complex.exp ((τ : ℂ) * (η i : ℂ)) • create i)
    (hannihilate : ∀ η i, α η (annihilate i) =
      Complex.exp (-(τ : ℂ) * (η i : ℂ)) • annihilate i) :
    α ε (ladderProduct create annihilate (List.ofFn q.localLeg)) =
      α (fun i => ε i - μ) (ladderProduct create annihilate (List.ofFn q.localLeg)) := by
  have hevolve (η : Mode → ℝ) :
      α η (ladderProduct create annihilate (List.ofFn q.localLeg)) =
        vertexTimeFactor η NumberConservingVertexLabel.localLeg q τ •
          ladderProduct create annihilate (List.ofFn q.localLeg) :=
    heisenbergEvolve_ladderProduct (α η) η create annihilate
      NumberConservingVertexLabel.localLeg q τ (hcreate η) (hannihilate η)
  rw [hevolve ε, hevolve (fun i => ε i - μ)]
  simp only [vertexTimeFactor, q.totalEnergyShift_sub_chemicalPotential ε μ]

end
end Common
end SecondQuantization
