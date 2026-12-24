import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Imaginary-time evolution of ordered field products

Each vertex label can carry an ordered family of creation and annihilation fields of its own width. The scalar
evolution of its product is determined by the sum of the individual energy shifts,
independently of the number of fields or particle statistics.
-/

namespace SecondQuantization
namespace Common

/-- A single creation or annihilation field together with its imaginary time. -/
structure TimedField (Mode : Type*) where
  /-- The imaginary time attached to the field. -/
  time : ℝ
  /-- The creation or annihilation label carried by the field. -/
  label : Common.FieldLabel Mode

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

variable {Mode Config Label : Type*} {width : Label → ℕ}

/-- Scalar imaginary-time factor of an ordered family of ladder fields. -/
noncomputable def vertexTimeFactor (ε : Mode → ℝ)
    (legs : ∀ q : Label, Fin (width q) → FieldLabel Mode) (q : Label) (τ : ℝ) : ℂ :=
  Complex.exp ((τ : ℂ) * (FieldLabel.totalEnergyShift ε (legs q) : ℂ))

/-- The scalar time factor of each vertex is continuous. -/
theorem continuous_vertexTimeFactor (ε : Mode → ℝ)
    (legs : ∀ q : Label, Fin (width q) → FieldLabel Mode) (q : Label) :
    Continuous (vertexTimeFactor ε legs q) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)

/-- A labelled ladder field inherits the free-evolution law of its creation or
annihilation operator, independently of statistics. -/
theorem heisenbergEvolve_ladderOperator
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (τ : ℝ) (field : FieldLabel Mode)
    (hcreate : ∀ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    heisenbergEvolve energy τ (field.ladderOperator create annihilate) =
      Complex.exp ((τ : ℂ) * (field.energyShift ε : ℂ)) •
        field.ladderOperator create annihilate := by
  cases field with
  | creation i => exact hcreate i
  | annihilation i =>
      simpa only [FieldLabel.ladderOperator, FieldLabel.energyShift,
        Complex.ofReal_neg, mul_neg, neg_mul] using hannihilate i

/-- A vertex assembled from ladder eigenoperators evolves with the total energy shift
of its ordered fields. The number of fields is arbitrary. -/
theorem heisenbergEvolve_fieldProduct
    (energy : Config → ℝ) (ε : Mode → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (legs : ∀ q : Label, Fin (width q) → FieldLabel Mode) (q : Label) (τ : ℝ)
    (hcreate : ∀ i, heisenbergEvolve energy τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i)
    (hannihilate : ∀ i, heisenbergEvolve energy τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i) :
    heisenbergEvolve energy τ
        (fieldVertexOperator create annihilate legs q) =
      vertexTimeFactor ε legs q τ •
        fieldVertexOperator create annihilate legs q := by
  exact heisenbergEvolve_prod_ofFn_eq_smul energy τ
    (fun l => (legs q l).ladderOperator create annihilate)
    (fun l => (legs q l).energyShift ε) (fun l =>
      heisenbergEvolve_ladderOperator energy ε create annihilate τ (legs q l)
        hcreate hannihilate)

/-- The interaction-picture evolution of a number-conserving vertex is unchanged
by a uniform chemical-potential shift, for any ladder representation with the
energy-shift laws for the free Hamiltonian. -/
theorem interactionPicture_numberConservingVertex_sub_chemicalPotential
    (energy : (Mode → ℝ) → Config → ℝ)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (ε : Mode → ℝ) (μ τ : ℝ) {k : ℕ} (q : NumberConservingVertexLabel Mode k)
    (hcreate : ∀ η i, heisenbergEvolve (energy η) τ (create i) =
      Complex.exp ((τ : ℂ) * (η i : ℂ)) • create i)
    (hannihilate : ∀ η i, heisenbergEvolve (energy η) τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (η i : ℂ)) • annihilate i) :
    interactionPicture (energy ε)
        (fieldVertexOperator create annihilate NumberConservingVertexLabel.localLeg q) τ =
      interactionPicture (energy (fun i => ε i - μ))
        (fieldVertexOperator create annihilate NumberConservingVertexLabel.localLeg q) τ := by
  have hevolve (η : Mode → ℝ) :
      interactionPicture (energy η)
          (fieldVertexOperator create annihilate NumberConservingVertexLabel.localLeg q) τ =
        vertexTimeFactor η NumberConservingVertexLabel.localLeg q τ •
          fieldVertexOperator create annihilate NumberConservingVertexLabel.localLeg q :=
    heisenbergEvolve_fieldProduct (energy η) η create annihilate
      NumberConservingVertexLabel.localLeg q τ (hcreate η) (hannihilate η)
  rw [hevolve ε, hevolve (fun i => ε i - μ)]
  simp only [vertexTimeFactor, q.totalEnergyShift_sub_chemicalPotential ε μ]

end
end Common
end SecondQuantization
