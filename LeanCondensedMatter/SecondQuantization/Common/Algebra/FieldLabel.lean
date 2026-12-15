import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import Mathlib.Analysis.Complex.Exponential

set_option linter.style.header false

/-!
# Ladder field labels

Statistics-independent creation and annihilation labels, finite enumeration, signed energy shifts,
and realization by supplied ladder operators. The same labels describe external and interaction legs.
Number-conserving vertex labels encode ordered creation and annihilation families of arbitrary size.
-/

namespace SecondQuantization
namespace Common

variable {Mode : Type*}

/-- A labelled ladder field, carrying either an annihilation or creation mode. -/
inductive FieldLabel (Mode : Type*) where
  | annihilation (mode : Mode)
  | creation (mode : Mode)
  deriving DecidableEq

/-- Field labels are equivalent to two tagged copies of the mode type. -/
def FieldLabel.equivSum : FieldLabel Mode ≃ Mode ⊕ Mode where
  toFun
    | .annihilation i => Sum.inl i
    | .creation i => Sum.inr i
  invFun
    | Sum.inl i => .annihilation i
    | Sum.inr i => .creation i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

noncomputable instance FieldLabel.instFintype [Fintype Mode] :
    Fintype (FieldLabel Mode) :=
  Fintype.ofEquiv (Mode ⊕ Mode) FieldLabel.equivSum.symm

variable {Config : Type*}

namespace FieldLabel

/-- The signed energy shift of a ladder field under the free Hamiltonian. -/
@[simp]
def energyShift (ε : Mode → ℝ) : FieldLabel Mode → ℝ
  | .creation i => ε i
  | .annihilation i => -ε i

/-- The free Gibbs rotation factor, independent of the ladder representation and statistics. -/
noncomputable def kmsFactor (ε : Mode → ℝ) (β : ℝ) : FieldLabel Mode → ℂ
  | .annihilation i => Complex.exp ((β : ℂ) * (ε i : ℂ))
  | .creation i => Complex.exp (-(β : ℂ) * (ε i : ℂ))

/-- Scalar coefficient of the exchange bracket of two ladder fields. -/
noncomputable def exchangeValue [DecidableEq Mode] (s : Statistics) :
    FieldLabel Mode → FieldLabel Mode → ℂ
  | .annihilation i, .creation j => if i = j then 1 else 0
  | .creation i, .annihilation j => if i = j then
      (match s with | .boson => -1 | .fermion => 1) else 0
  | .annihilation _, .annihilation _ => 0
  | .creation _, .creation _ => 0

/-- Realize a ladder field using arbitrary creation and annihilation maps. -/
@[simp]
def ladderOperator (leg : FieldLabel Mode)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  match leg with
  | .creation i => create i
  | .annihilation i => annihilate i

/-- The total energy shift of a finite family of ladder fields, independent of its ordering. -/
def totalEnergyShift {n : ℕ} (ε : Mode → ℝ) (fields : Fin n → FieldLabel Mode) : ℝ :=
  ∑ i, (fields i).energyShift ε

end FieldLabel

/-- Labels of a number-conserving k-body vertex: k creation and k annihilation modes. -/
structure NumberConservingVertexLabel (Mode : Type*) (k : ℕ) where
  /-- Creation modes, in left-to-right operator order. -/
  creationModes : Fin k → Mode
  /-- Annihilation modes, in right-to-left operator order. -/
  annihilationModes : Fin k → Mode
  deriving DecidableEq, Fintype

/-- The normal-ordered fields of a number-conserving vertex, with annihilation modes
in reverse order so that the first annihilation acts first. -/
def NumberConservingVertexLabel.localLeg {k : ℕ} (q : NumberConservingVertexLabel Mode k) :
    Fin (k + k) → FieldLabel Mode :=
  Fin.addCases (fun i => .creation (q.creationModes i))
    (fun i => .annihilation (q.annihilationModes i.rev))

/-- Subtracting a uniform chemical potential from the dispersion does not change
the energy shift of a vertex with equally many creation and annihilation fields. -/
theorem NumberConservingVertexLabel.totalEnergyShift_sub_chemicalPotential {k : ℕ}
    (q : NumberConservingVertexLabel Mode k) (ε : Mode → ℝ) (μ : ℝ) :
    FieldLabel.totalEnergyShift (fun i => ε i - μ) q.localLeg =
      FieldLabel.totalEnergyShift ε q.localLeg := by
  simp only [FieldLabel.totalEnergyShift, Fin.sum_univ_add,
    NumberConservingVertexLabel.localLeg, Fin.addCases_left, Fin.addCases_right,
    FieldLabel.energyShift]
  simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Fin.sum_const, nsmul_eq_mul]
  ring

/-- A two-body interaction vertex is the k = 2 specialization. -/
abbrev QuarticVertexLabel (Mode : Type*) := NumberConservingVertexLabel Mode 2

/-- The four semantic local legs of a two-body vertex. -/
abbrev quarticLocalLeg (q : QuarticVertexLabel Mode) : Fin 4 → FieldLabel Mode :=
  q.localLeg

@[simp]
theorem NumberConservingVertexLabel.localLeg_two (q : QuarticVertexLabel Mode) :
    q.localLeg = ![.creation (q.creationModes 0), .creation (q.creationModes 1),
      .annihilation (q.annihilationModes 1), .annihilation (q.annihilationModes 0)] := by
  funext l
  fin_cases l <;> rfl

/-- Ordered product for a vertex described by a finite family of ladder fields, whose width may depend on its label. -/
noncomputable abbrev fieldVertexOperator {Label : Type*} {width : Label → ℕ}
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (legs : ∀ q : Label, Fin (width q) → FieldLabel Mode) (q : Label) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  orderedOperatorProduct (fun l : FieldLabel Mode => l.ladderOperator create annihilate) (legs q)

/-- Interaction on a finite set of labels with label-dependent local widths. -/
noncomputable def fieldInteractionOn {Label : Type*} {width : Label → ℕ} (support : Finset Label)
    (create annihilate : Mode → AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config)
    (legs : ∀ q : Label, Fin (width q) → FieldLabel Mode) (g : Label → ℂ) :
    AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config :=
  ∑ q ∈ support, g q • fieldVertexOperator create annihilate legs q

/-- The canonical external labels for `T c_i(τ) c_j†(τ')`: external slot `0` is annihilation
mode `i`, and external slot `1` is creation mode `j`. -/
def twoPointExternalLabels (i j : Mode) : Fin 2 → FieldLabel Mode :=
  fun e => if e = 0 then .annihilation i else .creation j

@[simp]
theorem twoPointExternalLabels_zero (i j : Mode) :
    twoPointExternalLabels i j 0 = FieldLabel.annihilation i := by
  simp [twoPointExternalLabels]

@[simp]
theorem twoPointExternalLabels_one (i j : Mode) :
    twoPointExternalLabels i j 1 = FieldLabel.creation j := by
  simp [twoPointExternalLabels]

end Common
end SecondQuantization
