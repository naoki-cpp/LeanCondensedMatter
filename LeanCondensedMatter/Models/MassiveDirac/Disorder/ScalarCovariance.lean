import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import LeanCondensedMatter.Transport.Disorder.Born

set_option linter.style.header false

/-!
# Finite scalar disorder for the massive-Dirac AHE model

This module connects the concrete two-level massive-Dirac Hilbert space to the repository's
canonical exact finite-disorder second moment and Born self-energy.

The scalar assumption here is only an internal-space statement:

```text
Vω = uω I
```

on `DiracHilbert`. Under that exact finite-ensemble hypothesis,

```text
E[Vω X Vω] = E[uω²] X.
```

The theorem is exact for the supplied finite ensemble. It does not encode continuum momentum
transfer, white-noise delta covariance, a thermodynamic limit, or a weak-disorder closure. In
particular, the Born self-energy below remains a Born object; it is not identified with an exact
disorder-averaged Green operator.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory QuantumTheory.Transport

variable {Ω : Type*} [Fintype Ω]
variable {v m px py : ℝ}

/-- Exact finite scalar-disorder specialization of the massive-Dirac model at one momentum.

`impurityPotential_eq` says that disorder is scalar only in the two-component Dirac internal
space, as in Ado et al. (arXiv:1710.09354, Eqs. (1)–(2)). Their spatial correlator and
Gaussian law are not assumed here. -/
structure FiniteScalarDisorderModel (Ω : Type*) [Fintype Ω]
    (v m px py : ℝ) where
  /-- Canonical exact finite disorder ensemble. -/
  ensemble : FiniteDisorderEnsemble (H := DiracHilbert) (Ω := Ω)
  /-- Real scalar impurity amplitude in each finite configuration. -/
  amplitude : Ω → ℝ
  /-- The clean part of the ensemble is the massive-Dirac Hamiltonian at the supplied momentum. -/
  baseHamiltonian_eq :
    ensemble.baseHamiltonian.1 = hamiltonianOperator v m px py
  /-- Every impurity potential is proportional to the identity in Dirac internal space. -/
  impurityPotential_eq : ∀ ω,
    (ensemble.impurityPotential ω).1 =
      (amplitude ω : ℂ) • (1 : DiracHilbert →L[ℂ] DiracHilbert)

namespace FiniteScalarDisorderModel

variable (model : FiniteScalarDisorderModel Ω v m px py)

/-- Weighted finite scalar second moment `E[uω²]`, represented in `ℂ` so it acts directly on
bounded complex-linear operators. -/
noncomputable def secondMomentStrength : ℂ :=
  model.ensemble.scalarSecondMomentStrength model.amplitude

/-- Massive-Dirac scalar-disorder first-Born self-energy at an arbitrary signed regulator. This is
the exact finite second moment applied to the corresponding clean propagator, not an exact
disorder-averaged self-energy. -/
theorem bornSelfEnergyOfRegulator_eq_strength_smul
    (energy regulator : ℝ) :
    model.ensemble.bornSelfEnergyOfRegulator energy regulator =
      model.secondMomentStrength •
        resolvent (hamiltonianOperator v m px py)
          (spectralParameterOfRegulator energy regulator) := by
  unfold FiniteDisorderEnsemble.bornSelfEnergyOfRegulator
  rw [model.ensemble.secondMoment_eq_scalarSecondMomentStrength_smul_id
    model.amplitude model.impurityPotential_eq, smul_apply,
    ContinuousLinearMap.id_apply, FiniteDisorderEnsemble.freeGreenOfRegulator,
    model.baseHamiltonian_eq, secondMomentStrength]

end FiniteScalarDisorderModel

end

end QuantumTheory.Models.MassiveDirac
