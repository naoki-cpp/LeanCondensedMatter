import LeanCondensedMatter.Models.Heisenberg.QuadraticMagnon
import LeanCondensedMatter.Models.HolsteinPrimakoff
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.OneParticle

set_option linter.style.header false

/-!
# Exchange bonds after transverse Holstein-Primakoff factor replacement

Transverse-factor replacement means replacing the transverse HP square-root factors
by sqrt(2s), before dropping the longitudinal number-number term. The bond and ring
identities separate the quadratic operator from the longitudinal quartic remainder.
Source: Stancil-Prabhakar, Section 2.7.1, equations (2.154)-(2.156), converted to
one count per bond as in Section 2.5.

All operators act on unrestricted algebraic bosonic Fock space. These polynomial
identities neither estimate the transverse replacement error nor identify the
quadratic model with the exact capped-spin Hamiltonian.
-/

namespace Models.Heisenberg.QuadraticMagnon

open SecondQuantization SecondQuantization.Bosonic
open scoped BigOperators

noncomputable section
variable {Mode : Type*}

/-- Exchange bond after replacing transverse square-root factors by sqrt(2s),
before dropping the longitudinal quartic term. Spins are divided by hbar.
Its interpretation as a normal-ordered exchange bond requires distinct sites.
Stancil-Prabhakar, equations (2.154)-(2.156), with each bond counted once. -/
def transverseReplacedBond (J : ℝ) (twiceSpin : ℕ) (i j : Mode) :
    Module.End ℂ (FockSpace Mode) :=
  (-2 * (J : ℂ)) •
    ((HolsteinPrimakoff.spinZ 1 twiceSpin i).comp (HolsteinPrimakoff.spinZ 1 twiceSpin j) +
      (twiceSpin / 2 : ℂ) •
        ((create i).comp (annihilate j) + (create j).comp (annihilate i)))

/-- Exact polynomial decomposition after the transverse replacement. For distinct
sites the last term is quartic in ladder operators; dropping it defines the quadratic model. -/
theorem transverseReplacedBond_eq (J : ℝ) (twiceSpin : ℕ) (i j : Mode) :
    transverseReplacedBond J twiceSpin i j =
      (-((J : ℂ) * twiceSpin ^ 2 / 2)) • LinearMap.id +
        excitationBond J twiceSpin i j -
        (2 * (J : ℂ)) • (numberOperator i).comp (numberOperator j) := by
  apply LinearMap.ext
  intro ψ
  simp only [transverseReplacedBond, excitationBond, HolsteinPrimakoff.spinZ,
    Complex.ofReal_one, one_smul, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub, map_smul]
  module

open HolsteinPrimakoff in
/-- On a single embedded boson the exact HP exchange bond agrees with the quadratic
bond including its polarized energy. The spin interpretation requires `twiceSpin ≥ 1`;
the algebraic identity uses only distinct endpoints. Compare Liu–Xiong–Wang,
arXiv:2509.26607, Eqs. (1), (6), at Jz = J⊥ = 2J and zero field and anisotropy. -/
theorem exchangeBond_oneParticleEmbedding [Fintype Mode] (J : ℝ) (twiceSpin : ℕ)
    {i j : Mode} (hij : i ≠ j) (v : EuclideanSpace ℂ Mode) :
    let ψ := oneParticleEmbedding v
    (-2 * (J : ℂ)) • (spinZ 1 twiceSpin i (spinZ 1 twiceSpin j ψ) +
      (1 / 2 : ℂ) • (spinMinus 1 twiceSpin i (spinPlus 1 twiceSpin j ψ) +
        spinMinus 1 twiceSpin j (spinPlus 1 twiceSpin i ψ))) =
      (-((J : ℂ) * twiceSpin ^ 2 / 2)) • ψ + excitationBond J twiceSpin i j ψ := by
  -- Annihilating the only boson leaves both square roots acting on the vacuum.
  have hop (k l : Mode) :
      spinMinus 1 twiceSpin k (spinPlus 1 twiceSpin l (oneParticleEmbedding v)) =
        (twiceSpin : ℂ) • create k (annihilate l (oneParticleEmbedding v)) := by
    simp only [spinMinus, spinPlus, Complex.ofReal_one, one_smul, LinearMap.comp_apply,
      annihilate_oneParticleEmbedding, map_smul, deviationFactor_basisState, vacuum,
      Finsupp.zero_apply, deviationWeight_of_le (Nat.zero_le _), Nat.cast_zero, sub_zero, smul_smul]
    rw [mul_assoc, sqrt_natCast_mul_self, mul_comm]
  have density : numberOperator i (numberOperator j (oneParticleEmbedding v)) = 0 := by
    change numberOperator i (create j (annihilate j (oneParticleEmbedding v))) = 0
    rw [annihilate_oneParticleEmbedding, map_smul, create_fockVacuum, map_smul,
      numberOperator_basisState]
    simp [singleOccupation, hij.symm]
  have h := LinearMap.congr_fun (transverseReplacedBond_eq J twiceSpin i j)
    (oneParticleEmbedding v)
  simp only [transverseReplacedBond, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, density, smul_zero, sub_zero] at h
  dsimp only
  rw [hop, hop, ← smul_add, smul_smul, one_div, ← div_eq_inv_mul]
  exact h

variable {N : ℕ} [NeZero N]

/-- Summing replaced bonds gives the quadratic Hamiltonian plus the explicit
longitudinal quartic remainder. No transverse HP error is included in this identity. -/
theorem sum_transverseReplacedBond (J : ℝ) (twiceSpin : ℕ) :
    (∑ i : ZMod N, transverseReplacedBond J twiceSpin i (i + 1)) =
      hamiltonian J twiceSpin -
        (2 * (J : ℂ)) • ∑ i : ZMod N, (numberOperator i).comp (numberOperator (i + 1)) := by
  simp_rw [transverseReplacedBond_eq]
  apply LinearMap.ext
  intro ψ
  simp [hamiltonian, excitationHamiltonian, polarizedEnergy, ZMod.card,
    LinearMap.sum_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
  module

end
end Models.Heisenberg.QuadraticMagnon
