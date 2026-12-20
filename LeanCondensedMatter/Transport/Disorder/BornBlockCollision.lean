import LeanCondensedMatter.Transport.Disorder.QuantumKinetics

/-!
# Scalar-orbital-block Born collision on a momentum grid

For an unperturbed Hamiltonian that is scalar on each momentum block and an
impurity that acts as the identity on the orbital factor, the diagonal
momentum blocks of the regulated Born collision integral act entrywise as
a finite gain-minus-loss operator. This specializes the double commutator of
Culcer, Sekine and MacDonald, arXiv:1612.06865, Eqs. (23)–(24).

No momentum off-diagonal output is discarded in the parent theorem. The
restriction proved here does not show invariance of the momentum-diagonal
subspace; that would require additional covariance assumptions. The switch-on
rate is positive throughout, and no on-shell or zero-rate limit is taken.
-/

namespace QuantumTheory.Transport.FiniteDisorderEnsemble

open scoped BigOperators

noncomputable section

variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]

private theorem block_inner_commutator
    (r u : P → P → ℂ) (ρ : P → I → I → ℂ) (p q : P) (i j : I) :
    (∑ n : P × I,
      (r p n.1 * (if i = n.2 then u p n.1 else 0) *
          (if n.1 = q then ρ q n.2 j else 0) -
        (if p = n.1 then ρ n.1 i n.2 else 0) *
          (r n.1 q * (if n.2 = j then u n.1 q else 0)))) =
      r p q * u p q * (ρ q i j - ρ p i j) := by
  simp only [Finset.sum_sub_distrib, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_sub, mul_comm, mul_left_comm]

omit [DecidableEq P] in
private theorem block_outer_commutator
    (r u : P → P → ℂ) (ρ : P → I → I → ℂ) (p : P) (i j : I) :
    (∑ n : P × I,
      ((if i = n.2 then u p n.1 else 0) *
          (r n.1 p * u n.1 p * (ρ p n.2 j - ρ n.1 n.2 j)) -
        (r p n.1 * u p n.1 * (ρ n.1 i n.2 - ρ p i n.2)) *
          (if n.2 = j then u n.1 p else 0))) =
      ∑ q, (r p q + r q p) * (u p q * u q p) * (ρ p i j - ρ q i j) := by
  simp only [Fintype.sum_prod_type, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype Ω]

/-- In each diagonal momentum block, the negative of the half-line Born
collision is gained minus lost density, including off-diagonal orbital
entries. The real weights are the existing nonnegative, symmetric Born
transition rates evaluated on any fixed orbital index. -/
theorem inner_regularizedBornCollisionIntegral_scalarOrbitalBlock
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω)) (hbar η : ℝ)
    (hhbar : 0 < hbar) (hη : 0 < η) (b : OrthonormalBasis (P × I) ℂ H)
    (energy : P → ℝ)
    (heigen : ∀ p i, ensemble.baseHamiltonian.1 (b (p, i)) = (energy p : ℂ) • b (p, i))
    (u : Ω → P → P → ℂ)
    (hU : ∀ ω p q i j, inner ℂ (b (p, i)) ((ensemble.impurityPotential ω).1 (b (q, j))) =
      if i = j then u ω p q else 0)
    (A : H →L[ℂ] H) (ρ : P → I → I → ℂ)
    (hA : ∀ p q i j, inner ℂ (b (p, i)) (A (b (q, j))) =
      if p = q then ρ q i j else 0)
    (p : P) (i j : I) :
    inner ℂ (b (p, i)) (ensemble.regularizedBornCollisionIntegral hbar hhbar η A (b (p, j))) =
      -(finiteCollision
        (fun a c => (ensemble.regularizedBornTransitionRate hbar η b (energy ∘ Prod.fst)
          (a, i) (c, i) : ℂ))
        (fun q => ρ q i j) p) := by
  let r : P → P → ℂ := fun a c =>
    ((η : ℂ) + Complex.I * (((energy a - energy c) / hbar : ℝ) : ℂ))⁻¹
  let v : Ω → (P × I) → (P × I) → ℂ := fun ω a c =>
    inner ℂ (b a) ((ensemble.impurityPotential ω).1 (b c))
  let a : (P × I) → (P × I) → ℂ := fun s t => inner ℂ (b s) (A (b t))
  let k : Ω → (P × I) → (P × I) → ℂ := fun ω s t => ∑ n : P × I,
    (r s.1 n.1 * v ω s n * a n t - a s n * (r n.1 t.1 * v ω n t))
  have hv (ω : Ω) (s t : P × I) : v ω s t = if s.2 = t.2 then u ω s.1 t.1 else 0 :=
    hU ω s.1 t.1 s.2 t.2
  have ha (s t : P × I) : a s t = if s.1 = t.1 then ρ t.1 s.2 t.2 else 0 :=
    hA s.1 t.1 s.2 t.2
  have hk (ω : Ω) (s t : P × I) :
      k ω s t = r s.1 t.1 * u ω s.1 t.1 * (ρ t.1 s.2 t.2 - ρ s.1 s.2 t.2) := by
    simp only [k, hv, ha]
    exact block_inner_commutator r (u ω) ρ s.1 t.1 s.2 t.2
  have hc (ω : Ω) (q : P) : u ω q p = starRingEnd ℂ (u ω p q) := by
    have hs :
        starRingEnd ℂ (inner ℂ (b (p, i)) ((ensemble.impurityPotential ω).1 (b (q, i)))) =
          inner ℂ (b (q, i)) ((ensemble.impurityPotential ω).1 (b (p, i))) := by
      rw [inner_conj_symm]
      exact (ensemble.impurityPotential ω).2.isSymmetric.apply_clm _ _
    simpa only [hU, ite_true] using hs.symm
  let D (q : P) : ℝ := Lorentzian.spectralKernel ((energy p - energy q) / hbar) η
  have hr (q : P) : r p q + r q p = ((2 * D q : ℝ) : ℂ) := by
    have hflip : (energy q - energy p) / hbar = -((energy p - energy q) / hbar) := by ring
    simp only [r, hflip, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg, D]
    exact Lorentzian.inv_rate_add_I_add_inv_rate_sub_I_eq_two_spectralKernel _ _
  have houter (ω : Ω) :
      (∑ n : P × I, (v ω (p, i) n * k ω n (p, j) - k ω (p, i) n * v ω n (p, j))) =
        ∑ q, ((2 * D q * ‖u ω p q‖ ^ 2 : ℝ) : ℂ) * (ρ p i j - ρ q i j) := by
    simp only [hv, hk]
    rw [block_outer_commutator r (u ω) ρ p i j]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hr, hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_mul]
  have hmain := ensemble.inner_regularizedBornCollisionIntegral hbar hhbar η hη b
    (energy ∘ Prod.fst) (fun s => heigen s.1 s.2) A (p, i) (p, j)
  change _ = ((1 / hbar ^ 2 : ℝ) : ℂ) * ensemble.average (fun ω =>
    ∑ n : P × I, (v ω (p, i) n * k ω n (p, j) - k ω (p, i) n * v ω n (p, j))) at hmain
  rw [hmain]
  simp_rw [houter]
  change ((1 / hbar ^ 2 : ℝ) : ℂ) *
      (∑ ω : Ω, (ensemble.probability ω : ℂ) *
        ∑ q : P, ((2 * D q * ‖u ω p q‖ ^ 2 : ℝ) : ℂ) * (ρ p i j - ρ q i j)) =
    -(∑ q : P, (ensemble.regularizedBornTransitionRate hbar η b (energy ∘ Prod.fst)
      (p, i) (q, i) : ℂ) * (ρ q i j - ρ p i j))
  rw [← Finset.sum_neg_distrib]
  calc
    _ = ∑ q : P, ∑ ω : Ω, ((1 / hbar ^ 2 : ℝ) : ℂ) *
        ((ensemble.probability ω : ℂ) *
          (((2 * D q * ‖u ω p q‖ ^ 2 : ℝ) : ℂ) * (ρ p i j - ρ q i j))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [regularizedBornTransitionRate, regularizedBornRate, Function.comp_apply, hU,
        ite_true, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [D]
      push_cast
      ring

end

end QuantumTheory.Transport.FiniteDisorderEnsemble
