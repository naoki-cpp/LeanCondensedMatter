import LeanCondensedMatter.Transport.Disorder.BornCollision.Eigenbasis
import Mathlib.Algebra.Group.AddChar

set_option linter.style.header false

/-!
# Finite-basis restrictions of the regularized Born collision

The switched Born collision integral admits two different
finite-basis restrictions. For scalar orbital-identity impurity blocks, its
same-momentum projection is entrywise loss minus gain, including orbital
coherence. This does not imply invariance of the momentum-diagonal subspace.
The separate population–coherence criterion characterizes invariance in the
chosen clean energy basis through its actual disorder moments.

Both results retain the positive switching rate and complex detunings, as
motivated by Culcer, Sekine and MacDonald, arXiv:1612.06865, Eqs. (23)–(24)
and (48)–(49); neither takes an on-shell or regulator-removal limit.
-/

namespace QuantumTheory.FiniteDisorderEnsemble

open QuantumTheory.Transport

open scoped BigOperators

noncomputable section

section ScalarOrbitalBlock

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
    inner ℂ (b (p, i)) (ensemble.regularizedBornCollisionIntegral hbar hhbar η hη A (b (p, j))) =
      -(finiteCollision
        (fun a c => (ensemble.regularizedBornTransitionRate hbar η hhbar.ne' b (energy ∘ Prod.fst)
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
    have hsym := (ensemble.impurityPotential ω).2.isSymmetric
    simpa only [ContinuousLinearMap.coe_coe, hsym.apply_clm, hU, ite_true] using
      (hsym.conj_inner_sym (b (p, i)) (b (q, i))).symm
  let D (q : P) : ℝ := Lorentzian.spectralKernel ((energy p - energy q) / hbar) η
  have hr (q : P) : r p q + r q p = ((2 * D q : ℝ) : ℂ) := by
    have hflip : (energy q - energy p) / hbar = -((energy p - energy q) / hbar) := by ring
    simp only [r, hflip, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg, D]
    exact Lorentzian.inv_rate_add_I_add_inv_rate_sub_I_eq_two_spectralKernel _ _ hη.ne'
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
      (∑ ω : Ω, (ensemble.law.weights ω : ℂ) *
        ∑ q : P, ((2 * D q * ‖u ω p q‖ ^ 2 : ℝ) : ℂ) * (ρ p i j - ρ q i j)) =
    -(∑ q : P, (ensemble.regularizedBornTransitionRate hbar η hhbar.ne' b (energy ∘ Prod.fst)
      (p, i) (q, i) : ℂ) * (ρ q i j - ρ p i j))
  rw [← Finset.sum_neg_distrib]
  calc
    _ = ∑ q : P, ∑ ω : Ω, ((1 / hbar ^ 2 : ℝ) : ℂ) *
        ((ensemble.law.weights ω : ℂ) *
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

end ScalarOrbitalBlock

section PopulationCoherence

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

local notation "Op" => (H →L[ℂ] H)

-- Testing single occupied levels isolates each intermediate moment:
-- two resolvents with positive real parts cannot cancel.
private theorem collision_paths_iff {ι : Type*} [Fintype ι]
    (m l : ι) (hml : m ≠ l) (c : ι → ℂ) (d : ι → ι → ℂ)
    (hd : ∀ i j, 0 < (d i j).re) :
    (∀ f : ι → ℝ, ∑ n, c n * (((f l : ℂ) - f n) * (d n l)⁻¹ -
        ((f n : ℂ) - f m) * (d m n)⁻¹) = 0) ↔
      (∀ n, n ≠ m → n ≠ l → c n = 0) ∧ c m = c l := by
  classical
  let g (f : ι → ℝ) (n : ι) := c n * (((f l : ℂ) - f n) * (d n l)⁻¹ -
    ((f n : ℂ) - f m) * (d m n)⁻¹)
  have hpair (hz : ∀ n, n ≠ m → n ≠ l → c n = 0) (f : ι → ℝ) :
      (∑ n, g f n) = (c m - c l) * (((f l : ℂ) - f m) * (d m l)⁻¹) := by
    rw [← Finset.sum_subset (Finset.subset_univ {m, l}) ?_, Finset.sum_pair hml]
    · dsimp only [g]
      ring
    · intro n _ hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact mul_eq_zero_of_left (hz n hn.1 hn.2) _
  have hne (i j) : d i j ≠ 0 := ne_of_apply_ne Complex.re (hd i j).ne'
  change (∀ f, ∑ n, g f n = 0) ↔ _
  constructor
  · intro h
    have hz (n : ι) (hnm : n ≠ m) (hnl : n ≠ l) : c n = 0 := by
      have htest := h (fun i => if n = i then 1 else 0)
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_univ n) ?_] at htest
      · have hsum : (d n l)⁻¹ + (d m n)⁻¹ ≠ 0 := by
          rw [inv_add_inv (hne n l) (hne m n)]
          exact div_ne_zero (ne_of_apply_ne Complex.re (add_pos (hd n l) (hd m n)).ne')
            (mul_ne_zero (hne n l) (hne m n))
        have hzero : c n * (-(d n l)⁻¹ - (d m n)⁻¹) = 0 := by
          simpa [g, hnm, hnl] using htest
        rw [sub_eq_add_neg, ← neg_add] at hzero
        exact (mul_eq_zero_iff_right (neg_ne_zero.mpr hsum)).mp hzero
      · intro i _ hi
        simp [g, hnm, hnl, hi.symm]
    refine ⟨hz, ?_⟩
    have htest := h (fun i => if m = i then 1 else 0)
    rw [hpair hz (fun i => if m = i then 1 else 0)] at htest
    simpa [hml, hne, sub_eq_zero] using htest
  · rintro ⟨hz, he⟩ f
    rw [hpair hz f, he, sub_self, zero_mul]

-- In a diagonal output entry, only the two endpoint terms can survive the
-- moment constraints. Their common zero-detuning resolvent cancels them.
omit [Fintype Ω] in
private theorem map_diagonal_of_coherence_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    (L : (Ω → R) →ₗ[R] R) (v : Ω → ι → ι → R) (r a : ι → ι → R)
    (hr : ∀ i j, r i i = r j j) (ha : ∀ i, a i i = 0)
    (hc : ∀ m l : ι, m ≠ l →
      let c := fun n => L (fun ω => v ω m n * v ω n l)
      (∀ n, n ≠ m → n ≠ l → c n = 0) ∧ c m = c l) (m : ι) :
    let k := fun ω i j => ∑ n, (r i n * v ω i n * a n j - a i n * (r n j * v ω n j))
    L (fun ω => ∑ n, (v ω m n * k ω n m - k ω m n * v ω n m)) = 0 := by
  classical
  intro k
  let vpair (i j n : ι) := fun ω => v ω i n * v ω n j
  let c := fun i j n => L (vpair i j n)
  let t := fun n p => (r n p * a p m) * c m p n - (r p m * a n p) * c p n m -
    (r m p * a p n) * c n p m + (r p n * a m p) * c p m n
  have hsum : L (fun ω => ∑ n, (v ω m n * k ω n m - k ω m n * v ω n m)) =
      ∑ n, ∑ p, t n p := by
    let term (n p : ι) := (r n p * a p m) • vpair m p n - (r p m * a n p) • vpair p n m -
      (r m p * a p n) • vpair n p m + (r p n * a m p) • vpair p m n
    have hcongr : (fun ω => ∑ n, (v ω m n * k ω n m - k ω m n * v ω n m)) =
        ∑ n, ∑ p, term n p := by
      funext ω
      simp only [k, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => by
        simp only [term, vpair, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    simp only [hcongr, term, t, c, map_sum, map_add, map_sub, map_smul, smul_eq_mul]
  rw [hsum]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases hnm : n = m
  · subst n
    refine Finset.sum_eq_zero fun p _ => ?_
    dsimp only [t]
    ring
  rw [← Finset.sum_subset (Finset.subset_univ {n, m}) ?_, Finset.sum_pair hnm]
  · simp only [t, c, vpair, (hc m n (Ne.symm hnm)).2, (hc n m hnm).2, ha, hr n m]
    ring
  · intro p _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨hpn, hpm⟩ := hp
    simp [t, c, vpair, (hc m p (Ne.symm hpm)).1 n hnm (Ne.symm hpn), (hc p n hpn).1 m (Ne.symm hpm) (Ne.symm hnm),
      (hc n p (Ne.symm hpn)).1 m (Ne.symm hnm) (Ne.symm hpm), (hc p m hpm).1 n (Ne.symm hpn) hnm]

/-- In a fixed clean energy basis the regulated Born collision operator separates
real populations from coherences iff each intermediate impurity moment vanishes
and the two endpoint moments agree. The diagonal collision term is loss minus gain
and any input with zero diagonal gives zero diagonal output.
The criterion requires no spectral gap or nondegeneracy. -/
theorem regularizedBornCollisionIntegral_decouples_iff
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i) :
    ((∀ (A : Op) (f : ι → ℝ), (∀ i, A (b i) = (f i : ℂ) • b i) → ∀ l,
      ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b l) =
        -((finiteCollision (ensemble.regularizedBornTransitionRate hbar η hbar_pos.ne' b energy) f l : ℝ) : ℂ) •
          b l) ∧
      (∀ A : Op, (∀ i, inner ℂ (b i) (A (b i)) = 0) → ∀ l,
        inner ℂ (b l) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b l)) = 0)) ↔
      ∀ m l : ι, m ≠ l →
        let c := fun n =>
          inner ℂ (b m) (ensemble.secondMoment (InnerProductSpace.rankOne ℂ (b n) (b n)) (b l))
        (∀ n, n ≠ m → n ≠ l → c n = 0) ∧ c m = c l := by
  classical
  let d := fun i j => (η : ℂ) + Complex.I * (((energy i - energy j) / hbar : ℝ) : ℂ)
  have hd (i j) : 0 < (d i j).re := by simpa [d] using hη
  have _hd (i j) : d i j ≠ 0 := fun h => (hd i j).ne' (by rw [h]; rfl)
  let c := fun m l n =>
    inner ℂ (b m) (ensemble.secondMoment (InnerProductSpace.rankOne ℂ (b n) (b n)) (b l))
  have hscale : ((1 / hbar ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (1 / hbar ^ 2 : ℝ) ≠ 0)
  have hentry (A : Op) (f : ι → ℝ) (hA : ∀ i, A (b i) = (f i : ℂ) • b i) (m l : ι) :
      inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b l)) = 0 ↔
        ∑ n, c m l n * (((f l : ℂ) - f n) * (d n l)⁻¹ -
          ((f n : ℂ) - f m) * (d m n)⁻¹) = 0 := by
    rw [ensemble.inner_regularizedBornCollisionIntegral_of_diagonal hbar hbar_pos η hη
      b energy heigen A f hA m l]
    simp only [mul_assoc, ← Finset.mul_sum, mul_eq_zero_iff_left hscale, c, d]
  constructor
  · intro h m l hml
    apply (collision_paths_iff m l hml (c m l) d hd).mp
    intro f
    let A : Op := ∑ i, (f i : ℂ) • InnerProductSpace.rankOne ℂ (b i) (b i)
    have hA (j) : A (b j) = (f j : ℂ) • b j := by
      simp [A, InnerProductSpace.rankOne_apply, b.inner_eq_ite, ite_smul, smul_ite]
    apply (hentry A f hA m l).mp
    rw [h.1 A f hA l, inner_smul_right, b.orthonormal.inner_eq_zero hml, mul_zero]
  · intro h
    constructor
    · intro A f hA l
      rw [← b.sum_repr' (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b l)),
        Finset.sum_eq_single_of_mem l (Finset.mem_univ l) ?_]
      · rw [ensemble.inner_regularizedBornCollisionIntegral_diag hbar hbar_pos η hη
          b energy heigen A f hA l]
      · intro m _ hml
        rw [(hentry A f hA m l).mpr
          ((collision_paths_iff m l hml (c m l) d hd).mpr (h m l hml) f), zero_smul]
    · intro A hA l
      rw [ensemble.inner_regularizedBornCollisionIntegral hbar hbar_pos η hη b energy heigen A l l]
      apply mul_eq_zero_of_right
      exact map_diagonal_of_coherence_eq_zero ensemble.average
        (fun ω i j => inner ℂ (b i) ((ensemble.impurityPotential ω).1 (b j)))
        (fun i j => (d i j)⁻¹) (fun i j => inner ℂ (b i) (A (b j)))
        (by intros; simp [d]) hA (by simpa only [ensemble.inner_secondMoment_rankOne] using h) l

-- Keep the entry algebra generic: its tactics need not unfold the operators,
-- the spectral resolvents, or the concrete probability average.
private theorem phase_average_nested_commutator_eq_zero {ι : Type*} [Fintype ι] (probability : Ω → ℝ)
    (L : (Ω → ℂ) →ₗ[ℂ] ℂ)
    (hL : ∀ y, L y = ∑ ω, (probability ω : ℂ) * y ω)
    (σ : Ω ≃ Ω) (hσ : ∀ ω, probability (σ ω) = probability ω)
    (v : Ω → ι → ι → ℂ) (r a : ι → ι → ℂ) (phase : ι → ℂ)
    (hV : ∀ ω i j, phase j * v (σ ω) i j = phase i * v ω i j)
    (hA : ∀ i j, phase i ≠ phase j → a i j = 0)
    (m l : ι) (hml : phase m ≠ phase l) :
    let k := fun ω i j => ∑ n : ι,
      (r i n * v ω i n * a n j - a i n * (r n j * v ω n j))
    L (fun ω => ∑ n : ι, (v ω m n * k ω n l - k ω m n * v ω n l)) = 0 := by
  let k := fun ω i j => ∑ n : ι,
    (r i n * v ω i n * a n j - a i n * (r n j * v ω n j))
  let row := fun ω => ∑ n : ι, (v ω m n * k ω n l - k ω m n * v ω n l)
  have ha (i j : ι) : phase j * a i j = phase i * a i j := by
    by_cases h : phase i = phase j
    · rw [h]
    · simp only [hA i j h, mul_zero]
  have hv (ω : Ω) (i j : ι) : phase j * v (σ ω) i j = phase i * v ω i j :=
    hV ω i j
  have hk (ω : Ω) (i j : ι) : phase j * k (σ ω) i j = phase i * k ω i j := by
    simp only [k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_sub, mul_sub]
    congr 1
    · calc
        _ = r i n * v (σ ω) i n * (phase j * a n j) := by ring
        _ = r i n * (phase n * v (σ ω) i n) * a n j := by rw [ha]; ring
        _ = _ := by rw [hv]; ring
    · calc
        _ = a i n * r n j * (phase j * v (σ ω) n j) := by ring
        _ = a i n * r n j * (phase n * v ω n j) := by rw [hv]
        _ = (phase n * a i n) * (r n j * v ω n j) := by ring
        _ = _ := by rw [ha, mul_assoc]
  have hrow (ω : Ω) : phase l * row (σ ω) = phase m * row ω := by
    simp only [row, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_sub, mul_sub]
    congr 1
    · calc
        _ = v (σ ω) m n * (phase l * k (σ ω) n l) := by ring
        _ = (phase n * v (σ ω) m n) * k ω n l := by rw [hk]; ring
        _ = _ := by rw [hv]; ring
    · calc
        _ = k (σ ω) m n * (phase l * v (σ ω) n l) := by ring
        _ = (phase n * k (σ ω) m n) * v ω n l := by rw [hv]; ring
        _ = _ := by rw [hk]; ring
  have hmean : L (fun ω => row (σ ω)) = L row := by
    rw [hL, hL]
    calc
      _ = ∑ ω : Ω, (probability (σ ω) : ℂ) * row (σ ω) := by simp only [hσ]
      _ = _ := Equiv.sum_comp σ (fun ω => (probability ω : ℂ) * row ω)
  have heq : phase l * L row = phase m * L row := by
    calc
      _ = phase l * L (fun ω => row (σ ω)) :=
        congrArg (phase l * ·) hmean.symm
      _ = _ := by
        change phase l • L (fun ω => row (σ ω)) = phase m • L row
        rw [← map_smul, ← map_smul]
        exact congrArg L (funext hrow)
  have hzero : L row = 0 := by
    refine (mul_eq_zero_iff_left (sub_ne_zero.mpr hml.symm)).mp ?_
    rw [sub_mul, heq, sub_self]
  exact hzero

/-- The fixed-width Born collision preserves the blocks separated by a diagonal phase
if applying the corresponding translation to the impurity configurations preserves
their probability. The input can have arbitrary coherences within a phase block.
No translation invariance of an individual impurity or nondegeneracy of the clean
energies is needed. -/
theorem inner_regularizedBornCollisionIntegral_eq_zero_of_phase
    {ι : Type*} [Fintype ι] (hbar : ℝ) (hbar_pos : 0 < hbar)
    (η : ℝ) (hη : 0 < η) (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (σ : Ω ≃ Ω) (hσ : ∀ ω, ensemble.law.weights (σ ω) = ensemble.law.weights ω)
    (phase : ι → ℂ)
    (hV : ∀ ω i j, phase j * inner ℂ (b i) ((ensemble.impurityPotential (σ ω)).1 (b j)) =
      phase i * inner ℂ (b i) ((ensemble.impurityPotential ω).1 (b j)))
    (A : Op) (hA : ∀ i j, phase i ≠ phase j → inner ℂ (b i) (A (b j)) = 0)
    (m l : ι) (hml : phase m ≠ phase l) :
    inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b l)) = 0 := by
  rw [ensemble.inner_regularizedBornCollisionIntegral hbar hbar_pos η hη b energy heigen A m l]
  apply mul_eq_zero_of_right
  exact phase_average_nested_commutator_eq_zero ensemble.law.weights ensemble.average
    (fun _ => rfl) σ hσ
    (fun ω i j => inner ℂ (b i) ((ensemble.impurityPotential ω).1 (b j)))
    (fun i j => ((η : ℂ) + Complex.I * (((energy i - energy j) / hbar : ℝ) : ℂ))⁻¹)
    (fun i j => inner ℂ (b i) (A (b j))) phase hV hA m l hml

/-- A translation-invariant law for a finite on-site potential preserves momentum
blocks in the regulated Born collision. The matrix elements use the normalized
finite Fourier coefficient at the difference character; the supplied
`overlap` permits momentum-dependent clean band eigenvectors. Only the
probability law, not a single configuration, must be translation invariant.
A momentum block can contain several clean energies and internal coherences. -/
theorem inner_regularizedBornCollisionIntegral_eq_zero_of_onsiteTranslation
    {ι G : Type*} [Fintype ι] [Fintype G] [AddCommGroup G]
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η)
    (b : OrthonormalBasis ι ℂ H) (energy : ι → ℝ)
    (heigen : ∀ i, ensemble.baseHamiltonian.1 (b i) = (energy i : ℂ) • b i)
    (momentum : ι → AddChar G ℂ) (overlap : ι → ι → ℂ) (onsite : Ω → G → ℝ)
    (translation : G → Ω ≃ Ω)
    (hprob : ∀ g ω, ensemble.law.weights (translation g ω) = ensemble.law.weights ω)
    (hsite : ∀ g ω x, onsite (translation g ω) (x + g) = onsite ω x)
    (hV : ∀ ω i j, inner ℂ (b i) ((ensemble.impurityPotential ω).1 (b j)) =
      (overlap i j / (Fintype.card G : ℂ)) *
        ∑ x, (onsite ω x : ℂ) * (momentum i x * momentum j (-x)))
    (A : Op) (hA : ∀ i j, momentum i ≠ momentum j → inner ℂ (b i) (A (b j)) = 0)
    (m l : ι) (hml : momentum m ≠ momentum l) :
    inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A (b l)) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, momentum m g ≠ momentum l g := by
    by_contra! h
    exact hml (DFunLike.ext _ _ h)
  apply ensemble.inner_regularizedBornCollisionIntegral_eq_zero_of_phase
      hbar hbar_pos η hη b energy heigen (translation g) (hprob g) (fun i => momentum i g)
      ?_ A (fun i j hij => hA i j (ne_of_apply_ne (fun χ : AddChar G ℂ => χ g) hij)) m l hg
  intro ω i j
  rw [hV, hV]
  let f (x : G) := (onsite (translation g ω) x : ℂ) * (momentum i x * momentum j (-x))
  change momentum j g * ((overlap i j / (Fintype.card G : ℂ)) * ∑ x, f x) = _
  rw [← Equiv.sum_comp (Equiv.addRight g) f]
  simp only [Equiv.coe_addRight, f, hsite, neg_add_rev, AddChar.map_add_eq_mul]
  have hc : momentum j g * momentum j (-g) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = (overlap i j / (Fintype.card G : ℂ)) * (onsite ω x : ℂ) *
        (momentum i x * momentum i g * momentum j (-x)) *
        (momentum j g * momentum j (-g)) := by ring
    _ = _ := by rw [hc]; ring

end PopulationCoherence

end

end QuantumTheory.FiniteDisorderEnsemble
