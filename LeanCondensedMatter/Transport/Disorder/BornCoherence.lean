import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.LinearAlgebra.FiniteCollision
import LeanCondensedMatter.Transport.Disorder.Finite
import LeanCondensedMatter.Transport.Disorder.QuantumKinetics
import Mathlib.Algebra.Field.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Population–coherence decoupling in the regularized Born collision integral

Culcer, Sekine and MacDonald, arXiv:1612.06865, Eqs. (48)–(49), motivate
both directions of coupling. Here the full complex detunings are kept
at positive switching rate in a finite clean energy basis.
-/

namespace QuantumTheory.Transport.FiniteDisorderEnsemble

noncomputable section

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
      ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A (b l) =
        -((finiteCollision (ensemble.regularizedBornTransitionRate hbar η b energy) f l : ℝ) : ℂ) •
          b l) ∧
      (∀ A : Op, (∀ i, inner ℂ (b i) (A (b i)) = 0) → ∀ l,
        inner ℂ (b l) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A (b l)) = 0)) ↔
      ∀ m l : ι, m ≠ l →
        let c := fun n => ensemble.average (fun ω =>
          inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n)) *
            inner ℂ (b n) ((ensemble.impurityPotential ω).1 (b l)))
        (∀ n, n ≠ m → n ≠ l → c n = 0) ∧ c m = c l := by
  classical
  let d := fun i j => (η : ℂ) + Complex.I * (((energy i - energy j) / hbar : ℝ) : ℂ)
  have hd (i j) : 0 < (d i j).re := by simpa [d] using hη
  let c := fun m l n => ensemble.average (fun ω =>
    inner ℂ (b m) ((ensemble.impurityPotential ω).1 (b n)) *
      inner ℂ (b n) ((ensemble.impurityPotential ω).1 (b l)))
  have hscale : ((1 / hbar ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (1 / hbar ^ 2 : ℝ) ≠ 0)
  have hentry (A : Op) (f : ι → ℝ) (hA : ∀ i, A (b i) = (f i : ℂ) • b i) (m l : ι) :
      inner ℂ (b m) (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A (b l)) = 0 ↔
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
      rw [← b.sum_repr' (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η A (b l)),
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
        (by intros; simp [d]) hA h l

end

end QuantumTheory.Transport.FiniteDisorderEnsemble
