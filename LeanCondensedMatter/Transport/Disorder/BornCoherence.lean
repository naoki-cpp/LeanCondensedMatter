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

The interband source of Culcer, Sekine and MacDonald, arXiv:1612.06865,
Eq. (48), motivates the question. Here the full complex detunings are kept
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
private theorem diagonal_of_coherence_eq_zero {ι : Type*} [Fintype ι]
    (v : Ω → ι → ι → ℂ) (r a : ι → ι → ℂ)
    (hr : ∀ i j, r i i = r j j) (ha : ∀ i, a i i = 0)
    (hc : ∀ m l : ι, m ≠ l →
      let c := fun n => ensemble.average (fun ω => v ω m n * v ω n l)
      (∀ n, n ≠ m → n ≠ l → c n = 0) ∧ c m = c l) (m : ι) :
    let k := fun ω i j => ∑ n, (r i n * v ω i n * a n j - a i n * (r n j * v ω n j))
    ensemble.average (fun ω => ∑ n, (v ω m n * k ω n m - k ω m n * v ω n m)) = 0 := by
  classical
  intro k
  let c := fun i j n => ensemble.average (fun ω => v ω i n * v ω n j)
  let t := fun n p => c m p n * r n p * a p m - c p n m * r p m * a n p -
    c n p m * r m p * a p n + c p m n * r p n * a m p
  have hsum : ensemble.average (fun ω => ∑ n, (v ω m n * k ω n m - k ω m n * v ω n m)) =
      ∑ n, ∑ p, t n p := by
    simp only [k, average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [t, c, average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply,
      smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hsum]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases hnm : n = m
  · subst n
    refine Finset.sum_eq_zero fun p _ => ?_
    dsimp only [t]
    ring
  change n ≠ m at hnm
  rw [← Finset.sum_subset (Finset.subset_univ {n, m}) ?_, Finset.sum_pair hnm]
  · have hmn : c m n m = c m n n := (hc m n hnm.symm).2
    have hnm' : c n m n = c n m m := (hc n m hnm).2
    simp only [t, hmn, hnm', ha, hr n m]
    ring
  · intro p _ hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    change p ≠ n ∧ p ≠ m at hp
    obtain ⟨hpn, hpm⟩ := hp
    have h₁ : c m p n = 0 := (hc m p hpm.symm).1 n hnm hpn.symm
    have h₂ : c p n m = 0 := (hc p n hpn).1 m hpm.symm hnm.symm
    have h₃ : c n p m = 0 := (hc n p hpn.symm).1 m hnm.symm hpm.symm
    have h₄ : c p m n = 0 := (hc p m hpm).1 n hpn.symm hnm
    simp [t, h₁, h₂, h₃, h₄]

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
      exact ensemble.diagonal_of_coherence_eq_zero
        (fun ω i j => inner ℂ (b i) ((ensemble.impurityPotential ω).1 (b j)))
        (fun i j => (d i j)⁻¹) (fun i j => inner ℂ (b i) (A (b j)))
        (by intros; simp [d]) hA h l

end

end QuantumTheory.Transport.FiniteDisorderEnsemble
