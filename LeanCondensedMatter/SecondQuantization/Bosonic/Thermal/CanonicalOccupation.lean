import Mathlib.Data.Finsupp.Order
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.FreeHamiltonian
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction

set_option linter.style.header false

/-!
# Fixed-number ideal boson occupations

For the ideal gas, the one-mode occupation uses lower-particle-number partition sums
(Tsutsui–Kita, arXiv:1610.03617, Eq. (5a)). Removing k quanta from one mode reindexes the
tail of the occupation as the entire (N−k)-particle sector. Summing over modes gives their
canonical partition recursion (6), without grand-canonical convergence hypotheses.
The Boltzmann power sums in the recurrence also appear in Schmidt–Schnack
(arXiv:cond-mat/0104293, Eq. (31)).
-/

namespace SecondQuantization.Bosonic

open Common QuantumTheory

noncomputable section

variable {Mode : Type*}

local notation "Sector" => ParticleNumberSector Mode (Occupation Mode)
local notation "Z" => canonicalPartitionFunction (Config := Occupation Mode)

private theorem particleNumber_single (i : Mode) (k : ℕ) :
    particleNumber (Finsupp.single i k : Occupation Mode) = k := by
  classical
  simp [particleNumber_eq_finsupp_sum]

/-- Adding `k` particles in mode `i` yields precisely those states of the target sector
whose occupation at `i` is at least `k`. -/
private def addModeQuantaEquiv (i : Mode) {N k : ℕ} (hk : k ≤ N) :
    Sector (N - k) ≃ {n : Sector N // k ≤ n.val i} where
  toFun n := by
    classical
    refine ⟨⟨n.val + Finsupp.single i k, ?_⟩, ?_⟩
    · have hn : particleNumber n.val = N - k := n.property
      change particleNumber (n.val + Finsupp.single i k) = N
      rw [particleNumber_add, particleNumber_single, hn, Nat.sub_add_cancel hk]
    · simp
  invFun n := by
    have hk' : (Finsupp.single i k : Occupation Mode) ≤ n.val.val :=
      Finsupp.single_le_iff.mpr n.property
    refine ⟨n.val.val - Finsupp.single i k, ?_⟩
    change particleNumber (n.val.val - Finsupp.single i k) = N - k
    have h := congrArg particleNumber (tsub_add_cancel_of_le hk')
    have hn : particleNumber n.val.val = N := n.val.property
    rw [particleNumber_add, particleNumber_single, hn] at h
    omega
  left_inv n := Subtype.ext (add_tsub_cancel_right _ _)
  right_inv n := Subtype.ext (Subtype.ext
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr n.property)))

/-- The unnormalized weight of the fixed-number event `nᵢ ≥ k` is the partition sum of
the `N − k` sector times the weight of the removed quanta. For arbitrary modes this is
an equality of totalized sums; a probability interpretation requires convergence. -/
theorem tsum_canonicalBoltzmannWeight_modeOccupation_ge
    (ε : Mode → ℝ) (β : ℝ) (i : Mode) {N k : ℕ} (hk : k ≤ N) :
    (∑' n : {n : Sector N // k ≤ n.val i},
      eigenbasisBoltzmannWeight (freeEigenvalue ε) β n.val.val) =
      Real.exp (-(β * ε i) * (k : ℝ)) * Z ε β (N - k) := by
  have hε : freeEigenvalue ε (Finsupp.single i k) = (k : ℝ) * ε i := by
    classical
    simp [freeEigenvalue_eq_finsupp_sum]
  let e := addModeQuantaEquiv i hk
  let f (n : {n : Sector N // k ≤ n.val i}) :=
    eigenbasisBoltzmannWeight (freeEigenvalue ε) β n.val.val
  calc
    (∑' n, f n) = ∑' n : Sector (N - k), f (e n) := (e.tsum_eq f).symm
    _ = _ := by
      change (∑' n : Sector (N - k),
        eigenbasisBoltzmannWeight (freeEigenvalue ε) β (n.val + Finsupp.single i k)) =
          Real.exp (-(β * ε i) * (k : ℝ)) *
            ∑' n : Sector (N - k), eigenbasisBoltzmannWeight (freeEigenvalue ε) β n.val
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [eigenbasisBoltzmannWeight, freeEigenvalue_add, hε, mul_add, Real.exp_add,
        eigenbasisBoltzmannWeight, mul_comm]
      congr 2
      ring

/-- For finitely many modes the unnormalized first moment of a fixed mode is the
sum of its occupation tails. In Eq. (5a) of Tsutsui–Kita, this is the diagonal
in the one-particle eigenbasis before division by `Z_N`. -/
theorem tsum_modeOccupation_mul_canonicalBoltzmannWeight [Finite Mode]
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ) (i : Mode) :
    (∑' n : Sector N, (n.val i : ℝ) * eigenbasisBoltzmannWeight (freeEigenvalue ε) β n.val) =
      ∑ r ∈ Finset.range N,
        Real.exp (-(β * ε i) * ((r + 1 : ℕ) : ℝ)) * Z ε β (N - (r + 1)) := by
  classical
  let : Fintype (Sector N) := Fintype.ofFinite _
  let w (n : Sector N) := eigenbasisBoltzmannWeight (freeEigenvalue ε) β n.val
  rw [tsum_fintype]
  change (∑ n : Sector N, (n.val i : ℝ) * w n) = _
  calc
    _ = ∑ n : Sector N, ∑ r ∈ Finset.range N, if r + 1 ≤ n.val i then w n else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_filter]
      have hi := (occupation_le_particleNumber n.val i).trans_eq n.property
      have hr : (Finset.range N).filter (fun r => r + 1 ≤ n.val i) =
          Finset.range (n.val i) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      let s : Set (Sector N) := {n | r + 1 ≤ n.val i}
      calc
        _ = ∑' n : Sector N, s.indicator w n := by
          rw [tsum_fintype]
          simp only [Set.indicator_apply, s, Set.mem_ofPred_eq]
        _ = ∑' n : s, w n := (tsum_subtype s w).symm
        _ = _ := tsum_canonicalBoltzmannWeight_modeOccupation_ge ε β i
          (Nat.succ_le_of_lt (Finset.mem_range.mp hr))

private theorem canonical_ne_zero [Finite Mode] (ε : Mode → ℝ) (β : ℝ) (N : ℕ) (i : Mode) :
    Z ε β N ≠ 0 := by
  letI : Nonempty (Sector N) := ⟨⟨Finsupp.single i N, particleNumber_single i N⟩⟩
  exact (canonicalPartitionFunction_pos (Config := Occupation Mode) ε β N (summable_of_finite _)).ne'

/-- The canonical mean occupation of mode `i` is the normalized sum of its
occupation tails. The mode `i` witnesses nonemptiness of the sector. -/
theorem tsum_modeOccupation_mul_canonicalGibbsProbability [Finite Mode]
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ) (i : Mode) :
    have _hZ := canonical_ne_zero ε β N i
    (∑' n : Sector N, (n.val i : ℝ) * eigenbasisGibbsProbability
      (fun m : Sector N => freeEigenvalue ε m.val) β n) =
      (∑ r ∈ Finset.range N,
        Real.exp (-(β * ε i) * ((r + 1 : ℕ) : ℝ)) * Z ε β (N - (r + 1))) / Z ε β N := by
  intro hZ
  rw [← tsum_modeOccupation_mul_canonicalBoltzmannWeight ε β N i, div_eq_mul_inv,
    ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  change (n.val i : ℝ) * ((Z ε β N)⁻¹ *
    eigenbasisBoltzmannWeight (freeEigenvalue ε) β n.val) = _
  ring

/-- The bosonic Landsberg recurrence, in division-free form, including the
trivial `N = 0` case. `r + 1` is the length of the cycle in Eq. (6) of
Tsutsui–Kita; the inner sum is its one-particle partition function. -/
theorem mul_canonicalPartitionFunction_eq_sum_cycleWeights [Fintype Mode]
    (ε : Mode → ℝ) (β : ℝ) (N : ℕ) :
    (N : ℝ) * Z ε β N =
      ∑ r ∈ Finset.range N,
        (∑ i, Real.exp (-(β * ε i) * ((r + 1 : ℕ) : ℝ))) * Z ε β (N - (r + 1)) := by
  classical
  let : Fintype (Sector N) := Fintype.ofFinite _
  let w (n : Sector N) := eigenbasisBoltzmannWeight (freeEigenvalue ε) β n.val
  have hZ : Z ε β N = ∑ n : Sector N, w n := tsum_fintype _
  calc
    _ = ∑ n : Sector N, (∑ i, (n.val i : ℝ)) * w n := by
      rw [hZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hN : (∑ i, n.val i) = N :=
        (particleNumber_eq_sum_univ n.val).symm.trans n.property
      exact congrArg (· * w n) (by exact_mod_cast hN.symm)
    _ = ∑ i, ∑ n : Sector N, (n.val i : ℝ) * w n := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ r ∈ Finset.range N,
        Real.exp (-(β * ε i) * ((r + 1 : ℕ) : ℝ)) * Z ε β (N - (r + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = ∑' n : Sector N, (n.val i : ℝ) * w n := by symm; exact tsum_fintype _
        _ = _ := tsum_modeOccupation_mul_canonicalBoltzmannWeight ε β N i
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]

end

end SecondQuantization.Bosonic
