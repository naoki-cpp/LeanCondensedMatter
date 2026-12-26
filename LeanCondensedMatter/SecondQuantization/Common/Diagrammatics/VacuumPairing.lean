import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.MixedTimePairing.Vacuum
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight

set_option linter.style.header false

/-!
# Pairing evaluation on external support and its vacuum complement

The two sectors retain their endpoint orders, including at equal timestamps.
Even vacuum widths make the relative exchange factor one for either statistics.
-/

namespace SecondQuantization.Common

open Combinatorics

/-- A mixed-order vacuum split factors the weighted evaluation. The kernels only
need to agree on the embedded endpoints of normalized pairs. -/
theorem evaluation_mixedSupportLegEquiv_eq_mul
    {α : Type*} [LinearOrder α] {r E n : ℕ} (s : Statistics)
    (T : Finset (Fin n)) (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    let L := Fin (2 * (r * T.card + E))
    let R := Fin (2 * (r * ((Finset.univ : Finset (Fin n)) \ T).card))
    let A := Fin (2 * (r * n + E))
    ∀ (left : PairingOn L) (right : PairingOn R) (kernel : A → A → ℂ)
      (leftKernel : L → L → ℂ) (rightKernel : R → R → ℂ),
    let e := mixedSupportLegEquiv (r := r) T externalTime σ
    let p := PairingOn.ofSplit e left right
    (∀ pr : left.NormalizedPair, kernel (e (.inl pr.1.1)) (e (.inl pr.1.2)) =
      leftKernel pr.1.1 pr.1.2) →
    (∀ pr : right.NormalizedPair, kernel (e (.inr pr.1.1)) (e (.inr pr.1.2)) =
      rightKernel pr.1.1 pr.1.2) →
    p.evaluation (p.weight s) kernel =
      left.evaluation (left.weight s) leftKernel * right.evaluation (right.weight s) rightKernel := by
  intro L R A left right kernel leftKernel rightKernel e p hleft hright
  obtain ⟨hl, hr⟩ := mixedSupportLegEquiv_strictMono (r := r) T externalTime σ
  have h := PairingOn.evaluation_ofSplit_pow_crossingCount_eq_positionInversions_mul
    (s.zetaInt : ℂ) (by rw [pow_two]; exact_mod_cast s.zeta_sq) e left right
    kernel leftKernel rightKernel hl hr hleft hright
  dsimp only [e] at h
  rw [BlochDeDominicis.zetaInt_pow_eq_of_mod_two_eq s (b := 0)
    (mixedSupportLegEquiv_inversions_mod_two (r := r) T externalTime σ), pow_zero, one_mul] at h
  exact h

end SecondQuantization.Common
