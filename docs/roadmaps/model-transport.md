# Model transport benchmarks

Derive Hall responses for specified bands and disorder models. Keep exact finite-system
identities separate from weak-scattering approximations and scaling predictions.

## Band benchmarks

Use lattice models to test Chern quantization and time-reversal cancellation.
Treat an isolated Weyl node and a Rashba–exchange pole at fixed momentum as
separate regulated calculations.

- **Qi–Wu–Zhang.** The [square-lattice Hamiltonian](../../LeanCondensedMatter/Models/QWZ.lean)
  is gapped at zero exactly for `m ∉ {−2,0,2}`. Construct the smooth lower-band
  projector and evaluate its oriented Chern integral in each mass interval.
  Match the clean Hall response with cell measure `d²k/(2π)²`; a finite grid sum
  need not yield an integer. For two time-reversed BHZ blocks, show why
  the charge Hall terms cancel even when their difference is nonzero.
- **Weyl node.** For `H = ∑ᵢ vᵢ(kᵢ − k₀ᵢ)σᵢ` with nonzero slopes,
  use `sign(vₓvᵧv_z)` for chirality in right-handed coordinates. Derive the
  bands, charge currents and Berry curvature off the node. Fix the chemical
  potential and positive broadening; integrate the Green-function response
  with `d³k/(2π)³` over a bounded region including the \(k_z\) direction.
  A single regulated node is not a periodic lattice model.
- **Rashba–exchange charge Hall response.** At fixed momentum take a window
  centered on one band with radius below the band separation. For smooth
  real occupations, justify diagonal cancellation under the integral. Weight
  the [isolated pole](../../LeanCondensedMatter/Models/RashbaExchange/Bastin/Pole.lean)
  by the occupation at that energy and show the reversed pair vanishes
  after Hall projection and integration as broadening tends to zero. Its
  source double pole is resonant. Treat two-band windows, Fermi steps and
  endpoint poles separately.

## Massive Dirac response

Reduce the finite Fock trace before averaging disorder. Derive the
weak-disorder Hall coefficient separately, including crossed diagrams.

- **Finite free fermions.** Extend the [clean two-mode result](../../LeanCondensedMatter/Models/MassiveDirac/ManyBody/PointwiseHall.lean)
  to a finite momentum grid with two orbitals per point and static one-body
  disorder. For each configuration reduce the grand-canonical Fock response
  to one-particle transitions weighted by Fermi occupation differences.
  Retain distinct source and measured currents, frequency, positive switching
  rate and contact terms. Average only after this reduction. Matching a
  static Středa integral requires its own hypotheses; Born self-energies and
  ladder vertices are approximations, not consequences of the average.
- **Gaussian white noise.** For `ε_F > |m| > 0`, combine the moving-shell
  and tail estimates for the traceless second harmonic of the dressed
  current. Justify the Fourier–Bessel reduction of all channels, including
  ultraviolet subtraction and the order of broadening, weak-disorder,
  radial and cutoff limits. From the [regulated crossed diagrams](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianCrossed.lean),
  not the reference integral alone, derive [the X correction and Ψ cancellation](https://arxiv.org/pdf/1504.03658#page=5).
  Adding the non-crossing term should give
  `σₓᵧ = −(8e²/h) ε_F m³/(ε_F² + 3m²)²` at leading order.

## Anomalous Hall scaling

Match the surface and sea conductivities for a fixed longitudinal momentum.
Test scaling in the extended-state regime and treat localized hopping separately.

[Onoda, Sugimoto and Nagaosa](https://arxiv.org/pdf/cond-mat/0605580)
consider a slice at fixed \(p_z\). To compare it with the pure Dirac cone:

1. **Dispersion.** Rotate the cone’s in-plane Pauli axes to match
   `v(pₓσᵧ − pᵧσₓ) − Δ₀(p_z)σ_z` in Eq. (2). Adding `|p|² I/(2m_eff)`
   preserves projectors and curvature but shifts energies and velocities.
   Derive the new Fermi contours and resonance energy.
2. **Impurities.** The [scalar T-matrix self-energy](../../LeanCondensedMatter/Transport/Disorder/TMatrix.lean)
   separates the mean potential `n u I` for impurity density `n` and strength
   `u`. Check the scalar and \(\sigma_z\) channels of `Σ = n u (I − u G_loc)⁻¹`
   with an invertible shift and a self-consistent zero-field local Green
   function at finite cutoff. The clean-loop Born coefficient `n u²` alone
   does not close this equation.
3. **Keldysh response.** For occupation `f`, derive the linear-field lesser
   response `δG^< = f′ G_I + f (δGᴬ − δGᴿ)` and its surface vertex equation.
   Match the sum of surface and sea conductivities to the Středa calculation
   at the same cutoff and broadening. Retain contact terms and count the
   momentum measure once. The sea need not exhaust the intrinsic response.
4. **Regimes.** For sheet conductivities in units of `e²/h`, derive a
   finite-width skew term, then test `sₓᵧ/sₓₓ → S(u)` as `n → 0⁺` at fixed
   `u` and cutoff with `sₓₓ > 0`. Bound deviations from the intrinsic response
   on specified resonance and scattering windows.
5. **Hopping.** In a separate localized-state model specify transition rates,
   Hall observable and control parameter. Bound `|sₓᵧ|` above and below by
   positive multiples of `sₓₓ^α` as `sₓₓ → 0⁺`. The numerical trend near `α = 1.6`
   does not establish a hopping mechanism or an exact exponent.
