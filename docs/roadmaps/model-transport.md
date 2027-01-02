# Model transport benchmarks

Derive Hall responses for specified bands and disorder models. Keep exact finite-system
identities separate from weak-scattering approximations and scaling predictions.

## Band benchmarks

Use a gapped lattice model to test Hall quantization. An isolated Weyl node
or a single energy pole requires a different benchmark.

- **Qi–Wu–Zhang.** In [the square-lattice model](../../LeanCondensedMatter/Models/QWZ.lean)
  the Pauli vector is `(sin kₓ, sin kᵧ, m + cos kₓ + cos kᵧ)`.
  This is [Qi–Wu–Zhang Eq. (7)](https://arxiv.org/pdf/cond-mat/0505308#page=3)
  at `c = −1, eₛ = m+2` after rotating the Pauli axes about z. At fixed `eₛ`,
  reversing the sign of `c` reflects the third Pauli component, reversing the
  degree in Eq. (6). The table in Eq. (8) assumes `c > 0`: using `eₛ = m+2`
  to compare its signed Hall values requires reversing the signs, not just
  relabeling the masses.
  Removing the scalar dispersion from [Eq. (1)](https://arxiv.org/pdf/cond-mat/0505308#page=2)
  preserves each momentum's band projectors, not the indirect gap in Eq. (5).
  The derivative of the scalar term is an identity contribution to the vertex
  in Eq. (3): it has no matrix element between opposite bands at that momentum,
  but it changes the diagonal velocities.
  For example, `scalarDispersion_can_destroy_indirectGap` adds
  `ε = −2(cos kₓ + cos kᵧ)` at `m=1, V=1`: the upper branch is −1 at Γ
  and the lower branch is 3 at M, so no common chemical potential lies between
  the two bands, even though the traceless model is gapped at zero.
  For that traceless model, `isFermiGapped_iff` gives a gap at zero exactly
  for `m ∉ {−2,0,2}`. There `QWZ.gappedBlochSystem` selects the
  [lower band](https://arxiv.org/pdf/cond-mat/0505308#page=7) with `P₋ = (1 − H/|d|)/2`.
  The two bands of this Hamiltonian have opposite Chern integrals on `[0,2π)²`.
  `isLeast_energySq` finds the exact squared positive-branch threshold
  `min((m+2)², m², (m−2)²)` at Γ, X, or M.
  `berryCurvature_xy_eq` evaluates the actual projector curvature:
  `−s_b (cos kₓ + cos kᵧ + m cos kₓ cos kᵧ)/(2 E³)`, with
  `E = |d|` and `s_b = ±1` the band sign. In the differentiated projector,
  terms from the derivative of `1/E` cancel by cyclicity of the ordinary trace.
  `chernIntegral_neg_mass` proves that the two occupied integrals at gapped masses
  `m` and `−m` differ by a sign: the `(π,π)` shift interchanges the bands
  without reversing orientation. The occupied integral is exactly zero for
  `|m| > 2` (`chernIntegral_eq_zero_of_two_lt_abs`), as in the outer branch of
  [Qi–Wu–Zhang Eq. (8)](https://arxiv.org/pdf/cond-mat/0505308#page=3). For `m > 2`
  the third Pauli component `d_z` is positive, so the northern-chart denominator
  `2 E (E + d_z)` never vanishes. The projector curvature is the curl of the
  resulting periodic connection, and the two opposing edge contributions cancel
  by the one-variable fundamental theorem of calculus. Mass reversal handles `m < −2`.
  The finite `QWZ.finiteCleanHall` benchmark uses a centered midpoint grid on
  `[−π,π)²`, with cell area `(2π/N)²` and wave-vector measure `d²k/(2π)²`.
  Its antisymmetric tensor component is `e²/h` times the finite Chern sum.
  `tendsto_midpointChernSum` and `tendsto_finiteCleanHall_hallComponent` prove convergence
  to the centered-cell integral at fixed gapped mass. They use the
  [square midpoint rule](../../LeanCondensedMatter/Math/Analysis/Calculus/MidpointRule.lean)
  and continuity of the existing projector curvature. They do not give an integer finite-grid
  invariant or derive the [clean Kubo response](transport.md#clean-tknn-target).
  `tendsto_finiteCleanHall_hallComponent_zero_of_two_lt_abs` evaluates that limit
  in the outer phases. In the two inner phases the same limit is respectively
  +e²/h for 0 < m < 2 and −e²/h for −2 < m < 0, as follows from the
  following occupied-integral calculation.
  For `0 < m < 2`, `northChart_singular_iff` locates the **only** northern-gauge
  singularity on `[0,2π)²` at M = (π,π). Away from M,
  `berryCurvature_lower_eq_northCurl_of_ne_M` gives the occupied projector curvature
  as the curl of the northern connection. At M, `hasFDerivAt_transverse_at_M`
  computes the differential of the first two normalized Pauli components:
  `−I/(2−m)`. Its determinant is positive in the plane, whereas the outward-oriented
  south-pole chart reverses orientation. Compare
  [Sticlet et al., Eqs. (4), (6), (12)–(13)](https://arxiv.org/pdf/1201.6613#page=3).
  On the overlap, `northConnectionY_sub_southConnectionY` gives the angular
  differential in the transverse sine coordinates. The explicit lifted circle
  `mSineCircle` has north-minus-south circulation `2π`
  (`gaugeTransition_circulation_M`), with counterclockwise orientation in those
  coordinates. To evaluate the global integral, divide the quarter cell [0,π]²
  at π/2 in each coordinate. Use the southern chart on the square containing M
  and the northern chart on the other three rectangles. On each internal
  chart boundary the remaining integrand is d(arctan(sin t)); integrating from
  π/2 to π gives −π/4. The two edges and four reflected quarters give total
  curvature −2π. With the occupied normalization −1/(2π),
  `chernIntegral_eq_one_of_pos_of_lt_two` gives +1; mass reversal gives −1
  in `chernIntegral_eq_neg_one_of_neg_of_neg_two_lt`. Neither the proof nor
  the finite-grid limiting Hall value uses rounding or a global eigenvector.
  `chernIntegral_eq_neg_southPoleDegree` compares all gapped phases with the
  oriented sum over the four crossings: only negative masses map south, and
  the transverse Jacobian sign is cos kₓ cos kᵧ (+, −, −, +). The southern
  sphere orientation and the occupied normalization each supply a minus sign.
  Independently, `finiteCleanHall_hallComponent_eq_interbandSum` identifies each finite
  Hall quadrature with the two-current spectral dc expression
  of [Qi–Wu–Zhang, Eqs. (3) and (A2)](https://arxiv.org/pdf/cond-mat/0505308#page=7).
  The vertices are derivatives of the Hamiltonian, the lower band is filled, the upper
  band is empty, and the denominator is the squared band separation `(2E)²`.
  The physical quadrature uses a nonempty grid and positive ℏ; the algebraic equality
  also allows an empty sum and Lean’s totalized division. At fixed grid size,
  `tendsto_interbandCurrentCorrelator_sum` starts one step earlier, from the two oppositely oriented interband poles of the half-filled
  current correlator in Eq. (A2). Antisymmetrizing the vertices before division by the
  complex energy transfer `z` removes the apparent pole at zero. The punctured limit
  includes retarded approaches `Im z > 0` and recovers exactly the finite Hall benchmark.
  With `Δₘ² = minimumEnergySq m > 0`, the same two-pole identity gives a uniform
  `O(‖z‖²)` discrepancy from the finite dc quadrature for `0 < ‖z‖` and
  `‖z‖² ≤ 2 Δₘ²`, independently of the number of midpoint samples.
  `tendsto_regularizedFiniteInterbandHall` therefore allows simultaneous refinement
  and regulator removal along a common filter. Its inner-phase specialization
  `tendsto_regularizedFiniteInterbandHall_inner` gives `±e²/h` with the mass sign.
  This uses a fixed gapped, half-filled model and the interband formula; it is not a
  gap-closing limit, Matsubara continuation, or a general many-body Kubo reduction.
  Rounding the midpoint sum cannot serve as either proof: at `m = −1, N = 1`
  the existing formula gives `−π`.
- **Bernevig–Hughes–Zhang.** In the [decoupled lattice model](https://arxiv.org/pdf/cond-mat/0611399#page=6)
  with `A = 1`, `B = 1/2`, `M = m + 2` and `C = D = 0`, `QWZ.bhzBlocks` pairs
  the same QWZ model with its complex conjugate at reversed momentum. Both blocks
  occupy the **lower** band. Momentum inversion preserves the reciprocal torus,
  not necessarily the chosen fundamental cell. On `[0,2π)²`, `QWZ.bhz_chernIntegrals`
  gives zero for the sum and twice the first occupied integral for the difference.
  `QWZ.bhz_midpointHallComponents` proves the analogous finite-grid Hall cancellation by
  reversing both midpoint indices. The block difference does not yet define a measured spin current.
- Massive Dirac, Rashba–exchange and Weyl share `BerryGeometry.interbandBerryWeight`
  for each ordered pair with a nonzero gap. Weyl and disorder use
  `continuous_resolvent_of_isSelfAdjoint` at fixed nonzero regulator without a gap assumption.
- **Weyl node.** For the [untilted cone](../../LeanCondensedMatter/Models/Weyl.lean)
  with nonzero signed slopes \(a_i\) in right-handed axes, let \(q = k-k_0\)
  and \(E = \sqrt{\sum_i a_i^2 q_i^2}\). Off the node the interband trace gives
  \(\boldsymbol\Omega_s = -s a_x a_y a_z \mathbf q/(2 E^3)\) for energy \(s E\).
  At fixed chemical potential and positive broadening the conventional Smrčka–Středa I
  kernel is continuous at the crossing and integrable on a finite cube with measure
  \(d^3 k/(2\pi)^3\). Treat II separately. This is not a periodic lattice model.
- **Weyl slices.** At fixed \(k_z\), the signed transverse rescaling pulls back
  the massive Dirac curvature with Jacobian \(s_x s_y\). A simple mass zero
  gives a local cone. The mass \((k_z-a)(k_z-b)\), \(a<b\), gives two opposite
  chiralities. Following [Burkov and Balents](https://arxiv.org/abs/1105.5138),
  `hall_of_slice_plateau` integrates a supplied plateau to \(G(b-a)/(2\pi)\).
  For the quadratic mass, `quadratic_mass_relative_hall` derives the plateau
  at common \(\mu=0\). The signed occupations reduce to an effective threshold
  \(\max(|M|,|\mu|)\), equal to the band edge on every neutral slice.
  With positive transverse orientation and \(\sigma_{xy}=-(e^2/h)W\), subtracting
  the positive mass \(|M|\) at the same gap gives \(\Delta W=-1\) between nodes
  and zero outside. The gapless slices have measure zero. The cutoff limit is taken
  on each slice before integration. The absolute lattice background remains open.
- **Rashba–exchange.** At fixed nondegenerate momentum and positive broadening,
  [interval-integrable occupation](../../LeanCondensedMatter/Models/RashbaExchange/Bastin/ResponseBridge.lean)
  suffices to combine the two ordered energy integrals; diagonal band pairs cancel
  identically. For a real occupation continuous on the closed energy window, the
  [real part of the full Hall projection](../../LeanCondensedMatter/Models/RashbaExchange/Bastin/Pole.lean)
  tends to `−2π q² Ω_b f(E_b)` on a positive-radius window centered on band `b`
  that excludes the opposite band. The reversed, source-resonant pair vanishes only
  after energy integration. If the window contains disjoint positive-radius
  neighborhoods of *both* bands, the limit sums the two weighted curvatures.
  Neither result includes conductivity prefactors, a momentum integral, endpoint
  poles or a discontinuous Fermi edge.

## Massive Dirac response

Reduce the finite Fock trace before averaging disorder. Derive the
weak-disorder Hall coefficient separately, including crossed diagrams.

- **Finite free fermions.** At nonzero band separation and positive ℏ the
  [clean two-mode calculation](../../LeanCondensedMatter/Models/MassiveDirac/ManyBody/PointwiseHall.lean)
  gives the real static Hall response as the switching rate tends to zero
  from above at one momentum. The grand-canonical weights are Fermi occupations,
  not a normalized one-particle distribution. The [clean-grid comparison](../../LeanCondensedMatter/Models/MassiveDirac/ManyBody/FiniteGridCleanHall.lean)
  identifies the clean finite-grid response at positive switching rate with
  this pointwise response summed over grid labels and divided by the physical
  volume. Its fixed-grid limit is the same Fermi-weighted Berry sum; it does
  not assert convergence of a grid to a continuum momentum integral.
  Extend to a finite momentum grid with two orbitals per point and static
  one-body disorder. For each configuration reduce the Fock response to
  one-particle transitions weighted by Fermi occupation differences.
  Retain distinct source and measured currents, frequency, positive switching
  rate and contact terms. Average only after this reduction. Matching a
  static Středa integral requires its own hypotheses; Born self-energies and
  ladder vertices are approximations, not consequences of the average.
- **Gaussian white noise.** At nonzero broadening, nonnegative disorder
  strength and nonnegative momentum cutoff, the [X and Ψ diagrams](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianCrossed.lean)
  reduce to radial integrals for positive ℏ. The [on-shell currents](../../LeanCondensedMatter/Models/MassiveDirac/Streda/GaussianCrossed/OnShell.lean)
  retain the second harmonic in both sources. For `ε_F > |m|`, the
  [physical crossed limits](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianCrossedLimit.lean)
  give `σₓᵧ^X = (4e²/h) ε_F m (ε_F²−m²)/(ε_F²+3m²)²` and `σₓᵧ^Ψ = 0`.
  The limits first remove the external width and then send disorder to zero
  at fixed cutoffs. The momentum cutoff goes to infinity before the radius.
  [Adding the non-crossing Hall projection](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/Hall/GaussianWhiteNoise.lean)
  yields `σₓᵧ = −(8e²/h) ε_F m³/(ε_F²+3m²)²`, including for the full local
  ladder in mixed source order. The result assumes nonzero velocity and positive ℏ.

## Anomalous Hall scaling

The pure Dirac cone has a [normalized Born–ladder surface response](../../LeanCondensedMatter/Models/MassiveDirac/Conductivity/AnomalousHallScaling.lean),
in units of \(e^2/h\). At fixed positive disorder and a cutoff enclosing the metallic
shell, both coordinates converge as the broadening goes to zero if the real
renormalization is below one and the ladder determinant is nonzero. On that
boundary, \((W s_{xx}, s_{xy})\) tends to the normalized Drude coefficient and
non-crossing Hall response as \(W \to 0^+\). Crossed terms, a joint limit and
a full scaling law remain outside this result.

[Onoda, Sugimoto and Nagaosa](https://arxiv.org/pdf/cond-mat/0605580)
consider a slice at fixed \(p_z\). To realize
[Eq. (2), Fig. 1](https://arxiv.org/pdf/cond-mat/0605580#page=2), use
[RashbaExchange.HamiltonianParameters](../../LeanCondensedMatter/Models/RashbaExchange/Model.lean)
with \(m_\mathrm{eff}=m>0\), \(\alpha_R=-v\) and \(\Delta=-\Delta_0\) for
\(\Delta_0>0\).

1. **Dispersion.** The [comparison with the pure cone](../../LeanCondensedMatter/Models/Comparison/RashbaDirac.lean)
   uses Dirac velocity \(v\), mass parameter \(-\Delta_0\) and a rotation by
   \(+\pi/2\) sending \((p_x,p_y)\) to \((-p_y,p_x)\). The scalar term
   \(p^2/(2m)\) shifts the band energies while preserving the projectors and
   interband curvature. The cone's occupation threshold becomes
   \(\mu-p^2/(2m)\). At finite positive mass the two Hamiltonians coincide
   only at the crossing momentum. Taking \(m\to+\infty\) at fixed momentum,
   velocity and gap recovers the pure cone pointwise. Transferring a momentum
   integral or scaling law requires additional estimates.
   In the [shared dispersion](../../LeanCondensedMatter/Models/RashbaExchange/Model/Dispersion.lean),
   the Fermi contour is quadratic in \(p^2\) with a branch sign condition. Writing \(L=m_\mathrm{eff} v^2\), the exact lower continuum
   edge is \(-\Delta_0\) for \(L\le\Delta_0\) and
   \(-(L^2+\Delta_0^2)/(2L)\) otherwise. The [resonance energy](../../LeanCondensedMatter/Models/RashbaExchange/Model/Resonance.lean)
   \(E_\mathrm{res}\) measures the upper band minimum \(\Delta_0\) from that
   lower edge. The paper labels the upper branch \(\varepsilon_-\) and the
   lower branch \(\varepsilon_+\). Lean's `TwoBand.bandSign` gives the sign
   of the Pauli contribution, so these labels have the opposite signs.
   For \(E_F=\mu-\min E_{\rm lower}\), `mem_resonance_iff` identifies
   \(E_\mathrm{res}-2\Delta_0<E_F<E_\mathrm{res}\) with \(|\mu|<\Delta_0\).
   In this open interval `single_fermi_circle` gives one lower-band Fermi
   circle with positive radial velocity. Its interior is occupied and the
   upper band is empty. Choose the disk cutoff strictly beyond this circle.
2. **Impurities.** For an axial trial self-energy \(Σ=s_0 I+s_z σ_z\), the
   [finite-disk Dyson loop](../../LeanCondensedMatter/Models/RashbaExchange/TMatrix.lean)
   uses the same Σ in the resolvent and the impurity equation. With no radial
   Dyson pole, the angular integral removes both in-plane channels. Writing
   \(G_\mathrm{loc}=g_0 I+g_z σ_z\), the
   [scalar T-matrix self-energy](../../LeanCondensedMatter/Transport/Disorder/TMatrix.lean)
   \(Σ=n u (I-uG_\mathrm{loc})^{-1}\) at density n and strength u is equivalent to
   \(D=(1-u g_0)^2-(u g_z)^2\ne0\),
   \(s_0=n u (1-u g_0)/D\) and \(s_z=n u^2 g_z/D\).
   For a supplied retarded `IsAxialTMatrixSolution` at \(z=E+iη\) with \(η>0\),
   `sol.opposite` gives the conjugate coefficients at \(E-iη\).
   On each side `selfConsistentTMatrix_iff` gives an invertible Dyson shift at
   every momentum in the disk, an invertible impurity shift and \(Σ=nT\).
   The dressed propagator, local loop and T-matrix on the advanced side are
   the adjoints of their retarded counterparts. Both sides retain the mean
   potential \(nuI\) at the same energy reference. Existence, uniqueness and
   convergence of the iteration remain open. At a **fixed** loop, `scalarImpurityTMatrix_sub_series_isBigO`
   applies Mathlib's `NormedRing.inverse_add_norm_diff_nth_order` to give
   \(Σ=n u I+n u^2 G_\mathrm{loc}+O(u^3)\) at fixed density. This separates the
   mean potential but does not control feedback.
3. **Keldysh response.** For a local self-energy the
   [lesser coefficients](../../LeanCondensedMatter/Transport/Keldysh.lean)
   give \(δG^< = f'G_I+f(δG^A-δG^R)\). The
   [field equations](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/TMatrix.lean)
   use a supplied retarded solution and the ordered RA and same-side impurity
   insertions of [Eqs. (14)–(15)](https://arxiv.org/pdf/cond-mat/0605580#page=2).
   The kinetic equation retains the regulator in the inverse-propagator jump.
   At zero temperature the [disk conductivity](../../LeanCondensedMatter/Transport/Keldysh/Disk.lean)
   evaluates I at μ and integrates II from the lower energy cutoff a to μ.
   For clean resolvents the sum is the finite-window Bastin integral plus the
   surface primitive at a. An explicitly field-dependent measured current
   would add a contact term. The [pure-cone Born–Dyson tensor](../../LeanCondensedMatter/Models/MassiveDirac/Keldysh/Conductivity.lean)
   supplies only I.
   The same-side field equations require a supplied solution on the occupied interval.
4. **Surface vertex.** For a retarded axial solution at positive density, disk
   [rotation symmetry](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Circular.lean)
   determines both directions from one complex source amplitude \(b\)
   and one RA integral \(k\). Under a quarter turn the upper source gains
   a factor \(-i\) and the measured upper trace gains \(i\).
   The lower source and measured trace are the negative conjugates of
   their upper partners. Their product is the conjugate of the upper
   contraction. The lower propagation integral is \(\bar k\).
   Write \(w=T^R_\uparrow\overline{T^R_\downarrow}\). Each
   [vertex component](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Vertex.lean)
   is \(wb/(1-wk)\) or its lower-channel counterpart with the conjugate
   weight. For the retarded local loop \(G\), each diagonal amplitude equals
   \(u/(1-uG_{ii})\) at the same strength \(u\). Both the source \(b\) and propagation integral \(k\) include \(n\).
   At regular denominators, exchanging just the T matrices changes the upper
   component by \((w-\bar w)b/[(1-wk)(1-\bar w k)]\). The exchange-odd
   surface response is half the resulting conductivity difference.
   The [weight difference](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Skew.lean)
   probes the relative scattering phase. It vanishes at scalar Born order.
5. **Metallic regimes.** The [dilution criterion](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Dilution.lean)
   uses one set of moments for both sheet coordinates. At finite width
   the upper longitudinal contraction \(c\) fixes the Hall contraction
   \(-ic\). With \(z=wc/(1-wk)\), the vertex corrections to the scaled
   longitudinal and Hall responses are \(2\operatorname{Re}z\) and
   \(2\operatorname{Im}z\), respectively. The bare and occupied terms
   remain separate in each coordinate.
   First take \(\eta\to0^+\) at positive \(n\), then \(n\to0^+\) at
   fixed \(u\) and cutoff. If \(k\to K\) and \(c\to C\) with \(K,C\)
   real, the corresponding limiting \(z\) is \(wC/(1-wK)\) for the
   limiting weight \(w\) with \(1-wK\ne0\).
   With bare longitudinal residue \(B\), vanishing bare Hall and sea residues,
   and \(B+2\operatorname{Re} z>0\), the real longitudinal response is
   eventually positive and the Hall ratio tends to
   \(2\operatorname{Im} z/(B+2\operatorname{Re} z)\).

   The [single-circle result](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Metallic.lean)
   uses the diagonal boundary loops \(g_i\), \(t_i=u/(1-u g_i)\),
   \(w=t_0\overline{t_1}\), and the diagonal weights \(p,q\) of the
   lower-band projector. For pole weight \(\pi\nu>0\), the common RA
   integral has residue \(K=\pi\nu pq\). The bare longitudinal residue is
   \(B=\pi\nu(\hbar v_F)^2/2\). Integrating the source and measured current
   separately gives \(C=BK/2\). The optical identity implies
   \(2K\operatorname{Re}w\le1\) and positive longitudinal residue.
   The total Hall ratio therefore tends to
   \[
     S(u)=\frac{K\operatorname{Im}w}{1-K\operatorname{Re}w}.
   \]
   Exchanging the scattering amplitudes at fixed propagators reverses the
   leading Hall term.

   The [intrinsic reference](../../LeanCondensedMatter/Transport/Keldysh/Intrinsic.lean)
   keeps both equilibrium propagators and removes the two field vertices
   as in [Fig. 2(b)](https://arxiv.org/pdf/cond-mat/0605580#page=3).
   In the [Rashba-exchange comparison](../../LeanCondensedMatter/Models/RashbaExchange/Keldysh/Intrinsic.lean),
   varying \(n\in[n_0,n_1]\) with \(0<n_0<n_1\) and \(u\ne0\) gives
   a nonempty interval of [Born scattering scales](https://arxiv.org/pdf/0712.0210#page=10)
   \(\gamma_{\rm Born}=m n u^2/\hbar^2\). An upper bound \(C_*\) on the
   scaled undressed contraction and a lower bound \(\delta>0\) on the
   modulus of the cleared transport denominator give a surface error at most
   \(2u^2 C_*/(\delta n_0)\). A separate bound controls the same-side
   insertion traces over the occupied window and disk. The estimate passes
   to existing DC limits at each density.

   These results assume a supplied solution family. The dilution limit requires
   regular radial factors for the loops and surface kernels, a projected width
   relation and a bound on the occupied integrand. The intrinsic comparison
   requires uniform kernel bounds across the density interval. A small error
   for a particular scattering window requires quantitative estimates.
6. **Hopping.** A separate localized network uses the [activated form of Liu, Liu and Sinova](https://arxiv.org/pdf/1104.1473#page=10):
   `sₓₓ = P exp(−t)`, `sᴬᴴ = H sₓₓ² exp(c t)`, with `t = βξc → ∞` and fixed conductivity units.
   For eventually positive `P` and nonzero signed `H` with both log magnitudes sublinear in `t`,
   `sₓₓ → 0⁺` and `log |sᴬᴴ| / log sₓₓ → 2 − c`. Mathlib's real powers give a sharper criterion:
   `ActivationLaw.power_bounds_iff` requires the amplitude `|H| P^c` to stay between positive
   constants for two-sided power bounds. Deriving these inputs from hopping rates and triad
   statistics remains open; a fit near 1.6 does not identify the mechanism.
