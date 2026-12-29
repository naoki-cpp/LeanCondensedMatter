# Low-order fermionic linked-cluster identities

The [formal finite-mode fermionic Linked Cluster Theorem](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Theorem.lean) is available for every nonzero perturbation order and real `β`.
The orders `1`, `2`, and `3` make the factorial and disconnected-subtraction conventions readable
without unfolding the general moment-cumulant machinery. The explicit identities below are low-order consequences of the generic moment–cumulant
recurrence, not separate exported low-order or fermionic diagrammatic declarations.

Write

```text
zₙ = [λⁿ] normalizeByConstantCoeff (Common.dysonTraceSeries (fermionEnergy ε) β (Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)).
```

The formal logarithm satisfies

```text
1! [λ]  log Z = z₁,
2! [λ²] log Z = 2 z₂ - z₁²,
3! [λ³] log Z = 6 z₃ - 6 z₁ z₂ + 2 z₁³.
```

The first identity fixes the normalization. The second displays cancellation of a partition into two
single-vertex components. The third displays both one-plus-two decompositions and the partition into
three singletons.

The first-order identity is the kernel-checked `PowerSeries.coeff_one_logOf` in
`Math/RingTheory/PowerSeries/Normalization.lean`. The second- and third-order identities are
algebraic specializations of the kernel-checked
`Combinatorics.powerSeriesMomentCoeff_succ_recurrence` in
`Math/RingTheory/PowerSeries/Cumulant.lean`; the displayed equations are not
dedicated Lean theorem declarations. The recurrence applies to the normalized fermionic
`Common.dysonTraceSeries`, whose constant coefficient is one by
`PowerSeries.constantCoeff_normalizeByConstantCoeff` and
`Common.constantCoeff_dysonTraceSeries_ne_zero`.

Connected-diagram statements at orders `1`, `2`, and `3` are obtained by specializing the
general fermionic linked-cluster theorem. Analytic low-order statements similarly follow for `0 ≤ β` by
combining the analytic/formal bridge

```text
(dⁿ/dλⁿ)|₀ log (Z(λ) / Z(0)) = n! [λⁿ] log Ẑ
```

with these formal identities; the [analytic linked-cluster theorem](../../LeanCondensedMatter/SecondQuantization/Fermionic/Diagrammatics/LinkedCluster/Analytic.lean)
uses this bridge at every order. The logarithm here is the local analytic logarithm near
zero coupling, not a claim of convergence of the connected series at unit coupling.

## Zero-coupling ordered-response check

The [ordered two-level bubble](../../LeanCondensedMatter/SecondQuantization/Fermionic/Validation/OrderedBubbleResponse.lean)
evaluates the actual normalized grouped-source constant coefficient at coincident times.
For energies `(0,1)`, `β = log 2` and `μ = 0`, the Pauli vertices `X,Y` give
`C(X,Y) = i/6` and `C(Y,X) = -i/6`, with no equal-energy particle–hole term.
The signed elementary fourth cumulant vanishes for the fields making up those same
bilinears. It does not replace the stable ordered composite cumulant.

Using the same energies, Fermi occupations and ordered vertices in the finite Lehmann
conductivity table at `ω = 0`, `η = ℏ = volume = 1`, a common supplied contact `c` yields
`σ(X,Y) = -c + 1/6` and `σ(Y,X) = -c - 1/6`. Only the contact cancels in their
difference. This is a fixed-rate check, not a Peierls realization or a DC limit.
