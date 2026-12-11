# Quantum response and transport context

This glossary fixes the domain language for quantum dynamics, second quantization, and MassiveDirac current response. Definitions describe the physical concepts; implementation coverage and remaining targets are recorded in the architecture notes and roadmaps.

## Dynamics and second quantization

**Reference Hamiltonian**:
The Hamiltonian governing evolution before the response perturbation is added. It may contain interactions; “free” in the interaction-picture sense does not imply a noninteracting system.
_Avoid_: noninteracting Hamiltonian when only the reference dynamics is meant

**One-particle Hamiltonian**:
A self-adjoint operator on the one-particle Hilbert space, with its operator domain included when it is unbounded.
_Avoid_: many-body Hamiltonian

**Second-quantized one-particle Hamiltonian**:
The noninteracting many-body Hamiltonian dΓ(h), acting on an n-particle sector as the sum of h acting on each particle. A general interacting many-body Hamiltonian need not have this form.
_Avoid_: general many-body Hamiltonian

**Fock lift of a one-particle unitary**:
The unitary Γ(U) acting as the corresponding tensor or exterior power of U on each particle-number sector and as the identity on the vacuum sector.
_Avoid_: second-quantized Hamiltonian, dΓ(U)

**Finite-mode system**:
A system with finite-dimensional one-particle Hilbert space. Its fermionic Fock space is finite-dimensional, whereas its bosonic Fock space remains infinite-dimensional when at least one mode is present.
_Avoid_: finite-particle system, two-component system

**Invariant auxiliary domain**:
A chosen linear subspace D of the domain of h satisfying h(D) ⊆ D. Density and this invariance alone do not make D a core for h.
_Avoid_: operator domain, core unless the corresponding property is established

**Operator core**:
A subspace of an operator's domain on which restriction has the same graph closure as the original operator.
_Avoid_: dense invariant domain when only Hilbert-space density and invariance are known

## Response and state

**Linear response**:
The first-order change of an observable's expectation under a specified perturbation about specified reference dynamics and an initial state. Equilibrium and noninteracting dynamics are additional conditions.
_Avoid_: noninteracting response when no such assumption is made

**Normalized expectation functional**:
A continuous complex-linear functional on bounded operators that sends the identity to one. Normalization alone does not imply positivity; physical state realizations supply that additional property.
_Avoid_: density operator, positive state when only normalization is given

**One-particle covariance**:
The operator C encoding fermionic bilinear expectations through ω(c†(f)a(g)) = ⟨g, Cf⟩. In a number-conserving noninteracting thermal state, when the construction is defined, it is C = (I + exp(β(h − μI)))⁻¹ and generally does not have trace one.
_Avoid_: normalized one-particle Gibbs density

**Many-body to one-particle response reduction**:
An identity expressing a response of many-body observables in terms of one-particle data under stated assumptions on the dynamics, observables, and state.
_Avoid_: general interacting response theory

## MassiveDirac degrees of freedom

**Momentum fiber**:
The two-component internal state space at a fixed momentum in the continuum MassiveDirac model. The dimension of this fiber does not determine the number of modes when momentum varies.
_Avoid_: finite-mode MassiveDirac system

## Current response

**Single ladder rung and ladder-kernel matrix entry**:
The ladder kernel acts on a vertex by one impurity scattering insertion between retarded and advanced propagators. Its in-plane Pauli representation has matrix entries indexed by output and input directions; the first column is the action on the bare `σₓ` vertex. A current-rung coefficient is such a matrix entry, not the dressed vertex or a conductivity. The isotropic matrix `[[X,-Y],[Y,X]]` need not be a rotation matrix.
_Avoid_: conductivity, dressed response, rotation matrix for arbitrary `X,Y`

**Dressed current insertion**:
A source-indexed current operator after the retarded-advanced ladder dressing has been applied. It belongs to the retarded-advanced block; same-side remainders and response normalization remain separate physical contributions.
_Avoid_: full Středa response, exact disorder-averaged current

**Invertibility of the shifted ladder operator**:
Invertibility of `I - L`, where `L` is the ladder action. In the two-component representation this is equivalent to a nonzero determinant and guarantees a unique solution of the vertex equation. Totalized algebraic coefficients can be defined without this condition.
_Avoid_: disorder positivity, convergence of the ladder series without a separate convergence proof
