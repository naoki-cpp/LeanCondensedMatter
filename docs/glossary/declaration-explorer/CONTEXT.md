# Declaration Explorer vocabulary

The Declaration Explorer presents the project's compiled Lean declarations and their dependency graph. Lean remains the authority for declaration meaning; the math view is a readable rendering of Lean's pretty-printed expression.

**Statement**:
The type of a declaration. For a theorem, this is its proposition; for a definition, it is the declared type. The Explorer shows it in the selected declaration's detail panel.

**Structured statement**:
A versioned catalog record derived from Lean's elaborated declaration type. It separates outer binders into type parameters, variables, proposition assumptions, and typeclass instances, and records the remaining conclusion or result type. Application nodes preserve full constant names and explicit arguments. Structure records also include field types for a value named `self`. No theorem proof or opaque body is exported by this presentation record.

The Explorer uses the record to display settings, variables, assumptions, and the conclusion separately. Universe levels and outer implicit binders remain in the original Lean statement disclosure. Application nodes omit implicit arguments, following the usual Lean pretty-printing convention. Names may be shortened for display; colliding names remain qualified, and a symbol key records the full names. Missing or unsupported structured data uses the existing Lean presentation.

**Setting summary**:
A shared display rule for recognized assumptions. The initial rule describes a type as a complex Hilbert space only when `NormedAddCommGroup`, `InnerProductSpace` over `Complex`, and `CompleteSpace` refer to that type and the latter two obtain their instance arguments through structure projections from the same normed-group binder. Merely mentioning that binder is insufficient. The underlying typeclass assumptions remain available in a disclosure. Unrecognized or unmatched assumptions stay visible individually; a declaration's name never supplies mathematical assumptions.

**Typed inclusion**:
The displayed map `ι : ℝ ↪ ℂ` for `Complex.ofReal` when its elaborated argument and result types are `Real` and `Complex`. A generic `Coe` application is insufficient: a custom instance need not be this inclusion. Other applications retain their declared names or Lean text. This rule does not infer a coercion's meaning from the `↑` character.

Structured records become available after the declaration catalog is regenerated and published to the `graph-data` branch. Existing catalog data continues to display Lean expressions until then.

**Math view**:
Custom notation follows the [canonical mathematical notation policy](../../architecture/declaration-explorer.md#canonical-mathematical-notation). The descriptions below document the current renderer, including cases that still need alignment with that policy.

A best-effort display of an elaborated Lean expression (or its pretty-printed text when structured data is unavailable). Recognized fully qualified constants with matching explicit arity render as mathematical notation: sums, products, adjoints, traces, norms, exponentials, inner products and scalar actions. Finite sum and product notation retains the domain and applies the supplied function to a fresh display index; `tsum` notation does not assert summability. Inner products retain the scalar field and argument order in both explicit-field and inferred-field forms. Ordinary dot products remain distinct from Hermitian inner products. Norms, absolute values, distances, elementary real functions, matrix transposes and complex components have shared notation rules. `Star.star` uses conjugation notation only for a recorded complex argument and result; generic star remains distinct from an operator adjoint. Numeral applications retain Lean's pretty-printed literal rather than dropping the implicit natural-number index. Unsupported syntax or an unavailable formula renderer is shown in Lean notation instead. `LinearMap.IsPositive` and `ContinuousLinearMap.IsPositive` display the positive-semidefinite operator order `T ≽ 0`, not strict positivity or a scalar inequality. The original Lean statement remains authoritative.


**Dirac notation**:
A presentation convention for complex Hilbert-space vectors, their induced covectors and operators, not a separate mathematical type system. The semantic roles are scalar, vector, covector and operator; general maps, matrices and unknown expressions retain ordinary mathematical notation unless stronger evidence is available. A state representative, observable or density operator retains its wrapper identity in the semantic role, even when the explicit underlying vector or operator uses the same display symbol.

Expectation applications retain the expectation symbol even for pure densities; matrix elements are rendered only from inner-product expressions, so a representation theorem remains a visible equality. Trace-class trace may display the actual operator index supplied by the catalog as `traceTarget`, inferred from the proof's type rather than its syntax. The real observable expectation is unchanged.

The conventions are:

| Object or operation | Notation |
| --- | --- |
| Vector / induced covector | `|v⟩` / `⟨v|` |
| Scalar / complex conjugate | `z` / `z̄` |
| Operator / adjoint | `Â` / `Â†` |
| Inner product | `⟨u|v⟩`, conjugate-linear in the first entry |
| Operator applied to a vector | `Â|v⟩` |
| Covector composed with an operator | `⟨u|Â` |
| Rank-one map | `|u⟩⟨v|`, sending w to u times the inner product of v with w |
| Matrix element | `⟨u|Â|v⟩` |
| Vector linear combination | `a|u⟩ + b|v⟩` |
| Density operator / expectation | `ρ̂` / `⟨Â⟩_ρ = Tr(ρ̂Â)` |
| Pure density | `|ψ⟩⟨ψ|`, for a normalized representative |
| Pure-state expectation | `⟨Â⟩_{ρ_ψ}` |

Juxtaposition preserves operand order; sums and other non-atomic expressions require grouping when applied or multiplied. Adjoints of compound vectors use the adjoint of the entire expression, not a syntactic reversal of a ket label. Induced covectors are recognized from the canonical complex inner-product or Riesz map, not from arbitrary algebraic dual elements. Their recognized continuous-linear-map sums, differences, negatives, complex scalar actions and right compositions retain the covector role when the operands and result match. Explicit scalar coefficients are not conjugated again; conjugate-linearity is represented by the adjoint of a compound vector, not by rewriting an already formed covector. Compound covectors are grouped before application unless their juxtaposition is associative. A normalized representative must be explicitly projected before ordinary vector operations; an observable or density must similarly be projected before ordinary operator operations. The real observable expectation remains distinct from the complex expectation functional.

A typed `LinearMap.id` or `ContinuousLinearMap.id` is displayed as `Î`, a typed zero operator as `0̂`, and a typed zero vector as bold zero (never a vacuum ket). A numeral one alone does not establish the identity constructor. Nondependent explicit arrow types record their domain and codomain; a recognized vector or operator family applied to one argument uses a subscript for `Nat`, `Int`, or `Fin` domains and a parenthesized argument otherwise. This is a display convention, not evidence of time evolution. Vector labels include these indices or arguments inside the ket; operator indices and arguments follow the hat. The catalog supplies optional `valueType` evidence for zero literals and linear identity applications. Dependent functions, arbitrary projections and unrecognized family types retain generic notation. Unsupported cases retain the declared application or Lean fallback. The Dirac convention is the current typed display; an independently selectable general-mathematics convention is a separate concern.

**Lean notation**:
The Lean text kept with a formula. Statements use Lean's pretty-printed type. A structured definition body retains the pretty-printed elaborated expression in the statement telescope; a source-backed body retains the original source expression.

**Definition body**:
The body of a definition or abbreviation. When supplied, the optional `structuredStatement.definitionBody` expression tree (with a `text` field) shares the statement telescope and symbol names. The Explorer prefers that record and falls back to loading the public Lean source on demand when it is absent. Only `def` and `abbrev` bodies are eligible. The catalog producer emits this optional record for a small, explicitly reviewed selection in `scripts/TheoremCatalog.lean`. The selection is independent of retained-theorem audit status. The definition's leading lambdas are opened using the same local variables as its statement; nested lambdas retain scoped variable IDs. Each expression tree has a fixed node budget. The catalog validator checks that exactly the selected source-backed definitions are exported and that structured variable references are in scope. Equation-style declarations that cannot be isolated are shown as Lean source.

**Lambda binder**:
An expression node with `kind: "lambda"`, a `binder` containing its elaborated variable `id` and `type` expression, and a `body` expression in that scope. The renderer identifies bound occurrences by ID and gives them fresh display names. Finite sums, products, and total sums of explicit lambdas use the bound expression directly. Opaque text within a renamed scope falls back rather than guessing its bindings. Total sums do not assert summability.

**Opaque declaration**:
A declaration whose value is intentionally not exposed by the Explorer. Its type is shown as a statement; no body is read or published.

