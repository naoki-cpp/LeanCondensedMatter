# Conventions

Lean/Mathlib style and project-wide conventions.

## Naming

- **Follow Mathlib's naming conventions.** `UpperCamelCase` for types, structures, and `Prop`-valued classes/predicates; `lowerCamelCase` for definitions; `snake_case` theorem names that describe the conclusion, with `_of_` introducing hypotheses.
- **Declarations live in the namespace of their subject.** General operator facts under the relevant Mathlib namespace (e.g. `ContinuousLinearMap`); physics-level content under `QuantumTheory` and its subnamespaces.
- **Parallel generalizations mirror the original's names.** An infinite-dimensional (or otherwise generalized) counterpart keeps the finite-dimensional declaration's name inside a distinguishing subnamespace, so the correspondence is visible from the name alone.
- **Physics names track the dictionary** in `model-and-assumptions.md`.

## Project structure

- **Separate mathematical and physical layers:** `Math/` owns general mathematical infrastructure, including combinatorics and permutation theory (Tracks B and C). `QuantumTheory/` owns the physics postulates and what is built on them (Track A); `SecondQuantization/` owns Fock space, creation/annihilation and CCR/CAR (Track D), separately from axiomatic single-particle mechanics. Physical layers import mathematical modules, never the reverse.
- **Semantic responsibility determines ownership and file boundaries.** Move reusable facts to the earliest layer that owns their meaning; split modules that mix distinct mathematical, model, response, or observable responsibilities; collapse strict one-consumer chains whose intermediate modules only route proof stages.
- **Import direct dependencies at the use site.** In Lean module-system files, prefer ordinary `import`; consumers should import the canonical owner of each API they use rather than rely on incidental re-exports. Use `public import` only when a public declaration needs a name in the imported module's public scope, or when an intentional umbrella module re-exports a package interface. Keep proof-only imports ordinary, and favor the narrowest module that supplies a required public name. See [ADR 0023](adr/0023-lean-module-visibility.md).
- **Use general declarations directly.** When a domain-specific declaration is only a parameter specialization of a more general result, use the general declaration at the consumer. If reusable infrastructure is genuinely missing, add it at the most general layer that can state it rather than restoring a downstream wrapper.
- **Documentation describes the current repository.** Update architecture notes and roadmaps when the current design, constraints, or remaining work changes. Do not append completed-work logs to permanent documentation.

## Documentation and provenance

- **Do not include personal information in repository content.** This applies to code, comments, docstrings, documentation, examples, fixtures, and generated artifacts. Do not include private names or contact details, personal account identifiers, or machine-specific paths containing usernames. Use repository-relative paths, environment variables, or clearly fictional placeholders instead. Review generated content and copied logs before committing; remove personal information without repeating it in explanations. Public author names needed for scholarly citations and required attribution are permitted.
- **Distinguish implementation from justification.** Lean declarations determine what is currently formalized; their existence does not establish that the statement or physical model is the intended one. When code and documentation disagree, assess the mathematical statement, physical assumptions, and cited evidence independently, and correct the code, documentation, or both as warranted. Use “proved” only for results that compile without `sorry`; otherwise record the statement as a target or conjecture in the relevant roadmap.
- **Explorer notation follows canonical Lean forms.** Resolve competing representations in Lean before adding custom mathematical rendering. Give custom notation only to the canonical expression for a mathematical operation, using elaborated type evidence; preserve genuinely distinct operations and use the ordinary Lean fallback for noncanonical or unsupported expressions. See [the Declaration Explorer notation policy](architecture/declaration-explorer.md#canonical-mathematical-notation).
- **Correctness is the kernel's job, not prose's.** Do not pad code with citations or explanation for facts the type checker already guarantees.
- **Cite physical assumptions where they enter.** When a `def`, `structure`, or hypothesis embeds a physical modeling choice not forced by the mathematics, add a short source citation there. Routine lemmas need no citation.
- **Source only imported claims and assumptions.** In notes, cite external sources for imported results or physical assumptions, separate source claims from project interpretation, and link relevant Lean files or declarations when useful.
- **Documentation follows the canonical API.** When a refactor removes or moves an API, update prose to the current name/path rather than preserving documentation-only compatibility terminology.

## Refactoring and compatibility

- **Refactors target the justified canonical API.** Outside the exact scope of an active pull request, refactors do not preserve backward compatibility unless the user explicitly requires it for the current task.
- **Inspect active pull requests before editing.** Avoid files, declarations, and architectural decisions currently being changed elsewhere. Unrelated old APIs and paths receive no compatibility protection.
- **Prefer complete breaking migrations.** Rename, move, merge, or delete declarations and modules when doing so yields a clearer ownership boundary, dependency direction, or public API. Migrate all in-repository callers in the same pull request.
- **Do not add compatibility layers by default.** Remove obsolete aliases, forwarding theorems, forwarding modules, duplicate instances, duplicate re-exports, old import paths, and specialized wrappers around canonical generic declarations. Do not replace them with deprecation aliases or forwarding imports.
- **Prefer canonical structure over parallel specializations.** Before adding a definition, theorem, helper, or wrapper, search existing declarations, relevant `docs/`, and the generated theorem catalog (`docs/generated/theorems.md` / `docs/generated/theorems.json`, generated by `scripts/TheoremCatalog.lean`). When several declarations are coordinates, branches, cases, or projections of one mathematical object, expose one indexed or structured canonical API and specialize only at consumers that need a concrete component.
- **Abstract only at reusable boundaries.** A new public abstraction should represent an independent mathematical or physical concept, or have multiple concrete consumers. Otherwise reuse the existing API, keep the helper private/local, or inline the specialization.
- **Preserve mathematics, not historical packaging.** A distinct representation, theorem, or physical construction remains when it has independent semantic value. A module or declaration whose only purpose is to preserve an older name, path, layering decision, or proof organization should be removed or folded into its canonical owner.
- **Keep proof helpers private.** Intermediate uniqueness lemmas, transport steps, basis calculations, and one-use proof routing should be private or local unless they express independently reusable mathematical or physical content.
- **Do not add historical prose; remove it during refactors.** This applies to code comments, declaration docstrings, module documentation, and permanent notes. Describe the present model, API, assumptions, dependency boundary, and unresolved limitations. Do not add, and remove when encountered, issue and PR numbers, phase or slice labels, migration instructions, completed-work logs, former-path inventories, and prose whose only content is what used to exist.
- **Retain design rationale only when it constrains current work.** A past decision belongs in permanent documentation only when understanding it is necessary to use, extend, or safely modify the current implementation.
- **Protect invariants without CI archaeology.** Do not add bespoke regression-check logic, scripts, jobs, or workflows to CI. Prefer a Lean theorem or type-level guarantee; when a cross-file invariant needs checking, use the narrowest targeted local audit and express structural rules rather than enumerating deleted files, declarations, or paths.
- **Measure refactors by the resulting structure.** Line reduction is useful but secondary. The primary test is whether the repository has fewer competing APIs, clearer ownership, narrower imports, less public proof machinery, and documentation that matches the code now present.

## Mathematical domains and boundary cases

**Do not rely on a Lean or Mathlib default value to make a mathematical claim true outside its intended domain.** This rule applies to definitions, theorem statements, and intermediate proof steps, including cases closed by automation.

- For ordinary subtraction on `ℕ`, establish `b ≤ a` for `a - b`, use an additive identity, or work in `ℤ` for signed differences. For example, state a bound of `n - 1` swaps for a nonempty list as `swaps + 1 ≤ n`. Handle the empty list separately if needed. Truncated subtraction is appropriate when the intended quantity is explicitly the positive part.
- For division, logarithms, square roots, and conversions such as `ENNReal.toReal`, establish the relevant nonzero, positivity, nonnegativity, or finiteness conditions. A value at a pole cannot establish a limit there.
- Establish summability, integrability, or differentiability when interpreting a `tsum`, integral, or derivative as the corresponding analytic result. A zero returned by default supplies no such evidence.
- Use bounded indices or prove membership when accessing an element. An out-of-bounds fallback is appropriate only when the extension itself is specified, as in zero padding.

Use existing types, hypotheses, or local proofs to discharge these obligations, including in algebraic identities and auxiliary definitions. Pass the required evidence through the callers. For an intentional extension, specify its boundary value and justify it independently of the implementation default.

**Review test.** If Lean assigned a different value outside the intended domain, would the argument still establish the claimed result? If a step depends on that value, require a domain proof, a separate boundary argument, or an explicit mathematical extension before merging.

### Domain audit

Require finite multiplicities before indexing a spectral sum by `Fin (Module.finrank …)`. Check finiteness before interpreting `Nat.card` as a count. Establish invertibility when a matrix inverse solves an equation. Express convergence with `Tendsto` on a nontrivial filter. For iterated limits, prove inner convergence eventually along the outer filter. Select a limit only after proving existence. Use an equivalence on the image or an explicit extension with a proved evaluation law for an injective map.

After building the library, run `lake env lean -DmaxErrors=10000 scripts/CheckMathematicalDomains.lean` to reproduce the full CI audit. The audit builds one index of the library's lemmas and checks candidate declarations in parallel. To limit the number of worker threads locally, pass `-j2` to `lean` (or `-j1` for a serial run). The Actions summary groups unresolved declarations by module. The step log gives the individual goals.

- CI rejects direct literal natural underflow, predecessor of zero, zero divisors in division or remainder, inverse of zero, `Real.log 0`, negative literals passed to `Real.sqrt` or `Int.toNat`, `ENNReal.toReal ⊤`, and out-of-range `Fin` numerals in the types, definition bodies and proofs of all imported project declarations. This check runs even when the declaration is outside the diff.
- The same global rule covers direct dependencies on fallback lemmas for natural subtraction and predecessor, division and inversion at zero, inversion at a nonunit determinant, logarithms of nonpositive arguments, square roots, conversion of infinity, empty filters, undefined sums, integrals and derivatives, and unchecked indexing. It includes `Function.invFun` and `Filter.limUnder`. The complete list is in `forbiddenDependency`. Types and definition bodies also reject literal `0 ^ 0`, `Real.log` of a syntactic negation and limits along the bottom filter.
- CI checks that every tracked library module is imported. The audit checks types, bodies and proofs throughout the library, including identities proved by reflexivity. Every unresolved condition fails CI, including those in unchanged declarations. For local triage only, `DOMAIN_BASE=origin/main` reports unchanged symbolic obligations separately. CI ignores `DOMAIN_BASE`. Stage new files before using this optional Git comparison. Natural subtraction `a - b` requires `b ≤ a`, predecessor requires `1 ≤ a`, and natural division requires a nonzero divisor and exact divisibility. Use an additive statement or an explicitly defined extension when the ordinary domain does not apply.
- `Int.toNat` requires nonnegativity, `Nat.card` requires `Finite`, `Module.finrank` requires `Module.Finite`, `ENNReal.toReal` requires a value distinct from infinity, and matrix inversion requires `IsUnit`.
- For `Real.sqrt x` establish `0 ≤ x`, and for `Real.log x` establish `0 < x`. For `tsum` and `tprod` establish `Summable` or `Multipliable` with the actual summation filter. A Bochner integral requires `Integrable` for its measure, an interval integral requires `IntervalIntegrable` for its endpoints and measure, and both require a complete codomain. For `deriv` and `fderiv` establish `DifferentiableAt` for the function at the evaluation point.
- The kernel checks proof terms against the actual operands. The audit tries local hypotheses, instances, arithmetic, positivity and specialization of referenced bound lemmas. Field division and field inversion require a nonzero denominator or operand. For a real energy difference shifted by a complex frequency, a nonzero imaginary part of the shift suffices. A nonzero frequency alone can still coincide with a real pole. In particular, taking halves requires `NeZero (2 : K)` or a proof that implies it. The branches of an `if` receive the corresponding decision or its negation. For sums and products over `Finset.range n`, only the indexed term receives the bound `i < n`. This also applies when rewriting a finite sum by congruence or distributing a factor. Filtered sums and products can use the filtering predicate only in the indexed term. In a rewrite by `congrArg`, check the function at both endpoints and check the equality proof independently. For limit inputs the audit can use eventual nonzero proofs on natural numbers at infinity, real numbers approaching either infinity or zero from above, and punctured neighborhoods of zero in ℝ and ℂ. A width tending to zero from above supplies eventual nonvanishing on its own source filter. In an iterated right limit at zero, this applies to both coordinates. An unresolved condition can also mean that the proof search did not find the required fact within its budget. Make the required fact available at the operation. Comments and docstrings have no effect.
- Reformulate the operation or extend the audit with a checked obligation. The check is conservative and does not unfold arbitrary aliases or establish all analytic hypotheses.
- A failed search reports the declaration, the part being checked and the first missing condition in that part. Rerun after each fix to uncover remaining conditions. A checker error also fails the audit.

## Proof style

General cautions distilled from past sessions; detailed incident records live in `caveats.md`.

- **Proof search follows Pólya, compactly.** Understand the goal and hypotheses; search analogous results and reduce or transform to a tractable subgoal; execute the smallest justified plan; then check, simplify, and generalize. Prefer this pass over brute-force tactics or premature abstractions.
- **Do not use `.re` as a conversion to `ℝ`.** If a complex expression is mathematically real, prove that fact and expose a real-valued API instead. Use `.re` only when the real part itself is intended.
- **Abbreviations made with `have`/`haveI` are opaque.** They are not definitionally equal to the term they abbreviate. When a later step needs to unfold back to the original term, use `let`/`set`, or repeat the term at each use site.
- **Do not reindex a dependent `Sigma` index type through an `Equiv`.** Cast-based equivalences on dependent types risk genuine kernel timeouts even when they type-check. Reindex only the (non-dependent) base type, or split the sum into base and fiber parts instead.
- **Take analytic side conditions as explicit hypotheses.** When a definition needs compactness, summability, non-vanishing, or similar facts that do not follow from the ambient structure, accept them as arguments rather than deriving them — unless the derivation is itself a stated target.
- **Never guess a Mathlib lemma name.** If unsure a lemma exists or what it's called, find it first
  with `exact?`, `apply?`, `#find`, Loogle, or LeanSearch — do not write a plausible-sounding name
  and hope it compiles. Check the found lemma's exact signature with `#check` before using it.
- **Search Mathlib by compiling, not only by text.** When a lemma or instance is hard to locate by name, write a scratch file probing with `#check`/`#synth`/`exact?` and build it; delete the file afterwards.
- **Never leave search scaffolding or `sorry` in the final result.** `#check`/`exact?`/`#find` calls and any placeholder `sorry` are for the search process only; remove them (and delete scratch files) before the change is considered done.
- **Generalize canonically.** Preserve an older specialized declaration only when it expresses a distinct theorem or usable abstraction; otherwise replace it with the general declaration and migrate callers.
- **Name recurring proof idioms.** When the same proof block appears in more than one declaration, extract it as a named lemma in the most upstream file that can state it.

### Simplification policy

- **Treat `@[simp]` as a normal-form declaration, not a convenience annotation.** Add a theorem to the global simp set only when it describes the canonical form of the API and is safe to apply implicitly at essentially every consumer.
- **Use `@[simp]` for canonical computation rules and API boundaries.** Typical cases are constructor equations, projections and application rules, zero/one/identity and involution laws, canonical membership characterizations, vacuum or distinguished-state identities, project-owned wrappers reducing to their intended underlying form, and standard homomorphic rules whose right-hand side is the stable normal form.
- **Do not use `@[simp]` merely because a theorem is useful.** Leave commutativity/associativity and other reorderings, decomposition or representation theorems, long coordinate expansions, analytic or convergence results, rewrites to an equally natural representation, and lemmas introduced only to shorten one proof out of the global simp set. Apply them explicitly with `rw`, `simp [lemma]`, or another targeted tactic.
- **Default against a global simp rule when the normal form is ambiguous.** A candidate should have a clearly preferred right-hand side, remove or normalize at least one layer of project-specific structure, and remain desirable if it fires silently in unrelated downstream proofs. If any of these is unclear, keep the theorem untagged.
- **Use local simplification deliberately.** Use ordinary `simp` when a proof intentionally relies on the public simp API, `simp only [...]` when the proof should pin the exact rewrite set, and `rw` when applying a mathematically substantive transformation. Repeated `simp [largeDefinition]` at consumers is a signal to inspect whether a smaller canonical evaluation lemma or a better abstraction boundary is missing.
- **A specialized theorem may be retained as a deliberate simp boundary.** Even when a generic upstream theorem proves it, a domain-level specialization may remain public and tagged `@[simp]` when it is the canonical normalization rule for that API. This is an API boundary, not a compatibility wrapper, and should not justify parallel noncanonical aliases.
- **Keep the reviewed registry current.** `simp-boundaries.md` records reviewed Green global simp boundaries and declarations intentionally kept explicit-only; unlisted current simp declarations remain Yellow pending review.

## Lean workflow

- Never run Lean against the entire project unless explicitly necessary.
- Compile only the currently edited file.
- Limit command output to the first relevant error.
- **Filter `lake build` output before reading it — do not rely on `tail` alone.** A single `trace:
  .> LEAN_PATH=...` line lists every dependency's absolute path and can dwarf the actual error in
  characters, even though it's one line; `tail -N` does not shrink it. Drop lines matching
  `^(trace:|Some required targets logged failures:|- LeanCondensedMatter\.|error: build failed$)`
  (e.g. `| grep -vE '...'` in bash, `Where-Object` in PowerShell) and keep: file:line:col, the
  failed tactic, the pattern it searched for, and the full goal/local context. Fix the first error
  before reading later ones in the same output.
- Do not repeatedly read unchanged `.lean` files.
- After a failed proof, inspect only the error location and nearby definitions.
- Prefer small proof attempts and verify after each change.
- Do not use verbose flags unless debugging requires them.
- **Do not build after a docstring/comment-only change.** If a diff touches only `/-!  -/`/`/-- -/`
  comments (no code, no `omit`/`variable`/import changes), skip `lake build` entirely — check with
  a quick read for syntax sanity instead. This also applies to `docs/`-only and root-documentation-only changes.

## Dependencies

- **Mathlib only.** No other external Lean libraries; the toolchain and Mathlib revision are pinned (`lean-toolchain`, `lake-manifest.json`) and upgraded deliberately, not as a side effect of other work.
- **Survey Mathlib before building new theory.** Record the current survey outcome and the resulting design constraint in the relevant architecture note or active roadmap so it can be re-checked after upgrades; do not preserve a chronological search log.
- **Prefer Mathlib's general machinery over bespoke constructions** when both can close a goal, even if the bespoke route is locally shorter.

## Branch and PR workflow

- **One branch per unit of work**, cut from up-to-date `main`, named `type/short-slug` matching the commit type.
- **A PR is created for every unit of work.**
- **Review after implementation and iterate to a clean review.** Once implementation is complete, review the full change, fix every actionable finding, and repeat the review-and-fix cycle until a review pass finds no remaining actionable issues.
- **Merging requires an explicit instruction from the user** and passing required CI; merges are squash merges with branch deletion, followed by syncing local `main`.

## Commit conventions

- **Format:** [Conventional Commits](https://www.conventionalcommits.org/) — `type(scope): summary`, imperative mood, summary line kept short. Add a body when the "why" needs explanation.
- **Language:** English, regardless of the language used in chat/discussion.
- **Common types:** `feat` (new definition/theorem/proof), `fix` (correction to a definition or proof), `docs` (docs/ or root-level docs only), `refactor`, `chore` (tooling, deps, CI).
- **Scope:** name the affected area, e.g. `roadmap`, `conventions`, or a Lean module/namespace once source files exist.
