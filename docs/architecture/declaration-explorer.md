# Declaration and import explorer

The Declaration map is a Canvas view that groups declarations by module. Declaration dependency graphs and module import graphs share SVG rendering.

`docs-site/graph-presentation.js` owns mode-specific node colors, edge styles, and legend entries. Its `createGraphPresentation(mode)` interface returns `node`, `edge`, and `legend`. Legend entries use the same rules as graph marks; HTML and CSS do not maintain separate category lists or palettes. Legend samples increase line opacity for readability at their small size.

`docs-site/graph-layout.js` owns neighborhood traversal, tree-parent selection, density spacing, and radial placement. Its `buildGraphScene(catalog, options)` interface takes the catalog, root, direction, depth, filter predicate, and optional node cap. It returns scene geometry and truncation information without accessing browser state or mutating the catalog. Missing references are ignored, filters prune traversal, and the root remains visible.

`docs-site/declaration-hierarchy.js` indexes module paths, direct and descendant declarations, and counts. The overview uses the full hierarchy for module navigation and a filtered hierarchy for map points and directional dependency counts between sibling regions.

`docs-site/declaration-visibility.js` supplies the filtered declaration set to search, map hierarchy construction, and graph traversal. The dependency graph keeps its selected root even when traversal excludes that declaration.

In the map summary, “proved theorems” means visible theorem records whose catalog axiom list exists and contains no `sorryAx`. The summary reports records without axiom data separately.

`docs-site/map-navigation.js` owns the map camera, active scope, selected declaration, and transitions to parent regions. `docs-site/research-map.js` draws the canvas, handles input, and supplies animation timestamps.

`docs-site/map-scene.js` lays out regions and points and resolves visible labels and pointer targets against the same camera projection.

`docs-site/explorer-composition.js` moves the shared tablist and controls between the overview, declaration graph, and imports graph. It applies asynchronously prepared overview content only while its request is current.
It mounts and disposes the map as views change so resize observation and camera work are scoped to the active map.

`docs-site/explorer-location.js` translates between explorer views and URL/history entries, including the declaration graph's return destination.
Map region changes update the current history entry, which also stores the selected declaration.

`docs-site/map-zoom.js` owns shared zoom input, timing, and animation frame scheduling. Canvas and SVG retain their own coordinate transforms.

`docs-site/declaration-details.js` supplies statement and definition body display, source links, and relation counts to both declaration views. Each view resolves the relations it can open.

`docs-site/statement-types.js` classifies structured binders and compound expressions using type evidence and supplies setting summaries. `docs-site/statement-notation.js` owns mathematical symbols and notation rules, including the shared Dirac rendering. `docs-site/statement-model.js` traverses the expression tree, manages binder scopes and assembles the statement model. `docs-site/statement-view.js` renders that model into DOM elements; `docs-site/lean-math.js` supplies the Lean-text fallback and MathJax integration.

## Canonical mathematical notation

The elaborated Lean declaration is the source of truth. Custom mathematical notation belongs to the canonical Lean form of an operation, not to every definitionally or propositionally equivalent expression. When several expressions represent the same operation in the same mathematical setting, select and use the canonical API in Lean first. Do not add parallel Explorer rules to conceal a redundant definition, wrapper, or alternate algebraic form.

For linear and continuous-linear maps, the canonical forms are:

| Mathematical setting | Lean form | Custom mathematical notation |
| --- | --- | --- |
| Product of endomorphisms | `A * B` | Ordered operator product |
| Composition of general maps, including covectors with operators | `A.comp B` | Composition or typed application notation |
| Adjoint in a star algebra of endomorphisms | `star A` | Operator dagger when supported by type evidence |
| Adjoint between different inner product spaces | `adjoint A` | Adjoint of the map |
| Multiplicative identity in an endomorphism algebra | `1` | Operator identity when supported by type evidence |
| General identity morphism | `LinearMap.id`, `ContinuousLinearMap.id` | Identity map in its morphism context |

The distinction depends on elaborated types and available algebraic structure, not merely constant names, variable labels, or visual similarity. Generic star operations, scalar complex conjugation, and adjoints between different spaces have distinct typed interpretations. Do not infer operator identity from an untyped numeral or replace a meaningful heterogeneous composition with multiplication.

When introducing or changing mathematical notation:

1. Identify the canonical Lean expression and verify its mathematical setting.
2. Migrate competing Lean definitions and statements when they are genuinely redundant; retain operations with distinct semantic roles. Proof-local conversions at Mathlib interfaces remain legitimate.
3. Extend the structured catalog and type-driven rendering only as needed for the canonical expression. Test both the intended rendering and the rejection of unsupported or noncanonical alternatives.
4. Remove custom rendering branches for superseded forms rather than maintaining display aliases. Use the ordinary Lean presentation when a canonical form or sufficient type evidence is absent.

This is the policy for custom notation, not a claim that every existing renderer rule or library declaration already conforms. Existing noncanonical special cases are candidates for removal after the Lean migration. The original Lean statement must remain accessible, and CI audits of compiled declarations should enforce the Lean-side invariant once existing candidates have been reviewed.

## Catalog delivery

The complete generated declaration and theorem audit catalogs remain independent of the browser projection. `scripts/generate_declaration_catalog.py` exports a compact versioned Explorer index containing only presentation, search, and graph metadata. Module names are interned; project references use declaration row IDs. The browser reconstructs the dependency union and reverse edges from the type and value references, while external audit consumer names remain strings. Both structured presentations and original Lean statements are fetched on demand from separate content-addressed module shards. They are requested concurrently; if the structured presentation fails, the original Lean statement remains available. The index retains documentation for search.

The publisher writes only the v3 full-map index and the regional data; the old v1 and v2 files are removed in the same graph-data commit. The data and Pages workflows publish independently. The reader temporarily falls back to the currently published v1 index if v3 is absent; remove this last migration path after the new graph-data publication is confirmed.

The root overview loads a separate `module-summary.json` containing aggregate counts by top-level module, declaration kind, and generated status. It does not fetch the global declaration index or build declaration point geometry. Opening a region or a dependency graph uses the regional indexes when available. Declaration search and roadmap declaration-reference resolution use a separate compact `declaration-search.json` with interned module names, declaration names, kinds, generated flags, and documentation. Search preserves its existing ranking and filters without loading graph edges; if the search index has not been published, the reader falls back to the global declaration index. The import graph uses its independent module data. The full-map view remains available through the shared declaration index.

The module summary also links content-addressed top-level region indexes. Opening a region loads only that region's declaration metadata and local map geometry, retaining cross-region references and snapshot-local statement paths. Returning to the root returns to the aggregate overview. A content-addressed graph directory contains only declaration names, owner modules, kinds and generated flags. The summary binds it to the same region snapshot. Dependency graph navigation uses the directory to filter and locate neighbors, loading region shards only for accepted nodes in the bounded traversal. Synchronous full-catalog and asynchronous regional graph layouts share the same traversal, including directional order and node cap. Explicit whole-map requests and older snapshots still use the full compact index; region-local maps do not claim to display cross-region connections.

## Browser integration

`docs-site/graph.js` owns browser state, data loading, navigation, DOM rendering, selection, and viewport interaction. It supplies the filter predicate and renders the results from the layout and presentation modules.

Tests exercise the same presentation and layout interfaces as the browser. Presentation tests check that declaration and import legends match drawing rules. Layout tests cover cyclic references, missing neighbors, filtering, direction, determinism, and truncation.
