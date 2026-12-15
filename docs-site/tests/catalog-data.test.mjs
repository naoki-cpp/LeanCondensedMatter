import { test } from "node:test";
import assert from "node:assert/strict";
import { createCatalogData } from "../catalog-data.js";
import { searchCatalog } from "../catalog-search.js";
import { declarationAllowed } from "../declaration-model.js";

const base = "https://example.invalid/";
const path = "declaration-details/" + "a".repeat(64) + ".json";
const a = { name: "A", module: "M" };
const b = { name: "B", module: "M" };
const c = { name: "C", module: "N" };
const structure = { version: 1, binders: [] };
const index = { version: 1, modules: { M: path }, declarations: [a, b, c] };
const response = (value, status = 200) => ({
  status, ok: status === 200, json: async () => value,
});

test("loads only the index initially and shares one module request", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return response(url.endsWith("declaration-index-v3.json") ? index : { A: structure });
  }, base);
  assert.deepEqual(await data.load(), [a, b, c]);
  assert.deepEqual(calls, [base + "declaration-index-v3.json"]);
  assert.equal(data.hasDeferredStatement(c), false);
  assert.equal(await data.statement(c), null);
  assert.deepEqual(await Promise.all([data.statement(a), data.statement(b)]), [structure, null]);
  assert.deepEqual(await data.statement(a), structure);
  assert.deepEqual(calls, [base + "declaration-index-v3.json", base + path]);
});

test("failed shard requests are not permanently cached", async () => {
  let attempts = 0;
  const data = createCatalogData(async (url) => {
    if (url.endsWith("declaration-index-v3.json")) return response(index);
    return ++attempts === 1 ? response(null, 404) : response({ A: structure });
  }, base);
  await data.load();
  await assert.rejects(data.statement(a), /404/);
  assert.deepEqual(await data.statement(a), structure);
  assert.equal(attempts, 2);
});

test("uses legacy declarations only if the split index has not been published", async () => {
  const calls = [];
  const legacy = [{ ...a, structuredStatement: structure }];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return url.includes("declaration-index") ? response(null, 404) : response(legacy);
  }, base);
  assert.deepEqual(await data.load(), legacy);
  assert.equal(data.hasDeferredStatement(legacy[0]), false);
  assert.deepEqual(await data.statement(legacy[0]), structure);
  assert.deepEqual(calls, [base + "declaration-index-v3.json", base + "declaration-index-v2.json", base + "declaration-index.json", base + "declarations.json"]);
});

test("rejects unsupported index schemas and invalid shard paths", async () => {
  const invalid = createCatalogData(async () => response({ ...index, version: 99 }), base);
  await assert.rejects(invalid.load(), /unsupported/);
  const unsafe = createCatalogData(async () => response({ ...index, modules: { M: "../x" } }), base);
  await unsafe.load();
  await assert.rejects(unsafe.statement(a), /invalid declaration detail path/);
});

test("decodes compact references, reconstructs reverse edges and preserves audit status", async () => {
  const compact = {
    version: 2, modules: { M: path }, moduleNames: ["M", "N"],
    declarations: [
      { name: "A", module: 0, kind: "theorem", axioms: [], statement: "Nat",
        typeDependencies: [1], valueDependencies: [1, 2], directWrapperOf: 1,
        compiledConsumers: [2, "External.consumer"], docString: "docs" },
      { name: "B", module: 0, typeDependencies: [0] },
      { name: "C", module: 1, sourceFile: "custom.lean" },
    ],
  };
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return response(url.endsWith("declaration-index-v3.json") ? compact : { A: structure });
  }, base);
  const [first, second, third] = await data.load();
  assert.deepEqual(first, {
    name: "A", module: "M", kind: "theorem", axioms: [], statement: "Nat",
    typeDependencies: ["B"], valueDependencies: ["B", "C"], directWrapperOf: "B",
    compiledConsumers: ["C", "External.consumer"], docString: "docs",
    sourceFile: "M.lean", dependencies: ["B", "C"], dependents: ["B"],
  });
  assert.deepEqual(second.dependents, ["A"]);
  assert.deepEqual(third.dependents, ["A"]);
  assert.equal(third.sourceFile, "custom.lean");
  assert.equal(third.axioms, undefined);
  assert.deepEqual(calls, [base + "declaration-index-v3.json"]);
  assert.deepEqual(await data.statement(first), structure);
});

test("falls back to v1 during independent data and site publication", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return url.endsWith("declaration-index.json") ? response(index) : response(null, 404);
  }, base);
  assert.deepEqual(await data.load(), [a, b, c]);
  assert.deepEqual(calls, [base + "declaration-index-v3.json", base + "declaration-index-v2.json", base + "declaration-index.json"]);
});

test("rejects out-of-range compact references", async () => {
  const data = createCatalogData(async () => response({
    version: 2, modules: {}, moduleNames: ["M"],
    declarations: [{ name: "A", module: 0, typeDependencies: [1] }],
  }), base);
  await assert.rejects(data.load(), /invalid declaration reference/);
});

const textPath = "declaration-statements/" + "b".repeat(64) + ".json";
const split = {
  version: 3, modules: { M: path }, statementModules: { M: textPath },
  moduleNames: ["M"], declarations: [{ name: "A", module: 0 }, { name: "B", module: 0 }],
};

test("v3 defers both original and structured statements, sharing module requests", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    if (url.endsWith("declaration-index-v3.json")) return response(split);
    if (url.endsWith(textPath)) return response({ A: "∀ x, x = x", B: "Nat" });
    return response({ A: structure });
  }, base);
  const [first, second] = await data.load();
  assert.equal(first.statement, undefined);
  assert.deepEqual(calls, [base + "declaration-index-v3.json"]);
  const presentations = await Promise.all([data.presentation(first), data.presentation(second)]);
  assert.deepEqual(presentations, [
    { statement: "∀ x, x = x", structuredStatement: structure, structuredUnavailable: false },
    { statement: "Nat", structuredStatement: null, structuredUnavailable: false },
  ]);
  assert.deepEqual(calls, [base + "declaration-index-v3.json", base + textPath, base + path]);
});

test("v3 preserves the original Lean type when a structured shard fails", async () => {
  const data = createCatalogData(async (url) => {
    if (url.endsWith("declaration-index-v3.json")) return response(split);
    if (url.endsWith(textPath)) return response({ A: "Nat" });
    return response(null, 404);
  }, base);
  const [entry] = await data.load();
  assert.deepEqual(await data.presentation(entry), {
    statement: "Nat", structuredStatement: null, structuredUnavailable: true,
  });
});

test("v3 original statement failures can be retried", async () => {
  let attempts = 0;
  const data = createCatalogData(async (url) => {
    if (url.endsWith("declaration-index-v3.json")) return response({ ...split, modules: {} });
    return ++attempts === 1 ? response(null, 404) : response({ A: "Nat" });
  }, base);
  const [entry] = await data.load();
  assert.equal(data.hasDeferredStatement(entry), true);
  await assert.rejects(data.presentation(entry), /404/);
  assert.deepEqual(await data.presentation(entry), {
    statement: "Nat", structuredStatement: null, structuredUnavailable: false,
  });
});

test("prefers a published v2 index to the legacy v1 during rollout", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return url.endsWith("declaration-index-v3.json") ? response(null, 404) :
      response({ version: 2, modules: {}, moduleNames: ["M"],
        declarations: [{ name: "A", module: 0, statement: "Nat" }] });
  }, base);
  const [entry] = await data.load();
  assert.equal(entry.statement, "Nat");
  assert.deepEqual(calls, [base + "declaration-index-v3.json", base + "declaration-index-v2.json"]);
});

test("root overview requests no declaration index", async () => {
  const calls = [];
  const groups = [{ module: "LeanCondensedMatter.Math", counts: [
    { kind: "theorem", generated: false, total: 10, proved: 9, missingAxiomData: 1 },
  ] }];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return response({ version: 1, groups });
  }, base);
  assert.deepEqual(await data.overview(), groups);
  assert.deepEqual(calls, [base + "module-summary.json"]);
});

test("missing overview falls back without implicitly fetching declarations", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return response(null, 404);
  }, base);
  assert.equal(await data.overview(), null);
  assert.deepEqual(calls, [base + "module-summary.json"]);
});

test("invalid module summary does not masquerade as an empty catalog", async () => {
  const data = createCatalogData(async () => response({
    version: 1, groups: [null],
  }), base);
  await assert.rejects(data.overview(), /invalid module summary/);
});

test("search loads only its own index and shares concurrent requests", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return response({ version: 1, moduleNames: ["M", "N"], entries: [
      ["A", 0, "theorem", true, "response"],
      ["B", 1, "def", false],
    ] });
  }, base);
  const [first, second] = await Promise.all([data.search(), data.search()]);
  assert.equal(first, second);
  assert.deepEqual(first, [
    { name: "A", module: "M", kind: "theorem", generated: true, docString: "response" },
    { name: "B", module: "N", kind: "def", generated: false },
  ]);
  assert.deepEqual(calls, [base + "declaration-search.json"]);
});

test("search 404 signals rollout fallback without loading graph data", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return response(null, 404);
  }, base);
  assert.equal(await data.search(), null);
  assert.deepEqual(calls, [base + "declaration-search.json"]);
});

test("invalid search rows reject and allow retry", async () => {
  let calls = 0;
  const data = createCatalogData(async () => response({
    version: 1, moduleNames: ["M"], entries: [
      ["A", ++calls === 1 ? 9 : 0, "theorem", false],
    ],
  }), base);
  await assert.rejects(data.search(), /invalid declaration search row/);
  assert.equal((await data.search())[0].module, "M");
  assert.equal(calls, 2);
});

test("search projection preserves declaration rankings and visibility", async () => {
  const full = [
    { name: "Math.response", module: "M", kind: "theorem", generated: false, dependencies: ["X"] },
    { name: "X", module: "N", kind: "def", generated: false, docString: "nonlocal response" },
    { name: "_private.response", module: "M", kind: "theorem", generated: true },
  ];
  const data = createCatalogData(async () => response({
    version: 1, moduleNames: ["M", "N"], entries: full.map((entry) => [
      entry.name, entry.module === "M" ? 0 : 1, entry.kind, entry.generated,
      ...(entry.docString ? [entry.docString] : []),
    ]),
  }), base);
  const search = await data.search();
  for (const kind of ["*", "definition", "theorem"]) {
    for (const generated of [false, true]) {
      for (const query of ["response", "nonlocal", "M response", "_private.response"]) {
        const matches = (entries) => searchCatalog(
          entries.filter((entry) => declarationAllowed(entry, kind, generated)),
          query, 10).map((entry) => entry.name);
        assert.deepEqual(matches(search), matches(full));
      }
    }
  }
});

test("region loads one shard with cross-region names and snapshot-local statements", async () => {
  const regionPath = "declaration-regions/" + "c".repeat(64) + ".json";
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    if (url.endsWith(regionPath)) return response({
      version: 1, region: "M", names: ["A", "Outside"], moduleNames: ["M"],
      modules: { M: path }, statementModules: { M: textPath },
      declarations: [{ name: 0, module: 0, typeDependencies: [1], dependents: [1] }],
    });
    if (url.endsWith(textPath)) return response({ A: "Nat" });
    return response({ A: structure });
  }, base);
  const [entry] = await data.region({ module: "M", path: regionPath });
  assert.equal(entry.name, "A");
  assert.deepEqual(entry.dependencies, ["Outside"]);
  assert.deepEqual(entry.dependents, ["Outside"]);
  assert.deepEqual(calls, [base + regionPath]);
  assert.deepEqual(await data.presentation(entry), {
    statement: "Nat", structuredStatement: structure, structuredUnavailable: false,
  });
  assert.deepEqual(calls, [base + regionPath, base + textPath, base + path]);
});

test("graph directory is pinned by the overview and contains no graph edges", async () => {
  const directoryPath = "declaration-directories/" + "d".repeat(64) + ".json";
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return url.endsWith("module-summary.json")
      ? response({ version: 1, directoryPath, groups: [{ module: "M", counts: [] }] })
      : response({ version: 1, moduleNames: ["M"], entries: [["A", 0, "theorem", false]] });
  }, base);
  const [group] = await data.overview();
  assert.equal(group.directoryPath, directoryPath);
  assert.deepEqual(await data.directory(group.directoryPath),
    [{ name: "A", module: "M", kind: "theorem", generated: false }]);
  assert.deepEqual(calls, [base + "module-summary.json", base + directoryPath]);
});
