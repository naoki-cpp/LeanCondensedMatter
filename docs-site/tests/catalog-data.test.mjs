import { test } from "node:test";
import assert from "node:assert/strict";
import { createCatalogData } from "../catalog-data.js";
import { searchCatalog } from "../catalog-search.js";
import { declarationAllowed } from "../declaration-model.js";

const base = "https://example.invalid/";
const path = "declaration-details/" + "a".repeat(64) + ".json";
const structure = { version: 1, binders: [] };
const response = (value, status = 200) => ({
  status, ok: status === 200, json: async () => value,
});

const textPath = "declaration-statements/" + "b".repeat(64) + ".json";
const regionPath = "declaration-regions/" + "c".repeat(64) + ".json";
const group = { module: "M", path: regionPath };
const split = {
  version: 1, region: "M", names: ["A", "B"], modules: { M: path },
  statementModules: { M: textPath }, moduleNames: ["M"],
  declarations: [{ name: 0, module: 0 }, { name: 1, module: 0 }],
};

test("rejects unsupported region schemas and invalid shard paths", async () => {
  const invalid = createCatalogData(async () => response({ ...split, version: 99 }), base);
  await assert.rejects(invalid.region(group), /invalid declaration region/);
  const unsafe = createCatalogData(async () => response({ ...split, modules: { M: "../x" } }), base);
  const [entry] = await unsafe.region(group);
  await assert.rejects(unsafe.statement(entry), /invalid declaration detail path/);
});

test("all catalog readers require a string shard path in the matching folder", async () => {
  const directoryPath = "declaration-directories/" + "d".repeat(64) + ".json";
  for (const invalid of [[textPath], regionPath]) {
    const data = createCatalogData(async () => response({ ...split, statementModules: { M: invalid } }), base);
    await assert.rejects(data.region(group), /invalid declaration region owner/);
  }
  const data = createCatalogData(async () => response({
    version: 1, directoryPath, groups: [{ module: "M", path: textPath, counts: [] }],
  }), base);
  await assert.rejects(data.overview(), /invalid declaration region paths/);
  await assert.rejects(data.directory(regionPath), /invalid declaration detail path/);
});

test("decodes regional references and preserves audit status", async () => {
  const compact = {
    ...split, names: ["A", "B", "C", "External.consumer"],
    declarations: [
      { name: 0, module: 0, kind: "theorem", axioms: [],
        typeDependencies: [1], valueDependencies: [1, 2], directWrapperOf: 1,
        compiledConsumers: [2, 3], docString: "docs", dependents: [1] },
      { name: 1, module: 0, typeDependencies: [0], dependents: [0] },
    ],
  };
  const data = createCatalogData(async () => response(compact), base);
  const [first, second] = await data.region(group);
  assert.equal(first.name, "A");
  assert.equal(first.sourceFile, "M.lean");
  assert.deepEqual(first.dependencies, ["B", "C"]);
  assert.deepEqual(first.typeDependencies, ["B"]);
  assert.deepEqual(first.valueDependencies, ["B", "C"]);
  assert.deepEqual(first.compiledConsumers, ["C", "External.consumer"]);
  assert.equal(first.directWrapperOf, "B");
  assert.deepEqual(first.axioms, []);
  assert.deepEqual(first.dependents, ["B"]);
  assert.deepEqual(second.dependents, ["A"]);
});

test("rejects out-of-range region references", async () => {
  const data = createCatalogData(async () => response({
    ...split, declarations: [{ name: 0, module: 0, typeDependencies: [9] }],
  }), base);
  await assert.rejects(data.region(group), /invalid region reference/);
});

test("region defers both original and structured statements, sharing module requests", async () => {
  const calls = [];
  const data = createCatalogData(async (url, { cache }) => {
    calls.push([url, cache]);
    if (url.endsWith(regionPath)) return response(split);
    if (url.endsWith(textPath)) return response({ A: "∀ x, x = x", B: "Nat" });
    return response({ A: structure });
  }, base);
  const [first, second] = await data.region(group);
  assert.equal(first.statement, undefined);
  assert.deepEqual(calls, [[base + regionPath, "force-cache"]]);
  const presentations = await Promise.all([data.presentation(first), data.presentation(second)]);
  assert.deepEqual(presentations, [
    { statement: "∀ x, x = x", structuredStatement: structure, structuredUnavailable: false },
    { statement: "Nat", structuredStatement: null, structuredUnavailable: false },
  ]);
  assert.deepEqual(calls, [
    [base + regionPath, "force-cache"], [base + textPath, "force-cache"], [base + path, "force-cache"],
  ]);
});

test("compiled provenance only loads with the existing optional detail shard", async () => {
  const calls = [];
  const provenance = { kernelAxioms: { projectAxioms: ["Project.ax"] }, hypotheses: [] };
  const data = createCatalogData(async (url) => {
    calls.push(url);
    if (url.endsWith(regionPath)) return response(split);
    if (url.endsWith(textPath)) return response({ A: "True", B: "Nat" });
    return response({ A: { ...structure, provenance }, B: { provenance } });
  }, base);
  const [first, second] = await data.region(group);
  assert.equal(first.provenance, undefined);
  assert.deepEqual(calls, [base + regionPath]);
  const [a, b] = await Promise.all([data.presentation(first), data.presentation(second)]);
  assert.deepEqual(a.provenance, provenance);
  assert.deepEqual(a.structuredStatement.binders, []);
  assert.deepEqual(b, { statement: "Nat", structuredStatement: null, provenance, structuredUnavailable: false });
  assert.deepEqual(calls, [base + regionPath, base + textPath, base + path]);
});

test("retention rationale and compiled chains travel with existing lazy details", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    if (url.endsWith(regionPath)) return response(split);
    if (url.endsWith(textPath)) return response({ A: "True" });
    return response({ A: { retainedRationale: "Independent API.", singleConsumerChain: ["A", "B", "C"] } });
  }, base);
  const [entry] = await data.region(group);
  assert.deepEqual(calls, [base + regionPath]);
  assert.deepEqual(await data.presentation(entry), {
    statement: "True", structuredStatement: null, structuredUnavailable: false,
    retainedRationale: "Independent API.", singleConsumerChain: ["A", "B", "C"],
  });
  assert.deepEqual(calls, [base + regionPath, base + textPath, base + path]);
});

test("region preserves the original Lean type when a structured shard fails", async () => {
  const data = createCatalogData(async (url) => {
    if (url.endsWith(regionPath)) return response(split);
    if (url.endsWith(textPath)) return response({ A: "Nat" });
    return response(null, 404);
  }, base);
  const [entry] = await data.region(group);
  assert.deepEqual(await data.presentation(entry), {
    statement: "Nat", structuredStatement: null, structuredUnavailable: true,
  });
});

test("region original statement failures can be retried", async () => {
  let attempts = 0;
  const data = createCatalogData(async (url) => {
    if (url.endsWith(regionPath)) return response({ ...split, modules: {} });
    return ++attempts === 1 ? response(null, 404) : response({ A: "Nat" });
  }, base);
  const [entry] = await data.region(group);
  assert.equal(data.hasDeferredStatement(entry), true);
  await assert.rejects(data.presentation(entry), /404/);
  assert.deepEqual(await data.presentation(entry), {
    statement: "Nat", structuredStatement: null, structuredUnavailable: false,
  });
});

test("root overview requests no declaration index", async () => {
  const calls = [];
  const directoryPath = "declaration-directories/" + "d".repeat(64) + ".json";
  const groups = [{ module: "LeanCondensedMatter.Math", path: "declaration-regions/" + "c".repeat(64) + ".json", counts: [
    { kind: "theorem", generated: false, total: 10, proved: 9, missingAxiomData: 1 },
  ] }];
  const data = createCatalogData(async (url, { cache }) => {
    calls.push([url, cache]);
    return response({ version: 1, directoryPath, groups });
  }, base);
  assert.deepEqual(await data.overview(), groups.map((group) => ({ ...group, directoryPath, sourceCommit: undefined })));
  assert.deepEqual(calls, [[base + "module-summary.json", "no-cache"]]);
});

test("missing overview rejects without implicitly fetching declarations", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return response(null, 404);
  }, base);
  await assert.rejects(data.overview(), /failed to load module summary: 404/);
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
  const data = createCatalogData(async (url, { cache }) => {
    calls.push([url, cache]);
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
  assert.deepEqual(calls, [[base + "declaration-search.json", "no-cache"]]);
});

test("search 404 rejects without loading graph data", async () => {
  const calls = [];
  const data = createCatalogData(async (url) => {
    calls.push(url);
    return response(null, 404);
  }, base);
  await assert.rejects(data.search(), /failed to load declaration search: 404/);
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
  const sourceCommit = "a".repeat(40);
  const data = createCatalogData(async (url) => {
    calls.push(url);
    if (url.endsWith(regionPath)) return response(split);
    return url.endsWith("module-summary.json")
      ? response({ version: 1, sourceCommit, directoryPath, groups: [{ module: "M", path: regionPath, counts: [] }] })
      : response({ version: 1, moduleNames: ["M"], entries: [["A", 0, "theorem", false]] });
  }, base);
  const [group] = await data.overview();
  assert.equal(group.directoryPath, directoryPath);
  assert.deepEqual(await data.directory(group.directoryPath),
    [{ name: "A", module: "M", kind: "theorem", generated: false }]);
  assert.deepEqual(calls, [base + "module-summary.json", base + directoryPath]);
  assert.equal((await data.region(group))[0].sourceCommit, sourceCommit);
});

test("structured shard failures are not permanently cached", async () => {
  let attempts = 0;
  const data = createCatalogData(async (url) => {
    if (url.endsWith(regionPath)) return response(split);
    return ++attempts === 1 ? response(null, 404) : response({ A: structure });
  }, base);
  const [entry] = await data.region(group);
  await assert.rejects(data.statement(entry), /404/);
  assert.deepEqual(await data.statement(entry), structure);
  assert.equal(attempts, 2);
});

test("summary requires region and directory paths instead of falling back", async () => {
  const group = { module: "M", counts: [] };
  const directoryPath = "declaration-directories/" + "d".repeat(64) + ".json";
  const missingDirectory = createCatalogData(async () => response({
    version: 1, groups: [group],
  }), base);
  await assert.rejects(missingDirectory.overview(), /invalid declaration directory path/);
  const missingRegion = createCatalogData(async () => response({
    version: 1, directoryPath, groups: [group],
  }), base);
  await assert.rejects(missingRegion.overview(), /invalid declaration region paths/);
  const movingRef = createCatalogData(async () => response({
    version: 1, directoryPath, groups: [{ ...group, path: regionPath }], sourceCommit: "main",
  }), base);
  await assert.rejects(movingRef.overview(), /invalid catalog source commit/);
});
