import { test } from "node:test";
import assert from "node:assert/strict";
import { buildGraphScene, loadGraphNeighborhood } from "../graph-layout.js";

function catalog(edges) {
  const entries = new Map();
  for (const name of new Set(edges.flat())) entries.set(name, { dependencies: [], dependents: [] });
  for (const [source, target] of edges) {
    entries.get(source).dependencies.push(target);
    entries.get(target).dependents.push(source);
  }
  return entries;
}

test("scene handles cycles, missing references, filtering and direction without changing input", () => {
  const entries = catalog([["root", "a"], ["a", "b"], ["b", "root"], ["consumer", "root"], ["root", "hidden"]]);
  entries.get("a").dependencies.push("missing");
  const before = structuredClone(entries);
  const scene = buildGraphScene(entries, { root: "root", accepts: (name) => name !== "hidden" });
  assert.deepEqual(entries, before);
  assert.equal(scene.levels.get("root"), 0);
  assert.equal(scene.levels.get("a"), -1);
  assert.equal(scene.levels.get("consumer"), 1);
  assert.equal(scene.levels.has("hidden"), false);
  assert.equal(scene.levels.has("missing"), false);
  assert.equal(scene.positions.size, scene.levels.size);
  for (const [name, point] of scene.positions) {
    assert.ok(Number.isFinite(point.x) && Number.isFinite(point.y));
    if (scene.levels.get(name) < 0) assert.ok(point.x < scene.cx);
    if (scene.levels.get(name) > 0) assert.ok(point.x > scene.cx);
  }
  const onlyDependencies = buildGraphScene(entries, { root: "root", direction: "dependencies", depth: 1 });
  assert.equal(onlyDependencies.levels.has("consumer"), false);
  assert.equal(onlyDependencies.levels.has("b"), false);
});

test("scene is deterministic and caps dense neighborhoods", () => {
  const entries = catalog(Array.from({ length: 100 }, (_, i) => ["root", `node${i}`]));
  const scene = buildGraphScene(entries, { root: "root" });
  assert.equal(scene.levels.size, 80);
  assert.equal(scene.truncated, true);
  assert.deepEqual(buildGraphScene(new Map([...entries].reverse()), { root: "root" }), scene);
  assert.equal(new Set([...scene.positions.values()].map((p) => `${p.x}:${p.y}`)).size, 80);
});

test("lazy traversal preserves full scene, including cap, cycles and filters", async () => {
  const entries = catalog([["root", "a"], ["a", "b"], ["b", "root"],
    ["consumer", "root"], ["root", "hidden"], ["consumer", "b"],
    ...Array.from({ length: 12 }, (_, i) => ["a", "leaf" + i])]);
  entries.get("a").dependencies.push("missing");
  for (const direction of ["both", "dependencies", "consumers"]) {
    for (const depth of [1, 2, 4]) {
      for (const maxNodes of [3, 80]) {
        const options = { root: "root", direction, depth, maxNodes, accepts: (name) => name !== "hidden" };
        const calls = [];
        const { rows, neighborhood } = await loadGraphNeighborhood(entries, async (name) => {
          calls.push(name);
          return entries.get(name);
        }, options);
        assert.deepEqual(buildGraphScene(rows, { ...options, neighborhood }), buildGraphScene(entries, options));
        assert.equal(new Set(calls).size, calls.length);
        assert.deepEqual(new Set(calls), new Set(neighborhood.levels.keys()));
      }
    }
  }
});

test("lazy graph does not request filtered or capped neighbors", async () => {
  const entries = catalog([["root", "a"], ["root", "b"], ["root", "c"], ["a", "d"]]);
  const calls = [];
  const options = { root: "root", direction: "dependencies", depth: 1,
    maxNodes: 2, accepts: (name) => name !== "a" };
  const { rows, neighborhood } = await loadGraphNeighborhood(entries, async (name) => {
    calls.push(name);
    return entries.get(name);
  }, options);
  assert.deepEqual(calls, ["root", "b"]);
  assert.equal(neighborhood.truncated, true);
  assert.equal(rows.size, 2);
});

test("wide imports spread horizontally and can expand past the initial cap", () => {
  const rows = catalog(Array.from({ length: 90 }, (_, i) => ["root", "child" + i]));
  const base = buildGraphScene(rows, { root: "root" });
  const wide = buildGraphScene(rows, { root: "root", aspect: 3 });
  assert.equal(wide.truncated, true);
  assert.ok(wide.width > base.width);
  assert.equal(wide.height, base.height);
  assert.deepEqual(wide.levels, base.levels);
  const expanded = buildGraphScene(rows, { root: "root", aspect: 3, maxNodes: 160 });
  assert.equal(expanded.levels.size, 91);
  assert.equal(expanded.truncated, false);
});
