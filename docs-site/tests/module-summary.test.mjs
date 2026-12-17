import { createMapScene } from "../map-scene.js";
import { createMapNavigation } from "../map-navigation.js";
import { test } from "node:test";
import assert from "node:assert/strict";
import { summaryHierarchy, summaryCounts } from "../module-summary.js";
import { declarationCounts, declarationAllowed } from "../declaration-model.js";

test("summary buckets obey the same filtering and proof-count semantics as declarations", () => {
  const rows = [
    { kind: "theorem", generated: false, axioms: [] },
    { kind: "theorem", generated: false, axioms: ["sorryAx"] },
    { kind: "theorem", generated: true },
    { kind: "def", generated: false },
    { kind: "opaque", generated: true },
    { kind: "axiom", generated: false },
  ];
  const buckets = rows.map((row) => {
    const { total, proved, missingAxiomData } = declarationCounts([row], { includeGenerated: true });
    return { kind: row.kind, generated: row.generated, total, proved, missingAxiomData };
  });
  for (const kind of ["*", "theorem", "definition", "axiom", "constructor"]) {
    for (const generated of [false, true]) {
      const { generated: ignored, ...expected } = declarationCounts(
        rows.filter((row) => declarationAllowed(row, kind, generated)), { includeGenerated: true });
      assert.deepEqual(summaryCounts(buckets, kind, generated), expected);
    }
  }
});

test("whole-map geometry contains one proportional circle per matching module, not per declaration", () => {
  const bucket = (kind, generated, total) => ({ kind, generated, total, proved: 0, missingAxiomData: 0 });
  const groups = [
    { module: "LeanCondensedMatter.A", counts: [bucket("theorem", false, 40000)] },
    { module: "LeanCondensedMatter.B", counts: [bucket("theorem", false, 10000)] },
    { module: "LeanCondensedMatter.C", counts: [bucket("def", true, 200000)] },
  ];
  for (const width of [360, 960, 1440]) {
    const scene = createMapScene(summaryHierarchy(groups), width, 670);
    assert.equal(scene.points.length, 0);
    const frame = scene.frame(createMapNavigation(width, 670));
    assert.deepEqual(frame.labels.map(region => region.name), ["A", "B"]);
    assert.equal(frame.labels[0].radius, 2 * frame.labels[1].radius);
    for (const region of frame.labels) {
      const { x, y, radius } = region;
      assert.ok(x >= radius && x + radius <= width && y >= radius && y + radius <= 670);
      assert.equal(frame.target(x, y).region, region);
      assert.equal(region.points.length, 0);
    }
    assert.deepEqual(frame.bundles, []);
  }
  assert.equal(summaryHierarchy(groups, "definition", true).root.visibleCounts.total, 200000);
  assert.equal(summaryHierarchy(groups, "definition", false).root.children.size, 0);
});

test("summary imports aggregate submodules without counting internal or external edges", () => {
  const groups = ["A", "B"].map(name => ({ module: "LeanCondensedMatter." + name,
    counts: [{ kind: "def", total: 2, proved: 0, missingAxiomData: 0 }] }));
  const tree = summaryHierarchy(groups, "*", false, [
    { name: "LeanCondensedMatter.A.X", dependencies: ["LeanCondensedMatter.B.Y", "LeanCondensedMatter.B.Z",
      "LeanCondensedMatter.A.Y", "Mathlib.B"] },
  ]);
  const [a, b] = tree.root.children.values();
  assert.deepEqual([...a.imports], [b]);
  assert.equal(b.imports.size, 0);
});
