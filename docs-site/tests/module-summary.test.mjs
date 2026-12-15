import { test } from "node:test";
import assert from "node:assert/strict";
import { layoutModuleSummary, summaryCounts } from "../module-summary.js";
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
  const map = layoutModuleSummary(groups);
  assert.equal(map.nodes.length, 2);
  assert.deepEqual(map.nodes.map((node) => node.label), ["A", "B"]);
  assert.equal(map.nodes[0].radius, 2 * map.nodes[1].radius);
  assert.ok(map.nodes.every(({ x, y, radius }) => x - radius >= 0 && x + radius <= map.width &&
    y - radius >= 0 && y + radius <= map.height));
  assert.equal(layoutModuleSummary(groups, "definition", true).nodes.length, 1);
  assert.equal(layoutModuleSummary(groups, "definition", false).nodes.length, 0);
  assert.deepEqual(layoutModuleSummary([...groups].reverse()), map);
  const narrow = layoutModuleSummary(groups, "*", true, 2);
  assert.equal(narrow.width, 440);
  assert.equal(narrow.nodes.length, 3);
  assert.ok(narrow.nodes[2].y > narrow.nodes[0].y);
});
