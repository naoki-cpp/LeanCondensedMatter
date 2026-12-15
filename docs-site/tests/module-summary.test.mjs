import { test } from "node:test";
import assert from "node:assert/strict";
import { summaryCounts } from "../module-summary.js";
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
