import { test } from "node:test";
import assert from "node:assert/strict";
import { sitePage } from "../site-page.js";
import { trackProgress, featuredResults } from "../home.js";
import { writeExplorerLocation } from "../explorer-location.js";

const url = path => new URL(path, "https://example.org/project/");

test("home and explorer have separate URLs and deep links keep working", () => {
  for (const path of ["", "#home", "?utm_source=notes"]) assert.equal(sitePage(url(path)), "home");
  for (const path of ["?view=explorer", "?browse=Models", "?view=imports", "#QuantumTheory.result", "?module=A"]) {
    assert.equal(sitePage(url(path)), "explorer");
  }
  assert.equal(sitePage(url("?view=roadmap&track=A")), "roadmap");
  const { path } = writeExplorerLocation(url("?browse=Models").href, {
    page: "overview", browse: "LeanCondensedMatter", depth: 2, direction: "both", module: "*",
  });
  assert.equal(path, "/project/?view=explorer");
  const selection = writeExplorerLocation(url(path).href, {
    page: "overview", browse: "LeanCondensedMatter", depth: 2, direction: "both", module: "*",
  }, "Example.result");
  assert.equal(url(selection.path).searchParams.get("declaration"), "Example.result");
  assert.equal(url(selection.path).searchParams.get("view"), "explorer");
});

test("mixed progress counts milestones once even when a target spans tracks", () => {
  const targets = [{ tracks: ["A", "B"], milestones: [{ status: "proved" }, { status: "idea" }] }];
  assert.deepEqual(trackProgress(targets), { proved: 1, total: 2 });
});

test("home features documented, proved results with structured data only", () => {
  const row = { name: "example", kind: "theorem", detailShard: "data", dependents: [], axioms: [] };
  const cited = { ...row, name: "cited", docString: "Example" };
  const rows = [row, cited, ...[{ generated: true }, { axioms: null }, { axioms: ["sorryAx"] },
    { kind: "def" }, { detailShard: null }].map(extra => ({ ...row, ...extra }))];
  assert.deepEqual(featuredResults(rows, { target: ["cited"] }), [cited, row]);
});
