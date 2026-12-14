import { readSection, documentPath } from "../roadmap-source.js";
import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { markdown } from "../../scripts/render-roadmap.mjs";
import { filterTargets } from "../roadmap.js";

const data = JSON.parse(readFileSync(new URL("../roadmap.json", import.meta.url), "utf8"));

test("roadmap targets have valid tracks, scoped progress and local detail pages", () => {
  assert.ok(data.targets.length);
  assert.equal(new Set(data.targets.map(t => t.id)).size, data.targets.length);
  for (const target of data.targets) assert.match(target.id, /^R\d+$/);
  assert.equal(new Set(data.targets.map(item => item.title)).size, data.targets.length);
  for (const target of data.targets) {
    assert.ok(target.title.trim() && target.areas.length && target.tracks.length && target.milestones.length);
    for (const key of target.tracks) assert.ok(Object.hasOwn(data.tracks, key));
    for (const milestone of target.milestones) {
      assert.ok(Object.hasOwn(data.statuses, milestone.status));
      if (target.milestones.length > 1) assert.ok(milestone.scope?.trim());
    }
    assert.match(target.details.path, /^(docs|LeanCondensedMatter)\//);
    assert.ok(existsSync(new URL("../../" + target.details.path, import.meta.url)), target.details.path);
  }
});

test("Markdown roadmap is generated from the same records as the HTML page", () => {
  const current = readFileSync(new URL("../../docs/roadmap.md", import.meta.url), "utf8");
  assert.equal(current.replaceAll("\r\n", "\n"), markdown(data), "Run node scripts/render-roadmap.mjs");
});

test("filtering by one milestone retains qualifications and open work", () => {
  const mixed = { tracks: ["B", "C"], areas: ["Math"], milestones: [
    { status: "proved", scope: "Finite case" }, { status: "idea", scope: "General case" },
  ] };
  for (const status of ["proved", "idea"]) {
    assert.deepEqual(filterTargets([mixed], { track: "C", area: "Math", status }), [mixed]);
  }
  for (const query of [{ track: "D" }, { status: "stated" }, { area: "Crystal" }]) {
    assert.deepEqual(filterTargets([mixed], query), []);
  }
});

test("every target has readable notes in its linked document or Lean module", () => {
  for (const { details: { path } } of data.targets) {
    const source = readFileSync(new URL("../../" + documentPath(path), import.meta.url), "utf8");
    assert.ok(readSection(source, path)?.text, path);
  }
});

test("notes include subsections and exclude the next sibling", () => {
  const source = "# Main\n## Selected\nA\n### Child\nB\n## Next\nC";
  assert.equal(readSection(source, "a.md#selected").text, "A\n### Child\nB");
  assert.equal(readSection(source, "a.md#missing"), null);
});
