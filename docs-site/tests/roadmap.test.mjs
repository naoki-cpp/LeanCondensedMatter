import { resolveReferences, targetReferences } from "../roadmap-links.js";
import { readSection, documentPath } from "../roadmap-source.js";
import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { markdown, roadmapNotes } from "../../scripts/render-roadmap.mjs";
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

test("roadmap previews use the matching scope of shared notes", () => {
  const { summaries: excerpts } = roadmapNotes(data);
  assert.ok(data.targets.every(target => excerpts[target.id]?.trim()));
  assert.notEqual(excerpts.R003, excerpts.R004);
  assert.match(excerpts.R032, /trace per unit volume/i);
  assert.deepEqual(excerpts, JSON.parse(readFileSync(new URL("../roadmap-summaries.json", import.meta.url), "utf8")));
});

test("summary anchors are independent of milestone wording and reject stale headings", () => {
  const target = data.targets.find(t => t.details.summaryAnchor);
  const targets = [{ ...target, milestones: [] }];
  assert.deepEqual(roadmapNotes({ targets }), roadmapNotes({ targets: [target] }));
  targets[0].details = { ...target.details, summaryAnchor: "missing-section" };
  assert.throws(() => roadmapNotes({ targets }), /Missing roadmap summary/);
});

test("both notes outputs share one file snapshot but retain different anchors", () => {
  const file = "docs/notes.md";
  const targets = [
    { id: "R001", details: { path: file + "#details", summaryAnchor: "preview" } },
    { id: "R002", details: { path: file + "#other" } },
  ];
  let reads = 0;
  const read = path => {
    assert.equal(path, file);
    return "## Details\n`scope_lemma`\n## Preview\nPreview " + (++reads) +
      " uses `preview_lemma`.\n## Other\nOther `other_lemma`.";
  };
  const { summaries, references } = roadmapNotes({ targets }, read);
  assert.equal(reads, 1);
  assert.deepEqual(summaries, { R001: "Preview 1 uses preview_lemma.", R002: "Other other_lemma." });
  assert.deepEqual(references, { [file + "#details"]: ["scope_lemma"], [file + "#other"]: ["other_lemma"] });
  assert.match(roadmapNotes({ targets }, read).summaries.R001, /^Preview 2 /);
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

test("references link unique names in both directions and skip ambiguous or generated entries", () => {
  const catalog = ["A.result", "B.result", "A.unique", "A.auto"].map(name => ({
    name, module: "LeanCondensedMatter.Example", generated: name === "A.auto",
  }));
  const { byTarget, byDeclaration } = resolveReferences(catalog, { R001: ["result", "auto", "unique", "B.result"] });
  assert.deepEqual([...byTarget.get("R001").declarations], [catalog[2], catalog[1]]);
  assert.deepEqual(byDeclaration.get("A.unique"), ["R001"]);
  assert.deepEqual([...byTarget.get("R001").regions], ["Example"]);
});

test("the reference index follows source sections even when roadmap IDs change", () => {
  const target = data.targets.find(item => item.id === "R003");
  const { references: index } = roadmapNotes({ targets: [target] });
  const refs = targetReferences([{ ...target, id: "R900" }, { id: "R003", details: { path: "new" } }], index);
  assert.ok(refs.R900.includes("hamiltonian_eq_spinSum"));
  assert.deepEqual(refs.R003, []);
});
