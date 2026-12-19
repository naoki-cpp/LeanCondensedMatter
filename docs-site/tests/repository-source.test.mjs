import { test } from "node:test";
import assert from "node:assert/strict";
import { leanModuleDoc, loadRepositorySource } from "../repository-source.js";
import { readSection } from "../roadmap-source.js";

test("one source request is shared for a revision but not across revisions", async (context) => {
  const requests = [];
  context.mock.method(globalThis, "fetch", async (url) => {
    requests.push(url);
    return { ok: true, text: async () => url };
  });
  const path = "LeanCondensedMatter/Trace α.lean";
  const numbered = loadRepositorySource(path, "0123456789abcdef");
  assert.equal(numbered, loadRepositorySource(path, "0123456789abcdef"));
  const live = loadRepositorySource(path);
  assert.notEqual(await numbered, await live);
  assert.deepEqual(requests.map(url => url.split("/").slice(-3).join("/")), [
    "0123456789abcdef/LeanCondensedMatter/Trace%20%CE%B1.lean",
    "main/LeanCondensedMatter/Trace%20%CE%B1.lean",
  ]);
});

test("a failed source request is not cached", async (context) => {
  let attempts = 0;
  context.mock.method(globalThis, "fetch", async () => ++attempts === 1
    ? { ok: false, status: 404 }
    : { ok: true, text: async () => "restored" });
  await assert.rejects(loadRepositorySource("docs/retry-fixture.md"), /404/);
  assert.equal(await loadRepositorySource("docs/retry-fixture.md"), "restored");
  assert.equal(attempts, 2);
});

test("the same module document feeds overview text and roadmap sections", () => {
  const source = "-- Example: /- not a real comment\n/- Ordinary comment with nested /-! marker -/. -/\n"
    + "import Lean\n/-!\n# Module\nIntro\n/- Nested /- second -/ comment -/\n"
    + "## Scope\nOnly finite windows.\n-/\n"
    + "def x := 0\n/-!\n# Wrong document\n-/";
  assert.match(leanModuleDoc(source), /Intro[\s\S]*Only finite windows/);
  assert.doesNotMatch(leanModuleDoc(source), /Wrong document/);
  assert.equal(readSection(source, "Layer.lean#scope").text, "Only finite windows.");
  assert.equal(leanModuleDoc("/-! Not closed /- nested -/"), "");
});
