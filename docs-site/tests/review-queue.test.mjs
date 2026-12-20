import { test } from "node:test";
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { join } from "node:path";
import { createCatalogData } from "../catalog-data.js";
import { mountReviewQueue } from "../review-queue.js";

function controls(context) {
  const before = globalThis.document;
  context.after(() => { globalThis.document = before; });
  const element = () => ({
    children: [],
    append(...children) { this.children.push(...children); },
    replaceChildren(...children) { this.children = children; },
    addEventListener(event, callback) { this[event] = callback; },
  });
  globalThis.document = { createElement: element };
  const ui = Object.fromEntries(
    ["region", "category", "status", "results", "navigation"].map((key) => [key, element()]));
  ui.category.value = "*";
  ui.panel = { querySelector: (selector) => ui[selector.slice("[data-review-".length, -1)] };
  return ui;
}

function names(ui) {
  return ui.results.children.map((button) => button.textContent);
}

const testRegions = [{ module: "LeanCondensedMatter.Math" }, { module: "LeanCondensedMatter.Models" }];

test("pages through canonical tags only and opens the exact declaration name", async (context) => {
  const ui = controls(context);
  const calls = [];
  const rows = new Map(Array.from({ length: 22 }, (_, i) => {
    const name = `Operator.Owner.example${String(i).padStart(2, "0")}`;
    return [name, { name, reviewQueues: [i === 21 ? "replacement" : "publicSingleConsumer"] }];
  }));
  rows.set("NoDisposition", { name: "NoDisposition", terminal: true });
  rows.set("Unrecognized", { name: "Unrecognized", reviewQueues: ["unknown"] });
  mountReviewQueue(ui.panel, { groups: testRegions,
    loadRegion: async (group) => { calls.push(group.module); return rows; },
    onOpenDeclaration: (name) => calls.push(name),
  });
  assert.deepEqual(calls, []);
  ui.region.value = testRegions[0].module;
  await ui.region.change();
  assert.match(ui.status.textContent, /1–20 of 22/);
  assert.equal(names(ui).length, 20);
  const [prev, next] = ui.navigation.children;
  assert.ok(prev.disabled);
  next.click();
  assert.match(ui.status.textContent, /21–22 of 22/);
  assert.deepEqual(names(ui), ["Operator.Owner.example20", "Operator.Owner.example21"]);
  assert.ok(next.disabled);
  prev.click();
  assert.equal(names(ui)[0], "Operator.Owner.example00");

  ui.category.value = "replacement";
  ui.category.change();
  assert.deepEqual(names(ui), ["Operator.Owner.example21"]);
  assert.ok(ui.navigation.hidden);
  ui.results.children[0].click();
  assert.deepEqual(calls, [testRegions[0].module, "Operator.Owner.example21"]);

  ui.category.value = "retainedReaudit";
  ui.category.change();
  assert.deepEqual(names(ui), []);
  assert.match(ui.status.textContent, /No matching entries/);
});

test("ignores stale region responses and retries only the selected region", async (context) => {
  const ui = controls(context);
  let resolveMath;
  let modelLoads = 0;
  mountReviewQueue(ui.panel, { groups: testRegions,
    loadRegion: ({ module }) => {
      if (module === testRegions[0].module) return new Promise((resolve) => { resolveMath = resolve; });
      if (++modelLoads === 1) return Promise.reject(new Error("temporary publication failure"));
      return Promise.resolve(new Map([["Model.retained", { name: "Model.retained", reviewQueues: ["retainedReaudit"] }]]));
    },
  });

  ui.region.value = testRegions[0].module;
  const pending = ui.region.change();
  assert.ok(ui.category.disabled);
  ui.region.value = testRegions[1].module;
  await ui.region.change();
  assert.match(ui.status.textContent, /Could not load/);
  assert.deepEqual(names(ui), ["Retry region"]);
  resolveMath(new Map([["Other", { name: "Other", reviewQueues: ["terminal"] }]]));
  await pending;
  assert.deepEqual(names(ui), ["Retry region"]);
  await ui.results.children[0].click();
  assert.deepEqual(names(ui), ["Model.retained"]);
  assert.equal(modelLoads, 2);
  assert.equal(ui.category.disabled, false);
});

if (process.env.LCM_COMPILED_REVIEW_EXPLORER) {
  test("browses a compiled audit and opens its original evidence", async (context) => {
    const ui = controls(context);
    const fetched = [];
    const catalog = createCatalogData(async (path) => {
      fetched.push(path);
      return { ok: true, json: async () => JSON.parse(
        await readFile(join(process.env.LCM_COMPILED_REVIEW_EXPLORER, path), "utf8")) };
    }, "");
    const groups = await catalog.overview();
    let rows;
    mountReviewQueue(ui.panel, { groups,
      loadRegion: async (group) => rows = await catalog.region(group),
      onOpenDeclaration: (name) => catalog.presentation(rows.find((row) => row.name === name)),
    });
    assert.deepEqual(fetched, ["module-summary.json"]);
    ui.region.value = "LeanCondensedMatter";
    await ui.region.change();
    ui.category.value = "replacement";
    ui.category.change();
    assert.ok(names(ui).includes("fixed"));
    assert.ok(!names(ui).includes("retainedFixed"));

    ui.category.value = "retainedReaudit";
    ui.category.change();
    assert.deepEqual(names(ui), ["retainedFixed"]);
    ui.category.value = "consumerChain";
    ui.category.change();
    assert.ok(names(ui).includes("chainStart"));
    assert.equal(fetched.length, 2);
    assert.match(fetched[1], /^declaration-regions\//u);
    const evidence = await ui.results.children[names(ui).indexOf("chainStart")].click();
    assert.deepEqual(evidence.singleConsumerChain, ["chainStart", "chainMiddle", "chainEnd"]);
    assert.match(evidence.statement, /x = x/u);
    assert.equal(rows.find((row) => row.name === "chainEnd").kind, "opaque");
    assert.equal(fetched.length, 4);
  });
}
